module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahim Bendahi, Alexandre Duplessis,
   Arnaud Fickinger, "Towards Scalable Persistence-Based Topological Optimization",
   arXiv:2605.10996 (v1), https://arxiv.org/abs/2605.10996v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Persistence-Based Topological Objectives, Closed Vietoris–Rips Filtrations, and RKHS Setup

Formalization of the mathematical background (point clouds in $\mathbb{R}^d$, closed Vietoris–Rips
filtrations and persistent homology diagrams, finite persistence diagrams, persistence-based
simplification/augmentation/Wasserstein objectives, anchor index sets, and Gaussian RKHS
interpolation) together with the concrete topological objectives (bunny augmentation loss, 2D
maxpers loss, and 2D collapser loss) from Bendahi, Duplessis, and Fickinger, *Towards Scalable
Persistence-Based Topological Optimization* (`arXiv:2605.10996v1`).

## Main declarations

- **Point clouds and closed Vietoris–Rips filtrations**:
  - `vrEdgeDiameter`, `vrEdgeDiameter_nonneg`, `vrEdgeDiameter_le_iff`,
    `isFaceMonotone_vrEdgeDiameter`: pairwise Euclidean edge diameter on finite vertex sets and its
    face monotonicity on `⊤ : PreAbstractSimplicialComplex ι`.
  - `vietorisRipsFiltration`, `mem_vietorisRipsFiltration_iff`, `vietorisRipsFiltration_mono`,
    `singleton_mem_vietorisRipsFiltration`, `vietorisRipsFiltrationFunctor`,
    `vietorisRipsPHDiagram`: closed Vietoris–Rips sublevel precomplexes $K_t(X)$, filtration
    functor, persistent homology diagram, and comparison inclusions with
    `AbstractSimplicialComplex.vietorisRipsComplex`.
- **Persistence diagrams and topological objectives**:
  - `PersistenceDiagram`, `PersistenceDiagram.persistence`,
    `PersistenceDiagram.persistence_nonneg`, `PersistenceDiagram.toPlanarDiagramSpace`: finite
    planar persistence diagrams with $0 \le b_\alpha \le d_\alpha$ and quotient embedding into
    `AlgebraicTopology.PlanarDiagramSpace`.
  - `simplificationLoss`, `simplificationLoss_nonneg`, `simplificationLoss_eq_zero_iff`,
    `augmentationLoss`, `augmentationLoss_nonpos`: squared-persistence simplification and
    augmentation losses.
  - `diagramWassersteinCost`, `diagramWassersteinDist`, `diagramWassersteinDist_nonneg`,
    `diagramWassersteinDist_self`, `diagramWassersteinDist_symm`,
    `diagramWassersteinDist_eq_zero_iff`: diagonal-padded $p$-Wasserstein matching cost and
    distance using `AlgebraicTopology.diagonalProj`.
  - `pointCloudBoxPenalty`, `pointCloudBoxPenalty_nonneg`, `pointCloudBoxPenalty_eq_zero_iff`,
    `bunnyLoss`, `bunnyLoss_eq`, `maxpersLoss`, `maxpersLoss_eq`, `collapserLoss`,
    `collapserLoss_nonneg`, `collapserLoss_eq_zero_iff`: box penalty for $[-1, 1]^d$, 3D bunny
    augmentation loss, 2D maxpers loss, and 2D collapser loss.
- **Anchor sets and Gaussian RKHS interpolation**:
  - `anchorIndexSet`, `mem_anchorIndexSet_iff`, `card_anchorIndexSet_le`: active anchor set
    $I(X) = \{i : g_i \neq 0\}$.
  - `gaussianKernelScalar`, `rkhsKernelMatrix`, `rkhsKernelMatrix_isSymm`, `rkhsVectorField`,
    `IsRKHSInterpolant`, `existsUnique_isRKHSInterpolant_of_posDef`: scalar Gaussian kernel,
    symmetric kernel Gram matrix, representer-theorem vector field, and unique solvability under
    positive definiteness.
- **Non-vacuity witnesses**:
  - Explicit 3-point equilateral triangle `equilateralTriangle` in `EuclideanSpace ℝ (Fin 2)`
    exhibiting `vrEdgeDiameter`, `vietorisRipsFiltration` transitions across scale $t = 1$,
    `pointCloudBoxPenalty`, `bunnyLoss`, `maxpersLoss`, `collapserLoss`, positive definiteness of
    `rkhsKernelMatrix`, and unique RKHS interpolation.

## Source correspondence

- Source file: `iclr2026_conference.tex` (`arXiv:2605.10996v1`).
- Section 3.1 (Point clouds, closed Vietoris–Rips filtration, persistence diagrams):
  `vrEdgeDiameter`, `isFaceMonotone_vrEdgeDiameter`, `vietorisRipsFiltration`,
  `vietorisRipsFiltrationFunctor`, `vietorisRipsPHDiagram`, `PersistenceDiagram`.
- Section 3.2 (Persistence-based objectives): `simplificationLoss`, `augmentationLoss`,
  `diagramWassersteinCost`, `diagramWassersteinDist`.
- Section 3.3 (Sparsity of topological gradients and anchors): `anchorIndexSet`.
- Section 3.4 (Diffeomorphic interpolation as ambient smoothing): `gaussianKernelScalar`,
  `rkhsKernelMatrix`, `rkhsVectorField`, `IsRKHSInterpolant`.
- Section 5 (Bunny augmentation objective): `pointCloudBoxPenalty`, `bunnyLoss`.
- Appendix D (2D maxpers and 2D collapser objectives): `maxpersLoss`, `collapserLoss`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_10996

open CategoryTheory PaperLib.CategoryTheory
open scoped Matrix

universe u

/-! ### 1. Point clouds and closed Vietoris–Rips filtrations -/

section VietorisRips

variable {ι : Type u} {d : ℕ}

/-- Pairwise Euclidean edge diameter $\max_{p, q \in \sigma} \|x_p - x_q\|_2$ of a finite vertex
subset $\sigma$ in a point cloud $x : \iota \to \mathbb{R}^d$, taking value $0$ on `∅`. -/
noncomputable def vrEdgeDiameter (x : ι → EuclideanSpace ℝ (Fin d)) (σ : Finset ι) : ℝ :=
  if h : (σ ×ˢ σ).Nonempty then
    (σ ×ˢ σ).sup' h fun pq ↦ ‖x pq.1 - x pq.2‖
  else 0

/-- Definitional unfolding of `vrEdgeDiameter`. -/
lemma vrEdgeDiameter_def (x : ι → EuclideanSpace ℝ (Fin d)) (σ : Finset ι) :
    vrEdgeDiameter x σ =
      if h : (σ ×ˢ σ).Nonempty then
        (σ ×ˢ σ).sup' h fun pq ↦ ‖x pq.1 - x pq.2‖
      else 0 := rfl

/-- Nonnegativity of `vrEdgeDiameter`. -/
lemma vrEdgeDiameter_nonneg (x : ι → EuclideanSpace ℝ (Fin d)) (σ : Finset ι) :
    0 ≤ vrEdgeDiameter x σ := by
  rw [vrEdgeDiameter_def]
  split_ifs with h
  · obtain ⟨⟨p, q⟩, hpq⟩ := h
    exact (norm_nonneg (x p - x q)).trans
      (Finset.le_sup' (fun pq : ι × ι ↦ ‖x pq.1 - x pq.2‖) hpq)
  · exact le_rfl

/-- Upper-bound characterization of `vrEdgeDiameter x σ ≤ t`. -/
@[simp]
lemma vrEdgeDiameter_le_iff (x : ι → EuclideanSpace ℝ (Fin d)) (σ : Finset ι) (t : ℝ) :
    vrEdgeDiameter x σ ≤ t ↔ 0 ≤ t ∧ ∀ p ∈ σ, ∀ q ∈ σ, ‖x p - x q‖ ≤ t := by
  rw [vrEdgeDiameter_def]
  split_ifs with hne
  · constructor
    · intro ht
      refine ⟨?_, fun p hp q hq ↦ ?_⟩
      · obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := hne
        exact (norm_nonneg (x p₀ - x q₀)).trans
          ((Finset.le_sup' (fun pq : ι × ι ↦ ‖x pq.1 - x pq.2‖) hpq₀).trans ht)
      · have hpq : (p, q) ∈ σ ×ˢ σ := Finset.mem_product.mpr ⟨hp, hq⟩
        exact (Finset.le_sup' (fun pq : ι × ι ↦ ‖x pq.1 - x pq.2‖) hpq).trans ht
    · rintro ⟨_, hpq⟩
      rw [Finset.sup'_le_iff]
      rintro ⟨p, q⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hp, hq⟩
      exact hpq p hp q hq
  · constructor
    · intro ht
      refine ⟨ht, fun p hp q hq ↦ ?_⟩
      exact (hne ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩⟩).elim
    · exact fun h ↦ h.1

/-- Upper-bound characterization of `vrEdgeDiameter x σ ≤ t` on a nonempty subset `σ`. -/
lemma vrEdgeDiameter_le_iff_of_nonempty (x : ι → EuclideanSpace ℝ (Fin d)) {σ : Finset ι}
    (hσ : σ.Nonempty) (t : ℝ) :
    vrEdgeDiameter x σ ≤ t ↔ ∀ p ∈ σ, ∀ q ∈ σ, ‖x p - x q‖ ≤ t := by
  rw [vrEdgeDiameter_le_iff]
  obtain ⟨p₀, hp₀⟩ := hσ
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa using h p₀ hp₀ p₀ hp₀, h⟩⟩

/-- The edge diameter of any singleton `{i}` vanishes. -/
@[simp, grind =]
lemma vrEdgeDiameter_singleton (x : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    vrEdgeDiameter x {i} = 0 := by
  refine le_antisymm ?_ (vrEdgeDiameter_nonneg x {i})
  rw [vrEdgeDiameter_le_iff]
  refine ⟨le_rfl, fun p hp q hq ↦ ?_⟩
  rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq, sub_self, norm_zero]

/-- `vrEdgeDiameter x` is face-monotone on the full precomplex `⊤`. -/
theorem isFaceMonotone_vrEdgeDiameter (x : ι → EuclideanSpace ℝ (Fin d)) :
    (⊤ : PreAbstractSimplicialComplex ι).IsFaceMonotone (vrEdgeDiameter x) := by
  intro σ τ _ hτ hτσ
  rw [vrEdgeDiameter_le_iff_of_nonempty x hτ]
  intro p hp q hq
  have hpq : (p, q) ∈ σ ×ˢ σ := Finset.mem_product.mpr ⟨hτσ hp, hτσ hq⟩
  rw [vrEdgeDiameter_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun pq : ι × ι ↦ ‖x pq.1 - x pq.2‖) hpq
  · exact (hne ⟨(p, q), hpq⟩).elim

/-- Closed Vietoris–Rips filtration precomplex $K_t(X) = \{\sigma : \|x_p - x_q\|_2 \le t \
\forall p, q \in \sigma\}$ at filtration scale $t \in \mathbb{R}$. -/
noncomputable def vietorisRipsFiltration (x : ι → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    PreAbstractSimplicialComplex ι :=
  (⊤ : PreAbstractSimplicialComplex ι).weightSublevel (isFaceMonotone_vrEdgeDiameter x) t

/-- Definitional unfolding of `vietorisRipsFiltration`. -/
lemma vietorisRipsFiltration_def (x : ι → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    vietorisRipsFiltration x t =
      (⊤ : PreAbstractSimplicialComplex ι).weightSublevel (isFaceMonotone_vrEdgeDiameter x) t :=
  rfl

/-- Face membership characterization for `vietorisRipsFiltration x t`. -/
@[simp, grind =]
lemma mem_vietorisRipsFiltration_iff (x : ι → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (σ : Finset ι) :
    σ ∈ vietorisRipsFiltration x t ↔ σ.Nonempty ∧ ∀ p ∈ σ, ∀ q ∈ σ, ‖x p - x q‖ ≤ t := by
  rw [vietorisRipsFiltration_def, PreAbstractSimplicialComplex.mem_weightSublevel_iff]
  change σ.Nonempty ∧ vrEdgeDiameter x σ ≤ t ↔ _
  exact and_congr_right fun hσ ↦ vrEdgeDiameter_le_iff_of_nonempty x hσ t

/-- Monotonicity of `vietorisRipsFiltration x` with respect to the scale parameter `t`. -/
theorem vietorisRipsFiltration_mono (x : ι → EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    vietorisRipsFiltration x t₁ ≤ vietorisRipsFiltration x t₂ :=
  (⊤ : PreAbstractSimplicialComplex ι).weightSublevel_mono (isFaceMonotone_vrEdgeDiameter x) ht

/-- Every singleton `{i}` belongs to `vietorisRipsFiltration x t` for `0 ≤ t`. -/
lemma singleton_mem_vietorisRipsFiltration (x : ι → EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 ≤ t) (i : ι) :
    ({i} : Finset ι) ∈ vietorisRipsFiltration x t := by
  rw [mem_vietorisRipsFiltration_iff]
  refine ⟨Finset.singleton_nonempty i, fun p hp q hq ↦ ?_⟩
  rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq, sub_self, norm_zero]
  exact ht

/-- At negative filtration scales `t < 0`, `vietorisRipsFiltration x t` is empty (`⊥`). -/
lemma vietorisRipsFiltration_of_neg (x : ι → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t < 0) :
    vietorisRipsFiltration x t = ⊥ := by
  refine le_bot_iff.mp fun σ hσ ↦ ?_
  change σ ∈ vietorisRipsFiltration x t at hσ
  rw [mem_vietorisRipsFiltration_iff] at hσ
  obtain ⟨p, hp⟩ := hσ.1
  have h0 : (0 : ℝ) ≤ t := by simpa using hσ.2 p hp p hp
  linarith

/-- Functorial closed Vietoris–Rips filtration diagram $t \mapsto K_t(X)$ over $\mathbb{R}$. -/
noncomputable def vietorisRipsFiltrationFunctor (x : ι → EuclideanSpace ℝ (Fin d)) :
    Preorder.Diagram ℝ (PreAbstractSimplicialComplex ι) :=
  (⊤ : PreAbstractSimplicialComplex ι).weightSublevelFunctor (isFaceMonotone_vrEdgeDiameter x)

/-- Definitional unfolding of `vietorisRipsFiltrationFunctor`. -/
lemma vietorisRipsFiltrationFunctor_def (x : ι → EuclideanSpace ℝ (Fin d)) :
    vietorisRipsFiltrationFunctor x =
      (⊤ : PreAbstractSimplicialComplex ι).weightSublevelFunctor
        (isFaceMonotone_vrEdgeDiameter x) := rfl

/-- Object evaluation of `vietorisRipsFiltrationFunctor x` at scale `t`. -/
@[simp, grind =]
lemma vietorisRipsFiltrationFunctor_obj (x : ι → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (vietorisRipsFiltrationFunctor x).obj t = vietorisRipsFiltration x t := rfl

/-- Morphism action of `vietorisRipsFiltrationFunctor x` on `h : t₁ ⟶ t₂`. -/
@[simp]
lemma vietorisRipsFiltrationFunctor_map (x : ι → EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℝ}
    (h : t₁ ⟶ t₂) :
    (vietorisRipsFiltrationFunctor x).map h =
      homOfLE (vietorisRipsFiltration_mono x h.le) := rfl

/-- Degree-`k` persistent homology diagram $t \mapsto H_k(K_t(X); \mathbb{Z}_2)$ of the closed
Vietoris–Rips filtration on a point cloud `x : ι → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vietorisRipsPHDiagram (x : ι → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Preorder.Diagram ℝ (ModuleCat.{u} (ZMod 2)) :=
  (⊤ : PreAbstractSimplicialComplex ι).persistentHomologyDiagram
    (isFaceMonotone_vrEdgeDiameter x) k

/-- Definitional unfolding of `vietorisRipsPHDiagram`. -/
lemma vietorisRipsPHDiagram_def (x : ι → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    vietorisRipsPHDiagram x k =
      (⊤ : PreAbstractSimplicialComplex ι).persistentHomologyDiagram
        (isFaceMonotone_vrEdgeDiameter x) k := rfl

/-- Object evaluation of `vietorisRipsPHDiagram x k` at scale `t`. -/
@[simp, grind =]
lemma vietorisRipsPHDiagram_obj (x : ι → EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : ℝ) :
    (vietorisRipsPHDiagram x k).obj t =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor ι k).obj
        (vietorisRipsFiltration x t) := rfl

/-- Morphism action of `vietorisRipsPHDiagram x k` on `h : t₁ ⟶ t₂`. -/
@[simp]
lemma vietorisRipsPHDiagram_map (x : ι → EuclideanSpace ℝ (Fin d)) (k : ℕ) {t₁ t₂ : ℝ}
    (h : t₁ ⟶ t₂) :
    (vietorisRipsPHDiagram x k).map h =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor ι k).map
        (homOfLE (vietorisRipsFiltration_mono x h.le)) := rfl

/-- For `t < r` with `0 < r`, the closed Vietoris–Rips complex `vietorisRipsFiltration x t` embeds
into the pullback of `AbstractSimplicialComplex.vietorisRipsComplex` along `x`. -/
theorem vietorisRipsFiltration_le_comap_vietorisRipsComplex
    (x : ι → EuclideanSpace ℝ (Fin d)) {t r : ℝ} (hr : 0 < r) (htr : t < r) :
    vietorisRipsFiltration x t ≤
      (AbstractSimplicialComplex.vietorisRipsComplex
        (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex.comap x := by
  intro σ hσ
  change σ ∈ vietorisRipsFiltration x t at hσ
  change σ ∈ (AbstractSimplicialComplex.vietorisRipsComplex
    (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex.comap x
  rw [mem_vietorisRipsFiltration_iff] at hσ
  rw [PreAbstractSimplicialComplex.mem_comap,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
  refine ⟨hσ.1.image x, fun u hu v hv ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hσ.2 p hp q hq) htr

/-- For `0 < r ≤ t`, the pullback of `AbstractSimplicialComplex.vietorisRipsComplex` along `x`
is a subcomplex of `vietorisRipsFiltration x t`. -/
theorem comap_vietorisRipsComplex_le_vietorisRipsFiltration
    (x : ι → EuclideanSpace ℝ (Fin d)) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (AbstractSimplicialComplex.vietorisRipsComplex
      (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex.comap x ≤
      vietorisRipsFiltration x t := by
  intro σ hσ
  change σ ∈ (AbstractSimplicialComplex.vietorisRipsComplex
    (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex.comap x at hσ
  change σ ∈ vietorisRipsFiltration x t
  rw [PreAbstractSimplicialComplex.mem_comap,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ
  rw [mem_vietorisRipsFiltration_iff]
  refine ⟨Finset.image_nonempty.mp hσ.1, fun p hp q hq ↦ ?_⟩
  have hdist := hσ.2 (x p) (Finset.mem_image_of_mem x hp) (x q) (Finset.mem_image_of_mem x hq)
  rw [dist_eq_norm] at hdist
  exact (le_of_lt hdist).trans hrt

/-- For `t < r` with `0 < r`, the direct image `(vietorisRipsFiltration x t).map x` is a subcomplex
of `AbstractSimplicialComplex.vietorisRipsComplex (EuclideanSpace ℝ (Fin d)) r hr`. -/
theorem vietorisRipsFiltration_map_le_vietorisRipsComplex
    (x : ι → EuclideanSpace ℝ (Fin d)) {t r : ℝ} (hr : 0 < r) (htr : t < r) :
    (vietorisRipsFiltration x t).map x ≤
      (AbstractSimplicialComplex.vietorisRipsComplex
        (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex := by
  rintro τ ⟨σ, hσ, rfl⟩
  exact vietorisRipsFiltration_le_comap_vietorisRipsComplex x hr htr hσ

/-- Canonical simplicial map from the closed Vietoris–Rips complex `vietorisRipsFiltration x t` to
`AbstractSimplicialComplex.vietorisRipsComplex (EuclideanSpace ℝ (Fin d)) r hr` for `t < r`. -/
noncomputable def vietorisRipsFiltrationToComplex [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) {t r : ℝ} (hr : 0 < r) (htr : t < r) :
    PreAbstractSimplicialComplex.SimplicialMap (vietorisRipsFiltration x t)
      (AbstractSimplicialComplex.vietorisRipsComplex
        (EuclideanSpace ℝ (Fin d)) r hr).toPreAbstractSimplicialComplex :=
  (PreAbstractSimplicialComplex.SimplicialMap.comapMap _ x).comp
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (vietorisRipsFiltration_le_comap_vietorisRipsComplex x hr htr))

/-- On a subset `A : Set (EuclideanSpace ℝ (Fin d))`, `vietorisRipsFiltration Subtype.val t` is
contained in `AbstractSimplicialComplex.vietorisRipsComplex A r hr` whenever `t < r`. -/
theorem vietorisRipsFiltration_subtype_le_vietorisRipsComplex
    (A : Set (EuclideanSpace ℝ (Fin d))) {t r : ℝ} (hr : 0 < r) (htr : t < r) :
    vietorisRipsFiltration (Subtype.val : A → EuclideanSpace ℝ (Fin d)) t ≤
      (AbstractSimplicialComplex.vietorisRipsComplex A r hr).toPreAbstractSimplicialComplex := by
  intro σ hσ
  change σ ∈ vietorisRipsFiltration (Subtype.val : A → EuclideanSpace ℝ (Fin d)) t at hσ
  change σ ∈ (AbstractSimplicialComplex.vietorisRipsComplex
    A r hr).toPreAbstractSimplicialComplex
  rw [mem_vietorisRipsFiltration_iff] at hσ
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_vietorisRipsComplex_iff]
  refine ⟨hσ.1, fun p hp q hq ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm]
  exact lt_of_le_of_lt (hσ.2 p hp q hq) htr

/-- On a subset `A : Set (EuclideanSpace ℝ (Fin d))`, `AbstractSimplicialComplex.vietorisRipsComplex
A r hr` is contained in `vietorisRipsFiltration Subtype.val t` whenever `0 < r ≤ t`. -/
theorem vietorisRipsComplex_le_vietorisRipsFiltration_subtype
    (A : Set (EuclideanSpace ℝ (Fin d))) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (AbstractSimplicialComplex.vietorisRipsComplex A r hr).toPreAbstractSimplicialComplex ≤
      vietorisRipsFiltration (Subtype.val : A → EuclideanSpace ℝ (Fin d)) t := by
  intro σ hσ
  change σ ∈ (AbstractSimplicialComplex.vietorisRipsComplex
    A r hr).toPreAbstractSimplicialComplex at hσ
  change σ ∈ vietorisRipsFiltration (Subtype.val : A → EuclideanSpace ℝ (Fin d)) t
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ
  rw [mem_vietorisRipsFiltration_iff]
  refine ⟨hσ.1, fun p hp q hq ↦ ?_⟩
  have hdist := hσ.2 p hp q hq
  rw [Subtype.dist_eq, dist_eq_norm] at hdist
  exact (le_of_lt hdist).trans hrt

end VietorisRips

/-! ### 2. Persistence diagrams and topological optimization objectives -/

section PersistenceObjectives

/-- Finite planar persistence diagram $\mathrm{Dgm} = \{(b_\alpha, d_\alpha)\}_{\alpha \in \kappa}$
satisfying $0 \le b_\alpha \le d_\alpha$ for every index $\alpha \in \kappa$. -/
@[ext]
structure PersistenceDiagram (κ : Type*) where
  /-- Birth-death pairs $(b_\alpha, d_\alpha) \in \mathbb{R} \times \mathbb{R}$. -/
  points : κ → ℝ × ℝ
  /-- Nonnegativity of birth scales: $0 \le b_\alpha$. -/
  nonneg_birth : ∀ α, 0 ≤ (points α).1
  /-- Birth-death order: $b_\alpha \le d_\alpha$. -/
  birth_le_death : ∀ α, AlgebraicTopology.IsBirthDeathPair (points α)

namespace PersistenceDiagram

/-- Persistence (lifespan) $\mathrm{pers}_\alpha = d_\alpha - b_\alpha$ of feature $\alpha$ in
a persistence diagram `D`. -/
def persistence {κ : Type*} (D : PersistenceDiagram κ) (α : κ) : ℝ :=
  AlgebraicTopology.persistenceLifespan (D.points α)

/-- Definitional unfolding of `PersistenceDiagram.persistence`. -/
lemma persistence_def {κ : Type*} (D : PersistenceDiagram κ) (α : κ) :
    D.persistence α = AlgebraicTopology.persistenceLifespan (D.points α) := rfl

/-- Coordinate evaluation of `PersistenceDiagram.persistence`. -/
@[simp, grind =]
lemma persistence_apply {κ : Type*} (D : PersistenceDiagram κ) (α : κ) :
    D.persistence α = (D.points α).2 - (D.points α).1 := rfl

/-- Nonnegativity of feature persistence: $0 \le \mathrm{pers}_\alpha$. -/
lemma persistence_nonneg {κ : Type*} (D : PersistenceDiagram κ) (α : κ) :
    0 ≤ D.persistence α :=
  (D.birth_le_death α).persistenceLifespan_nonneg

/-- Nonnegativity of death scales: $0 \le d_\alpha$. -/
lemma nonneg_death {κ : Type*} (D : PersistenceDiagram κ) (α : κ) :
    0 ≤ (D.points α).2 :=
  (D.nonneg_birth α).trans (D.birth_le_death α)

/-- Quotient class of a finite persistence diagram in `AlgebraicTopology.PlanarDiagramSpace`. -/
noncomputable def toPlanarDiagramSpace {κ : Type*} [Fintype κ] (D : PersistenceDiagram κ) :
    AlgebraicTopology.PlanarDiagramSpace :=
  AlgebraicTopology.PlanarDiagramSpace.ofFamily D.points

/-- Definitional unfolding of `PersistenceDiagram.toPlanarDiagramSpace`. -/
lemma toPlanarDiagramSpace_def {κ : Type*} [Fintype κ] (D : PersistenceDiagram κ) :
    D.toPlanarDiagramSpace = AlgebraicTopology.PlanarDiagramSpace.ofFamily D.points := rfl

end PersistenceDiagram

/-- Topological simplification loss $\sum_{\alpha \in \tilde{\mathcal{I}}} \mathrm{pers}_\alpha^2$
on a selected subset `sub` of diagram features. -/
def simplificationLoss {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) : ℝ :=
  ∑ α ∈ sub, (D.persistence α) ^ 2

/-- Definitional unfolding of `simplificationLoss`. -/
lemma simplificationLoss_def {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    simplificationLoss D sub = ∑ α ∈ sub, (D.persistence α) ^ 2 := rfl

/-- Nonnegativity of `simplificationLoss`. -/
lemma simplificationLoss_nonneg {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    0 ≤ simplificationLoss D sub :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `simplificationLoss D sub = 0` iff every selected feature has zero persistence. -/
lemma simplificationLoss_eq_zero_iff {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    simplificationLoss D sub = 0 ↔ ∀ α ∈ sub, D.persistence α = 0 := by
  rw [simplificationLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun α _ ↦ ?_
  rw [sq_eq_zero_iff]

/-- `simplificationLoss D sub = 0` iff every selected point lies on the diagonal $b_\alpha =
d_\alpha$. -/
lemma simplificationLoss_eq_zero_iff_diag {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    simplificationLoss D sub = 0 ↔ ∀ α ∈ sub, (D.points α).1 = (D.points α).2 := by
  rw [simplificationLoss_eq_zero_iff]
  refine forall₂_congr fun α _ ↦ ?_
  rw [PersistenceDiagram.persistence_apply, sub_eq_zero, eq_comm]

/-- Topological augmentation loss $-\sum_{\alpha \in \tilde{\mathcal{I}}} \mathrm{pers}_\alpha^2$
on a selected subset `sub` of diagram features. -/
def augmentationLoss {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) : ℝ :=
  - simplificationLoss D sub

/-- Definitional unfolding of `augmentationLoss`. -/
lemma augmentationLoss_def {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    augmentationLoss D sub = - simplificationLoss D sub := rfl

/-- Nonpositivity of `augmentationLoss`. -/
lemma augmentationLoss_nonpos {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    augmentationLoss D sub ≤ 0 :=
  neg_nonpos.mpr (simplificationLoss_nonneg D sub)

/-- `augmentationLoss D sub = 0` iff every selected feature has zero persistence. -/
lemma augmentationLoss_eq_zero_iff {κ : Type*} (D : PersistenceDiagram κ) (sub : Finset κ) :
    augmentationLoss D sub = 0 ↔ ∀ α ∈ sub, D.persistence α = 0 := by
  rw [augmentationLoss_def, neg_eq_zero, simplificationLoss_eq_zero_iff]

/-- Total $p$-th power cost of a partial bijection $m : \kappa_1 \simeq. \kappa_2$ between finite
persistence diagrams `D₁` and `D₂`, matching unmatched points to `AlgebraicTopology.diagonalProj`.
-/
noncomputable def diagramWassersteinCost {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) (m : κ₁ ≃. κ₂) : ℝ :=
  (∑ i : κ₁, match m i with
    | some j => dist (D₁.points i) (D₂.points j) ^ p
    | none => dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) ^ p) +
  (∑ j : κ₂, match m.symm j with
    | some _ => 0
    | none => dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) ^ p)

/-- Definitional unfolding of `diagramWassersteinCost`. -/
lemma diagramWassersteinCost_def {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) (m : κ₁ ≃. κ₂) :
    diagramWassersteinCost D₁ D₂ p m =
      (∑ i : κ₁, match m i with
        | some j => dist (D₁.points i) (D₂.points j) ^ p
        | none => dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) ^ p) +
      (∑ j : κ₂, match m.symm j with
        | some _ => 0
        | none => dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) ^ p) :=
  rfl

/-- Nonnegativity of `diagramWassersteinCost`. -/
lemma diagramWassersteinCost_nonneg {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) (m : κ₁ ≃. κ₂) :
    0 ≤ diagramWassersteinCost D₁ D₂ p m := by
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
  · rcases m i with _ | j
    · exact Real.rpow_nonneg dist_nonneg p
    · exact Real.rpow_nonneg dist_nonneg p
  · rcases m.symm j with _ | i
    · exact Real.rpow_nonneg dist_nonneg p
    · exact le_rfl

private lemma sum_pequiv_matched_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (m : κ₁ ≃. κ₂) (f : κ₁ → κ₂ → ℝ) :
    (∑ i : κ₁, match m i with | some j => f i j | none => 0) =
      ∑ j : κ₂, match m.symm j with | some i => f i j | none => 0 := by
  classical
  have hL : (∑ i : κ₁, match m i with | some j => f i j | none => 0) =
      ∑ i : κ₁, ∑ j : κ₂, if m i = some j then f i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases m i with _ | j₀ <;> simp
  have hR : (∑ j : κ₂, match m.symm j with | some i => f i j | none => 0) =
      ∑ j : κ₂, ∑ i : κ₁, if m i = some j then f i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases h : m.symm j with _ | i₀
    · have hnone : ∀ i : κ₁, m i ≠ some j := fun i hi ↦ by
        have h' := (PEquiv.eq_some_iff m).mpr hi
        rw [h] at h'
        cases h'
      simp [hnone]
    · have heq : ∀ i : κ₁, (m i = some j) ↔ i = i₀ := fun i ↦ by
        rw [← PEquiv.eq_some_iff m, h, Option.some.injEq, eq_comm]
      simp [heq]
  rw [hL, hR, Finset.sum_comm]

/-- Symmetry of `diagramWassersteinCost` under `PEquiv.symm`. -/
lemma diagramWassersteinCost_symm {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) (m : κ₁ ≃. κ₂) :
    diagramWassersteinCost D₂ D₁ p m.symm = diagramWassersteinCost D₁ D₂ p m := by
  classical
  have hsplit₁ :
      (∑ i : κ₁, match m i with
        | some j => dist (D₁.points i) (D₂.points j) ^ p
        | none => dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) ^ p) =
      (∑ i : κ₁, match m i with
        | some j => dist (D₁.points i) (D₂.points j) ^ p
        | none => 0) +
      (∑ i : κ₁, match m i with
        | some _ => 0
        | none => dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) ^ p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases m i with _ | j <;> simp
  have hsplit₂ :
      (∑ j : κ₂, match m.symm j with
        | some i => dist (D₂.points j) (D₁.points i) ^ p
        | none => dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) ^ p) =
      (∑ j : κ₂, match m.symm j with
        | some i => dist (D₂.points j) (D₁.points i) ^ p
        | none => 0) +
      (∑ j : κ₂, match m.symm j with
        | some _ => 0
        | none => dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) ^ p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases m.symm j with _ | i <;> simp
  have hcomm :
      (∑ j : κ₂, match m.symm j with
        | some i => dist (D₂.points j) (D₁.points i) ^ p
        | none => 0) =
      ∑ j : κ₂, match m.symm j with
        | some i => dist (D₁.points i) (D₂.points j) ^ p
        | none => 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases m.symm j with _ | i
    · rfl
    · simp [dist_comm]
  have hmatch :
      (∑ j : κ₂, match m.symm j with
        | some i => dist (D₂.points j) (D₁.points i) ^ p
        | none => 0) =
      ∑ i : κ₁, match m i with
        | some j => dist (D₁.points i) (D₂.points j) ^ p
        | none => 0 :=
    hcomm.trans (sum_pequiv_matched_eq m (fun i j ↦ dist (D₁.points i) (D₂.points j) ^ p)).symm
  rw [diagramWassersteinCost_def, diagramWassersteinCost_def, hsplit₁, hsplit₂, hmatch,
    PEquiv.symm_symm]
  ring

/-- Diagonal-padded $p$-Wasserstein distance $W_p(D_1, D_2)$ between finite persistence diagrams
for $1 \le p$. -/
noncomputable def diagramWassersteinDist {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p)) ^ (1 / p)

/-- Definitional unfolding of `diagramWassersteinDist`. -/
lemma diagramWassersteinDist_def {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) :
    diagramWassersteinDist D₁ D₂ p =
      (Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p)) ^ (1 / p) := rfl

/-- Nonnegativity of `diagramWassersteinDist`. -/
lemma diagramWassersteinDist_nonneg {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) :
    0 ≤ diagramWassersteinDist D₁ D₂ p := by
  rw [diagramWassersteinDist_def]
  exact Real.rpow_nonneg
    ((Finset.le_inf'_iff _ _).mpr fun m _ ↦ diagramWassersteinCost_nonneg D₁ D₂ p m) _

/-- Attainment of the infimum in `diagramWassersteinCost` by an optimal partial equivalence. -/
theorem exists_pequiv_diagramWassersteinCost_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) :
    ∃ m : κ₁ ≃. κ₂, diagramWassersteinCost D₁ D₂ p m =
      Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p) := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p)
  exact ⟨m, hm.symm⟩

/-- Upper bound on `diagramWassersteinDist` from any partial equivalence `m : κ₁ ≃. κ₂` when
`0 ≤ p`. -/
lemma diagramWassersteinDist_le_of_pequiv {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) {p : ℝ} (hp : 0 ≤ p)
    (m : κ₁ ≃. κ₂) :
    diagramWassersteinDist D₁ D₂ p ≤ (diagramWassersteinCost D₁ D₂ p m) ^ (1 / p) := by
  rw [diagramWassersteinDist_def]
  have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p) :=
    (Finset.le_inf'_iff _ _).mpr fun m' _ ↦ diagramWassersteinCost_nonneg D₁ D₂ p m'
  exact Real.rpow_le_rpow hinf_nonneg (Finset.inf'_le _ (Finset.mem_univ m)) (by positivity)

/-- Reflexivity of `diagramWassersteinDist`: $W_p(D, D) = 0$ for $1 \le p$. -/
@[simp, grind =]
theorem diagramWassersteinDist_self {κ : Type*} [Fintype κ]
    (D : PersistenceDiagram κ) {p : ℝ} (hp : 1 ≤ p) :
    diagramWassersteinDist D D p = 0 := by
  have hp0 : p ≠ 0 := by linarith
  have h1p0 : (1 / p : ℝ) ≠ 0 := one_div_ne_zero hp0
  have hcost : diagramWassersteinCost D D p (PEquiv.refl κ) = 0 := by
    rw [diagramWassersteinCost_def]
    have h1 : (∑ i : κ, match (PEquiv.refl κ) i with
        | some j => dist (D.points i) (D.points j) ^ p
        | none => dist (D.points i) (AlgebraicTopology.diagonalProj (D.points i)) ^ p) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Real.zero_rpow hp0]
    have h2 : (∑ j : κ, match (PEquiv.refl κ).symm j with
        | some _ => (0 : ℝ)
        | none => dist (D.points j) (AlgebraicTopology.diagonalProj (D.points j)) ^ p) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h1, h2, add_zero]
  refine le_antisymm ?_ (diagramWassersteinDist_nonneg D D p)
  calc diagramWassersteinDist D D p
      ≤ (diagramWassersteinCost D D p (PEquiv.refl κ)) ^ (1 / p) :=
        diagramWassersteinDist_le_of_pequiv D D (by linarith) (PEquiv.refl κ)
    _ = 0 := by rw [hcost, Real.zero_rpow h1p0]

/-- Symmetry of `diagramWassersteinDist`: $W_p(D_1, D_2) = W_p(D_2, D_1)$. -/
theorem diagramWassersteinDist_symm {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) (p : ℝ) :
    diagramWassersteinDist D₁ D₂ p = diagramWassersteinDist D₂ D₁ p := by
  rw [diagramWassersteinDist_def, diagramWassersteinDist_def]
  congr 1
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq D₂ D₁ p
    rw [← hm, ← diagramWassersteinCost_symm]
    exact Finset.inf'_le _ (Finset.mem_univ m.symm)
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq D₁ D₂ p
    rw [← hm, ← diagramWassersteinCost_symm]
    exact Finset.inf'_le _ (Finset.mem_univ m.symm)

/-- Zero-distance characterization for `diagramWassersteinDist`: for $1 \le p$,
$W_p(D_1, D_2) = 0$ if and only if `[D₁] = [D₂]` in `AlgebraicTopology.PlanarDiagramSpace`. -/
theorem diagramWassersteinDist_eq_zero_iff {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (D₁ : PersistenceDiagram κ₁) (D₂ : PersistenceDiagram κ₂) {p : ℝ} (hp : 1 ≤ p) :
    diagramWassersteinDist D₁ D₂ p = 0 ↔
      D₁.toPlanarDiagramSpace = D₂.toPlanarDiagramSpace := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < (1 / p : ℝ) := one_div_pos.mpr hp_pos
  rw [PersistenceDiagram.toPlanarDiagramSpace_def, PersistenceDiagram.toPlanarDiagramSpace_def,
    AlgebraicTopology.PlanarDiagramSpace.ofFamily_eq_ofFamily_iff, diagramWassersteinDist_def]
  have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p) :=
    (Finset.le_inf'_iff _ _).mpr fun m _ ↦ diagramWassersteinCost_nonneg D₁ D₂ p m
  rw [Real.rpow_eq_zero hinf_nonneg h1p_pos.ne']
  have hinf_iff :
      Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost D₁ D₂ p) = 0 ↔
        ∃ m : κ₁ ≃. κ₂, diagramWassersteinCost D₁ D₂ p m = 0 := by
    constructor
    · intro h0
      obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq D₁ D₂ p
      exact ⟨m, hm.trans h0⟩
    · rintro ⟨m, hm⟩
      exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ m)).trans hm.le) hinf_nonneg
  rw [hinf_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm_matched : AlgebraicTopology.IsDiagBottleneckMatched D₁.points D₂.points 0 := by
      refine ⟨le_rfl, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hsum1 :
            (∑ i' : κ₁, match m i' with
              | some j' => dist (D₁.points i') (D₂.points j') ^ p
              | none =>
                dist (D₁.points i') (AlgebraicTopology.diagonalProj (D₁.points i')) ^ p) = 0 := by
          have h2 : 0 ≤ ∑ j' : κ₂, match m.symm j' with
              | some _ => (0 : ℝ)
              | none =>
                dist (D₂.points j') (AlgebraicTopology.diagonalProj (D₂.points j')) ^ p :=
            Finset.sum_nonneg fun j' _ ↦ by
              rcases m.symm j' with _ | i'
              · exact Real.rpow_nonneg dist_nonneg p
              · exact le_rfl
          have h1 : 0 ≤ ∑ i' : κ₁, match m i' with
              | some j' => dist (D₁.points i') (D₂.points j') ^ p
              | none =>
                dist (D₁.points i') (AlgebraicTopology.diagonalProj (D₁.points i')) ^ p :=
            Finset.sum_nonneg fun i' _ ↦ by
              rcases m i' with _ | j' <;> exact Real.rpow_nonneg dist_nonneg p
          rw [diagramWassersteinCost_def] at hm
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ by
          rcases m i' with _ | j' <;> exact Real.rpow_nonneg dist_nonneg p).mp hsum1 i
          (Finset.mem_univ i)
        rw [hij] at hterm
        rw [Real.rpow_eq_zero dist_nonneg hp_pos.ne'] at hterm
        exact hterm.le
      · have hsum1 :
            (∑ i' : κ₁, match m i' with
              | some j' => dist (D₁.points i') (D₂.points j') ^ p
              | none =>
                dist (D₁.points i') (AlgebraicTopology.diagonalProj (D₁.points i')) ^ p) = 0 := by
          have h2 : 0 ≤ ∑ j' : κ₂, match m.symm j' with
              | some _ => (0 : ℝ)
              | none =>
                dist (D₂.points j') (AlgebraicTopology.diagonalProj (D₂.points j')) ^ p :=
            Finset.sum_nonneg fun j' _ ↦ by
              rcases m.symm j' with _ | i'
              · exact Real.rpow_nonneg dist_nonneg p
              · exact le_rfl
          have h1 : 0 ≤ ∑ i' : κ₁, match m i' with
              | some j' => dist (D₁.points i') (D₂.points j') ^ p
              | none =>
                dist (D₁.points i') (AlgebraicTopology.diagonalProj (D₁.points i')) ^ p :=
            Finset.sum_nonneg fun i' _ ↦ by
              rcases m i' with _ | j' <;> exact Real.rpow_nonneg dist_nonneg p
          rw [diagramWassersteinCost_def] at hm
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ by
          rcases m i' with _ | j' <;> exact Real.rpow_nonneg dist_nonneg p).mp hsum1 i
          (Finset.mem_univ i)
        rw [hi] at hterm
        rw [Real.rpow_eq_zero dist_nonneg hp_pos.ne'] at hterm
        exact hterm.le
      · have hsum2 :
            (∑ j' : κ₂, match m.symm j' with
              | some _ => (0 : ℝ)
              | none =>
                dist (D₂.points j') (AlgebraicTopology.diagonalProj (D₂.points j')) ^ p) = 0 := by
          have h1 : 0 ≤ ∑ i' : κ₁, match m i' with
              | some j' => dist (D₁.points i') (D₂.points j') ^ p
              | none =>
                dist (D₁.points i') (AlgebraicTopology.diagonalProj (D₁.points i')) ^ p :=
            Finset.sum_nonneg fun i' _ ↦ by
              rcases m i' with _ | j' <;> exact Real.rpow_nonneg dist_nonneg p
          have h2 : 0 ≤ ∑ j' : κ₂, match m.symm j' with
              | some _ => (0 : ℝ)
              | none =>
                dist (D₂.points j') (AlgebraicTopology.diagonalProj (D₂.points j')) ^ p :=
            Finset.sum_nonneg fun j' _ ↦ by
              rcases m.symm j' with _ | i'
              · exact Real.rpow_nonneg dist_nonneg p
              · exact le_rfl
          rw [diagramWassersteinCost_def] at hm
          linarith
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
          rcases m.symm j' with _ | i'
          · exact Real.rpow_nonneg dist_nonneg p
          · exact le_rfl).mp hsum2 j (Finset.mem_univ j)
        rw [hj] at hterm
        rw [Real.rpow_eq_zero dist_nonneg hp_pos.ne'] at hterm
        exact hterm.le
    have hle := hm_matched.planarBottleneckDist_le_two_mul
    rw [mul_zero] at hle
    exact le_antisymm hle (AlgebraicTopology.planarBottleneckDist_nonneg _ _)
  · intro hbot
    obtain ⟨_, m, hpair, hleft, hright⟩ :=
      AlgebraicTopology.isDiagBottleneckMatched_of_planarBottleneckDist_le hbot.le
    refine ⟨m, ?_⟩
    rw [diagramWassersteinCost_def]
    have h1 :
        (∑ i : κ₁, match m i with
          | some j => dist (D₁.points i) (D₂.points j) ^ p
          | none => dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) ^ p) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hi : m i with _ | j
      · have hd : dist (D₁.points i) (AlgebraicTopology.diagonalProj (D₁.points i)) = 0 :=
          le_antisymm (hleft i hi) dist_nonneg
        simp [hd, Real.zero_rpow hp_pos.ne']
      · have hd : dist (D₁.points i) (D₂.points j) = 0 :=
          le_antisymm (hpair i j hi) dist_nonneg
        simp [hd, Real.zero_rpow hp_pos.ne']
    have h2 :
        (∑ j : κ₂, match m.symm j with
          | some _ => (0 : ℝ)
          | none => dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) ^ p) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hj : m.symm j with _ | i
      · have hd : dist (D₂.points j) (AlgebraicTopology.diagonalProj (D₂.points j)) = 0 :=
          le_antisymm (hright j hj) dist_nonneg
        simp [hd, Real.zero_rpow hp_pos.ne']
      · rfl
    rw [h1, h2, add_zero]

/-- Soft $\ell_\infty$ box penalty $\sum_{i} \max(\|x_i\|_\infty - 1, 0)$ penalizing points of a
point cloud $x : \iota \to \mathbb{R}^d$ outside $[-1, 1]^d$. -/
noncomputable def pointCloudBoxPenalty {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, max (‖(WithLp.equiv ⊤ (Fin d → ℝ)).symm (x i)‖ - 1) 0

/-- Definitional unfolding of `pointCloudBoxPenalty`. -/
lemma pointCloudBoxPenalty_def {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    pointCloudBoxPenalty x =
      ∑ i : ι, max (‖(WithLp.equiv ⊤ (Fin d → ℝ)).symm (x i)‖ - 1) 0 := rfl

/-- Nonnegativity of `pointCloudBoxPenalty`. -/
lemma pointCloudBoxPenalty_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    0 ≤ pointCloudBoxPenalty x :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- Vanishing characterization of `pointCloudBoxPenalty`: `pointCloudBoxPenalty x = 0` if and
only if every coordinate of every point `x i` lies in `[-1, 1]`. -/
theorem pointCloudBoxPenalty_eq_zero_iff {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    pointCloudBoxPenalty x = 0 ↔ ∀ i : ι, ∀ k : Fin d, -1 ≤ x i k ∧ x i k ≤ 1 := by
  rw [pointCloudBoxPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ 0]
  simp only [Finset.mem_univ, forall_true_left, max_eq_right_iff, sub_nonpos,
    WithLp.equiv_symm_apply, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le]

/-- Set-membership variant of `pointCloudBoxPenalty_eq_zero_iff` using `Set.Icc (-1 : ℝ) 1`. -/
theorem pointCloudBoxPenalty_eq_zero_iff_mem_Icc {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    pointCloudBoxPenalty x = 0 ↔ ∀ i : ι, ∀ k : Fin d, x i k ∈ Set.Icc (-1 : ℝ) 1 :=
  pointCloudBoxPenalty_eq_zero_iff x

/-- 3D Stanford Bunny topological augmentation objective
$\mathcal{L}_{\mathrm{bunny}}(X) = -\sum_{\alpha \in \mathrm{Dgm}_2(X)} (\frac{1}{2}(d_\alpha -
b_\alpha))^2 + \sum_i \max(\|x_i\|_\infty - 1, 0)$. -/
noncomputable def bunnyLoss {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₂ : PersistenceDiagram κ) : ℝ :=
  - ∑ α : κ, ((1 / 2 : ℝ) * D₂.persistence α) ^ 2 + pointCloudBoxPenalty x

/-- Definitional unfolding of `bunnyLoss`. -/
lemma bunnyLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₂ : PersistenceDiagram κ) :
    bunnyLoss x D₂ =
      - ∑ α : κ, ((1 / 2 : ℝ) * D₂.persistence α) ^ 2 + pointCloudBoxPenalty x := rfl

/-- Equivalent expression of `bunnyLoss` in terms of `augmentationLoss`. -/
theorem bunnyLoss_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₂ : PersistenceDiagram κ) :
    bunnyLoss x D₂ = (1 / 4 : ℝ) * augmentationLoss D₂ Finset.univ + pointCloudBoxPenalty x := by
  rw [bunnyLoss_def, augmentationLoss_def, simplificationLoss_def]
  have hsum : (∑ α : κ, ((1 / 2 : ℝ) * D₂.persistence α) ^ 2) =
      (1 / 4 : ℝ) * ∑ α : κ, D₂.persistence α ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- 2D maxpers topological augmentation objective
$\mathcal{L}_{\mathrm{maxpers}}(X) = -\sum_{\alpha \in \mathrm{Dgm}_1(X)} (\frac{1}{2}(d_\alpha -
b_\alpha))^2 + \sum_i \max(\|x_i\|_\infty - 1, 0)$. -/
noncomputable def maxpersLoss {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₁ : PersistenceDiagram κ) : ℝ :=
  - ∑ α : κ, ((1 / 2 : ℝ) * D₁.persistence α) ^ 2 + pointCloudBoxPenalty x

/-- Definitional unfolding of `maxpersLoss`. -/
lemma maxpersLoss_def {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₁ : PersistenceDiagram κ) :
    maxpersLoss x D₁ =
      - ∑ α : κ, ((1 / 2 : ℝ) * D₁.persistence α) ^ 2 + pointCloudBoxPenalty x := rfl

/-- Equivalent expression of `maxpersLoss` in terms of `augmentationLoss`. -/
theorem maxpersLoss_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D₁ : PersistenceDiagram κ) :
    maxpersLoss x D₁ = (1 / 4 : ℝ) * augmentationLoss D₁ Finset.univ + pointCloudBoxPenalty x :=
  bunnyLoss_eq x D₁

/-- Algebraic identity `maxpersLoss x D = bunnyLoss x D`. -/
lemma maxpersLoss_eq_bunnyLoss {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (D : PersistenceDiagram κ) :
    maxpersLoss x D = bunnyLoss x D := rfl

/-- 2D topological collapser objective
$\mathcal{L}_{\mathrm{coll}}(X) = \sum_{\alpha \in \mathrm{Dgm}_1(X)} (d_\alpha + b_\alpha)^2$,
penalizing both birth and death scales. -/
def collapserLoss {κ : Type*} [Fintype κ] (D₁ : PersistenceDiagram κ) : ℝ :=
  ∑ α : κ, ((D₁.points α).2 + (D₁.points α).1) ^ 2

/-- Definitional unfolding of `collapserLoss`. -/
lemma collapserLoss_def {κ : Type*} [Fintype κ] (D₁ : PersistenceDiagram κ) :
    collapserLoss D₁ = ∑ α : κ, ((D₁.points α).2 + (D₁.points α).1) ^ 2 := rfl

/-- Nonnegativity of `collapserLoss`. -/
lemma collapserLoss_nonneg {κ : Type*} [Fintype κ] (D₁ : PersistenceDiagram κ) :
    0 ≤ collapserLoss D₁ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing characterization of `collapserLoss`: because $0 \le b_\alpha \le d_\alpha$,
`collapserLoss D₁ = 0` holds if and only if every diagram point collapses to the origin `(0, 0)`. -/
theorem collapserLoss_eq_zero_iff {κ : Type*} [Fintype κ] (D₁ : PersistenceDiagram κ) :
    collapserLoss D₁ = 0 ↔ ∀ α : κ, D₁.points α = (0, 0) := by
  rw [collapserLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]
  constructor
  · intro h α
    have hα := h α
    have hb : 0 ≤ (D₁.points α).1 := D₁.nonneg_birth α
    have hbd : (D₁.points α).1 ≤ (D₁.points α).2 := D₁.birth_le_death α
    exact Prod.ext (by linarith) (by linarith)
  · intro h α
    rw [h α, add_zero]

end PersistenceObjectives

/-! ### 3. Anchor sets and Gaussian RKHS interpolation setup -/

section AnchorAndRKHS

/-- Anchor index set $I(X) = \{i \in \iota : g_i \neq 0\}$ of indices receiving nonzero gradient
updates. -/
noncomputable def anchorIndexSet {ι E : Type*} [Fintype ι] [Zero E] (grad : ι → E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ grad i ≠ 0

/-- Definitional unfolding of `anchorIndexSet` when a decidable predicate instance is available. -/
lemma anchorIndexSet_def {ι E : Type*} [Fintype ι] [Zero E] (grad : ι → E)
    [DecidablePred fun i ↦ grad i ≠ 0] :
    anchorIndexSet grad = Finset.univ.filter fun i ↦ grad i ≠ 0 := by
  ext i
  classical
  simp [anchorIndexSet]

/-- Membership characterization for `anchorIndexSet`: `i ∈ anchorIndexSet grad ↔ grad i ≠ 0`. -/
@[simp, grind =]
lemma mem_anchorIndexSet_iff {ι E : Type*} [Fintype ι] [Zero E] (grad : ι → E) (i : ι) :
    i ∈ anchorIndexSet grad ↔ grad i ≠ 0 := by
  classical
  simp [anchorIndexSet]

/-- Upper bound on the number of anchor indices: `(anchorIndexSet grad).card ≤ Fintype.card ι`. -/
lemma card_anchorIndexSet_le {ι E : Type*} [Fintype ι] [Zero E] (grad : ι → E) :
    (anchorIndexSet grad).card ≤ Fintype.card ι := by
  classical
  exact (Finset.univ.filter fun i ↦ grad i ≠ 0).card_le_univ

/-- Scalar Gaussian RBF kernel $k_\sigma(u, v) = \exp(-\|u - v\|^2 / (2\sigma^2))$ with bandwidth
$\sigma$. -/
noncomputable def gaussianKernelScalar {E : Type*} [SeminormedAddCommGroup E]
    (σ : ℝ) (u v : E) : ℝ :=
  Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianKernelScalar`. -/
lemma gaussianKernelScalar_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) :
    gaussianKernelScalar σ u v = Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Strict positivity of `gaussianKernelScalar`. -/
lemma gaussianKernelScalar_pos {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) :
    0 < gaussianKernelScalar σ u v :=
  Real.exp_pos _

/-- Unit upper bound `gaussianKernelScalar σ u v ≤ 1`. -/
lemma gaussianKernelScalar_le_one {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) :
    gaussianKernelScalar σ u v ≤ 1 := by
  rw [gaussianKernelScalar_def, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (by positivity)

/-- Self-evaluation `gaussianKernelScalar σ u u = 1`. -/
@[simp, grind =]
lemma gaussianKernelScalar_self {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u : E) :
    gaussianKernelScalar σ u u = 1 := by
  simp [gaussianKernelScalar_def]

/-- Symmetry of `gaussianKernelScalar`: $k_\sigma(u, v) = k_\sigma(v, u)$. -/
lemma gaussianKernelScalar_symm {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) :
    gaussianKernelScalar σ u v = gaussianKernelScalar σ v u := by
  rw [gaussianKernelScalar_def, gaussianKernelScalar_def, norm_sub_rev]

/-- For nonzero bandwidth `σ ≠ 0` on a normed space, `gaussianKernelScalar σ u v = 1 ↔ u = v`. -/
lemma gaussianKernelScalar_eq_one_iff {E : Type*} [NormedAddCommGroup E] {σ : ℝ} (hσ : σ ≠ 0)
    (u v : E) :
    gaussianKernelScalar σ u v = 1 ↔ u = v := by
  rw [gaussianKernelScalar_def, Real.exp_eq_one_iff, div_eq_zero_iff, neg_eq_zero,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  have hden : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
  simp [hden]

/-- Gaussian kernel Gram matrix $\mathbb{K}_{ij} = k_\sigma(x_i, x_j)$ on a point cloud
$x : \iota \to \mathbb{R}^d$. -/
noncomputable def rkhsKernelMatrix {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ gaussianKernelScalar σ (x i) (x j)

/-- Definitional unfolding of `rkhsKernelMatrix`. -/
lemma rkhsKernelMatrix_def {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    rkhsKernelMatrix x σ = Matrix.of fun i j ↦ gaussianKernelScalar σ (x i) (x j) := rfl

/-- Entry evaluation of `rkhsKernelMatrix`. -/
@[simp, grind =]
lemma rkhsKernelMatrix_apply {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i j : ι) :
    rkhsKernelMatrix x σ i j = gaussianKernelScalar σ (x i) (x j) := rfl

/-- Symmetry of the Gaussian kernel Gram matrix `rkhsKernelMatrix x σ`. -/
theorem rkhsKernelMatrix_isSymm {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (rkhsKernelMatrix x σ).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, rkhsKernelMatrix_apply, gaussianKernelScalar_symm]

/-- Hermitian property of the real symmetric kernel Gram matrix `rkhsKernelMatrix x σ`. -/
theorem rkhsKernelMatrix_isHermitian {ι : Type*} {d : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (rkhsKernelMatrix x σ).IsHermitian :=
  rkhsKernelMatrix_isSymm x σ

/-- Vector-valued Gaussian RKHS expansion $v(z) = \sum_{i \in I} k_\sigma(z, x_i) a_i$ supported on
anchor index set $I$. -/
noncomputable def rkhsVectorField {ι : Type*} {d : ℕ}
    (x a : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ I, gaussianKernelScalar σ z (x i) • a i

/-- Definitional unfolding of `rkhsVectorField`. -/
lemma rkhsVectorField_def {ι : Type*} {d : ℕ}
    (x a : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    rkhsVectorField x a I σ z = ∑ i ∈ I, gaussianKernelScalar σ z (x i) • a i := rfl

/-- Evaluation of `rkhsVectorField` at a point `x i` via the kernel Gram matrix entries. -/
lemma rkhsVectorField_apply_point {ι : Type*} {d : ℕ}
    (x a : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ) (i : ι) :
    rkhsVectorField x a I σ (x i) = ∑ j ∈ I, rkhsKernelMatrix x σ i j • a j := rfl

/-- Predicate characterizing vector fields $v : \mathbb{R}^d \to \mathbb{R}^d$ arising as Gaussian
RKHS interpolants of anchor gradients $(x_i, g_i)_{i \in I}$ at bandwidth $\sigma$. -/
def IsRKHSInterpolant {ι : Type*} {d : ℕ}
    (x g : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ a : ι → EuclideanSpace ℝ (Fin d),
    (∀ z, v z = rkhsVectorField x a I σ z) ∧ ∀ i ∈ I, v (x i) = g i

/-- Unfolding characterization of `IsRKHSInterpolant`. -/
lemma isRKHSInterpolant_iff {ι : Type*} {d : ℕ}
    (x g : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsRKHSInterpolant x g I σ v ↔
      ∃ a : ι → EuclideanSpace ℝ (Fin d),
        (∀ z, v z = rkhsVectorField x a I σ z) ∧ ∀ i ∈ I, v (x i) = g i := Iff.rfl

/-- Every Gaussian RKHS interpolant matches the prescribed gradient `g i` at every anchor
`i ∈ I`. -/
lemma IsRKHSInterpolant.interpolates {ι : Type*} {d : ℕ}
    {x g : ι → EuclideanSpace ℝ (Fin d)} {I : Finset ι} {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : IsRKHSInterpolant x g I σ v) {i : ι} (hi : i ∈ I) :
    v (x i) = g i := by
  rcases hv with ⟨_, _, hinterp⟩
  exact hinterp i hi

/-- Linear-system characterization of `IsRKHSInterpolant` in terms of `rkhsKernelMatrix`. -/
theorem isRKHSInterpolant_iff_kernelSystem {ι : Type*} {d : ℕ}
    (x g : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsRKHSInterpolant x g I σ v ↔
      ∃ a : ι → EuclideanSpace ℝ (Fin d),
        (∀ z, v z = rkhsVectorField x a I σ z) ∧
        ∀ i ∈ I, (∑ j ∈ I, rkhsKernelMatrix x σ i j • a j) = g i := by
  rw [isRKHSInterpolant_iff]
  refine exists_congr fun a ↦ and_congr_right fun hv ↦ forall₂_congr fun i _ ↦ ?_
  rw [hv (x i), rkhsVectorField_apply_point]

/-- Whenever the restricted Gaussian kernel Gram matrix on anchor set `I` is positive definite,
there exists a unique Gaussian RKHS interpolant `v` matching `g` on `I`. -/
theorem existsUnique_isRKHSInterpolant_of_posDef {ι : Type*} {d : ℕ}
    (x g : ι → EuclideanSpace ℝ (Fin d)) (I : Finset ι) (σ : ℝ)
    (hK : (rkhsKernelMatrix (fun u : I ↦ x u.1) σ).PosDef) :
    ∃! v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), IsRKHSInterpolant x g I σ v := by
  classical
  let K : Matrix I I ℝ := rkhsKernelMatrix (fun u : I ↦ x u.1) σ
  have hdet : IsUnit K.det := K.isUnit_iff_isUnit_det.mp hK.isUnit
  have hmul_inv : ∀ rhs : I → ℝ, K *ᵥ (K⁻¹ *ᵥ rhs) = rhs := fun rhs ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hdet, Matrix.one_mulVec]
  let a : ι → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : i ∈ I then
      WithLp.toLp 2 (fun k : Fin d ↦ (K⁻¹ *ᵥ (fun m : I ↦ g m.1 k)) ⟨i, hi⟩)
    else 0
  refine ⟨rkhsVectorField x a I σ, ?_, ?_⟩
  · refine ⟨a, fun _ ↦ rfl, fun i hi ↦ ?_⟩
    ext k
    simp only [rkhsVectorField_def]
    have hcoord : (∑ j ∈ I, gaussianKernelScalar σ (x i) (x j) • a j) k =
        ∑ j ∈ I, gaussianKernelScalar σ (x i) (x j) * a j k := by
      simp [smul_eq_mul]
    rw [hcoord, ← Finset.sum_coe_sort I]
    have hterm : (∑ j : I, gaussianKernelScalar σ (x i) (x j.1) * a j.1 k) =
        (K *ᵥ (fun m : I ↦ (K⁻¹ *ᵥ (fun r : I ↦ g r.1 k)) m)) ⟨i, hi⟩ := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [K, a, j.2]
    rw [hterm, hmul_inv]
  · rintro v ⟨a', hv, hinterp⟩
    have ha_eq : ∀ j ∈ I, a' j = a j := by
      intro j hj
      ext k
      have hvec : K *ᵥ (fun m : I ↦ a' m.1 k) = K *ᵥ (fun m : I ↦ a m.1 k) := by
        ext ⟨i, hi⟩
        have h1 : (K *ᵥ (fun m : I ↦ a' m.1 k)) ⟨i, hi⟩ = g i k := by
          rw [Matrix.mulVec, dotProduct]
          have hs : (∑ m : I, K ⟨i, hi⟩ m * a' m.1 k) =
              (∑ m ∈ I, gaussianKernelScalar σ (x i) (x m) • a' m) k := by
            rw [← Finset.sum_coe_sort I]
            simp [K, smul_eq_mul]
          rw [hs, ← rkhsVectorField_def, ← hv (x i), hinterp i hi]
        have h2 : (K *ᵥ (fun m : I ↦ a m.1 k)) ⟨i, hi⟩ = g i k := by
          rw [Matrix.mulVec, dotProduct]
          have hs : (∑ m : I, K ⟨i, hi⟩ m * a m.1 k) =
              (K *ᵥ (fun m : I ↦ (K⁻¹ *ᵥ (fun r : I ↦ g r.1 k)) m)) ⟨i, hi⟩ := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [K, a, m.2]
          rw [hs, hmul_inv]
        exact h1.trans h2.symm
      have hinj := hK.mulVec_injective hvec
      exact congrFun hinj ⟨j, hj⟩
    funext z
    rw [hv z, rkhsVectorField_def, rkhsVectorField_def]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [ha_eq j hj]

end AnchorAndRKHS

/-! ### 4. Non-vacuity witnesses on a 3-point equilateral triangle in $\mathbb{R}^2$ -/

section EquilateralTriangleWitness

private lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Explicit 3-point unit equilateral triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
$(0, 0)$, $(1, 0)$, and $(1/2, \sqrt{3}/2)$. -/
noncomputable def equilateralTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1 / 2, √3 / 2]

/-- Coordinate evaluation of `equilateralTriangle`. -/
@[simp, grind =]
lemma equilateralTriangle_zero : equilateralTriangle 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Coordinate evaluation of `equilateralTriangle` at index `1`. -/
@[simp, grind =]
lemma equilateralTriangle_one : equilateralTriangle 1 = WithLp.toLp 2 ![1, 0] := rfl

/-- Coordinate evaluation of `equilateralTriangle` at index `2`. -/
@[simp, grind =]
lemma equilateralTriangle_two : equilateralTriangle 2 = WithLp.toLp 2 ![1 / 2, √3 / 2] := rfl

/-- Every pair of distinct vertices in `equilateralTriangle` has Euclidean distance `1`. -/
theorem norm_equilateralTriangle_sub_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ‖equilateralTriangle i - equilateralTriangle j‖ = 1 := by
  have hsq : ‖equilateralTriangle i - equilateralTriangle j‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp_all <;> ring_nf <;> rw [sqrt3_sq] <;> norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Exact pairwise Euclidean distance formula on `equilateralTriangle`. -/
@[simp, grind =]
theorem norm_equilateralTriangle_sub (i j : Fin 3) :
    ‖equilateralTriangle i - equilateralTriangle j‖ = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, norm_equilateralTriangle_sub_of_ne hij]

/-- Any distinct pair `{i, j}` in `equilateralTriangle` has edge diameter `1`. -/
theorem vrEdgeDiameter_equilateralTriangle_pair {i j : Fin 3} (hij : i ≠ j) :
    vrEdgeDiameter equilateralTriangle {i, j} = 1 := by
  apply le_antisymm
  · rw [vrEdgeDiameter_le_iff]
    refine ⟨zero_le_one, fun p _ q _ ↦ ?_⟩
    rw [norm_equilateralTriangle_sub]
    split_ifs <;> norm_num
  · have hpq : (i, j) ∈ ({i, j} : Finset (Fin 3)) ×ˢ ({i, j} : Finset (Fin 3)) :=
      Finset.mem_product.mpr ⟨Finset.mem_insert_self i {j},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    rw [vrEdgeDiameter_def]
    split_ifs with hne
    · rw [← norm_equilateralTriangle_sub_of_ne hij]
      exact Finset.le_sup'
        (fun pq : Fin 3 × Fin 3 ↦ ‖equilateralTriangle pq.1 - equilateralTriangle pq.2‖) hpq
    · exact (hne ⟨(i, j), hpq⟩).elim

/-- The full 2-simplex `Finset.univ` of `equilateralTriangle` has edge diameter `1`. -/
theorem vrEdgeDiameter_equilateralTriangle_univ :
    vrEdgeDiameter equilateralTriangle Finset.univ = 1 := by
  apply le_antisymm
  · rw [vrEdgeDiameter_le_iff]
    refine ⟨zero_le_one, fun p _ q _ ↦ ?_⟩
    rw [norm_equilateralTriangle_sub]
    split_ifs <;> norm_num
  · have hpq : ((0 : Fin 3), (1 : Fin 3)) ∈
        (Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)) :=
      Finset.mem_product.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 1⟩
    rw [vrEdgeDiameter_def]
    split_ifs with hne
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      rw [← norm_equilateralTriangle_sub_of_ne h01]
      exact Finset.le_sup'
        (fun pq : Fin 3 × Fin 3 ↦ ‖equilateralTriangle pq.1 - equilateralTriangle pq.2‖) hpq
    · exact (hne ⟨(0, 1), hpq⟩).elim

/-- For `0 ≤ t`, every vertex `{i}` belongs to `vietorisRipsFiltration equilateralTriangle t`. -/
theorem singleton_mem_vietorisRipsFiltration_equilateralTriangle {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    ({i} : Finset (Fin 3)) ∈ vietorisRipsFiltration equilateralTriangle t :=
  singleton_mem_vietorisRipsFiltration equilateralTriangle ht i

/-- Before scale `t = 1` (`t < 1`), no edge `{i, j}` (`i ≠ j`) enters
`vietorisRipsFiltration equilateralTriangle t`. -/
theorem pair_notMem_vietorisRipsFiltration_equilateralTriangle_of_lt {t : ℝ} (ht : t < 1)
    {i j : Fin 3} (hij : i ≠ j) :
    ({i, j} : Finset (Fin 3)) ∉ vietorisRipsFiltration equilateralTriangle t := by
  rw [mem_vietorisRipsFiltration_iff]
  rintro ⟨_, hdist⟩
  have h1 := hdist i (Finset.mem_insert_self i {j}) j
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  rw [norm_equilateralTriangle_sub_of_ne hij] at h1
  linarith

/-- Before scale `t = 1` (`t < 1`), the filled 2-simplex `Finset.univ` is not in
`vietorisRipsFiltration equilateralTriangle t`. -/
theorem univ_notMem_vietorisRipsFiltration_equilateralTriangle_of_lt {t : ℝ} (ht : t < 1) :
    (Finset.univ : Finset (Fin 3)) ∉ vietorisRipsFiltration equilateralTriangle t := by
  intro huniv
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  have hne : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_insert_self 0 {1}⟩
  have h01 := ((vietorisRipsFiltration equilateralTriangle t).isRelLowerSet_faces huniv).2 hsub hne
  exact pair_notMem_vietorisRipsFiltration_equilateralTriangle_of_lt ht (by decide) h01

/-- At scale `t = 1`, every edge `{i, j}` belongs to
`vietorisRipsFiltration equilateralTriangle 1`. -/
theorem pair_mem_vietorisRipsFiltration_equilateralTriangle_one (i j : Fin 3) :
    ({i, j} : Finset (Fin 3)) ∈ vietorisRipsFiltration equilateralTriangle 1 := by
  rw [mem_vietorisRipsFiltration_iff]
  refine ⟨⟨i, Finset.mem_insert_self i {j}⟩, fun p _ q _ ↦ ?_⟩
  rw [norm_equilateralTriangle_sub]
  split_ifs <;> norm_num

/-- At scale `t = 1`, `vietorisRipsFiltration equilateralTriangle 1` equals the full precomplex
`⊤` (so the 2-simplex `Finset.univ` enters at `t = 1`). -/
theorem vietorisRipsFiltration_equilateralTriangle_one_eq_top :
    vietorisRipsFiltration equilateralTriangle 1 = ⊤ := by
  refine eq_top_iff.mpr fun σ hσ ↦ ?_
  change σ ∈ vietorisRipsFiltration equilateralTriangle 1
  rw [mem_vietorisRipsFiltration_iff]
  refine ⟨hσ, fun p _ q _ ↦ ?_⟩
  rw [norm_equilateralTriangle_sub]
  split_ifs <;> norm_num

/-- All vertices of `equilateralTriangle` lie in `[0, 1]^2 ⊆ [-1, 1]^2`, so its box penalty
vanishes. -/
theorem pointCloudBoxPenalty_equilateralTriangle_eq_zero :
    pointCloudBoxPenalty equilateralTriangle = 0 := by
  rw [pointCloudBoxPenalty_eq_zero_iff]
  have hsqrt3 : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt3_nonneg : 0 ≤ √3 := Real.sqrt_nonneg 3
  intro i k
  fin_cases i <;> fin_cases k <;> simp <;> constructor <;> linarith

/-- Scaling `equilateralTriangle` by `2` pushes vertices outside `[-1, 1]^2`, giving strictly
positive `pointCloudBoxPenalty`. -/
theorem pointCloudBoxPenalty_two_smul_equilateralTriangle_pos :
    0 < pointCloudBoxPenalty (fun i ↦ (2 : ℝ) • equilateralTriangle i) := by
  by_contra hle
  push Not at hle
  have h0 : pointCloudBoxPenalty (fun i ↦ (2 : ℝ) • equilateralTriangle i) = 0 :=
    le_antisymm hle (pointCloudBoxPenalty_nonneg _)
  rw [pointCloudBoxPenalty_eq_zero_iff] at h0
  have h10 := (h0 1 0).2
  simp [PiLp.smul_apply] at h10

/-- Non-degenerate 1-feature persistence diagram with birth `0` and death `1`. -/
def unitBarDiagram : PersistenceDiagram (Fin 1) where
  points := fun _ ↦ (0, 1)
  nonneg_birth := fun _ ↦ le_rfl
  birth_le_death := fun _ ↦ zero_le_one

/-- Degenerate zero-persistence diagram with birth `0` and death `0`. -/
def originBarDiagram : PersistenceDiagram (Fin 1) where
  points := fun _ ↦ (0, 0)
  nonneg_birth := fun _ ↦ le_rfl
  birth_le_death := fun _ ↦ le_rfl

/-- Exact `bunnyLoss` evaluation on `(equilateralTriangle, unitBarDiagram)`. -/
theorem bunnyLoss_equilateralTriangle_eq :
    bunnyLoss equilateralTriangle unitBarDiagram = - (1 / 4 : ℝ) := by
  rw [bunnyLoss_def, pointCloudBoxPenalty_equilateralTriangle_eq_zero]
  simp [unitBarDiagram]
  ring

/-- Exact `maxpersLoss` evaluation on `(equilateralTriangle, unitBarDiagram)`. -/
theorem maxpersLoss_equilateralTriangle_eq :
    maxpersLoss equilateralTriangle unitBarDiagram = - (1 / 4 : ℝ) := by
  rw [maxpersLoss_eq_bunnyLoss, bunnyLoss_equilateralTriangle_eq]

/-- Exact `collapserLoss` evaluation on `unitBarDiagram` (`= 1`) and `originBarDiagram` (`= 0`). -/
theorem collapserLoss_unitBarDiagram_and_originBarDiagram :
    collapserLoss unitBarDiagram = 1 ∧ collapserLoss originBarDiagram = 0 := by
  constructor
  · simp [collapserLoss_def, unitBarDiagram]
  · rw [collapserLoss_eq_zero_iff]
    intro α
    rfl

/-- Explicit entry formula for `rkhsKernelMatrix equilateralTriangle σ`. -/
lemma rkhsKernelMatrix_equilateralTriangle_apply (σ : ℝ) (i j : Fin 3) :
    rkhsKernelMatrix equilateralTriangle σ i j =
      if i = j then 1 else Real.exp (- 1 / (2 * σ ^ 2)) := by
  rw [rkhsKernelMatrix_apply, gaussianKernelScalar_def, norm_equilateralTriangle_sub]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- For every nonzero bandwidth `σ ≠ 0`, the Gaussian kernel Gram matrix
`rkhsKernelMatrix equilateralTriangle σ` is strictly positive definite. -/
theorem posDef_rkhsKernelMatrix_equilateralTriangle {σ : ℝ} (hσ : σ ≠ 0) :
    (rkhsKernelMatrix equilateralTriangle σ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (rkhsKernelMatrix_isHermitian equilateralTriangle σ) fun v hv ↦ ?_
  set c : ℝ := Real.exp (- 1 / (2 * σ ^ 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_lt_one : c < 1 := by
    rw [Real.exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (by positivity)
  have hquad : star v ⬝ᵥ (rkhsKernelMatrix equilateralTriangle σ *ᵥ v) =
      (1 - c) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + c * (v 0 + v 1 + v 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      rkhsKernelMatrix_equilateralTriangle_apply]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h01, h02, h10, h12, h20, h21, c]
    ring
  have hv_sq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    apply hv
    ext i
    fin_cases i <;> simp [hv0, hv1, hv2]
  rw [hquad]
  have h1 : 0 < (1 - c) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := mul_pos (sub_pos.mpr hc_lt_one) hv_sq_pos
  have h2 : 0 ≤ c * (v 0 + v 1 + v 2) ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _)
  linarith

/-- Sparse gradient field on `equilateralTriangle` supported on vertex `0` alone. -/
noncomputable def sparseTriangleGrad : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-1, 0]
  | 1 => 0
  | 2 => 0

/-- The anchor set of `sparseTriangleGrad` is the strict singleton `{0}` of cardinality `1 < 3`. -/
theorem anchorIndexSet_sparseTriangleGrad :
    anchorIndexSet sparseTriangleGrad = {0} := by
  ext i
  rw [mem_anchorIndexSet_iff, Finset.mem_singleton]
  fin_cases i
  · simp [sparseTriangleGrad, WithLp.ext_iff]
  · simp [sparseTriangleGrad]
  · simp [sparseTriangleGrad]

/-- For every nonzero bandwidth `σ ≠ 0` and any anchor subset `I : Finset (Fin 3)`, there exists
a unique Gaussian RKHS interpolant matching `sparseTriangleGrad` on `I`. -/
theorem existsUnique_rkhsInterpolant_equilateralTriangle
    (I : Finset (Fin 3)) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃! v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsRKHSInterpolant equilateralTriangle sparseTriangleGrad I σ v := by
  have hsub : (rkhsKernelMatrix (fun u : I ↦ equilateralTriangle u.1) σ).PosDef := by
    change ((rkhsKernelMatrix equilateralTriangle σ).submatrix Subtype.val Subtype.val).PosDef
    exact (posDef_rkhsKernelMatrix_equilateralTriangle hσ).submatrix Subtype.coe_injective
  exact existsUnique_isRKHSInterpolant_of_posDef equilateralTriangle sparseTriangleGrad I σ hsub

end EquilateralTriangleWitness

end Papers.arxiv_2605_10996

end
