module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Puthawala, "Maximal Equidistant
   Spacings", arXiv:2602.18440v1, https://arxiv.org/abs/2602.18440v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Simplex

/-!
# Euclidean, Affine, Equilateral, and Rotation Background

This module formalizes the affine, convex, orthogonal-projection, equilateral-simplex, and
subspace-aligning rotation background from Appendix B of Michael Puthawala, *Maximal Equidistant
Spacings* (`arXiv:2602.18440v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18440.AreOrthoAffine`,
  `Papers.arxiv_2602_18440.affineSpan_eq_iff_least`,
  `Papers.arxiv_2602_18440.affineSpan_eq_sInf_set`,
  `Papers.arxiv_2602_18440.coe_affineSpan_eq_biInter`,
  `Papers.arxiv_2602_18440.exists_max_linearIndependent_sub_and_affineSpan_eq`,
  `Papers.arxiv_2602_18440.affineSpan_tfae`: affine subspace orthogonality and minimal,
  infimum/intersection, and maximal difference-span characterizations of `affineSpan`.
* `Papers.arxiv_2602_18440.convexHull_eq_iInter_convex_superset`,
  `Papers.arxiv_2602_18440.convexHull_eq_iff_least`: minimal convex superset characterizations.
* `Papers.arxiv_2602_18440.pointReflect`: point reflection $y \mapsto 2c - y$ across $c$,
  involutivity, center-distance preservation, and midpoint hull membership.
* `Papers.arxiv_2602_18440.span_range_sub_left_eq`,
  `Papers.arxiv_2602_18440.span_range_sub_left_eq_vectorSpan`,
  `Papers.arxiv_2602_18440.isOrtho_vectorSpan_range_tfae`: basepoint-independent edge-difference
  characterizations of `vectorSpan` and subspace orthogonality.
* `Papers.arxiv_2602_18440.affineProj`: orthogonal projection onto a nonempty affine subspace via
  `starProjection`, Pythagorean decomposition, tower property, and compatibility with
  `pointReflect` and `EuclideanGeometry.reflection`.
* `Papers.arxiv_2602_18440.stdEquilateralPoints`,
  `Papers.arxiv_2602_18440.affineIndependent_of_pairwise_norm_sub_eq`,
  `Papers.arxiv_2602_18440.norm_sub_centroid_of_pairwise_norm_sub_eq`,
  `Papers.arxiv_2602_18440.circumcenter_and_circumradius_of_equilateral`: centered regular
  $k$-point configurations in $\mathbb{R}^{k - 1}$, affine independence, and circumradius
  $\ell \sqrt{(k - 1) / (2 k)}$.
* `Papers.arxiv_2602_18440.exists_rotation_map_subspaces`: existence of a determinant-$1$ linear
  isometry aligning two tuples of pairwise orthogonal subspaces of matching dimensions.

## Source correspondence

* `\label{def:addine-set}`, `\label{prop:characterization-of-a_i}`: `AreOrthoAffine`,
  `areOrthoAffine_comm`, `affineSpan_eq_iff_least`, `affineSpan_eq_sInf_set`,
  `coe_affineSpan_eq_biInter`, `exists_max_linearIndependent_sub_and_affineSpan_eq`,
  `affineSpan_tfae`.
* `\label{def:convex-hull}`: `convexHull_eq_iInter_convex_superset`, `convexHull_eq_iff_least`.
* `\label{def:reflection-operator}`: `pointReflect`, `pointReflect_involutive`,
  `norm_sub_center_of_mem_pointReflect`, `center_mem_affineSpan_union_pointReflect`, `affineProj`.
* `\label{prop:affine-space-containing-points}`: `span_range_sub_left_eq`,
  `span_range_sub_left_eq_vectorSpan`, `isOrtho_vectorSpan_range_tfae`.
* `\label{prop:circumcenter-of-equi-simplex}`: `stdEquilateralPoints`,
  `affineIndependent_of_pairwise_norm_sub_eq`, `norm_sub_centroid_of_pairwise_norm_sub_eq`,
  `circumcenter_and_circumradius_of_equilateral`.
* `\label{lem:existence-of-rotation-that-aligns-subspaces}`: `exists_rotation_map_subspaces`.

## Formalization Notes

* In Proposition B.0.7 (`arXiv:2602.18440v1`, `main.tex:2864`), $k$ points at pairwise distance
  $\ell$ form a $(k - 1)$-simplex with circumradius $\ell \sqrt{(k - 1) / (2 k)}$ rather than
  $\ell \sqrt{k / (2 (k + 1))}$ (`exists_equilateral_simplex_circumradius_ne_shifted`).
* In Lemma B.0.8 (`arXiv:2602.18440v1`), aligning subspaces via a determinant-$1$ linear isometry
  uses pairwise orthogonality within each tuple (`exists_iSupIndep_subspaces_no_isometry_map`).
-/

@[expose] public section

noncomputable section

open Affine AffineSubspace EuclideanGeometry Finset Function Module Submodule
open scoped Pointwise InnerProductSpace RealInnerProductSpace EuclideanSpace

namespace Papers.arxiv_2602_18440

/-! ### Section 1: Affine Sets, Convex Hull, Reflection, and Edge Spans -/

/-- Two affine subspaces of $\mathbb{R}^n$ are orthogonal when their direction submodules are
orthogonal. -/
def AreOrthoAffine {n : ℕ}
    (A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  A₁.direction ⟂ A₂.direction

theorem areOrthoAffine_def {n : ℕ}
    (A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    AreOrthoAffine A₁ A₂ = (A₁.direction ⟂ A₂.direction) :=
  rfl

@[simp]
theorem areOrthoAffine_iff {n : ℕ}
    {A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    AreOrthoAffine A₁ A₂ ↔ A₁.direction ⟂ A₂.direction :=
  Iff.rfl

/-- Symmetry of orthogonality for affine subspaces in $\mathbb{R}^n$. -/
theorem AreOrthoAffine.symm {n : ℕ}
    {A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h : AreOrthoAffine A₁ A₂) : AreOrthoAffine A₂ A₁ :=
  Submodule.IsOrtho.symm h

/-- Commutativity of orthogonality for affine subspaces in $\mathbb{R}^n$. -/
theorem areOrthoAffine_comm {n : ℕ}
    {A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    AreOrthoAffine A₁ A₂ ↔ AreOrthoAffine A₂ A₁ :=
  ⟨AreOrthoAffine.symm, AreOrthoAffine.symm⟩

/-- An affine subspace $A \subseteq \mathbb{R}^n$ equals the affine span of $U$ if and only if $A$
is the least affine subspace containing $U$. -/
theorem affineSpan_eq_iff_least {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} :
    A = affineSpan ℝ U ↔
      U ⊆ (A : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
          U ⊆ (B : Set (EuclideanSpace ℝ (Fin n))) → A ≤ B := by
  constructor
  · rintro rfl
    exact ⟨subset_affineSpan ℝ U, fun B hB ↦ affineSpan_le.mpr hB⟩
  · rintro ⟨hUA, hmin⟩
    exact le_antisymm (hmin (affineSpan ℝ U) (subset_affineSpan ℝ U)) (affineSpan_le.mpr hUA)

/-- The affine span of $U \subseteq \mathbb{R}^n$ is the infimum of all affine subspaces
containing $U$. -/
theorem affineSpan_eq_sInf_set {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    affineSpan ℝ U =
      sInf {B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) |
        U ⊆ (B : Set (EuclideanSpace ℝ (Fin n)))} :=
  AffineSubspace.affineSpan_eq_sInf ℝ (EuclideanSpace ℝ (Fin n)) U

/-- Underlying-set intersection form of `affineSpan_eq_sInf_set`. -/
theorem coe_affineSpan_eq_biInter {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    (affineSpan ℝ U : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ (B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
        (_ : U ⊆ (B : Set (EuclideanSpace ℝ (Fin n)))),
        (B : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [affineSpan_eq_sInf_set]
  rfl

/-- For any nonempty subset $U \subseteq \mathbb{R}^n$, there exist
$m = \dim(\mathrm{vectorSpan}(U))$ pairs $(p_k, q_k) \in U \times U$ whose differences $p_k - q_k$
are linearly independent, maximal among linearly independent difference families from $U$, and span
the direction of $\mathrm{affineSpan}(U)$ so that
$\mathrm{affineSpan}(U) = y + \mathrm{span}\{p_k - q_k\}$ for every $y \in U$. -/
theorem exists_max_linearIndependent_sub_and_affineSpan_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U.Nonempty) :
    ∃ (m : ℕ) (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      m = finrank ℝ (vectorSpan ℝ U) ∧
      (∀ k, p k ∈ U ∧ q k ∈ U) ∧
      LinearIndependent ℝ (fun k ↦ p k - q k) ∧
      (∀ (m' : ℕ) (p' q' : Fin m' → EuclideanSpace ℝ (Fin n)),
        (∀ k, p' k ∈ U ∧ q' k ∈ U) →
        LinearIndependent ℝ (fun k ↦ p' k - q' k) → m' ≤ m) ∧
      ∀ y ∈ U, (affineSpan ℝ U : Set (EuclideanSpace ℝ (Fin n))) =
        (y + ·) '' (Submodule.span ℝ (Set.range fun k ↦ p k - q k) :
          Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let _ := hU
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ U
  let D : Set (EuclideanSpace ℝ (Fin n)) := U -ᵥ U
  let S : Set W := Subtype.val ⁻¹' D
  have htop : (⊤ : Submodule ℝ W) ≤ Submodule.span ℝ S := by
    rw [← Submodule.map_le_map_iff_of_injective W.injective_subtype,
      Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    have himg : W.subtype '' S = D := by
      ext x
      simp only [W, S, D, Submodule.coe_subtype, Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hx ↦ ⟨⟨x, vsub_set_subset_vectorSpan ℝ U hx⟩, hx, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    rw [himg]
    exact le_rfl
  let b0 := Basis.ofSpan htop
  let _ : Fintype ((linearIndepOn_empty ℝ id).extend (Set.empty_subset S)) :=
    FiniteDimensional.fintypeBasisIndex b0
  let m := finrank ℝ W
  have hm_card : Fintype.card ((linearIndepOn_empty ℝ id).extend (Set.empty_subset S)) = m := by
    simpa [m] using (Module.finrank_eq_card_basis b0).symm
  let e := Fintype.equivFinOfCardEq hm_card
  let b : Basis (Fin m) ℝ W := b0.reindex e
  have hb_mem : ∀ k : Fin m, (b k : EuclideanSpace ℝ (Fin n)) ∈ D := by
    intro k
    have hk : b0 (e.symm k) ∈ Set.range b0 := Set.mem_range_self _
    have hsub := Basis.ofSpan_subset htop hk
    simpa [b, S] using hsub
  choose p hp q hq hpq using fun k : Fin m ↦ Set.mem_vsub.mp (hb_mem k)
  have hpq' : ∀ k : Fin m, p k - q k = (b k : EuclideanSpace ℝ (Fin n)) := by
    intro k
    simpa [vsub_eq_sub] using hpq k
  refine ⟨m, p, q, rfl, fun k ↦ ⟨hp k, hq k⟩, ?_, ?_, ?_⟩
  · have hli : LinearIndependent ℝ (fun k : Fin m ↦ (b k : EuclideanSpace ℝ (Fin n))) :=
      b.linearIndependent.map' W.subtype W.ker_subtype
    have hfun : (fun k : Fin m ↦ p k - q k) = fun k ↦ (b k : EuclideanSpace ℝ (Fin n)) :=
      funext hpq'
    rwa [hfun]
  · intro m' p' q' hpq_mem hli'
    let v' : Fin m' → W := fun k ↦
      ⟨p' k - q' k, vsub_mem_vectorSpan ℝ (hpq_mem k).1 (hpq_mem k).2⟩
    have hv'_li : LinearIndependent ℝ v' :=
      LinearIndependent.of_comp W.subtype hli'
    simpa [m] using hv'_li.fintype_card_le_finrank
  · intro y hy
    have hspan_eq : Submodule.span ℝ (Set.range fun k ↦ p k - q k) = W := by
      have hr : (Set.range fun k ↦ p k - q k) = W.subtype '' Set.range b := by
        ext x
        simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨b k, ⟨k, rfl⟩, (hpq' k).symm⟩
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, hpq' k⟩
      rw [hr, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan_eq]
    ext z
    simp only [W, SetLike.mem_coe, Set.mem_image]
    constructor
    · intro hz
      refine ⟨z - y, ?_, by abel⟩
      have hzy := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz (mem_affineSpan ℝ hy)
      simpa [vsub_eq_sub] using hzy
    · rintro ⟨v, hv, rfl⟩
      have hv' := vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (mem_affineSpan ℝ hy) hv
      simpa [vadd_eq_add, add_comm] using hv'

/-- Three-way characterization of an affine subspace $A \subseteq \mathbb{R}^n$ coinciding with
$\mathrm{affineSpan}(U)$ for a nonempty subset $U \subseteq \mathbb{R}^n$:
1. $A$ is the least affine subspace containing $U$;
2. $A$ is the infimum of all affine subspaces containing $U$;
3. There exists a maximal linearly independent difference family $(p_k - q_k)_{k < m}$ from $U$
   such that $(A : \mathrm{Set}\;\mathbb{R}^n) = y + \mathrm{span}\{p_k - q_k\}$ for all $y \in U$.
-/
theorem affineSpan_tfae {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U.Nonempty)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :
    List.TFAE
      [U ⊆ (A : Set (EuclideanSpace ℝ (Fin n))) ∧
          ∀ B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
            U ⊆ (B : Set (EuclideanSpace ℝ (Fin n))) → A ≤ B,
       A = sInf {B : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) |
          U ⊆ (B : Set (EuclideanSpace ℝ (Fin n)))},
       ∃ (m : ℕ) (p q : Fin m → EuclideanSpace ℝ (Fin n)),
          (∀ k, p k ∈ U ∧ q k ∈ U) ∧
          LinearIndependent ℝ (fun k ↦ p k - q k) ∧
          (∀ (m' : ℕ) (p' q' : Fin m' → EuclideanSpace ℝ (Fin n)),
            (∀ k, p' k ∈ U ∧ q' k ∈ U) →
            LinearIndependent ℝ (fun k ↦ p' k - q' k) → m' ≤ m) ∧
          ∀ y ∈ U, (A : Set (EuclideanSpace ℝ (Fin n))) =
            (y + ·) '' (Submodule.span ℝ (Set.range fun k ↦ p k - q k) :
              Set (EuclideanSpace ℝ (Fin n)))] := by
  tfae_have 1 ↔ 2 := by
    rw [← affineSpan_eq_iff_least, ← affineSpan_eq_sInf_set]
  tfae_have 1 → 3 := by
    intro h1
    have hA : A = affineSpan ℝ U := affineSpan_eq_iff_least.mpr h1
    subst hA
    obtain ⟨m, p, q, -, hpq, hli, hmax, hspan⟩ :=
      exists_max_linearIndependent_sub_and_affineSpan_eq hU
    exact ⟨m, p, q, hpq, hli, hmax, hspan⟩
  tfae_have 3 → 1 := by
    rintro ⟨m, p, q, hpq, hli, hmax, hAeq⟩
    rw [← affineSpan_eq_iff_least]
    obtain ⟨m₀, p₀, q₀, hm₀, hpq₀, hli₀, hmax₀, hspan₀⟩ :=
      exists_max_linearIndependent_sub_and_affineSpan_eq hU
    have hmm₀ : m = m₀ := le_antisymm (hmax₀ m p q hpq hli) (hmax m₀ p₀ q₀ hpq₀ hli₀)
    have hsub : Submodule.span ℝ (Set.range fun k ↦ p k - q k) ≤ vectorSpan ℝ U := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact vsub_mem_vectorSpan ℝ (hpq k).1 (hpq k).2
    have hspan_eq : Submodule.span ℝ (Set.range fun k ↦ p k - q k) = vectorSpan ℝ U := by
      refine Submodule.eq_of_le_of_finrank_eq hsub ?_
      rw [finrank_span_eq_card hli, Fintype.card_fin, hmm₀, hm₀]
    obtain ⟨y₀, hy₀⟩ := hU
    apply AffineSubspace.coe_injective
    rw [hAeq y₀ hy₀, hspan₀ y₀ hy₀]
    have hspan₀_eq : Submodule.span ℝ (Set.range fun k ↦ p₀ k - q₀ k) = vectorSpan ℝ U := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact vsub_mem_vectorSpan ℝ (hpq₀ k).1 (hpq₀ k).2
      · rw [finrank_span_eq_card hli₀, Fintype.card_fin, hm₀]
    rw [hspan_eq, hspan₀_eq]
  tfae_finish

/-- The convex hull of $X \subseteq \mathbb{R}^n$ equals the intersection of all convex supersets
of $X$. -/
theorem convexHull_eq_iInter_convex_superset {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    convexHull ℝ X =
      ⋂ (C : Set (EuclideanSpace ℝ (Fin n))) (_ : Convex ℝ C) (_ : X ⊆ C), C := by
  rw [convexHull_eq_iInter]
  ext x
  simp only [Set.mem_iInter]
  exact ⟨fun h C hC hXC ↦ h C hXC hC, fun h C hXC hC ↦ h C hC hXC⟩

/-- A subset $K \subseteq \mathbb{R}^n$ equals $\mathrm{convexHull}(X)$ if and only if $K$ is the
least convex set containing $X$. -/
theorem convexHull_eq_iff_least {n : ℕ}
    {X K : Set (EuclideanSpace ℝ (Fin n))} :
    K = convexHull ℝ X ↔
      Convex ℝ K ∧ X ⊆ K ∧ ∀ C : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ C → X ⊆ C → K ⊆ C := by
  constructor
  · rintro rfl
    exact ⟨convex_convexHull ℝ X, subset_convexHull ℝ X, fun C hC hXC ↦ convexHull_min hXC hC⟩
  · rintro ⟨hKconv, hXK, hmin⟩
    exact Set.Subset.antisymm (hmin (convexHull ℝ X) (convex_convexHull ℝ X)
      (subset_convexHull ℝ X)) (convexHull_min hXK hKconv)

/-- Point reflection of a subset $X \subseteq \mathbb{R}^n$ across a center $c \in \mathbb{R}^n$,
mapping each $y \in X$ to $2 c - y$. -/
def pointReflect {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y ↦ (2 : ℝ) • c - y) '' X

theorem pointReflect_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    pointReflect c X = (fun y ↦ (2 : ℝ) • c - y) '' X :=
  rfl

@[simp]
theorem mem_pointReflect_iff {n : ℕ} {c z : EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} :
    z ∈ pointReflect c X ↔ ∃ y ∈ X, (2 : ℝ) • c - y = z :=
  Iff.rfl

/-- Reflecting a subset $X \subseteq \mathbb{R}^n$ twice across the same center $c$ recovers $X$. -/
@[simp]
theorem pointReflect_involutive {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    pointReflect c (pointReflect c X) = X := by
  ext x
  simp only [mem_pointReflect_iff]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    have heq : (2 : ℝ) • c - ((2 : ℝ) • c - y) = y := by abel
    rwa [heq]
  · intro hx
    refine ⟨(2 : ℝ) • c - x, ⟨x, hx, rfl⟩, ?_⟩
    abel

@[simp]
theorem pointReflect_nonempty {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} :
    (pointReflect c X).Nonempty ↔ X.Nonempty :=
  Set.image_nonempty

/-- Point reflection across $c$ preserves the distance to $c$: any reflected point
$z \in \mathrm{pointReflect}\;c\;X$ arises from some $y \in X$ with $\|z - c\| = \|y - c\|$. -/
theorem norm_sub_center_of_mem_pointReflect {n : ℕ} {c z : EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hz : z ∈ pointReflect c X) :
    ∃ y ∈ X, z = (2 : ℝ) • c - y ∧ ‖z - c‖ = ‖y - c‖ := by
  obtain ⟨y, hy, rfl⟩ := hz
  refine ⟨y, hy, rfl, ?_⟩
  have hsub : (2 : ℝ) • c - y - c = -(y - c) := by module
  rw [hsub, norm_neg]

/-- Whenever $X$ is nonempty, the reflection center $c$ lies in the affine span of
$X \cup \mathrm{pointReflect}\;c\;X$. -/
theorem center_mem_affineSpan_union_pointReflect {n : ℕ} {c y : EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hy : y ∈ X) :
    c ∈ affineSpan ℝ (X ∪ pointReflect c X) := by
  have hy_mem : y ∈ affineSpan ℝ (X ∪ pointReflect c X) :=
    mem_affineSpan ℝ (Set.mem_union_left _ hy)
  have href_mem : (2 : ℝ) • c - y ∈ affineSpan ℝ (X ∪ pointReflect c X) :=
    mem_affineSpan ℝ (Set.mem_union_right _ ⟨y, hy, rfl⟩)
  have hmid : AffineMap.lineMap y ((2 : ℝ) • c - y) (1 / 2 : ℝ) = c := by
    rw [AffineMap.lineMap_apply_module]
    module
  have hlin := AffineMap.lineMap_mem (1 / 2 : ℝ) hy_mem href_mem
  rwa [hmid] at hlin

/-- For any family $x : \mathrm{Fin}\;I \to \mathbb{R}^n$ and any two indices $i, j$, the linear
spans of the edge differences rooted at $x_i$ and at $x_j$ coincide. -/
theorem span_range_sub_left_eq {I n : ℕ} (x : Fin I → EuclideanSpace ℝ (Fin n)) (i j : Fin I) :
    Submodule.span ℝ (Set.range fun k ↦ x i - x k) =
      Submodule.span ℝ (Set.range fun k ↦ x j - x k) := by
  have hle : ∀ a b : Fin I,
      Submodule.span ℝ (Set.range fun k ↦ x a - x k) ≤
        Submodule.span ℝ (Set.range fun k ↦ x b - x k) := by
    intro a b
    rw [Submodule.span_le]
    rintro v ⟨k, rfl⟩
    change x a - x k ∈ Submodule.span ℝ (Set.range fun k ↦ x b - x k)
    have hba : x b - x a ∈ Submodule.span ℝ (Set.range fun k ↦ x b - x k) :=
      Submodule.subset_span ⟨a, rfl⟩
    have hbk : x b - x k ∈ Submodule.span ℝ (Set.range fun k ↦ x b - x k) :=
      Submodule.subset_span ⟨k, rfl⟩
    have heq : x a - x k = (x b - x k) - (x b - x a) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hbk hba
  exact le_antisymm (hle i j) (hle j i)

/-- The span of the edge differences rooted at any vertex $x_i$ equals the `vectorSpan` of
$\mathrm{range}\;x$. -/
theorem span_range_sub_left_eq_vectorSpan {I n : ℕ} (x : Fin I → EuclideanSpace ℝ (Fin n))
    (i : Fin I) :
    Submodule.span ℝ (Set.range fun k ↦ x i - x k) = vectorSpan ℝ (Set.range x) := by
  rw [vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_range_self i)]
  congr 1
  ext v
  simp [vsub_eq_sub]

/-- Three-way equivalence characterizing orthogonality of a subspace $V \subseteq \mathbb{R}^n$ to
the direction of the affine span of $I \ge 1$ points $x : \mathrm{Fin}\;I \to \mathbb{R}^n$. -/
theorem isOrtho_vectorSpan_range_tfae {I n : ℕ} (hI : 1 ≤ I)
    (x : Fin I → EuclideanSpace ℝ (Fin n)) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    List.TFAE
      [V ⟂ vectorSpan ℝ (Set.range x),
       ∃ i : Fin I, ∀ j : Fin I, ∀ v ∈ V, ⟪v, x i - x j⟫_ℝ = 0,
       ∀ i j : Fin I, ∀ v ∈ V, ⟪v, x i - x j⟫_ℝ = 0] := by
  tfae_have 1 → 3 := by
    intro h i j v hv
    exact h.inner_eq hv (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))
  tfae_have 3 → 2 := by
    intro h
    exact ⟨⟨0, hI⟩, fun j v hv ↦ h ⟨0, hI⟩ j v hv⟩
  tfae_have 2 → 1 := by
    rintro ⟨i, hi⟩
    rw [← span_range_sub_left_eq_vectorSpan x i, Submodule.isOrtho_iff_inner_eq]
    intro v hv w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      exact hi j v hv
    · exact inner_zero_right v
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [inner_add_right, hu₁, hu₂, add_zero]
    · intro r u _ hu
      rw [inner_smul_right, hu, mul_zero]
  tfae_finish

theorem isOrtho_vectorSpan_range_iff_exists_forall_inner_eq_zero {I n : ℕ} (hI : 1 ≤ I)
    {x : Fin I → EuclideanSpace ℝ (Fin n)} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    V ⟂ vectorSpan ℝ (Set.range x) ↔
      ∃ i : Fin I, ∀ j : Fin I, ∀ v ∈ V, ⟪v, x i - x j⟫_ℝ = 0 :=
  (isOrtho_vectorSpan_range_tfae hI x V).out 1 2

theorem isOrtho_vectorSpan_range_iff_forall_inner_eq_zero {I n : ℕ}
    {x : Fin I → EuclideanSpace ℝ (Fin n)} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} :
    V ⟂ vectorSpan ℝ (Set.range x) ↔
      ∀ i j : Fin I, ∀ v ∈ V, ⟪v, x i - x j⟫_ℝ = 0 := by
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · simp [Set.range_eq_empty]
  · exact (isOrtho_vectorSpan_range_tfae hI x V).out 1 3

/-! ### Affine Orthogonal Projection -/

/-- Orthogonal projection of $x \in \mathbb{R}^n$ onto a nonempty affine subspace $A$, defined as
the midpoint of $x$ and its Euclidean reflection across $A$. -/
def affineProj {n : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  midpoint ℝ x (EuclideanGeometry.reflection A x)

theorem affineProj_def {n : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) :
    affineProj A x = midpoint ℝ x (EuclideanGeometry.reflection A x) :=
  rfl

/-- Relative to any basepoint $p_0 \in A$, `affineProj A x` equals $p_0$ plus the projection
`A.direction.starProjection (x - p₀)`. -/
theorem affineProj_eq_add_starProjection {n : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A]
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ∈ A) (x : EuclideanSpace ℝ (Fin n)) :
    affineProj A x = p₀ + A.direction.starProjection (x - p₀) := by
  rw [affineProj_def, midpoint_eq_smul_add, invOf_eq_inv,
    EuclideanGeometry.reflection_apply_of_mem A x hp₀, vsub_eq_sub, vadd_eq_add,
    Submodule.reflection_apply]
  module

@[simp]
theorem affineProj_mem {n : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) : affineProj A x ∈ A := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty A›
  rw [affineProj_eq_add_starProjection hp₀, add_comm]
  exact vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hp₀

/-- The displacement $x - \mathrm{affineProj}\;A\;x$ lies in `A.directionᗮ`. -/
theorem sub_affineProj_mem_orthogonal {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) : x - affineProj A x ∈ A.directionᗮ := by
  obtain ⟨p₀, hp₀⟩ := ‹Nonempty A›
  rw [affineProj_eq_add_starProjection hp₀]
  have heq : x - (p₀ + A.direction.starProjection (x - p₀)) =
      (x - p₀) - A.direction.starProjection (x - p₀) := by abel
  rw [heq]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- Characteristic property of `affineProj`: $q = \mathrm{affineProj}\;A\;x$ iff $q \in A$ and
$x - q \in A.\mathrm{direction}^\perp$. -/
theorem affineProj_eq_iff {n : ℕ} {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A]
    {x q : EuclideanSpace ℝ (Fin n)} :
    affineProj A x = q ↔ q ∈ A ∧ x - q ∈ A.directionᗮ := by
  refine ⟨?_, fun ⟨hq, hxq⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨affineProj_mem A x, sub_affineProj_mem_orthogonal A x⟩
  · rw [affineProj_eq_add_starProjection hq,
      Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simpa using hxq), add_zero]

@[simp]
theorem affineProj_eq_self_iff {n : ℕ} {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    [Nonempty A] {x : EuclideanSpace ℝ (Fin n)} :
    affineProj A x = x ↔ x ∈ A := by
  rw [affineProj_eq_iff]; simp

/-- Two points whose difference lies in `A.directionᗮ` have the same projection onto $A$. -/
theorem affineProj_eq_of_sub_mem_orthogonal {n : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A]
    {x y : EuclideanSpace ℝ (Fin n)} (h : y - x ∈ A.directionᗮ) :
    affineProj A y = affineProj A x := by
  rw [affineProj_eq_iff]
  refine ⟨affineProj_mem A x, ?_⟩
  have heq : y - affineProj A x = (y - x) + (x - affineProj A x) := by abel
  rw [heq]; exact Submodule.add_mem _ h (sub_affineProj_mem_orthogonal A x)

/-- Tower property of `affineProj` for nested nonempty affine subspaces $A_1 \le A_2$. -/
theorem affineProj_affineProj_of_le {n : ℕ}
    {A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A₁] [Nonempty A₂]
    (h : A₁ ≤ A₂) (x : EuclideanSpace ℝ (Fin n)) :
    affineProj A₁ (affineProj A₂ x) = affineProj A₁ x := by
  apply affineProj_eq_of_sub_mem_orthogonal
  have hneg : affineProj A₂ x - x = -(x - affineProj A₂ x) := by abel
  rw [hneg]
  exact Submodule.neg_mem _
    (Submodule.orthogonal_le (AffineSubspace.direction_le h) (sub_affineProj_mem_orthogonal A₂ x))

/-- Pythagorean decomposition for `affineProj`: for every $y \in A$,
$\|x - y\|^2 = \|x - \mathrm{affineProj}\;A\;x\|^2 + \|\mathrm{affineProj}\;A\;x - y\|^2$. -/
theorem norm_sub_sq_eq_norm_sub_affineProj_sq_add {n : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ A) :
    ‖x - y‖ ^ 2 = ‖x - affineProj A x‖ ^ 2 + ‖affineProj A x - y‖ ^ 2 := by
  have heq : x - y = (x - affineProj A x) + (affineProj A x - y) := by abel
  have hdir : affineProj A x - y ∈ A.direction := by
    change affineProj A x -ᵥ y ∈ A.direction
    exact vsub_mem_direction (affineProj_mem A x) hy
  have horth : ⟪x - affineProj A x, affineProj A x - y⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hdir (sub_affineProj_mem_orthogonal A x)
  rw [heq, norm_add_sq_real, horth]; ring

/-- Point reflection of $x$ across `affineProj A x` equals its Euclidean reflection across $A$. -/
theorem two_smul_affineProj_sub {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) • affineProj A x - x = EuclideanGeometry.reflection A x := by
  rw [affineProj_def, midpoint_eq_smul_add, invOf_eq_inv]; module

/-- Reflecting a subset $X$ across `affineProj A x` agrees with Euclidean reflection across $A$
whenever every $y \in X$ satisfies $y - x \in A.\mathrm{direction}^\perp$. -/
theorem pointReflect_affineProj_eq_reflection {n : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin n)) {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ y ∈ X, y - x ∈ A.directionᗮ) :
    pointReflect (affineProj A x) X = EuclideanGeometry.reflection A '' X := by
  ext z
  simp only [mem_pointReflect_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy,
      (affineProj_eq_of_sub_mem_orthogonal (hX y hy) ▸ two_smul_affineProj_sub A y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, affineProj_eq_of_sub_mem_orthogonal (hX y hy) ▸ two_smul_affineProj_sub A y⟩

/-- Congruence of `affineProj` in the affine subspace argument. -/
theorem affineProj_congr {n : ℕ}
    {A₁ A₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} [Nonempty A₁] [Nonempty A₂]
    (h : A₁ = A₂) (x : EuclideanSpace ℝ (Fin n)) :
    affineProj A₁ x = affineProj A₂ x := by
  subst h; rfl

/-! ### Section 3: Equilateral Configurations and Circumradius -/

/-- All-ones vector $(1, \dots, 1) \in \mathbb{R}^m$, used to center standard equilateral
configurations on the zero-sum hyperplane. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun _ ↦ 1)

theorem onesVec_ne_zero (m : ℕ) : onesVec (m + 1) ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) h)

theorem mem_orthogonal_onesVec (l : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    (l / Real.sqrt 2) •
        (EuclideanSpace.single i (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)) ∈
      (Submodule.span ℝ {onesVec (m + 1)})ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, inner_sub_right,
    inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
    real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ _ : Fin (m + 1), (1 : ℝ) ^ 2) = (m + 1 : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  change (l / Real.sqrt 2) * (1 - (m + 1 : ℝ)⁻¹ * ∑ _ : Fin (m + 1), (1 : ℝ) ^ 2) = 0
  rw [hsum, inv_mul_cancel₀ (by positivity), sub_self, mul_zero]

/-- Centered regular $k$-point configuration of side length $\ell$ in $\mathbb{R}^{k - 1}$,
obtained by projecting the scaled standard basis $(\ell / \sqrt{2}) e_i \in \mathbb{R}^k$ onto the
zero-sum hyperplane $\mathbf{1}^\perp \simeq \mathbb{R}^{k - 1}$. -/
def stdEquilateralPoints (l : ℝ) : (k : ℕ) → Fin k → EuclideanSpace ℝ (Fin (k - 1))
  | 0 => Fin.elim0
  | m + 1 => fun i ↦
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m (onesVec_ne_zero m)).repr
        ⟨(l / Real.sqrt 2) •
          (EuclideanSpace.single i (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)),
         mem_orthogonal_onesVec l m i⟩

/-- The points of `stdEquilateralPoints` are centered at the origin. -/
@[simp]
theorem sum_stdEquilateralPoints (l : ℝ) (k : ℕ) :
    ∑ i : Fin k, stdEquilateralPoints l k i = 0 := by
  rcases k with _ | m
  · simp
  · dsimp only [stdEquilateralPoints]
    let f := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m (onesVec_ne_zero m)).repr
    change ∑ i : Fin (m + 1), f ⟨_, mem_orthogonal_onesVec l m i⟩ = 0
    rw [← map_sum]
    suffices h0 : (∑ i : Fin (m + 1),
        (⟨(l / Real.sqrt 2) •
            (EuclideanSpace.single i (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)),
          mem_orthogonal_onesVec l m i⟩ :
            (Submodule.span ℝ {onesVec (m + 1)})ᗮ)) = 0 by rw [h0, map_zero]
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [ZeroMemClass.coe_zero, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hsingle : (∑ i : Fin (m + 1), EuclideanSpace.single i (1 : ℝ)) = onesVec (m + 1) := by
      ext r; simp [onesVec, EuclideanSpace.single, Pi.single_apply]
    rw [hsingle, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one,
      inv_smul_smul₀ (by positivity), sub_self, smul_zero]

/-- For $\ell \ge 0$, distinct vertices of `stdEquilateralPoints l k` are at distance $\ell$. -/
theorem norm_sub_stdEquilateralPoints {l : ℝ} (hl : 0 ≤ l) {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    ‖stdEquilateralPoints l k i - stdEquilateralPoints l k j‖ = l := by
  rcases k with _ | m
  · exact i.elim0
  · dsimp only [stdEquilateralPoints]
    let f := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m (onesVec_ne_zero m)).repr
    change ‖f ⟨_, mem_orthogonal_onesVec l m i⟩ - f ⟨_, mem_orthogonal_onesVec l m j⟩‖ = l
    rw [← map_sub, f.norm_map, ← Submodule.norm_coe, Submodule.coe_sub]
    have hdiff : (l / Real.sqrt 2) •
          (EuclideanSpace.single i (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)) -
        (l / Real.sqrt 2) •
          (EuclideanSpace.single j (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)) =
        (l / Real.sqrt 2) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) :=
      by module
    change ‖(l / Real.sqrt 2) •
        (EuclideanSpace.single i (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1)) -
      (l / Real.sqrt 2) •
        (EuclideanSpace.single j (1 : ℝ) - ((m + 1 : ℝ)⁻¹) • onesVec (m + 1))‖ = l
    rw [hdiff, ← sq_eq_sq₀ (norm_nonneg _) hl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      div_pow, Real.sq_sqrt zero_le_two, norm_sub_sq_real,
      EuclideanSpace.orthonormal_single.norm_eq_one i,
      EuclideanSpace.orthonormal_single.norm_eq_one j,
      EuclideanSpace.orthonormal_single.inner_eq_zero hij]
    ring

/-- Any family of points in $\mathbb{R}^n$ at positive pairwise distance $\ell > 0$ is affinely
independent. -/
theorem affineIndependent_of_pairwise_norm_sub_eq {k n : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin n)} {l : ℝ} (hl : 0 < l)
    (hv : ∀ i j : Fin k, i ≠ j → ‖v i - v j‖ = l) :
    AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw_vsub
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0] at hw_vsub
  have h1 : (∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i - v j‖ ^ 2) = 0 := by
    have hexp : ∀ i j : Fin k,
        w i * w j * ‖v i - v j‖ ^ 2 =
          w j * (w i * ‖v i‖ ^ 2) + w i * (w j * ‖v j‖ ^ 2) -
            2 * ⟪w i • v i, w j • v j⟫_ℝ := fun i j ↦ by
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin k, ∑ j : Fin k, w j * (w i * ‖v i‖ ^ 2)) = 0 := by
      simp_rw [← Finset.sum_mul, hw0, zero_mul, Finset.sum_const_zero]
    have hs2 : (∑ i : Fin k, ∑ j : Fin k, w i * (w j * ‖v j‖ ^ 2)) = 0 := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hw0, zero_mul]
    have hs3 : (∑ i : Fin k, ∑ j : Fin k, 2 * ⟪w i • v i, w j • v j⟫_ℝ) = 0 := by
      simp_rw [← Finset.mul_sum]
      simp_rw [← inner_sum (𝕜 := ℝ), ← sum_inner (𝕜 := ℝ), hw_vsub, inner_zero_left, mul_zero]
    rw [hs1, hs2, hs3]; ring
  have h2 : (∑ i : Fin k, ∑ j : Fin k, w i * w j * ‖v i - v j‖ ^ 2) =
      -(l ^ 2 * ∑ i : Fin k, (w i) ^ 2) := by
    have hval : ∀ i j : Fin k,
        w i * w j * ‖v i - v j‖ ^ 2 = l ^ 2 * (w i * w j - if i = j then (w i) ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [sub_self, norm_zero, ite_eq_left rfl]; ring
      · rw [hv i j hij, ite_eq_right hij]; ring
    simp_rw [hval, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, hw0, mul_zero, Finset.sum_const_zero]; ring
  rw [h2, neg_eq_zero, mul_eq_zero] at h1
  have hsum_sq : ∑ i : Fin k, (w i) ^ 2 = 0 := h1.resolve_left (pow_ne_zero 2 hl.ne')
  exact fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j)).mp hsum_sq i (Finset.mem_univ i))

/-- Squared distance from each vertex of a $k$-point equilateral configuration ($k \ge 1$) of side
length $\ell \ge 0$ to its centroid. -/
theorem norm_sub_centroid_sq_of_pairwise_norm_sub_eq {k n : ℕ} (hk : 1 ≤ k)
    {v : Fin k → EuclideanSpace ℝ (Fin n)} {l : ℝ}
    (hv : ∀ i j : Fin k, i ≠ j → ‖v i - v j‖ = l) (i : Fin k) :
    ‖v i - (Finset.univ : Finset (Fin k)).centroid ℝ v‖ ^ 2 =
      l ^ 2 * ((k - 1 : ℕ) : ℝ) / (2 * k) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_eq : (Finset.univ : Finset (Fin k)).centroid ℝ v = (k : ℝ)⁻¹ • ∑ j : Fin k, v j := by
    have hcw := (Finset.univ : Finset (Fin k)).sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hcw]
    simp [Finset.centroidWeights_apply, Finset.smul_sum]
  have hdiff : v i - (Finset.univ : Finset (Fin k)).centroid ℝ v =
      (k : ℝ)⁻¹ • ∑ j : Fin k, (v i - v j) := by
    rw [hc_eq, eq_inv_smul_iff₀ hk_pos.ne', smul_sub, smul_inv_smul₀ hk_pos.ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hrow : ∀ a : Fin k, (∑ j : Fin k, ‖v a - v j‖ ^ 2) = ((k - 1 : ℕ) : ℝ) * l ^ 2 := by
    intro a
    have hterm : ∀ j : Fin k, ‖v a - v j‖ ^ 2 = l ^ 2 - if a = j then l ^ 2 else 0 := fun j ↦ by
      by_cases haj : a = j
      · subst haj; simp
      · rw [ite_eq_right haj, hv a j haj, sub_zero]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a), Nat.cast_pred hk]
    ring
  have hsum_norm : 2 * ‖∑ j : Fin k, (v i - v j)‖ ^ 2 =
      (k : ℝ) * (((k - 1 : ℕ) : ℝ) * l ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner (𝕜 := ℝ)]
    simp_rw [inner_sum (𝕜 := ℝ)]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hpol : ∀ j m : Fin k,
        2 * ⟪v i - v j, v i - v m⟫_ℝ =
          ‖v i - v j‖ ^ 2 + ‖v i - v m‖ ^ 2 - ‖v m - v j‖ ^ 2 := fun j m ↦ by
      have hsub : (v i - v j) - (v i - v m) = v m - v j := by abel
      have hn := norm_sub_sq_real (v i - v j) (v i - v m)
      rw [hsub] at hn; linarith
    simp_rw [hpol, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin k, ∑ _ : Fin k, ‖v i - v j‖ ^ 2) =
        (k : ℝ) * (((k - 1 : ℕ) : ℝ) * l ^ 2) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hrow i]
    have hs2 : (∑ _ : Fin k, ∑ m : Fin k, ‖v i - v m‖ ^ 2) =
        (k : ℝ) * (((k - 1 : ℕ) : ℝ) * l ^ 2) := by
      simp_rw [hrow i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs3 : (∑ j : Fin k, ∑ m : Fin k, ‖v m - v j‖ ^ 2) =
        (k : ℝ) * (((k - 1 : ℕ) : ℝ) * l ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs1, hs2, hs3]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have hsq : ‖∑ j : Fin k, (v i - v j)‖ ^ 2 = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * l ^ 2 / 2 := by
    linarith
  rw [hsq]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp [hk_ne]

/-- Distance from each vertex of a $k$-point equilateral configuration ($k \ge 1$) of side length
$\ell \ge 0$ to its centroid: $\|v_i - c\| = \ell \sqrt{(k - 1) / (2 k)}$, with
$c \in \mathrm{affineSpan}(\mathrm{range}\;v)$. -/
theorem norm_sub_centroid_of_pairwise_norm_sub_eq {k n : ℕ} (hk : 1 ≤ k)
    {v : Fin k → EuclideanSpace ℝ (Fin n)} {l : ℝ} (hl : 0 ≤ l)
    (hv : ∀ i j : Fin k, i ≠ j → ‖v i - v j‖ = l) :
    (Finset.univ : Finset (Fin k)).centroid ℝ v ∈ affineSpan ℝ (Set.range v) ∧
      ∀ i : Fin k,
        ‖v i - (Finset.univ : Finset (Fin k)).centroid ℝ v‖ =
          l * Real.sqrt (((k - 1 : ℕ) : ℝ) / (2 * k)) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Finset.centroid_def]
    exact affineCombination_mem_affineSpan
      ((Finset.univ : Finset (Fin k)).sum_centroidWeights_eq_one_of_nonempty ℝ huniv_ne) v
  · have hnonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) / (2 * k) := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hl (Real.sqrt_nonneg _)),
      norm_sub_centroid_sq_of_pairwise_norm_sub_eq hk hv i, mul_pow, Real.sq_sqrt hnonneg,
      mul_div_assoc]

/-- For an equilateral $d$-simplex $s$ of side length $\ell \ge 0$ ($k = d + 1$ vertices), its
circumcenter equals its centroid and its circumradius equals
$\ell \sqrt{d / (2 (d + 1))} = \ell \sqrt{(k - 1) / (2 k)}$. -/
theorem circumcenter_and_circumradius_of_equilateral {d n : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d} {l : ℝ} (hl : 0 ≤ l)
    (hs : ∀ i j : Fin (d + 1), i ≠ j → dist (s.points i) (s.points j) = l) :
    s.circumcenter = (Finset.univ : Finset (Fin (d + 1))).centroid ℝ s.points ∧
      s.circumradius = l * Real.sqrt ((d : ℝ) / (2 * (d + 1 : ℝ))) := by
  have hv : ∀ i j : Fin (d + 1), i ≠ j → ‖s.points i - s.points j‖ = l := fun i j hij ↦ by
    simpa [dist_eq_norm] using hs i j hij
  obtain ⟨hc_mem, hc_dist⟩ := norm_sub_centroid_of_pairwise_norm_sub_eq (by omega) hl hv
  have hdist : ∀ i : Fin (d + 1),
      dist (s.points i) ((Finset.univ : Finset (Fin (d + 1))).centroid ℝ s.points) =
        l * Real.sqrt ((d : ℝ) / (2 * (d + 1 : ℝ))) := fun i ↦ by
    rw [dist_eq_norm, hc_dist i, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact ⟨(s.eq_circumcenter_of_dist_eq hc_mem hdist).symm,
    (s.eq_circumradius_of_dist_eq hc_mem hdist).symm⟩

/-- Concrete counterexample ($k = 2$, $\ell = 1$ in $\mathbb{R}^1$, vertices $0$ and $1$) showing
that the circumradius of a $k$-point equilateral simplex is $1 / 2 = \sqrt{(2 - 1) / (2 \cdot 2)}$
rather than $\sqrt{2 / (2 (2 + 1))} = \sqrt{1 / 3}$. -/
theorem exists_equilateral_simplex_circumradius_ne_shifted :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1,
      (∀ i j : Fin 2, i ≠ j → dist (s.points i) (s.points j) = 1) ∧
      ‖s.points 0 - s.circumcenter‖ = 1 / 2 ∧
      ‖s.points 0 - s.circumcenter‖ ≠ (1 : ℝ) * Real.sqrt ((2 : ℝ) / (2 * (2 + 1 : ℝ))) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![!₂[0], !₂[1]]
  have hv : ∀ i j : Fin 2, i ≠ j → ‖v i - v j‖ = 1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v, EuclideanSpace.norm_eq]
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨v, affineIndependent_of_pairwise_norm_sub_eq zero_lt_one hv⟩
  have hs_dist : ∀ i j : Fin 2, i ≠ j → dist (s.points i) (s.points j) = 1 := fun i j hij ↦ by
    simpa [s, dist_eq_norm] using hv i j hij
  obtain ⟨_, hrad⟩ := circumcenter_and_circumradius_of_equilateral zero_le_one hs_dist
  have hnorm : ‖s.points 0 - s.circumcenter‖ = 1 / 2 := by
    rw [← dist_eq_norm, s.dist_circumcenter_eq_circumradius 0, hrad]
    have hquarter : (1 : ℝ) / (2 * (1 + 1 : ℝ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [Nat.cast_one, hquarter, Real.sqrt_sq (by norm_num), one_mul]
  refine ⟨s, hs_dist, hnorm, ?_⟩
  rw [hnorm, one_mul]
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-! ### Section 4: Subspace-Aligning Rotation -/

private def extOrthSub {k n : ℕ} (W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Option (Fin k) → Submodule ℝ (EuclideanSpace ℝ (Fin n))
  | some i => W i
  | none => (⨆ i, W i)ᗮ

private lemma extOrthSub_orth_and_internal {k n : ℕ}
    {W : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hW : Pairwise (fun i j ↦ W i ⟂ W j)) :
    OrthogonalFamily ℝ (fun o ↦ extOrthSub W o) (fun o ↦ (extOrthSub W o).subtypeₗᵢ) ∧
      DirectSum.IsInternal (extOrthSub W) := by
  have horth : OrthogonalFamily ℝ (fun o ↦ extOrthSub W o)
      (fun o ↦ (extOrthSub W o).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun o₁ o₂ hne ↦ by
      cases o₁ <;> cases o₂
      · exact absurd rfl hne
      · exact (Submodule.isOrtho_orthogonal_left (⨆ i, W i)).mono_right (le_iSup W _)
      · exact (Submodule.isOrtho_orthogonal_right (⨆ j, W j)).mono_left (le_iSup W _)
      · exact hW fun hij ↦ hne (congrArg some hij)
  refine ⟨horth, horth.isInternal_iff.mpr ?_⟩
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hz_none : z ∈ extOrthSub W none := by
    change z ∈ (⨆ i, W i)ᗮ
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun i ↦ Submodule.orthogonal_le (le_iSup (extOrthSub W) (some i)) hz
  exact inner_self_eq_zero.mp (hz z (le_iSup (extOrthSub W) none hz_none))

/-- Given two $k$-tuples of pairwise orthogonal subspaces $(V_0, \dots, V_{k - 1})$ and
$(V'_0, \dots, V'_{k - 1})$ of $\mathbb{R}^n$ with $\dim V_i = \dim V'_i$ for every $i$, there
exists a rotation (a linear isometry equivalence of determinant $1$) mapping each $V_i$ onto
$V'_i$. -/
theorem exists_rotation_map_subspaces {k n : ℕ}
    {V V' : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : Pairwise (fun i j ↦ V i ⟂ V j))
    (hV' : Pairwise (fun i j ↦ V' i ⟂ V' j))
    (hdim : ∀ i : Fin k, finrank ℝ (V i) = finrank ℝ (V' i)) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      LinearMap.det U.toLinearMap = 1 ∧
      ∀ i : Fin k, (V i).map U.toLinearMap = V' i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨LinearIsometryEquiv.refl ℝ _, LinearMap.det_id, fun i ↦ ?_⟩
    exact Submodule.eq_bot_of_subsingleton.trans Submodule.eq_bot_of_subsingleton.symm
  obtain ⟨hV_orth, hV_int⟩ := extOrthSub_orth_and_internal hV
  obtain ⟨hV'_orth, hV'_int⟩ := extOrthSub_orth_and_internal hV'
  have hsum_eq : (∑ o : Option (Fin k), finrank ℝ (extOrthSub V o)) =
      ∑ o : Option (Fin k), finrank ℝ (extOrthSub V' o) := by
    let B0 := hV_int.collectedOrthonormalBasis hV_orth
      fun o ↦ stdOrthonormalBasis ℝ (extOrthSub V o)
    let B0' := hV'_int.collectedOrthonormalBasis hV'_orth
      fun o ↦ stdOrthonormalBasis ℝ (extOrthSub V' o)
    have hc1 := (Module.finrank_eq_card_basis B0.toBasis).symm
    have hc2 := Module.finrank_eq_card_basis B0'.toBasis
    simp only [Fintype.card_sigma, Fintype.card_fin] at hc1 hc2
    exact hc1.trans hc2
  have hdim_ext : ∀ o : Option (Fin k), finrank ℝ (extOrthSub V o) = finrank ℝ (extOrthSub V' o) :=
    fun o ↦ by
      cases o with
      | some i => exact hdim i
      | none =>
        rw [Fintype.sum_option, Fintype.sum_option] at hsum_eq
        have hs : (∑ i : Fin k, finrank ℝ (extOrthSub V (some i))) =
            ∑ i : Fin k, finrank ℝ (extOrthSub V' (some i)) := Finset.sum_congr rfl fun i _ ↦ hdim i
        omega
  let bV := fun o : Option (Fin k) ↦ stdOrthonormalBasis ℝ (extOrthSub V o)
  let bV' := fun o : Option (Fin k) ↦
    (stdOrthonormalBasis ℝ (extOrthSub V' o)).reindex (finCongr (hdim_ext o).symm)
  let ι := Σ o : Option (Fin k), Fin (finrank ℝ (extOrthSub V o))
  let B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)) :=
    hV_int.collectedOrthonormalBasis hV_orth bV
  let B' : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)) :=
    hV'_int.collectedOrthonormalBasis hV'_orth bV'
  let U₀ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := B.equiv B' (Equiv.refl ι)
  have hB_mem : ∀ p : ι, B p ∈ extOrthSub V p.1 :=
    hV_int.collectedOrthonormalBasis_mem hV_orth bV
  have hB'_mem : ∀ p : ι, B' p ∈ extOrthSub V' p.1 :=
    hV'_int.collectedOrthonormalBasis_mem hV'_orth bV'
  have hmap_U₀ : ∀ i : Fin k, (V i).map U₀.toLinearMap = V' i := fun i ↦ by
    refine Submodule.eq_of_le_of_finrank_eq (fun y hy ↦ ?_) ?_
    · rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      change U₀ x ∈ V' i
      rw [← B.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : p.1 = some i
      · rw [map_smul]
        have hUp : U₀ (B p) = B' p := B.equiv_apply_basis B' (Equiv.refl ι) p
        rw [hUp]
        have hmem := hB'_mem p
        rw [hp] at hmem
        exact Submodule.smul_mem (V' i) _ hmem
      · have horth : ⟪B p, x⟫_ℝ = 0 := (hV_orth.isOrtho hp).inner_eq (hB_mem p) hx
        have hrepr : B.repr x p = 0 := by rw [B.repr_apply_apply, horth]
        rw [hrepr, zero_smul, map_zero]
        exact zero_mem _
    · rw [← hdim i]; exact U₀.toLinearEquiv.finrank_map_eq (V i)
  let stdB := EuclideanSpace.basisFun (Fin n) ℝ
  have hdet_sq : (LinearMap.det U₀.toLinearMap) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix stdB.toBasis]
    simpa [sq] using (Matrix.det_of_mem_unitary (U₀.toMatrix_mem_unitaryGroup stdB stdB)).2
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨U₀, hdet1, hmap_U₀⟩
  · have hcard_ι : Fintype.card ι = n := by
      rw [← Module.finrank_eq_card_basis B'.toBasis, finrank_euclideanSpace_fin]
    have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let p₀ : ι := Classical.arbitrary ι
    let u₀ : EuclideanSpace ℝ (Fin n) := B' p₀
    let R := (Submodule.span ℝ {u₀})ᗮ.reflection
    have hdet_R : LinearMap.det R.toLinearMap = -1 := by
      dsimp only [R]
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton (B'.orthonormal.ne_zero p₀), pow_one]
    let U := U₀.trans R
    refine ⟨U, ?_, fun i ↦ ?_⟩
    · have hcomp : U.toLinearMap = R.toLinearMap.comp U₀.toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, hdet_R, hdet_neg1]; ring
    · have hcomp : U.toLinearMap = R.toLinearMap.comp U₀.toLinearMap := rfl
      rw [hcomp, Submodule.map_comp, hmap_U₀ i]
      refine Submodule.eq_of_le_of_finrank_eq ?_ (R.toLinearEquiv.finrank_map_eq (V' i))
      intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      change R x ∈ V' i
      rw [← B'.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp1 : p.1 = some i
      · have hmem := hB'_mem p; rw [hp1] at hmem
        rw [map_smul]
        refine Submodule.smul_mem (V' i) _ ?_
        by_cases hp0 : p = p₀
        · have hBu : B' p = u₀ := congrArg B' hp0
          rw [hBu, Submodule.reflection_orthogonalComplement_singleton_eq_neg u₀, ← hBu]
          exact Submodule.neg_mem (V' i) hmem
        · have horth_p : B' p ∈ (Submodule.span ℝ {u₀})ᗮ := by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            exact B'.orthonormal.inner_eq_zero (Ne.symm hp0)
          rw [Submodule.reflection_mem_subspace_eq_self horth_p]
          exact hmem
      · have horth : ⟪B' p, x⟫_ℝ = 0 := (hV'_orth.isOrtho hp1).inner_eq (hB'_mem p) hx
        have hrepr : B'.repr x p = 0 := by rw [B'.repr_apply_apply, horth]
        rw [hrepr, zero_smul, map_zero]
        exact zero_mem _

/-- Two-dimensional counterexample showing that direct-sum independence (`iSupIndep`) and equal
dimensions alone do not suffice for `exists_rotation_map_subspaces` without pairwise orthogonality:
two orthogonal lines in $\mathbb{R}^2$ cannot be mapped by any linear isometry onto two lines
meeting at $45^\circ$. -/
theorem exists_iSupIndep_subspaces_no_isometry_map :
    ∃ V V' : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      iSupIndep V ∧ iSupIndep V' ∧
      (∀ i : Fin 2, finrank ℝ (V i) = finrank ℝ (V' i)) ∧
      ¬ ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
          ∀ i : Fin 2, (V i).map U.toLinearMap = V' i := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let d₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let V : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![Submodule.span ℝ {e₀}, Submodule.span ℝ {e₁}]
  let V' : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![Submodule.span ℝ {e₀}, Submodule.span ℝ {d₁}]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  have he₁_ne : e₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)
  have hd₁_ne : d₁ ≠ 0 := fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  have hind_pair : ∀ u v : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![u, v] →
        iSupIndep (![Submodule.span ℝ {u}, Submodule.span ℝ {v}] :
          Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    intro u v hli i
    have hdisj : Disjoint (Submodule.span ℝ {u}) (Submodule.span ℝ {v}) := by
      rw [Submodule.disjoint_def]
      intro x hxu hxv
      rcases Submodule.mem_span_singleton.mp hxu with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hxv with ⟨b, hab⟩
      have hlin : ∑ k : Fin 2, (![a, -b] k) • (![u, v] k) = 0 := by
        rw [Fin.sum_univ_two]; simp [hab.symm]
      have ha0 := Fintype.linearIndependent_iff.mp hli ![a, -b] hlin 0
      simp at ha0; simp [ha0]
    fin_cases i
    · refine hdisj.mono_right (iSup₂_le fun j hj ↦ ?_)
      fin_cases j; · exact absurd rfl hj
      · exact le_rfl
    · refine hdisj.symm.mono_right (iSup₂_le fun j hj ↦ ?_)
      fin_cases j; · exact le_rfl
      · exact absurd rfl hj
  have hli_V : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e₀, e₁] at h0 h1; fin_cases i <;> simp_all
  have hli_V' : LinearIndependent ℝ ![e₀, d₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp [e₀, d₁] at h0 h1; fin_cases i <;> simp_all
  refine ⟨V, V', hind_pair e₀ e₁ hli_V, hind_pair e₀ d₁ hli_V', ?_, ?_⟩
  · intro i; fin_cases i
    · rfl
    · change finrank ℝ (Submodule.span ℝ {e₁}) = finrank ℝ (Submodule.span ℝ {d₁})
      rw [finrank_span_singleton he₁_ne, finrank_span_singleton hd₁_ne]
  · rintro ⟨U, hU⟩
    have hU0 : U e₀ ∈ V' 0 := by
      rw [← hU 0]; exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self e₀)
    have hU1 : U e₁ ∈ V' 1 := by
      rw [← hU 1]; exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self e₁)
    rcases Submodule.mem_span_singleton.mp hU0 with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp hU1 with ⟨b, hb⟩
    have ha_ne : a ≠ 0 := fun h0 ↦ he₀_ne (U.injective (by rw [U.map_zero, ← ha, h0, zero_smul]))
    have hb_ne : b ≠ 0 := fun h0 ↦ he₁_ne (U.injective (by rw [U.map_zero, ← hb, h0, zero_smul]))
    have hin : ⟪U e₀, U e₁⟫_ℝ = 0 := by
      rw [U.inner_map_map]; simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two]
    rw [← ha, ← hb, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hin
    have he₀d₁ : ⟪e₀, d₁⟫_ℝ = 1 := by simp [e₀, d₁, PiLp.inner_apply, Fin.sum_univ_two]
    rw [he₀d₁, mul_one, mul_eq_zero] at hin
    exact hin.elim ha_ne hb_ne

end Papers.arxiv_2602_18440
