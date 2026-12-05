module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Geometry.Convex.Cone.Basic
public import Papers.arxiv_2610_21181.AnchorCriterion
public import Papers.arxiv_2610_21181.Applications
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.DimensionTwoAndFaces
public import Papers.arxiv_2610_21181.FiniteStages
public import Papers.arxiv_2610_21181.MonomialCharts
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Papers.arxiv_2610_21181.GoodLocus

/-!
# Section 1 Main Theorems: Theorems A--D

This module packages the main theorems stated in Section 1 (Introduction) of
Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`), directly in terms of
compact convex sets $S \subset \mathbb{R}_+^n$ with $0 \in S$, sparse polynomial spaces
$\mathcal{P}^S_m$, and sparse polynomial rings $\mathcal{P}^S$:

* `Papers.arxiv_2610_21181.thmA`: Oka--Weil approximation and geometric
  characterization of $S$-convexity when $\mathbb{R}_+ S$ is rational polyhedral (proved under
  standard Lean axioms).
* `Papers.arxiv_2610_21181.thmB`: four-way equivalence on nonempty compact
  $S$-convex sets between uniform $\mathcal{P}^S$-approximation, finite-stage hull compactness,
  corona certificates in $G_S$, and containment in bounded sparse polyhedra (proved under standard
  Lean axioms).
* `thmC` and `thmC_coordSubspace`: verification of Theorem B and Oka--Weil approximation for $n
  = 2$, subsets of
  $(\mathbb{C}^*)^n$, anchor cones satisfying `(A1)`--`(A2)`, and compact $S$-convex sets inside
  coordinate subspaces of dimension at most two (explicitly taking the unrefereed preprint
  hypothesis `SigurdardottirTorusOkaWeilProp`, `arXiv:2409.12132v3`, Theorem 1.1).
* `Papers.arxiv_2610_21181.thmD`, `Papers.arxiv_2610_21181.thmD_rationalPolyhedral`, and
  `Papers.arxiv_2610_21181.thmD_dim_two`: sparse Oka--Stolzenberg criterion for
  continuous escaping hypersurface families in a fixed $\mathcal{P}^S_m$.

## Main declarations

* `Papers.arxiv_2610_21181.thmA`: Theorem A, Oka--Weil approximation and
  geometric characterization of $S$-convexity when $\mathbb{R}_+ S$ is rational polyhedral.
* `Papers.arxiv_2610_21181.thmB`: Theorem B, four-way equivalence on nonempty
  compact $S$-convex sets between uniform $\mathcal{P}^S$-approximation, finite-stage hull
  compactness, corona certificates in $G_S$, and containment in bounded sparse polyhedra.
* `thmC`, `thmC_coordSubspace`: Theorem C, verification of Theorem B and Oka--Weil approximation
  for $n = 2$,
  $(\mathbb{C}^*)^n$, anchor cones `(A1)`--`(A2)`, and coordinate subspaces of dimension $\le 2$,
  explicitly parameterized by `SigurdardottirTorusOkaWeilProp` (`arXiv:2409.12132v3`, Theorem 1.1).
* `Papers.arxiv_2610_21181.thmD`, `Papers.arxiv_2610_21181.thmD_rationalPolyhedral`,
  `Papers.arxiv_2610_21181.thmD_dim_two`: Theorem D, sparse Oka--Stolzenberg
  criterion in a fixed $\mathcal{P}^S_m$ and its rational polyhedral and $n = 2$ specializations.

## Source correspondence

* Section 1: `thmA`.
* Section 1: `thmB`.
* Section 1: `thmC`, `thmC_coordSubspace`.
* Section 1: `thmD`, `thmD_rationalPolyhedral`, `thmD_dim_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Set Topology

namespace Papers.arxiv_2610_21181

section MainTheorems

/-- **Theorem A**: Let $S \subset \mathbb{R}_+^n$ be convex with $0 \in S$
(generalizing by omitting the unused compactness hypothesis on $S$), and assume that
$\mathbb{R}_+ S$ is a rational polyhedral cone.
1. If $K \subset \mathbb{C}^n$ is compact and $S$-convex, then every function holomorphic in an
   open neighbourhood of $K$ can be approximated uniformly on $K$ by elements of $\mathcal{P}^S$.
2. A compact set $K$ is $S$-convex if and only if $K \subset U_S$ and the image of $K$ under a
   monomial map defined by generators of $\mathcal{P}^S$ is polynomially convex. -/
theorem thmA {n : ℕ} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    (hrat : IsRationalPolyhedralCone (coneOfSet S))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    (IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K →
      ∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) ∧
    (∀ {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)},
      polySet S =
          (Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)) :
            Set (MvPolynomial (Fin n) ℂ)) →
        (IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K ↔
          K ⊆ goodLocusCone (coneOfSet S) (ConvexCone.subset_hull hS0) ∧
            TauCeti.IsPolynomiallyConvex (monomialMap g '' K))) := by
  have hΓ := isExponentCone_coneOfSet hS0 hSpos
  have hres := rational_polyhedral_oka_weil_poly hΓ hrat hK
  have hpoly : polySet S =
      (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0) :
        Set (MvPolynomial (Fin n) ℂ)) :=
    polySet_eq_polyCone hSconv hS0
  refine ⟨fun hconv Ω f hΩ hKΩ hf ε hε ↦ ?_, fun hg ↦ hres.1 (SetLike.coe_injective ?_)⟩
  · obtain ⟨p, hp, hp_app⟩ := hres.2 hconv Ω f hΩ hKΩ hf ε hε
    exact ⟨p, hpoly ▸ SetLike.mem_coe.mpr hp, hp_app⟩
  · exact hpoly.symm.trans hg

private lemma hasOkaWeilProperty_iff_polySet_approx {n : ℕ} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) {K : Set (Fin n → ℂ)} :
    HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K ↔
      (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) := by
  have hpoly := polySet_eq_polyCone hSconv hS0
  constructor
  · intro how Ω f hΩ hKΩ hf ε hε
    obtain ⟨p, hp, hp_app⟩ := how Ω f hΩ hKΩ hf ε hε
    exact ⟨p, hpoly ▸ SetLike.mem_coe.mpr hp, hp_app⟩
  · intro happ Ω f hΩ hKΩ hf ε hε
    obtain ⟨p, hp, hp_app⟩ := happ Ω f hΩ hKΩ hf ε hε
    exact ⟨p, SetLike.mem_coe.mp (hpoly ▸ hp), hp_app⟩

/-- **Theorem B**: Let $S \subset \mathbb{R}_+^n$ be convex with $0 \in S$
(generalizing by omitting the unused compactness hypothesis on $S$), and let
$K \subset \mathbb{C}^n$ be a nonempty compact $S$-convex set. The following conditions are
equivalent:
(i) every function holomorphic in an open neighbourhood of $K$ is a uniform limit on $K$ of
    elements of $\mathcal{P}^S$;
(ii) there is a finitely generated monomial subring $\mathcal{B} \subset \mathcal{P}^S$ such that
     $\widehat{K}^{\mathcal{B}}$ is compact;
(iii) there exist $\beta^1, \dots, \beta^r \in G_S$ and $q_1, \dots, q_r \in \mathcal{P}^S$ with
      $\|1 - \sum_{k=1}^r z^{\beta^k} q_k\|_K < 1$;
(iv) $K$ is contained in a bounded sparse polyhedron. -/
theorem thmB {n : ℕ} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    List.TFAE [
      (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε),
      (∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B ∧ (B : Set (MvPolynomial (Fin n) ℂ)) ⊆ polySet S ∧
          IsCompact (algHull B K)),
      (∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone (coneOfSet S) (ConvexCone.subset_hull hS0)) ∧
        (∀ k, q k ∈ polySet S) ∧
        ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1),
      (∃ D : Set (Fin n → ℂ),
        K ⊆ D ∧ IsSparsePolyhedronAround (coneOfSet S) (ConvexCone.subset_hull hS0) K D ∧
          Bornology.IsBounded D)
    ] := by
  have hΓ := isExponentCone_coneOfSet hS0 hSpos
  have hpoly := polySet_eq_polyCone hSconv hS0
  have h12 :
      (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) ↔
      (∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B ∧ (B : Set (MvPolynomial (Fin n) ℂ)) ⊆ polySet S ∧
          IsCompact (algHull B K)) := by
    rw [← hasOkaWeilProperty_iff_polySet_approx hSconv hS0,
      hasOkaWeilProperty_iff_exists_fg_compact_algHull hΓ hne hK hKconv]
    constructor
    · rintro ⟨B, hfg, hle, hcpt⟩
      exact ⟨B, hfg, hpoly ▸ SetLike.coe_subset_coe.mpr hle, hcpt⟩
    · rintro ⟨B, hfg, hsub, hcpt⟩
      exact ⟨B, hfg, SetLike.coe_subset_coe.mp (hpoly ▸ hsub), hcpt⟩
  have h13 :
      (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) ↔
      (∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
        (∀ k, β k ∈ goodExponentsCone (coneOfSet S) (ConvexCone.subset_hull hS0)) ∧
        (∀ k, q k ∈ polySet S) ∧
        ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1) := by
    rw [← hasOkaWeilProperty_iff_polySet_approx hSconv hS0,
      hasOkaWeilProperty_iff_exists_corona_certificate hΓ hne hK hKconv]
    constructor
    · rintro ⟨r, β, q, hβ, hq, hcert⟩
      exact ⟨r, β, q, hβ, fun k ↦ hpoly ▸ SetLike.mem_coe.mpr (hq k), hcert⟩
    · rintro ⟨r, β, q, hβ, hq, hcert⟩
      exact ⟨r, β, q, hβ, fun k ↦ SetLike.mem_coe.mp (hpoly ▸ hq k), hcert⟩
  have h14 :
      (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) ↔
      (∃ D : Set (Fin n → ℂ),
        K ⊆ D ∧ IsSparsePolyhedronAround (coneOfSet S) (ConvexCone.subset_hull hS0) K D ∧
          Bornology.IsBounded D) := by
    rw [← hasOkaWeilProperty_iff_polySet_approx hSconv hS0,
      hasOkaWeilProperty_iff_exists_bounded_sparsePolyhedron hΓ hne hK hKconv]
    constructor
    · rintro ⟨D, hD, hD_bdd⟩
      have ⟨N, p, c, _, _, hK_lt, hD_eq⟩ := hD
      exact ⟨D, fun z hz ↦ hD_eq.symm ▸ fun j ↦ hK_lt j z hz, hD, hD_bdd⟩
    · rintro ⟨D, _, hD, hD_bdd⟩
      exact ⟨D, hD, hD_bdd⟩
  tfae_have 1 → 2 := h12.mp
  tfae_have 2 → 1 := h12.mpr
  tfae_have 1 → 3 := h13.mp
  tfae_have 3 → 1 := h13.mpr
  tfae_have 1 → 4 := h14.mp
  tfae_have 4 → 1 := h14.mpr
  tfae_finish

/-- **Theorem C**: Let $S \subset \mathbb{R}_+^n$ be compact and convex with
$0 \in S$, and let $K \subset \mathbb{C}^n$ be compact and $S$-convex. Assuming
`SigurdardottirTorusOkaWeilProp`, all four conditions of Theorem B (and hence the Oka--Weil
approximation theorem) hold on $K$ whenever (a) $n = 2$, (b) $K \subset (\mathbb{C}^*)^n$, or
(c) there is a nonempty proper subset $I \subset \{1, \dots, n\}$ satisfying `(A1)` and `(A2)`.
-/
theorem thmC {n : ℕ} (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K)
    (hcase : n = 2 ∨
      (∀ z ∈ K, ∀ i : Fin n, z i ≠ 0) ∨
      (∃ I : Set (Fin n), I.Nonempty ∧ I ≠ Set.univ ∧
        HasAnchorConditionA1 (coneOfSet S) I ∧
        HasAnchorConditionA2 (coneOfSet S) (ConvexCone.subset_hull hS0) I)) :
    (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
      IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
        ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε) ∧
    (∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B ∧ (B : Set (MvPolynomial (Fin n) ℂ)) ⊆ polySet S ∧
        IsCompact (algHull B K)) ∧
    (∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
      (∀ k, β k ∈ goodExponentsCone (coneOfSet S) (ConvexCone.subset_hull hS0)) ∧
      (∀ k, q k ∈ polySet S) ∧
      ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1) ∧
    (∃ D : Set (Fin n → ℂ),
      K ⊆ D ∧ IsSparsePolyhedronAround (coneOfSet S) (ConvexCone.subset_hull hS0) K D ∧
        Bornology.IsBounded D) := by
  have hΓ := isExponentCone_coneOfSet hS0 hSpos
  have hpoly := polySet_eq_polyCone hSconv hS0
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨fun _ _ _ _ _ _ _ ↦
        ⟨0, hpoly ▸ SetLike.mem_coe.mpr (polyCone _ _).zero_mem, fun _ hz ↦ False.elim hz⟩,
      ⟨⊥, ⟨0, Fin.elim0, by simp⟩, fun _ hx ↦ hpoly ▸ SetLike.mem_coe.mpr
        ((bot_le : (⊥ : Subalgebra _ _) ≤ polyCone _ _) hx), isCompact_algHull_empty _⟩,
      ⟨0, Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun _ hz ↦ False.elim hz⟩,
      ⟨∅, Subset.rfl, ⟨1, fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ (polyCone _ _).one_mem,
        fun _ ↦ by norm_num, fun _ _ hw ↦ False.elim hw, ?_⟩, Bornology.isBounded_empty⟩⟩
    ext z
    simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, map_one, norm_one, false_iff,
      not_forall, not_lt]
    exact ⟨0, by norm_num⟩
  · have hstage : ∃ B₀ ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
        IsFGMonomialAlgebra B₀ ∧ IsCompact (algHull B₀ K) := by
      rcases hcase with rfl | htorus | ⟨I, _, hIuniv, hA1, hA2⟩
      · exact dimtwo_finite_stage hSig hScmp hSconv hS0 hSpos hK hKconv
      · have hint := nonempty_interior_of_isAlgConvex hΓ hKne hK hKconv
        exact (torus_corona_certificate_and_finite_stage hSig hScmp hSconv hS0 hSpos hint
          hK htorus hKconv).2
      · exact anchor_theorem_part_b hΓ hIuniv hA1 hA2 hK hKconv
    obtain ⟨B₀, hB₀_le, hB₀_fg, hB₀_cpt⟩ := hstage
    have h2 : ∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
        IsFGMonomialAlgebra B ∧ (B : Set (MvPolynomial (Fin n) ℂ)) ⊆ polySet S ∧
          IsCompact (algHull B K) :=
      ⟨B₀, hB₀_fg, hpoly ▸ SetLike.coe_subset_coe.mpr hB₀_le, hB₀_cpt⟩
    have htfae := thmB hSconv hS0 hSpos hKne hK hKconv
    exact ⟨(htfae.out 2 1).mp h2, h2, (htfae.out 2 3).mp h2, (htfae.out 2 4).mp h2⟩

/-- **Theorem C (`\label{thmC}`, coordinate subspace clause)**: For arbitrary $n$ and compact
convex $S \subset \mathbb{R}_+^n$ with $0 \in S$, assuming `SigurdardottirTorusOkaWeilProp`, the
Oka--Weil property for $\mathcal{P}^S$ holds on every compact $S$-convex subset $K$ contained in
a coordinate subspace $\mathbb{C}^J$ of dimension $|J| \le 2$. -/
theorem thmC_coordSubspace {n : ℕ} (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {J : Finset (Fin n)} (hJcard : J.card ≤ 2)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKface : K ⊆ {z : Fin n → ℂ | ∀ i ∉ J, z i = 0})
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K ∧
      ∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
        IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
          ∀ ε : ℝ, 0 < ε → ∃ p ∈ polySet S, ∀ z ∈ K, ‖eval z p - f z‖ < ε := by
  have how :=
    (face_restriction_convex_and_okaWeil hScmp hSconv hS0 hSpos hK hKface hKconv).2.2 hSig hJcard
  exact ⟨how, (hasOkaWeilProperty_iff_polySet_approx hSconv hS0).mp how⟩

/-- **Theorem D (`\label{thmD}`, Sparse Oka--Stolzenberg Criterion)**: Let
$S \subset \mathbb{R}_+^n$ be convex with $0 \in S$ (generalizing by omitting the unused
compactness hypothesis on $S$), and let $K \subset \mathbb{C}^n$ be compact such that
$\widehat{K}^{\mathcal{B}}$ is compact for some finitely generated monomial subalgebra
$\mathcal{B} \subset \mathcal{P}^S$. Then $z \notin \widehat{K}^S$ if and only if there exist
$m \in \mathbb{N}$ and a continuous family $(p_t)_{t \ge 0}$ in $\mathcal{P}^S_m$ such that
$p_0(z) = 0$, $p_t$ never vanishes on $K$ for $t \ge 0$, and the hypersurfaces $\{p_t = 0\}$
leave every compact subset of $\mathbb{C}^n$ as $t \to \infty$. -/
theorem thmD {n : ℕ} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hB₀ : ∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B ∧ (B : Set (MvPolynomial (Fin n) ℂ)) ⊆ polySet S ∧
        IsCompact (algHull B K))
    (z : Fin n → ℂ) :
    z ∉ algHull (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K ↔
      ∃ (m : ℕ) (p : ℝ → MvPolynomial (Fin n) ℂ),
        (∀ t ≥ 0, p t ∈ polyConeDegree S m) ∧
        IsContinuousPolyFamily p ∧
        eval z (p 0) = 0 ∧
        (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
        IsEscapingHypersurfaceFamily p := by
  have hΓ := isExponentCone_coneOfSet hS0 hSpos
  have hpoly := polySet_eq_polyCone hSconv hS0
  have hB₀' : ∃ B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B ∧ B ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0) ∧
        IsCompact (algHull B K) := by
    obtain ⟨B, hfg, hsub, hcpt⟩ := hB₀
    exact ⟨B, hfg, SetLike.coe_subset_coe.mp (hpoly ▸ hsub), hcpt⟩
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p₀, _, _, hm_ex, hp_cont, hp0, hpK, hpesc⟩ :=
      notMem_algHull_implies_escaping_polyFamily hΓ hz
    obtain ⟨m, hm⟩ := hm_ex rfl hSconv hS0
    exact ⟨m, fun t ↦ p₀ - C ((1 + t : ℝ) : ℂ), hm, hp_cont, hp0, hpK, hpesc⟩
  · rintro ⟨m, p, hp_deg, hp_cont, hp0, hpK, hpesc⟩
    have hp_cone : ∀ t ≥ 0, p t ∈ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0) := by
      intro t ht
      have hmem : p t ∈ polySet S := Set.mem_iUnion.mpr ⟨m, hp_deg t ht⟩
      exact SetLike.mem_coe.mp (hpoly ▸ hmem)
    exact (sparse_oka_stolzenberg hΓ hK hB₀' z).mpr
      ⟨p, hp_cone, hp_cont, hp0, hpK, hpesc⟩

/-- **Theorem D (`\label{thmD}`, rational polyhedral specialization)**: For a compact $S$-convex
set $K \subset \mathbb{C}^n$ when $\mathbb{R}_+ S$ is rational polyhedral (proved under standard
Lean axioms, without requiring compactness of $S$). -/
theorem thmD_rationalPolyhedral {n : ℕ} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    (hrat : IsRationalPolyhedralCone (coneOfSet S))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K)
    (z : Fin n → ℂ) :
    z ∉ algHull (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K ↔
      ∃ (m : ℕ) (p : ℝ → MvPolynomial (Fin n) ℂ),
        (∀ t ≥ 0, p t ∈ polyConeDegree S m) ∧
        IsContinuousPolyFamily p ∧
        eval z (p 0) = 0 ∧
        (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
        IsEscapingHypersurfaceFamily p := by
  have hΓ := isExponentCone_coneOfSet hS0 hSpos
  have hfg := fg_polyCone_of_isRationalPolyhedralCone hΓ hrat
  have hpoly := polySet_eq_polyCone hSconv hS0
  refine thmD hSconv hS0 hSpos hK ?_ z
  exact ⟨polyCone (coneOfSet S) (ConvexCone.subset_hull hS0), hfg, hpoly ▸ Subset.rfl,
    by rw [hKconv]; exact hK⟩

/-- **Theorem D (`\label{thmD}`, two-dimensional specialization)**: Assuming
`SigurdardottirTorusOkaWeilProp`, the sparse Oka--Stolzenberg criterion holds for every compact
$S$-convex set $K \subset \mathbb{C}^2$ whenever $S \subset \mathbb{R}_+^2$ is compact convex
with $0 \in S$. -/
theorem thmD_dim_two (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin 2 → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin 2 → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant 2)
    {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K)
    (z : Fin 2 → ℂ) :
    z ∉ algHull (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K ↔
      ∃ (m : ℕ) (p : ℝ → MvPolynomial (Fin 2) ℂ),
        (∀ t ≥ 0, p t ∈ polyConeDegree S m) ∧
        IsContinuousPolyFamily p ∧
        eval z (p 0) = 0 ∧
        (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
        IsEscapingHypersurfaceFamily p := by
  have hpoly := polySet_eq_polyCone hSconv hS0
  obtain ⟨B₀, hB₀_le, hB₀_fg, hB₀_cpt⟩ :=
    dimtwo_finite_stage hSig hScmp hSconv hS0 hSpos hK hKconv
  exact thmD hSconv hS0 hSpos hK
    ⟨B₀, hB₀_fg, hpoly ▸ SetLike.coe_subset_coe.mpr hB₀_le, hB₀_cpt⟩ z

end MainTheorems

end Papers.arxiv_2610_21181
