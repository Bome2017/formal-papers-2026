module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Shivaramakrishna Pragada,
   "Energy and independence number", arXiv:2607.19817, https://arxiv.org/abs/2607.19817.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Combinatorics.FractionalColoring.Duality
import PaperLib.LinearAlgebra.Matrix.SpectralPart
import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Gallai's Identity, Inertia Bounds, and the Projective Rank Hierarchy

This module formalizes the structural graph-parameter identities and spectral/semidefinite
relaxation hierarchies from the introduction of Hitesh Kumar and Shivaramakrishna Pragada,
*Energy and independence number* (`arXiv:2607.19817`), under standard Lean axioms:

1. **Gallai's identity** ($\alpha(G) + \tau(G) = n$): derived from
   `SimpleGraph.indepNum_add_vertexCoverNum` (`PaperLib.Combinatorics.SuperDomination.Gallai`),
   giving `indepNum_le_card` and `vertexCoverNum_toNat_eq_card_sub_indepNum`.
2. **Adjacency inertia counts and Cvetković's inertia bound**: equivalence between the Hermitian
   positive/negative inertia indices $n^+(G), n^-(G)$ of $A(G)$ and eigenvalue counts of the
   nonincreasing real adjacency spectrum $\lambda_1(G) \ge \cdots \ge \lambda_n(G)$, together with
   $\alpha(G) \le \min\{n - n^+(G),\, n - n^-(G)\}$ (via `SimpleGraph.indepNum_le_min_inertia`)
   and $\max\{n^+(G),\, n^-(G)\} \le n - \alpha(G)$.
3. **Mančinska–Roberson projective rank $\xi_f$ and the full sandwich hierarchy**:
   $$\alpha(G) \le \vartheta^-(G) \le \vartheta(G) \le \xi_f(\overline{G})
     \le \chi_f(\overline{G})$$
   unconditionally for every finite simple graph $G$, connecting the independence number,
   Schrijver's $\vartheta^-(G)$, Lovász's $\vartheta(G)$, the projective rank
   $\xi_f(\overline{G})$, and the fractional chromatic number $\chi_f(\overline{G})$.

## Main declarations

* Gallai's identity corollaries:
  `indepNum_le_card`, `vertexCoverNum_toNat_eq_card_sub_indepNum`.
* Adjacency inertia and Cvetković's bound:
  `posInertia_adjMatrix_eq_card_pos_adjEigenvalues`,
  `negInertia_adjMatrix_eq_card_neg_adjEigenvalues`,
  `indepNum_le_min_card_sub_inertia`, `max_inertia_le_card_sub_indepNum`.
* Projective representations and projective rank $\xi_f$:
  `HasProjectiveRep`, `hasProjectiveRep_def`, `hasProjectiveRep_iff`,
  `projectiveRankSet`, `projectiveRankSet_def`, `mem_projectiveRankSet_iff`,
  `projectiveRank`, `projectiveRank_def`, `bddBelow_projectiveRankSet`,
  `hasProjectiveRep_of_multiColorable`, `hasProjectiveRep_card_one`,
  `projectiveRankSet_nonempty`, `projectiveRank_nonneg`,
  `projectiveRank_le_of_hasProjectiveRep`, `le_projectiveRank_iff`,
  `projectiveRank_of_isEmpty`, `HasProjectiveRep.mono`, `HasProjectiveRep.of_iso`,
  `projectiveRank_mono`, `projectiveRank_congr`, `projectiveRank_le_card`.
* Full sandwich hierarchy and canonical evaluations:
  `lovaszTheta_le_projectiveRank_compl`, `lovaszTheta_compl_le_projectiveRank`,
  `projectiveRank_le_fractionalChromaticNumber`, `indepNum_le_schrijverTheta_all`,
  `schrijverTheta_le_lovaszTheta_all`, `theta_projectiveRank_fractionalChromatic_chain`,
  `clique_projectiveRank_fractionalChromatic_chain`, `one_le_projectiveRank`,
  `hasProjectiveRep_bot_one_one`, `projectiveRank_bot`, `projectiveRank_top`.

## Source correspondence

Corresponds to Section 1 of `energy_independence.tex`:
* Line 99 ($\alpha(G) + \tau(G) = n$, linking Conjecture 1.1 and equation `(1.1)`):
  `SimpleGraph.indepNum_add_vertexCoverNum_enat`, `SimpleGraph.indepNum_add_vertexCoverNum`,
  `indepNum_le_card`, `vertexCoverNum_toNat_eq_card_sub_indepNum`.
* Lines 123–126 (Cvetković's inertia bound $\alpha(G) \le \min\{n - n^+(G),\, n - n^-(G)\}$):
  `posInertia_adjMatrix_eq_card_pos_adjEigenvalues`,
  `negInertia_adjMatrix_eq_card_neg_adjEigenvalues`,
  `indepNum_le_min_card_sub_inertia`, `max_inertia_le_card_sub_indepNum`.
* Lines 130–132 ($\alpha(G) \le \vartheta^-(G) \le \vartheta(G) \le \xi_f(\overline{G}) \le
  \chi_f(\overline{G})$):
  `HasProjectiveRep`, `projectiveRankSet`, `projectiveRank`,
  `lovaszTheta_le_projectiveRank_compl`, `projectiveRank_le_fractionalChromaticNumber`,
  `indepNum_le_schrijverTheta_all`, `schrijverTheta_le_lovaszTheta_all`,
  `theta_projectiveRank_fractionalChromatic_chain`,
  `clique_projectiveRank_fractionalChromatic_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19817

open scoped Finset

/-! ### 1. Gallai's Identity -/

/-- The independence number of any finite simple graph `G` on `V` is at most `Fintype.card V`. -/
theorem indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  have h := G.indepNum_add_vertexCoverNum
  omega

/-- Natural-number vertex cover formula from Gallai's identity:
`G.vertexCoverNum.toNat = Fintype.card V - G.indepNum`. -/
theorem vertexCoverNum_toNat_eq_card_sub_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat = Fintype.card V - G.indepNum := by
  have h := G.indepNum_add_vertexCoverNum
  omega

/-! ### 2. Adjacency Inertia and Cvetković's Inertia Bound -/

/-- The positive inertia index `posInertia` of `G.adjMatrix ℝ` equals the number of strictly
positive entries of the ordered adjacency spectrum `G.adjEigenvalues`. -/
theorem posInertia_adjMatrix_eq_card_pos_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.isHermitian_adjMatrix_real.posInertia =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < G.adjEigenvalues i).card := by
  rw [G.isHermitian_adjMatrix_real.posInertia_def,
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 < x),
    ← G.adjEigenvalues_def]

/-- The negative inertia index `negInertia` of `G.adjMatrix ℝ` equals the number of strictly
negative entries of the ordered adjacency spectrum `G.adjEigenvalues`. -/
theorem negInertia_adjMatrix_eq_card_neg_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.isHermitian_adjMatrix_real.negInertia =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i < 0).card := by
  rw [G.isHermitian_adjMatrix_real.negInertia_def,
    G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x < 0),
    ← G.adjEigenvalues_def]

private lemma card_eq_zero_add_card_pos_eq_card_sub_negInertia {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    #{i : V | hA.eigenvalues i = 0} + #{i : V | 0 < hA.eigenvalues i} =
      Fintype.card V - hA.negInertia := by
  have hdisj :
      Disjoint (Finset.univ.filter fun i : V ↦ hA.eigenvalues i = 0)
        (Finset.univ.filter fun i : V ↦ 0 < hA.eigenvalues i) :=
    Finset.disjoint_filter.mpr fun _ _ h0 hpos ↦ hpos.ne' h0
  have hunion :
      (Finset.univ.filter fun i : V ↦ hA.eigenvalues i = 0) ∪
          (Finset.univ.filter fun i : V ↦ 0 < hA.eigenvalues i) =
        Finset.univ.filter fun i : V ↦ ¬ hA.eigenvalues i < 0 := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ h0.symm.le) le_of_lt, fun h ↦ h.eq_or_lt.imp Eq.symm id⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun i : V ↦ hA.eigenvalues i < 0)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← hA.negInertia_def] at hpart
  omega

private lemma card_eq_zero_add_card_neg_eq_card_sub_posInertia {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    #{i : V | hA.eigenvalues i = 0} + #{i : V | hA.eigenvalues i < 0} =
      Fintype.card V - hA.posInertia := by
  have hdisj :
      Disjoint (Finset.univ.filter fun i : V ↦ hA.eigenvalues i = 0)
        (Finset.univ.filter fun i : V ↦ hA.eigenvalues i < 0) :=
    Finset.disjoint_filter.mpr fun _ _ h0 hneg ↦ hneg.ne h0
  have hunion :
      (Finset.univ.filter fun i : V ↦ hA.eigenvalues i = 0) ∪
          (Finset.univ.filter fun i : V ↦ hA.eigenvalues i < 0) =
        Finset.univ.filter fun i : V ↦ ¬ 0 < hA.eigenvalues i := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h ↦ h.elim le_of_eq le_of_lt, fun h ↦ h.lt_or_eq.symm⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun i : V ↦ 0 < hA.eigenvalues i)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← hA.posInertia_def] at hpart
  omega

/-- **Cvetković's adjacency inertia bound**: for every finite simple graph `G`, the independence
number satisfies `G.indepNum ≤ min (|V| - n⁺(G)) (|V| - n⁻(G))`. -/
theorem indepNum_le_min_card_sub_inertia {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepNum ≤
      min (Fintype.card V - G.isHermitian_adjMatrix_real.posInertia)
        (Fintype.card V - G.isHermitian_adjMatrix_real.negInertia) := by
  classical
  have hsymm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  have hdiag : ∀ u : V, (G.adjMatrix ℝ) u u = 0 := fun u ↦ by simp
  have hoff : ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.adjMatrix ℝ) u v = 0 :=
    fun u v _ h ↦ by simp [h]
  have hmin := G.indepNum_le_min_inertia (G.adjMatrix ℝ) hsymm hdiag hoff
  have heq : hsymm.isHermitian = G.isHermitian_adjMatrix_real := Subsingleton.elim _ _
  rw [heq, card_eq_zero_add_card_pos_eq_card_sub_negInertia,
    card_eq_zero_add_card_neg_eq_card_sub_posInertia, min_comm] at hmin
  exact hmin

/-- Equivalent form of Cvetković's inertia bound bounding the maximum of positive and negative
inertia indices by `Fintype.card V - G.indepNum`. -/
theorem max_inertia_le_card_sub_indepNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    max G.isHermitian_adjMatrix_real.posInertia G.isHermitian_adjMatrix_real.negInertia ≤
      Fintype.card V - G.indepNum := by
  have hmin := indepNum_le_min_card_sub_inertia G
  have hsum := G.isHermitian_adjMatrix_real.posInertia_add_negInertia_add_nullity
  have h1 := (le_min_iff.mp hmin).1
  have h2 := (le_min_iff.mp hmin).2
  exact max_le (by omega) (by omega)

/-! ### 3. Projective Representations and Projective Rank $\xi_f$ -/

/-- A `(d, r)`-projective representation of a simple graph `G` (Mančinska–Roberson): `1 ≤ r` and an
assignment of rank-`r` orthogonal projection matrices `E v : Matrix (Fin d) (Fin d) ℂ` to vertices
such that adjacent vertices receive orthogonal projections (`E u * E v = 0`). -/
def HasProjectiveRep {V : Type*} (G : SimpleGraph V) (d r : ℕ) : Prop :=
  1 ≤ r ∧ ∃ E : V → Matrix (Fin d) (Fin d) ℂ,
    (∀ v : V, IsStarProjection (E v)) ∧
    (∀ v : V, (E v).rank = r) ∧
    (∀ u v : V, G.Adj u v → E u * E v = 0)

/-- Definitional unfolding of `HasProjectiveRep`. -/
theorem hasProjectiveRep_def {V : Type*} (G : SimpleGraph V) (d r : ℕ) :
    HasProjectiveRep G d r =
      (1 ≤ r ∧ ∃ E : V → Matrix (Fin d) (Fin d) ℂ,
        (∀ v : V, IsStarProjection (E v)) ∧
        (∀ v : V, (E v).rank = r) ∧
        (∀ u v : V, G.Adj u v → E u * E v = 0)) := by
  rfl

/-- Logical characterization of `HasProjectiveRep`. -/
@[simp, grind =]
theorem hasProjectiveRep_iff {V : Type*} {G : SimpleGraph V} {d r : ℕ} :
    HasProjectiveRep G d r ↔
      1 ≤ r ∧ ∃ E : V → Matrix (Fin d) (Fin d) ℂ,
        (∀ v : V, IsStarProjection (E v)) ∧
        (∀ v : V, (E v).rank = r) ∧
        (∀ u v : V, G.Adj u v → E u * E v = 0) := by
  rw [hasProjectiveRep_def]

/-- The set of dimension-to-rank ratios `(d : ℝ) / (r : ℝ)` realized by projective representations
of `G`. -/
def projectiveRankSet {V : Type*} (G : SimpleGraph V) : Set ℝ :=
  {x : ℝ | ∃ d r : ℕ, HasProjectiveRep G d r ∧ x = (d : ℝ) / (r : ℝ)}

/-- Definitional unfolding of `projectiveRankSet`. -/
theorem projectiveRankSet_def {V : Type*} (G : SimpleGraph V) :
    projectiveRankSet G = {x : ℝ | ∃ d r : ℕ, HasProjectiveRep G d r ∧ x = (d : ℝ) / (r : ℝ)} := by
  rfl

/-- Membership characterization of `projectiveRankSet`. -/
@[simp, grind =]
theorem mem_projectiveRankSet_iff {V : Type*} {G : SimpleGraph V} {x : ℝ} :
    x ∈ projectiveRankSet G ↔ ∃ d r : ℕ, HasProjectiveRep G d r ∧ x = (d : ℝ) / (r : ℝ) := by
  rw [projectiveRankSet_def]; exact Iff.rfl

/-- The **projective rank** $\xi_f(G)$ of a simple graph `G`, defined as the infimum of
`(d : ℝ) / (r : ℝ)` over all `(d, r)`-projective representations of `G`. -/
noncomputable def projectiveRank {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf (projectiveRankSet G)

/-- Definitional unfolding of `projectiveRank`. -/
theorem projectiveRank_def {V : Type*} (G : SimpleGraph V) :
    projectiveRank G = sInf (projectiveRankSet G) := by
  rfl

/-- `projectiveRankSet G` is bounded below by `0`. -/
theorem bddBelow_projectiveRankSet {V : Type*} (G : SimpleGraph V) :
    BddBelow (projectiveRankSet G) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨d, r, _, rfl⟩
  positivity

private lemma isStarProjection_diagonal_indicator {d : ℕ} (s : Finset (Fin d)) :
    IsStarProjection (Matrix.diagonal fun i : Fin d ↦ if i ∈ s then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; by_cases his : i ∈ s <;> simp [his]
  · change star (Matrix.diagonal _) = Matrix.diagonal _
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; funext i; by_cases his : i ∈ s <;> simp [his]

private lemma rank_diagonal_indicator {d : ℕ} (s : Finset (Fin d)) :
    (Matrix.diagonal fun i : Fin d ↦ if i ∈ s then (1 : ℂ) else 0).rank = s.card := by
  let P : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i : Fin d ↦ if i ∈ s then (1 : ℂ) else 0
  have htr := Matrix.isStarProjection_trace_eq_rank (isStarProjection_diagonal_indicator s)
  have htr_eq : P.trace = (s.card : ℂ) := by
    simp only [P, Matrix.trace_diagonal, Finset.sum_boole]
    rw [show (Finset.univ.filter fun i : Fin d ↦ i ∈ s) = s by ext i; simp]
  exact Nat.cast_injective (R := ℂ) (htr.symm.trans htr_eq)

private lemma mul_diagonal_indicator_eq_zero_of_disjoint {d : ℕ} {s t : Finset (Fin d)}
    (h : Disjoint s t) :
    (Matrix.diagonal fun i : Fin d ↦ if i ∈ s then (1 : ℂ) else 0) *
      (Matrix.diagonal fun i : Fin d ↦ if i ∈ t then (1 : ℂ) else 0) = 0 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases his : i ∈ s
    · simp [Finset.disjoint_left.mp h his]
    · simp [his]
  · simp [hij]

/-- Every `(d, r)`-multi-colorable simple graph with `1 ≤ r` admits a `(d, r)`-projective
representation by diagonal `{0, 1}` projection matrices. -/
theorem hasProjectiveRep_of_multiColorable {V : Type*} {H : SimpleGraph V} {d r : ℕ}
    (hr : 1 ≤ r) (hc : H.MultiColorable d r) : HasProjectiveRep H d r := by
  obtain ⟨C⟩ := SimpleGraph.multiColorable_iff.mp hc
  refine ⟨hr, fun v ↦ Matrix.diagonal fun i : Fin d ↦ if i ∈ C v then (1 : ℂ) else 0,
    fun v ↦ isStarProjection_diagonal_indicator (C v),
    fun v ↦ (rank_diagonal_indicator (C v)).trans (C.card_apply v),
    fun u v hadj ↦ mul_diagonal_indicator_eq_zero_of_disjoint (C.disjoint hadj)⟩

/-- Every finite simple graph `G` on `V` admits a `(Fintype.card V, 1)`-projective representation
via standard basis rank-`1` projections. -/
theorem hasProjectiveRep_card_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasProjectiveRep G (Fintype.card V) 1 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine hasProjectiveRep_of_multiColorable le_rfl (SimpleGraph.multiColorable_iff.mpr ⟨{
    colorSet := fun v ↦ {e v}
    card_colorSet := fun v ↦ Finset.card_singleton (e v)
    disjoint_of_adj := fun hadj ↦
      Finset.disjoint_singleton.mpr (e.injective.ne (G.ne_of_adj hadj)) }⟩)

/-- For any finite simple graph `G`, `projectiveRankSet G` is nonempty. -/
theorem projectiveRankSet_nonempty {V : Type*} [Finite V] (G : SimpleGraph V) :
    (projectiveRankSet G).Nonempty := by
  let _ := Fintype.ofFinite V
  exact ⟨(Fintype.card V : ℝ) / ((1 : ℕ) : ℝ), Fintype.card V, 1, hasProjectiveRep_card_one G, rfl⟩

/-- Any `(d, r)`-projective representation of `G` yields the upper bound
`projectiveRank G ≤ (d : ℝ) / (r : ℝ)`. -/
theorem projectiveRank_le_of_hasProjectiveRep {V : Type*} {G : SimpleGraph V} {d r : ℕ}
    (h : HasProjectiveRep G d r) : projectiveRank G ≤ (d : ℝ) / (r : ℝ) :=
  csInf_le (bddBelow_projectiveRankSet G) ⟨d, r, h, rfl⟩

/-- Greatest-lower-bound characterization of `projectiveRank` on finite vertex types. -/
theorem le_projectiveRank_iff {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℝ} :
    c ≤ projectiveRank G ↔ ∀ d r : ℕ, HasProjectiveRep G d r → c ≤ (d : ℝ) / (r : ℝ) := by
  rw [projectiveRank_def,
    le_csInf_iff (bddBelow_projectiveRankSet G) (projectiveRankSet_nonempty G)]
  exact ⟨fun h d r hrep ↦ h _ ⟨d, r, hrep, rfl⟩, fun h _ ⟨d, r, hrep, hx⟩ ↦ hx ▸ h d r hrep⟩

/-- For every simple graph `G`, `0 ≤ projectiveRank G`. -/
theorem projectiveRank_nonneg {V : Type*} (G : SimpleGraph V) : 0 ≤ projectiveRank G :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hx⟩ ↦ hx ▸ by positivity

/-- On an empty vertex type, `projectiveRank G = 0`. -/
@[simp]
theorem projectiveRank_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    projectiveRank G = 0 := by
  let _ : Fintype V := Fintype.ofIsEmpty
  refine le_antisymm ?_ (projectiveRank_nonneg G)
  simpa [Fintype.card_eq_zero] using
    projectiveRank_le_of_hasProjectiveRep (hasProjectiveRep_card_one G)

/-- Every finite simple graph satisfies `projectiveRank G ≤ Fintype.card V`. -/
theorem projectiveRank_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    projectiveRank G ≤ Fintype.card V := by
  simpa using projectiveRank_le_of_hasProjectiveRep (hasProjectiveRep_card_one G)

/-- Subgraph monotonicity of projective representations: if `G ≤ H`, any `(d, r)`-projective
representation of `H` is also a `(d, r)`-projective representation of `G`. -/
theorem HasProjectiveRep.mono {V : Type*} {G H : SimpleGraph V} {d r : ℕ} (h : G ≤ H)
    (hrep : HasProjectiveRep H d r) : HasProjectiveRep G d r := by
  rcases hrep with ⟨hr, E, hproj, hrank, horth⟩
  exact ⟨hr, E, hproj, hrank, fun u v hadj ↦ horth u v (h hadj)⟩

/-- Pullback of a `(d, r)`-projective representation along a graph isomorphism `e : G ≃g H`. -/
theorem HasProjectiveRep.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d r : ℕ}
    (e : G ≃g H) (hrep : HasProjectiveRep H d r) : HasProjectiveRep G d r := by
  rcases hrep with ⟨hr, E, hproj, hrank, horth⟩
  exact ⟨hr, fun v ↦ E (e v), fun v ↦ hproj (e v), fun v ↦ hrank (e v),
    fun u v hadj ↦ horth (e u) (e v) (e.map_rel_iff.mpr hadj)⟩

/-- Subgraph monotonicity of `projectiveRank`: if `G ≤ H`, then
`projectiveRank G ≤ projectiveRank H`. -/
@[gcongr]
theorem projectiveRank_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    projectiveRank G ≤ projectiveRank H :=
  le_projectiveRank_iff.mpr fun _ _ hrep ↦ projectiveRank_le_of_hasProjectiveRep (hrep.mono h)

/-- Graph-isomorphism invariance of `projectiveRank`. -/
theorem projectiveRank_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    projectiveRank G = projectiveRank H := by
  rw [projectiveRank_def, projectiveRank_def]; congr 1; ext x
  exact ⟨fun ⟨d, r, h, hx⟩ ↦ ⟨d, r, h.of_iso e.symm, hx⟩,
    fun ⟨d, r, h, hx⟩ ↦ ⟨d, r, h.of_iso e, hx⟩⟩

/-! ### 4. Lovász $\vartheta$, Projective Rank, and Fractional Chromatic Sandwich Chain -/

private lemma re_trace_conjTranspose_mul_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ Complex.re (A.conjTranspose * A).trace := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_nonneg fun j _ ↦ by
    linarith [mul_self_nonneg (A j i).re, mul_self_nonneg (A j i).im]

private lemma lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  rw [G.lovaszTheta_def]
  have hempty : G.lovaszThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have htr := (SimpleGraph.mem_lovaszThetaSet_iff.mp hB).2.1; simp [Matrix.trace] at htr
  simp [hempty]

private lemma schrijverTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : G.schrijverTheta = 0 := by
  rw [G.schrijverTheta_def]
  have hempty : G.schrijverThetaSet = ∅ := Set.eq_empty_of_forall_notMem fun B hB ↦ by
    have htr := (SimpleGraph.mem_schrijverThetaSet_iff.mp hB).2.1; simp [Matrix.trace] at htr
  simp [hempty]

/-- **Lovász–Mančinska–Roberson inequality**: for every finite simple graph `G`,
`G.lovaszTheta ≤ projectiveRank Gᶜ`. -/
theorem lovaszTheta_le_projectiveRank_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.lovaszTheta ≤ projectiveRank Gᶜ := by
  by_cases hV : Nonempty V
  · classical
    have : Nonempty V := hV
    refine le_projectiveRank_iff.mpr fun d r hrep ↦ ?_
    rcases hasProjectiveRep_iff.mp hrep with ⟨hr, E, hproj, hrank, horth⟩
    obtain ⟨v₀⟩ := hV
    have hd_rank : r + (E v₀).nullity = d := by
      simpa [hrank v₀, Fintype.card_fin] using Matrix.rank_add_nullity (E v₀)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hE_tr : ∀ u : V, Complex.re (E u).trace = (r : ℝ) := fun u ↦ by
      simpa [hrank u] using Matrix.isStarProjection_re_trace_eq_rank (hproj u)
    let K : Matrix V V ℝ := Matrix.of fun u w ↦ (r : ℝ)⁻¹ * Complex.re (E u * E w).trace
    let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
    have hK_symm : K.IsSymm := Matrix.IsSymm.ext fun u w ↦ by
      simp only [K, Matrix.of_apply, Matrix.trace_mul_comm (E u) (E w)]
    have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
    have hDiff_herm : (((d : ℝ) / (r : ℝ)) • K - J).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr ((hK_symm.smul _).sub hJ_symm)
    have hDiff_psd : (((d : ℝ) / (r : ℝ)) • K - J).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDiff_herm fun z ↦ ?_
      let S : Matrix (Fin d) (Fin d) ℂ := ∑ u : V, z u • E u
      let s : ℝ := (r : ℝ) * ∑ u : V, z u
      have hS_herm : S.conjTranspose = S := by
        simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [(hproj u).isHermitian.eq]
      have hS_tr : Complex.re S.trace = s := by
        simp only [S, s, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re,
          smul_eq_mul, hE_tr]
        rw [← Finset.sum_mul, mul_comm]
      have hSS_tr : Complex.re (S * S).trace = (r : ℝ) * dotProduct z (Matrix.mulVec K z) := by
        have hmul : S * S = ∑ u : V, ∑ w : V, (z u * z w) • (E u * E w) := by
          simp only [S, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
            rw [mul_comm (z w) (z u)]
        rw [hmul]
        simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re,
          smul_eq_mul, K, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        field_simp [hr_pos.ne']
      let A : Matrix (Fin d) (Fin d) ℂ := (d : ℝ) • S - s • (1 : Matrix (Fin d) (Fin d) ℂ)
      have hA_herm : A.conjTranspose = A := by
        simp [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hS_herm]
      have hAA_nonneg : 0 ≤ Complex.re (A * A).trace := by
        have h0 := re_trace_conjTranspose_mul_self_nonneg A; rwa [hA_herm] at h0
      have hAA_expand :
          A * A = ((d : ℝ) * (d : ℝ)) • (S * S) - ((d : ℝ) * s) • S -
            (s * (d : ℝ)) • S + (s * s) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        simp only [A, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul]; abel
      have htr_one : Complex.re (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℝ) := by
        simp [Matrix.trace]
      have hAA_re : Complex.re (A * A).trace = (d : ℝ) * (r : ℝ) *
          ((d : ℝ) * dotProduct z (Matrix.mulVec K z) - (r : ℝ) * (∑ u : V, z u) ^ 2) := by
        rw [hAA_expand]
        simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Complex.add_re,
          Complex.sub_re, Complex.smul_re, smul_eq_mul, hSS_tr, hS_tr, htr_one, s]
        ring
      rw [hAA_re] at hAA_nonneg
      have hcore :
          0 ≤ (d : ℝ) * dotProduct z (Matrix.mulVec K z) - (r : ℝ) * (∑ u : V, z u) ^ 2 :=
        nonneg_of_mul_nonneg_right hAA_nonneg (mul_pos hd_pos hr_pos)
      have hJ_quad : dotProduct z (Matrix.mulVec J z) = (∑ u : V, z u) ^ 2 := by
        simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
      have hquad : dotProduct (star z) (Matrix.mulVec (((d : ℝ) / (r : ℝ)) • K - J) z) =
          ((d : ℝ) / (r : ℝ)) * dotProduct z (Matrix.mulVec K z) - (∑ u : V, z u) ^ 2 := by
        simp [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, hJ_quad]
      rw [hquad, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      linarith
    refine G.lovaszTheta_le_iff.mpr fun X hX ↦ ?_
    rcases SimpleGraph.mem_lovaszThetaSet_iff.mp hX with ⟨hX_psd, hX_tr, hX_adj⟩
    have htr_nonneg : 0 ≤ ((((d : ℝ) / (r : ℝ)) • K - J) * X).trace :=
      Matrix.trace_mul_nonneg_of_posSemidef hDiff_psd hX_psd
    have hKX_tr : (K * X).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hrow : ∀ u : V, (∑ w : V, K u w * X w u) = X u u := fun u ↦ by
        rw [Finset.sum_eq_single u]
        · have hKuu : K u u = 1 := by
            simp only [K, Matrix.of_apply, (hproj u).isIdempotentElem.eq, hE_tr u,
              inv_mul_cancel₀ hr_pos.ne']
          rw [hKuu, one_mul]
        · intro w _ hwu
          by_cases hadj : G.Adj w u
          · rw [hX_adj w u hadj, mul_zero]
          · have hcompl : Gᶜ.Adj u w := (G.compl_adj u w).mpr ⟨hwu.symm, fun huw ↦ hadj huw.symm⟩
            simp [K, horth u w hcompl]
        · exact fun hu ↦ False.elim (hu (Finset.mem_univ u))
      simp_rw [hrow]; exact hX_tr
    have hJX_tr : (J * X).trace = ∑ u : V, ∑ w : V, X u w := by
      simp only [J, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, one_mul]
      exact Finset.sum_comm
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hKX_tr, mul_one, hJX_tr, sub_nonneg] at htr_nonneg
    exact htr_nonneg
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [lovaszTheta_eq_zero_of_isEmpty G, projectiveRank_of_isEmpty Gᶜ]

/-- Dual form of the Lovász–Mančinska–Roberson inequality: `Gᶜ.lovaszTheta ≤ projectiveRank G`. -/
theorem lovaszTheta_compl_le_projectiveRank {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Gᶜ.lovaszTheta ≤ projectiveRank G := by
  simpa only [compl_compl] using lovaszTheta_le_projectiveRank_compl Gᶜ

/-- **Projective rank is bounded above by the fractional chromatic number**: for every finite
simple graph `H`, `projectiveRank H ≤ H.fractionalChromaticNumber`. -/
theorem projectiveRank_le_fractionalChromaticNumber {V : Type*} [Fintype V] (H : SimpleGraph V) :
    projectiveRank H ≤ H.fractionalChromaticNumber := by
  classical
  let q : ℚ := H.fractionalChromaticNumberRat
  let A : Matrix (V ⊕ Unit) H.indepSets ℚ :=
    Matrix.of fun row S ↦ Sum.elim (fun v ↦ if v ∈ S.1 then (-1 : ℚ) else 0) (fun _ ↦ 1) row
  let b : V ⊕ Unit → ℚ := Sum.elim (fun _ ↦ -1) (fun _ ↦ q)
  have hdual :
      ∀ y : V ⊕ Unit → ℚ, 0 ≤ y → 0 ≤ Matrix.mulVec A.transpose y → 0 ≤ dotProduct b y := by
    intro y hy0 hAy
    let u : V → ℚ := fun v ↦ y (Sum.inl v)
    let t : ℚ := y (Sum.inr ())
    have hu0 : ∀ v : V, 0 ≤ u v := fun v ↦ hy0 (Sum.inl v)
    have ht0 : 0 ≤ t := hy0 (Sum.inr ())
    have hS_le : ∀ S ∈ H.indepSets, ∑ v ∈ S, u v ≤ t := by
      intro S hS
      have h := hAy ⟨S, hS⟩
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        one_mul, ite_mul, neg_mul, zero_mul, Pi.zero_apply] at h
      rw [show (∑ v : V, if v ∈ S then -u v else 0) = -∑ v ∈ S, u v by
        simp [Finset.sum_ite_mem, Finset.sum_neg_distrib]] at h; linarith
    have hdot : dotProduct b y = q * t - ∑ v : V, u v := by
      simp [b, u, t, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, add_comm]
    rw [hdot, sub_nonneg]
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have hu_zero : ∀ v : V, u v = 0 := fun v ↦ by
        have hv := hS_le {v} (H.singleton_mem_indepSets v)
        simp only [Finset.sum_singleton, ← ht_zero] at hv; exact le_antisymm hv (hu0 v)
      simp [hu_zero, ← ht_zero]
    · have ht_real_pos : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht_pos
      let μ : V → ℝ := fun v ↦ (t : ℝ)⁻¹ * (u v : ℝ)
      have hμ : H.IsFractionalClique μ := (H.isFractionalClique_def μ).mpr
        ⟨fun v ↦ mul_nonneg (inv_nonneg.mpr ht_real_pos.le) (Rat.cast_nonneg.mpr (hu0 v)),
          fun S hS ↦ by
            have hS_real : ∑ v ∈ S, (u v : ℝ) ≤ (t : ℝ) := by exact_mod_cast hS_le S hS
            calc ∑ v ∈ S, (t : ℝ)⁻¹ * (u v : ℝ)
                = (t : ℝ)⁻¹ * ∑ v ∈ S, (u v : ℝ) := (Finset.mul_sum ..).symm
              _ ≤ (t : ℝ)⁻¹ * (t : ℝ) :=
                  mul_le_mul_of_nonneg_left hS_real (inv_nonneg.mpr ht_real_pos.le)
              _ = 1 := inv_mul_cancel₀ ht_real_pos.ne'⟩
      have hle : ∑ v : V, μ v ≤ (q : ℝ) := by
        rw [H.coe_fractionalChromaticNumberRat,
          ← H.fractionalCliqueNumber_eq_fractionalChromaticNumber]
        exact SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ
      have hmul : ∑ v : V, (u v : ℝ) ≤ (q : ℝ) * (t : ℝ) := by
        have hsum_μ : ∑ v : V, μ v = (t : ℝ)⁻¹ * ∑ v : V, (u v : ℝ) := (Finset.mul_sum ..).symm
        rw [hsum_μ] at hle
        have hm := mul_le_mul_of_nonneg_left hle ht_real_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ ht_real_pos.ne', one_mul, mul_comm] at hm
      exact_mod_cast hmul
  obtain ⟨x, hx0, hAx⟩ := (A.exists_nonneg_mulVec_le_iff b).mpr hdual
  have hv_cov : ∀ v : V, (1 : ℚ) ≤ ∑ S : H.indepSets, if v ∈ S.1 then x S else 0 := fun v ↦ by
    have hv := hAx (Sum.inl v)
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, ite_mul, neg_mul,
      one_mul, zero_mul] at hv
    have hsum : (∑ S : H.indepSets, if v ∈ S.1 then -x S else 0) =
        -∑ S : H.indepSets, if v ∈ S.1 then x S else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [hsum] at hv; linarith
  have hx_sum : ∑ S : H.indepSets, x S ≤ q := by
    simpa [A, b, Matrix.mulVec, dotProduct] using hAx (Sum.inr ())
  let r : ℕ := ∏ S : H.indepSets, (x S).den
  have hr_pos : 0 < r := Finset.prod_pos fun S _ ↦ (x S).den_pos
  let m : H.indepSets → ℕ :=
    fun S ↦ (x S).num.toNat * ∏ T ∈ Finset.univ.erase S, (x T).den
  have hm_eq : ∀ S : H.indepSets, (m S : ℚ) = x S * (r : ℚ) := fun S ↦ by
    have hnum : ((x S).num.toNat : ℚ) = ((x S).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hx0 S))
    have hden_ne : ((x S).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x S).den_nz
    have hx_num : ((x S).num : ℚ) = x S * ((x S).den : ℚ) :=
      (div_mul_cancel₀ ((x S).num : ℚ) hden_ne).symm.trans (by rw [Rat.num_div_den (x S)])
    have hprod : (x S).den * (∏ T ∈ Finset.univ.erase S, (x T).den) = r :=
      Finset.mul_prod_erase Finset.univ (fun T : H.indepSets ↦ (x T).den) (Finset.mem_univ S)
    calc (m S : ℚ)
        = ((x S).num.toNat : ℚ) * ((∏ T ∈ Finset.univ.erase S, (x T).den : ℕ) : ℚ) :=
          Nat.cast_mul ..
      _ = (x S * ((x S).den : ℚ)) * ((∏ T ∈ Finset.univ.erase S, (x T).den : ℕ) : ℚ) := by
          rw [hnum, hx_num]
      _ = x S * (((x S).den * ∏ T ∈ Finset.univ.erase S, (x T).den : ℕ) : ℚ) := by
          rw [Nat.cast_mul, mul_assoc]
      _ = x S * (r : ℚ) := by rw [hprod]
  let d : ℕ := ∑ S : H.indepSets, m S
  let α := Σ S : H.indepSets, Fin (m S)
  let P : V → Finset α := fun v ↦ Finset.univ.filter fun p : α ↦ v ∈ p.1.1
  have hP_card : ∀ v : V, r ≤ (P v).card := fun v ↦ by
    have hcard_eq : (P v).card = ∑ S : H.indepSets, if v ∈ S.1 then m S else 0 := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun S _ ↦ by by_cases hvS : v ∈ S.1 <;> simp [hvS]
    have hrat : (r : ℚ) ≤ ((P v).card : ℚ) := by
      rw [hcard_eq, Nat.cast_sum]
      calc (r : ℚ) = 1 * (r : ℚ) := (one_mul _).symm
        _ ≤ (∑ S : H.indepSets, if v ∈ S.1 then x S else 0) * (r : ℚ) :=
            mul_le_mul_of_nonneg_right (hv_cov v) (Nat.cast_nonneg r)
        _ = ∑ S : H.indepSets, if v ∈ S.1 then (m S : ℚ) else 0 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [hm_eq S]
        _ = ∑ S : H.indepSets, ((if v ∈ S.1 then m S else 0 : ℕ) : ℚ) :=
            Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    exact Nat.cast_le.mp hrat
  choose C₀ hC₀_sub hC₀_card using fun v : V ↦ Finset.exists_subset_card_eq (hP_card v)
  let M₀ : H.MultiColoring α r :=
    { colorSet := C₀, card_colorSet := hC₀_card
      disjoint_of_adj := fun {u w} hadj ↦ Finset.disjoint_left.mpr fun p hpu hpw ↦
        SimpleGraph.mem_indepSets_iff.mp p.1.2
          (Finset.mem_filter.mp (hC₀_sub u hpu)).2
          (Finset.mem_filter.mp (hC₀_sub w hpw)).2 (H.ne_of_adj hadj) hadj }
  have hcard_α : Fintype.card α = d := by simp [α, d, Fintype.card_sigma]
  let eα : α ≃ Fin d := (Fintype.equivFin α).trans (finCongr hcard_α)
  have hmc : H.MultiColorable d r :=
    SimpleGraph.multiColorable_iff.mpr ⟨SimpleGraph.MultiColoring.recolorOfEquiv eα M₀⟩
  have hrep : HasProjectiveRep H d r := hasProjectiveRep_of_multiColorable hr_pos hmc
  have hd_rat : (d : ℚ) ≤ q * (r : ℚ) := by
    calc (d : ℚ) = ∑ S : H.indepSets, (m S : ℚ) := Nat.cast_sum ..
      _ = ∑ S : H.indepSets, x S * (r : ℚ) := Finset.sum_congr rfl fun S _ ↦ hm_eq S
      _ = (∑ S : H.indepSets, x S) * (r : ℚ) := (Finset.sum_mul ..).symm
      _ ≤ q * (r : ℚ) := mul_le_mul_of_nonneg_right hx_sum (Nat.cast_nonneg r)
  have hd_real : (d : ℝ) ≤ H.fractionalChromaticNumber * (r : ℝ) := by
    rw [← H.coe_fractionalChromaticNumberRat]; exact_mod_cast hd_rat
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  exact (projectiveRank_le_of_hasProjectiveRep hrep).trans ((div_le_iff₀ hr_real_pos).mpr hd_real)

/-- Unconditional **Schrijver lower bound** across all finite simple graphs (including on empty
vertex types): `(G.indepNum : ℝ) ≤ G.schrijverTheta`. -/
theorem indepNum_le_schrijverTheta_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.schrijverTheta := by
  by_cases hV : Nonempty V
  · exact G.indepNum_le_schrijverTheta
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hind : G.indepNum = 0 := by
      have h := indepNum_le_card G; simp only [Fintype.card_eq_zero] at h; omega
    rw [hind, Nat.cast_zero, schrijverTheta_eq_zero_of_isEmpty G]

/-- Unconditional **Schrijver–Lovász inequality** across all finite simple graphs (including on
empty vertex types): `G.schrijverTheta ≤ G.lovaszTheta`. -/
theorem schrijverTheta_le_lovaszTheta_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.schrijverTheta ≤ G.lovaszTheta := by
  by_cases hV : Nonempty V
  · exact G.schrijverTheta_le_lovaszTheta
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [schrijverTheta_eq_zero_of_isEmpty G, lovaszTheta_eq_zero_of_isEmpty G]

/-- **Full sandwich hierarchy**
$\alpha(G) \le \vartheta^-(G) \le \vartheta(G) \le \xi_f(\overline{G}) \le \chi_f(\overline{G})$
for every finite simple graph `G`. -/
theorem theta_projectiveRank_fractionalChromatic_chain {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.schrijverTheta ∧
      G.schrijverTheta ≤ G.lovaszTheta ∧
      G.lovaszTheta ≤ projectiveRank Gᶜ ∧
      projectiveRank Gᶜ ≤ Gᶜ.fractionalChromaticNumber :=
  ⟨indepNum_le_schrijverTheta_all G, schrijverTheta_le_lovaszTheta_all G,
    lovaszTheta_le_projectiveRank_compl G, projectiveRank_le_fractionalChromaticNumber Gᶜ⟩

/-- Dual clique sandwich chain
$\omega(G) \le \vartheta^-(\overline{G}) \le \vartheta(\overline{G}) \le \xi_f(G) \le \chi_f(G)$
for every finite simple graph `G`. -/
theorem clique_projectiveRank_fractionalChromatic_chain {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ Gᶜ.schrijverTheta ∧
      Gᶜ.schrijverTheta ≤ Gᶜ.lovaszTheta ∧
      Gᶜ.lovaszTheta ≤ projectiveRank G ∧
      projectiveRank G ≤ G.fractionalChromaticNumber := by
  have h := theta_projectiveRank_fractionalChromatic_chain Gᶜ
  rwa [SimpleGraph.indepNum_compl, compl_compl] at h

/-! ### 5. Canonical Benchmarks on Edgeless and Complete Graphs -/

/-- Every nonempty finite simple graph satisfies `1 ≤ projectiveRank G`. -/
theorem one_le_projectiveRank {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ projectiveRank G := by
  let _ := Fintype.ofFinite V
  exact Gᶜ.one_le_lovaszTheta.trans (lovaszTheta_compl_le_projectiveRank G)

/-- The edgeless graph `⊥` admits a `(1, 1)`-projective representation assigning the identity
matrix `1 : Matrix (Fin 1) (Fin 1) ℂ` to every vertex. -/
theorem hasProjectiveRep_bot_one_one {V : Type*} : HasProjectiveRep (⊥ : SimpleGraph V) 1 1 :=
  ⟨le_rfl, fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ),
    fun _ ↦ ⟨Matrix.mul_one 1, Matrix.conjTranspose_one⟩,
    fun _ ↦ by simp, fun _ _ hadj ↦ False.elim hadj⟩

/-- On any nonempty finite vertex type, the edgeless graph `⊥` has projective rank `1`. -/
@[simp]
theorem projectiveRank_bot {V : Type*} [Finite V] [Nonempty V] :
    projectiveRank (⊥ : SimpleGraph V) = 1 :=
  le_antisymm
    (by simpa using projectiveRank_le_of_hasProjectiveRep (hasProjectiveRep_bot_one_one (V := V)))
    (one_le_projectiveRank ⊥)

/-- On every finite vertex type, the complete graph `⊤` has projective rank `Fintype.card V`. -/
@[simp]
theorem projectiveRank_top {V : Type*} [Fintype V] :
    projectiveRank (⊤ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (projectiveRank_le_card ⊤) ?_
  rcases clique_projectiveRank_fractionalChromatic_chain (⊤ : SimpleGraph V) with ⟨h1, h2, h3, -⟩
  simpa [SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card] using h1.trans (h2.trans h3)

end Papers.arxiv_2607_19817
