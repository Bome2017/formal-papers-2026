module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Papers.arxiv_2610_29466.JointLeverage
public import Papers.arxiv_2610_29466.ProjectionLeverage

import Mathlib.Data.Nat.Choose.Basic

/-!
# Graph Spectral Sparsifiers, Intersection Networks, and Joint Effective Resistances

This module formalizes the spectral-sparsifier definition, intersection-network construction,
weighted boundary matrix, and joint effective resistance sampling distribution of Section 3.3
(`\label{graph_spars_subsec}`, `latex_version.tex`, lines 884–908)
of Charalambides, Pilanci, and Hero (`arXiv:2610.29466v1`). All results in this module are proved
under standard Lean axioms.

## Main declarations

- **Spectral sparsifiers (`\eqref{sp_spars_id}`, lines 890–896)**:
  `Papers.arxiv_2610_29466.IsSpectralSparsifier`,
  `Papers.arxiv_2610_29466.isSpectralSparsifier_refl`,
  `Papers.arxiv_2610_29466.isSpectralSparsifier_mono`,
  `Papers.arxiv_2610_29466.isSpectralSparsifier_of_norm_sub_gram_le`.
- **Intersection networks and boundary matrices (lines 898–902)**:
  `Papers.arxiv_2610_29466.intersectNetwork`,
  `Papers.arxiv_2610_29466.upperTriEdges`,
  `Papers.arxiv_2610_29466.card_upperTriEdges`,
  `Papers.arxiv_2610_29466.edgeEquiv`,
  `Papers.arxiv_2610_29466.boundaryMatrix`,
  `Papers.arxiv_2610_29466.transpose_boundaryMatrix_mul_boundaryMatrix`,
  `Papers.arxiv_2610_29466.transpose_boundaryMatrix_mul_self`.
- **Boundary leverage scores and joint effective resistance distribution (lines 900–908)**:
  `Papers.arxiv_2610_29466.pinv_eq_hermitianPseudoInverse_transpose_mul_self`,
  `Papers.arxiv_2610_29466.projLeverageScore_boundaryMatrix`,
  `Papers.arxiv_2610_29466.jointEffectiveResistance`,
  `Papers.arxiv_2610_29466.sqrt_projLeverageScore_boundaryMatrix_mul`,
  `Papers.arxiv_2610_29466.jointEffectiveResistance_eq_div_of_pos`,
  `Papers.arxiv_2610_29466.jointERWeight`,
  `Papers.arxiv_2610_29466.jointERProb`,
  `Papers.arxiv_2610_29466.jointERPMF`,
  `Papers.arxiv_2610_29466.jointERMeasure`.

## Source correspondence

- `latex_version.tex`, Subsection `\label{graph_spars_subsec}`,
  Definition 18 (`\eqref{sp_spars_id}`, lines 890–896), and intersection-graph boundary identities
  and joint effective resistance formulas (`\eqref{sampling_distr_ER}`, `arXiv:2610.29466v1`, lines
  898–908).

## Formalization Notes

None (see `SparsifierSampling.lean` and `GraphSparsification.lean` for the Corollary 19 shortcut
counterexample and resistance-domination repair).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open ElectricalNetwork Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Graph Spectral Sparsifiers and Subspace-Embedding Bridge -/

section SpectralSparsifier

/-- A resistor network `G_tilde` is an **`ε`-spectral sparsifier** of `G` if
`(1 - ε) * (xᵀ L_{G̃} x) ≤ xᵀ L_G x ≤ (1 + ε) * (xᵀ L_{G̃} x)` for every `x : V → ℝ`. -/
def IsSpectralSparsifier {V : Type*} [Fintype V] [DecidableEq V]
    (G G_tilde : ResistorNetwork V) (ε : ℝ) : Prop :=
  ∀ x : V → ℝ,
    (1 - ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x) ≤ x ⬝ᵥ G.laplacianMatrix.mulVec x ∧
      x ⬝ᵥ G.laplacianMatrix.mulVec x ≤ (1 + ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x)

/-- Definitional expansion of `IsSpectralSparsifier`. -/
theorem isSpectralSparsifier_def {V : Type*} [Fintype V] [DecidableEq V]
    (G G_tilde : ResistorNetwork V) (ε : ℝ) :
    IsSpectralSparsifier G G_tilde ε ↔
      ∀ x : V → ℝ,
        (1 - ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x) ≤ x ⬝ᵥ G.laplacianMatrix.mulVec x ∧
          x ⬝ᵥ G.laplacianMatrix.mulVec x ≤ (1 + ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x) := by
  rfl

/-- Simplification characterization of `IsSpectralSparsifier`. -/
@[simp, grind =]
theorem isSpectralSparsifier_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G G_tilde : ResistorNetwork V} {ε : ℝ} :
    IsSpectralSparsifier G G_tilde ε ↔
      ∀ x : V → ℝ,
        (1 - ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x) ≤ x ⬝ᵥ G.laplacianMatrix.mulVec x ∧
          x ⬝ᵥ G.laplacianMatrix.mulVec x ≤ (1 + ε) * (x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x) := by
  rfl

/-- Every resistor network is an `ε`-spectral sparsifier of itself whenever `0 ≤ ε`. -/
theorem isSpectralSparsifier_refl {V : Type*} [Fintype V] [DecidableEq V]
    (G : ResistorNetwork V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsSpectralSparsifier G G ε := by
  intro x
  have hq : 0 ≤ x ⬝ᵥ G.laplacianMatrix.mulVec x := by
    rw [G.dotProduct_laplacianMatrix_mulVec]
    exact G.dirichletEnergy_nonneg x
  exact ⟨by nlinarith, by nlinarith⟩

/-- Monotonicity of `IsSpectralSparsifier` in the tolerance parameter `ε`. -/
theorem isSpectralSparsifier_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G G_tilde : ResistorNetwork V} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : IsSpectralSparsifier G G_tilde ε₁) :
    IsSpectralSparsifier G G_tilde ε₂ := by
  intro x
  have hq : 0 ≤ x ⬝ᵥ G_tilde.laplacianMatrix.mulVec x := by
    rw [G_tilde.dotProduct_laplacianMatrix_mulVec]
    exact G_tilde.dirichletEnergy_nonneg x
  obtain ⟨hlo, hhi⟩ := h x
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Subspace-embedding-to-sparsifier bridge**: if `B_H = U_H * R_H` with `U_Hᵀ * U_H = 1`,
`B_Hᵀ * B_H = H.laplacianMatrix`, `(S * B_H)ᵀ * (S * B_H) = H_tilde.laplacianMatrix`,
`0 ≤ ε ≤ 1`, and `‖1 - (S * U_H)ᵀ * (S * U_H)‖ ≤ ε / 2`, then `IsSpectralSparsifier H H_tilde ε`. -/
theorem isSpectralSparsifier_of_norm_sub_gram_le {n E d r : ℕ}
    {H H_tilde : ResistorNetwork (Fin n)} {B_H : Matrix (Fin E) (Fin n) ℝ}
    {U_H : Matrix (Fin E) (Fin d) ℝ} {R_H : Matrix (Fin d) (Fin n) ℝ}
    {S : Matrix (Fin r) (Fin E) ℝ} {ε : ℝ}
    (hU : U_Hᵀ * U_H = 1) (hBH : B_H = U_H * R_H)
    (hLap : B_Hᵀ * B_H = H.laplacianMatrix)
    (hLap_tilde : (S * B_H)ᵀ * (S * B_H) = H_tilde.laplacianMatrix)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgram : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - (S * U_H)ᵀ * (S * U_H)‖ ≤ ε / 2) :
    IsSpectralSparsifier H H_tilde ε := by
  have hSE : S.IsSubspaceEmbedding (LinearMap.range U_H.toEuclideanLin) (ε / 2) :=
    (isSubspaceEmbedding_range_iff_l2_opNorm_gram hU (by linarith) (by linarith)).mpr hgram
  intro x
  let z : EuclideanSpace ℝ (Fin E) := B_H.toEuclideanLin (WithLp.toLp 2 x)
  have hz : z ∈ LinearMap.range U_H.toEuclideanLin := by
    refine ⟨R_H.toEuclideanLin (WithLp.toLp 2 x), ?_⟩
    apply WithLp.ofLp_injective 2
    simp [z, hBH, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
  have hqH : x ⬝ᵥ H.laplacianMatrix.mulVec x = ‖z‖ ^ 2 := by
    rw [← hLap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      EuclideanSpace.norm_sq_eq]
    simp [z, toLpLin_apply, dotProduct, sq]
  have hqHt : x ⬝ᵥ H_tilde.laplacianMatrix.mulVec x = ‖S.toEuclideanLin z‖ ^ 2 := by
    rw [← hLap_tilde, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      EuclideanSpace.norm_sq_eq]
    simp [z, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec, dotProduct, sq]
  have hlo := hSE.le_norm_sq hz
  have hhi := hSE.norm_sq_le hz
  have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  rw [hqH, hqHt]
  exact ⟨by nlinarith [sq_nonneg ε], by nlinarith [sq_nonneg ε]⟩

end SpectralSparsifier

/-! ### 2. Intersection Network and Boundary Matrix Factorization -/

section IntersectionAndBoundary

/-- **Intersection resistor network** `H = G₁ ∩ G₂` with geometric-mean conductances
`w_e^H = √(w_e^1 * w_e^2)`. -/
def intersectNetwork {V : Type*} (N₁ N₂ : ResistorNetwork V) : ResistorNetwork V where
  conductance u v := Real.sqrt (N₁.conductance u v * N₂.conductance u v)
  conductance_nonneg _ _ := Real.sqrt_nonneg _
  conductance_symm u v := by rw [N₁.conductance_symm u v, N₂.conductance_symm u v]
  conductance_self u := by simp [N₁.conductance_self u]

/-- Conductance of `intersectNetwork N₁ N₂` on `(u, v)`. -/
@[simp, grind =]
theorem intersectNetwork_conductance {V : Type*} (N₁ N₂ : ResistorNetwork V) (u v : V) :
    (intersectNetwork N₁ N₂).conductance u v =
      Real.sqrt (N₁.conductance u v * N₂.conductance u v) := by
  rfl

/-- Symmetry of `intersectNetwork` in its two network arguments. -/
theorem intersectNetwork_comm {V : Type*} (N₁ N₂ : ResistorNetwork V) :
    intersectNetwork N₁ N₂ = intersectNetwork N₂ N₁ := by
  ext u v
  simp [mul_comm]

/-- Intersecting a resistor network with itself recovers the original network. -/
@[simp, grind =]
theorem intersectNetwork_self {V : Type*} (N : ResistorNetwork V) :
    intersectNetwork N N = N := by
  ext u v
  simp [Real.sqrt_mul_self (N.conductance_nonneg u v)]

/-- The support graph of `intersectNetwork N₁ N₂` is the edge intersection `E_1 ∩ E_2`. -/
theorem intersectNetwork_supportGraph_adj {V : Type*} (N₁ N₂ : ResistorNetwork V) (u v : V) :
    (intersectNetwork N₁ N₂).supportGraph.Adj u v ↔
      N₁.supportGraph.Adj u v ∧ N₂.supportGraph.Adj u v := by
  simp only [ResistorNetwork.supportGraph_adj, intersectNetwork_conductance]
  rw [Real.sqrt_pos]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩
  · by_contra h1
    have h0 : N₁.conductance u v = 0 := le_antisymm (not_lt.mp h1) (N₁.conductance_nonneg u v)
    simp [h0] at h
  · by_contra h2
    have h0 : N₂.conductance u v = 0 := le_antisymm (not_lt.mp h2) (N₂.conductance_nonneg u v)
    simp [h0] at h

/-- Strictly upper-triangular vertex pairs `{(u, v) : Fin n × Fin n | u < v}` indexing all
`Nat.choose n 2` undirected edges on `Fin n`. -/
abbrev upperTriEdges (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- There are `Nat.choose n 2` strictly upper-triangular pairs in `Fin n × Fin n`. -/
theorem card_upperTriEdges (n : ℕ) : Fintype.card (upperTriEdges n) = Nat.choose n 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hU : Fintype.card (upperTriEdges n) = U.card := Fintype.card_subtype _
  have hLU : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simpa [U, L] using hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      exact ⟨p.swap, by simpa [U, L] using hp, Prod.swap_swap p⟩
  have hD : D.card = n := by
    have hDeq : D = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, b⟩
      simp [D, eq_comm]
    rw [hDeq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hdisjUL : Disjoint U L := Finset.disjoint_left.mpr fun _ hpU hpL ↦
    lt_asymm (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpL).2
  have hdisjULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun _ hpUL hpD ↦ by
    have heq := (Finset.mem_filter.mp hpD).2
    rcases Finset.mem_union.mp hpUL with hpU | hpL
    · exact (ne_of_lt (Finset.mem_filter.mp hpU).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp hpL).2) heq
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext ⟨a, b⟩
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have htot : (U.card + L.card) + D.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisjUL, ← Finset.card_union_of_disjoint hdisjULD,
      hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsub : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.add_comm]
  rw [hU, Nat.choose_two_right]
  omega

/-- Canonical enumeration `Fin (Nat.choose n 2) ≃ upperTriEdges n` of all undirected pairs. -/
def edgeEquiv (n : ℕ) : Fin (Nat.choose n 2) ≃ upperTriEdges n :=
  (Fintype.equivFinOfCardEq (card_upperTriEdges n)).symm

/-- Definitional expansion of `edgeEquiv`. -/
theorem edgeEquiv_def (n : ℕ) :
    edgeEquiv n = (Fintype.equivFinOfCardEq (card_upperTriEdges n)).symm := by
  rfl

/-- **Weighted boundary matrix** `B_N ∈ ℝ^{choose n 2 × n}`, whose `e`-th row for
`(u, v) = (edgeEquiv n e).1` is `√(w_{u,v}) • (e_u - e_v)`. -/
def boundaryMatrix {n : ℕ} (N : ResistorNetwork (Fin n)) :
    Matrix (Fin (Nat.choose n 2)) (Fin n) ℝ :=
  Matrix.of fun e ↦
    Real.sqrt (N.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) •
      unitDemand (edgeEquiv n e).1.1 (edgeEquiv n e).1.2

/-- Definitional expansion of `boundaryMatrix`. -/
theorem boundaryMatrix_def {n : ℕ} (N : ResistorNetwork (Fin n)) :
    boundaryMatrix N =
      Matrix.of fun e ↦
        Real.sqrt (N.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) •
          unitDemand (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := by
  rfl

/-- Entrywise evaluation of `boundaryMatrix`. -/
@[simp, grind =]
theorem boundaryMatrix_apply {n : ℕ} (N : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2))
    (i : Fin n) :
    boundaryMatrix N e i =
      Real.sqrt (N.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) *
        unitDemand (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 i := by
  rfl

/-- Row-vector evaluation of `boundaryMatrix`. -/
theorem boundaryMatrix_row {n : ℕ} (N : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) :
    boundaryMatrix N e =
      Real.sqrt (N.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) •
        unitDemand (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := by
  rfl

private lemma sum_prod_eq_two_smul_sum_upperTriEdges {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) :
    (∑ u : Fin n, ∑ v : Fin n, f u v) = 2 • ∑ p : upperTriEdges n, f p.1.1 p.1.2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hdisjUL : Disjoint U L := Finset.disjoint_left.mpr fun _ hpU hpL ↦
    lt_asymm (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpL).2
  have hdisjULD : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun _ hpUL hpD ↦ by
    have heq := (Finset.mem_filter.mp hpD).2
    rcases Finset.mem_union.mp hpUL with hpU | hpL
    · exact (ne_of_lt (Finset.mem_filter.mp hpU).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp hpL).2) heq
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext ⟨a, b⟩
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hLU : ∑ p ∈ L, f p.1 p.2 = ∑ p ∈ U, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp; simpa [U, L] using hp
    · intro _ _ _ _ h; exact Prod.swap_injective h
    · intro p hp; exact ⟨p.swap, by simpa [U, L] using hp, Prod.swap_swap p⟩
    · intro p _; exact hsymm p.1 p.2
  have hD : ∑ p ∈ D, f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
    exact hdiag p.2
  have hUsub : ∑ p ∈ U, f p.1 p.2 = ∑ p : upperTriEdges n, f p.1.1 p.1.2 := by
    simpa [U] using Finset.sum_subtype U (fun _ ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ _))) (fun p ↦ f p.1 p.2)
  rw [← Fintype.sum_prod_type', ← hunion,
    Finset.sum_union hdisjULD, Finset.sum_union hdisjUL, hLU, hD, add_zero, hUsub, two_smul]

/-- **Bilinear intersection Laplacian identity** (`L_H = B₁ᵀ * B₂`): for any two networks
`N₁, N₂` on `Fin n`, `(boundaryMatrix N₁)ᵀ * boundaryMatrix N₂` equals
`(intersectNetwork N₁ N₂).laplacianMatrix`. -/
theorem transpose_boundaryMatrix_mul_boundaryMatrix {n : ℕ}
    (N₁ N₂ : ResistorNetwork (Fin n)) :
    (boundaryMatrix N₁)ᵀ * boundaryMatrix N₂ = (intersectNetwork N₁ N₂).laplacianMatrix := by
  let H := intersectNetwork N₁ N₂
  have hsymm : ∀ u v : Fin n, H.conductance u v • rankOnePair u v =
      H.conductance v u • rankOnePair v u := fun u v ↦ by
    rw [H.conductance_symm, rankOnePair_symm]
  have hdiag : ∀ u : Fin n, H.conductance u u • rankOnePair u u = 0 := fun u ↦ by
    simp [H.conductance_self]
  have hlap : H.laplacianMatrix =
      ∑ p : upperTriEdges n, H.conductance p.1.1 p.1.2 • rankOnePair p.1.1 p.1.2 := by
    rw [H.laplacianMatrix_eq_sum_rankOnePair,
      sum_prod_eq_two_smul_sum_upperTriEdges _ hsymm hdiag, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  ext i j
  rw [hlap, Matrix.mul_apply, Matrix.sum_apply]
  conv_rhs =>
    rw [← (edgeEquiv n).sum_comp fun p ↦ (H.conductance p.1.1 p.1.2 • rankOnePair p.1.1 p.1.2) i j]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  set u := (edgeEquiv n e).1.1
  set v := (edgeEquiv n e).1.2
  rw [Matrix.transpose_apply, boundaryMatrix_apply, boundaryMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, rankOnePair_eq_vecMulVec_unitDemand, Matrix.vecMulVec_apply]
  have hsqrt : Real.sqrt (N₁.conductance u v) * Real.sqrt (N₂.conductance u v) =
      H.conductance u v := by
    rw [← Real.sqrt_mul (N₁.conductance_nonneg u v), intersectNetwork_conductance]
  calc (Real.sqrt (N₁.conductance u v) * unitDemand u v i) *
          (Real.sqrt (N₂.conductance u v) * unitDemand u v j)
      = (Real.sqrt (N₁.conductance u v) * Real.sqrt (N₂.conductance u v)) *
          (unitDemand u v i * unitDemand u v j) := by ring
    _ = H.conductance u v * (unitDemand u v i * unitDemand u v j) := by rw [hsqrt]

/-- **Boundary matrix outer-product identity** (`L_N = B_Nᵀ * B_N`). -/
theorem transpose_boundaryMatrix_mul_self {n : ℕ} (N : ResistorNetwork (Fin n)) :
    (boundaryMatrix N)ᵀ * boundaryMatrix N = N.laplacianMatrix := by
  rw [transpose_boundaryMatrix_mul_boundaryMatrix, intersectNetwork_self]

end IntersectionAndBoundary

/-! ### 3. Boundary Leverage Scores and Joint Effective Resistance Distribution -/

section JointEffectiveResistance

/-- **Moore–Penrose pseudoinverse via the Hermitian Gram pseudoinverse**: for every real matrix
`B : Matrix m k ℝ`, `B.pinv = (Bᵀ * B).hermitianPseudoInverse * Bᵀ`. -/
theorem pinv_eq_hermitianPseudoInverse_transpose_mul_self {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (B : Matrix m k ℝ) :
    B.pinv = (Bᵀ * B).hermitianPseudoInverse * Bᵀ := by
  classical
  let L : Matrix k k ℝ := Bᵀ * B
  have hL : L.IsHermitian := by
    dsimp only [L, Matrix.IsHermitian]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hLLp : (L * L.hermitianPseudoInverse).IsHermitian :=
    Matrix.isHermitian_mul_hermitianPseudoInverse L
  let P : Matrix m k ℝ := B * ((1 : Matrix k k ℝ) - L * L.hermitianPseudoInverse)
  have h1sub : ((1 : Matrix k k ℝ) - L * L.hermitianPseudoInverse)ᴴ =
      (1 : Matrix k k ℝ) - L * L.hermitianPseudoInverse := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hLLp.eq]
  have hzero_left : ((1 : Matrix k k ℝ) - L * L.hermitianPseudoInverse) * L = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_hermitianPseudoInverse_mul hL, sub_self]
  have hPP : Pᴴ * P = 0 := by
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, h1sub, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B _, show Bᵀ * B = L from rfl,
      ← Matrix.mul_assoc, hzero_left, Matrix.zero_mul]
  have hP0 : P = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hPP
  have hBL : B * (L * L.hermitianPseudoInverse) = B := by
    have hsub : B - B * (L * L.hermitianPseudoInverse) = 0 := by
      simpa only [P, Matrix.mul_sub, Matrix.mul_one] using hP0
    exact (sub_eq_zero.mp hsub).symm
  have hBL' : B * (L.hermitianPseudoInverse * L) = B := by
    rwa [← (Matrix.commute_hermitianPseudoInverse L).eq]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc B * (L.hermitianPseudoInverse * Bᵀ) * B
        = B * (L.hermitianPseudoInverse * L) := by simp only [L, Matrix.mul_assoc]
      _ = B := hBL'
  · calc (L.hermitianPseudoInverse * Bᵀ) * B * (L.hermitianPseudoInverse * Bᵀ)
        = (L.hermitianPseudoInverse * L * L.hermitianPseudoInverse) * Bᵀ := by
            simp only [L, Matrix.mul_assoc]
      _ = L.hermitianPseudoInverse * Bᵀ := by rw [Matrix.hermitianPseudoInverse_mul_self_mul]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial Bᵀ, Matrix.transpose_transpose,
      (Matrix.isHermitian_hermitianPseudoInverse L).eq,
      Matrix.conjTranspose_eq_transpose_of_trivial B, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc]
    exact Matrix.isHermitian_hermitianPseudoInverse_mul L

/-- **Boundary leverage score equals conductance times effective resistance**: for edge `e` with
endpoints `(u, v) = (edgeEquiv n e).1`,
`projLeverageScore (boundaryMatrix N) e = N.conductance u v * N.mpEffectiveResistance u v`. -/
theorem projLeverageScore_boundaryMatrix {n : ℕ} (N : ResistorNetwork (Fin n))
    (e : Fin (Nat.choose n 2)) :
    projLeverageScore (boundaryMatrix N) e =
      N.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
        N.mpEffectiveResistance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := by
  set u := (edgeEquiv n e).1.1
  set v := (edgeEquiv n e).1.2
  set P := N.laplacianMatrix.hermitianPseudoInverse
  rw [projLeverageScore_def, pinv_eq_hermitianPseudoInverse_transpose_mul_self,
    transpose_boundaryMatrix_mul_self]
  change (boundaryMatrix N * (P * (boundaryMatrix N)ᵀ)) e e =
    N.conductance u v * N.mpEffectiveResistance u v
  rw [Matrix.mul_apply, N.mpEffectiveResistance_def]
  have hterm (i : Fin n) :
      boundaryMatrix N e i * (P * (boundaryMatrix N)ᵀ) i e =
        N.conductance u v * (unitDemand u v i * (P.mulVec (unitDemand u v)) i) := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hrow : ∑ j : Fin n, P i j * (boundaryMatrix N)ᵀ j e =
        Real.sqrt (N.conductance u v) * ∑ j : Fin n, P i j * unitDemand u v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_apply, boundaryMatrix_apply]
      ring
    rw [hrow, boundaryMatrix_apply]
    calc (Real.sqrt (N.conductance u v) * unitDemand u v i) *
            (Real.sqrt (N.conductance u v) * ∑ j : Fin n, P i j * unitDemand u v j)
        = (Real.sqrt (N.conductance u v) * Real.sqrt (N.conductance u v)) *
            (unitDemand u v i * ∑ j : Fin n, P i j * unitDemand u v j) := by ring
      _ = N.conductance u v * (unitDemand u v i * ∑ j : Fin n, P i j * unitDemand u v j) := by
          rw [Real.mul_self_sqrt (N.conductance_nonneg u v)]
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

/-- **Joint effective resistance** `r_e^H = √(r_e^1 * r_e^2)` across two networks `N₁, N₂`. -/
def jointEffectiveResistance {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (u v : Fin n) : ℝ :=
  Real.sqrt (N₁.mpEffectiveResistance u v * N₂.mpEffectiveResistance u v)

/-- Definitional expansion of `jointEffectiveResistance`. -/
theorem jointEffectiveResistance_def {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (u v : Fin n) :
    jointEffectiveResistance N₁ N₂ u v =
      Real.sqrt (N₁.mpEffectiveResistance u v * N₂.mpEffectiveResistance u v) := by
  rfl

/-- `jointEffectiveResistance` is nonnegative. -/
theorem jointEffectiveResistance_nonneg {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n))
    (u v : Fin n) : 0 ≤ jointEffectiveResistance N₁ N₂ u v :=
  Real.sqrt_nonneg _

/-- Endpoint symmetry of `jointEffectiveResistance`. -/
theorem jointEffectiveResistance_symm {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (u v : Fin n) :
    jointEffectiveResistance N₁ N₂ u v = jointEffectiveResistance N₁ N₂ v u := by
  rw [jointEffectiveResistance_def, N₁.mpEffectiveResistance_symm u v,
    N₂.mpEffectiveResistance_symm u v, ← jointEffectiveResistance_def]

/-- Network-argument symmetry of `jointEffectiveResistance`. -/
theorem jointEffectiveResistance_comm {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (u v : Fin n) :
    jointEffectiveResistance N₁ N₂ u v = jointEffectiveResistance N₂ N₁ u v := by
  simp only [jointEffectiveResistance_def, mul_comm]

/-- Diagonal evaluation `jointEffectiveResistance N₁ N₂ u u = 0`. -/
@[simp, grind =]
theorem jointEffectiveResistance_self {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (u : Fin n) :
    jointEffectiveResistance N₁ N₂ u u = 0 := by
  simp [jointEffectiveResistance_def]

/-- Self-pairing specialization `jointEffectiveResistance N N u v = N.mpEffectiveResistance u v`. -/
@[simp, grind =]
theorem jointEffectiveResistance_self_network {n : ℕ} (N : ResistorNetwork (Fin n))
    (u v : Fin n) :
    jointEffectiveResistance N N u v = N.mpEffectiveResistance u v := by
  rw [jointEffectiveResistance_def, Real.sqrt_mul_self (N.mpEffectiveResistance_nonneg u v)]

/-- **Geometric-mean leverage-score factorization**: for edge `e` with `(u, v) = (edgeEquiv n e).1`,
`√(ℓ_e^1 * ℓ_e^2) = w_e^H * r_e^H`. -/
theorem sqrt_projLeverageScore_boundaryMatrix_mul {n : ℕ}
    (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) :
    Real.sqrt (projLeverageScore (boundaryMatrix N₁) e *
        projLeverageScore (boundaryMatrix N₂) e) =
      (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
        jointEffectiveResistance N₁ N₂ (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := by
  set u := (edgeEquiv n e).1.1
  set v := (edgeEquiv n e).1.2
  rw [projLeverageScore_boundaryMatrix N₁ e, projLeverageScore_boundaryMatrix N₂ e,
    show (N₁.conductance u v * N₁.mpEffectiveResistance u v) *
        (N₂.conductance u v * N₂.mpEffectiveResistance u v) =
      (N₁.conductance u v * N₂.conductance u v) *
        (N₁.mpEffectiveResistance u v * N₂.mpEffectiveResistance u v) by ring,
    Real.sqrt_mul (mul_nonneg (N₁.conductance_nonneg u v) (N₂.conductance_nonneg u v)),
    intersectNetwork_conductance, jointEffectiveResistance_def]

/-- Ratio form `r_e^H = √(ℓ_e^1 * ℓ_e^2) / √(w_e^1 * w_e^2)` for every active intersection edge
`e ∈ E_H` (`0 < w_e^H`). -/
theorem jointEffectiveResistance_eq_div_of_pos {n : ℕ}
    (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2))
    (hw : 0 < (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) :
    jointEffectiveResistance N₁ N₂ (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 =
      Real.sqrt (projLeverageScore (boundaryMatrix N₁) e *
          projLeverageScore (boundaryMatrix N₂) e) /
        Real.sqrt (N₁.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
          N₂.conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2) := by
  rw [sqrt_projLeverageScore_boundaryMatrix_mul, ← intersectNetwork_conductance,
    mul_div_cancel_left₀ _ hw.ne']

/-- Unnormalized joint-effective-resistance sampling weight `w_e^H * r_e^H`. -/
def jointERWeight {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) : ℝ :=
  (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
    jointEffectiveResistance N₁ N₂ (edgeEquiv n e).1.1 (edgeEquiv n e).1.2

/-- Definitional expansion of `jointERWeight`. -/
theorem jointERWeight_def {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) :
    jointERWeight N₁ N₂ e =
      (intersectNetwork N₁ N₂).conductance (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 *
        jointEffectiveResistance N₁ N₂ (edgeEquiv n e).1.1 (edgeEquiv n e).1.2 := by
  rfl

/-- Every `jointERWeight` is nonnegative. -/
theorem jointERWeight_nonneg {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n))
    (e : Fin (Nat.choose n 2)) : 0 ≤ jointERWeight N₁ N₂ e :=
  mul_nonneg ((intersectNetwork N₁ N₂).conductance_nonneg _ _)
    (jointEffectiveResistance_nonneg N₁ N₂ _ _)

/-- Agreement `jointERWeight N₁ N₂ e = √(projLeverageScore B₁ e * projLeverageScore B₂ e)`. -/
theorem jointERWeight_eq_sqrt_projLeverageScore {n : ℕ}
    (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) :
    jointERWeight N₁ N₂ e =
      Real.sqrt (projLeverageScore (boundaryMatrix N₁) e *
        projLeverageScore (boundaryMatrix N₂) e) :=
  (sqrt_projLeverageScore_boundaryMatrix_mul N₁ N₂ e).symm

/-- Normalized joint-effective-resistance sampling probability
`p_e = (w_e^H * r_e^H) / ∑_{e'} w_{e'}^H * r_{e'}^H`. -/
def jointERProb {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) : ℝ :=
  jointERWeight N₁ N₂ e / ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e'

/-- Definitional expansion of `jointERProb`. -/
theorem jointERProb_def {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n)) (e : Fin (Nat.choose n 2)) :
    jointERProb N₁ N₂ e =
      jointERWeight N₁ N₂ e / ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e' := by
  rfl

/-- Every `jointERProb` is nonnegative. -/
theorem jointERProb_nonneg {n : ℕ} (N₁ N₂ : ResistorNetwork (Fin n))
    (e : Fin (Nat.choose n 2)) : 0 ≤ jointERProb N₁ N₂ e :=
  div_nonneg (jointERWeight_nonneg N₁ N₂ e)
    (Finset.sum_nonneg fun e' _ ↦ jointERWeight_nonneg N₁ N₂ e')

/-- Probability mass function on `Fin (Nat.choose n 2)` realizing `jointERProb N₁ N₂` whenever the
normalizing sum is positive. -/
def jointERPMF {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e') :
    PMF (Fin (Nat.choose n 2)) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (jointERProb N₁ N₂ e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ jointERProb_nonneg N₁ N₂ e)]
    simp only [jointERProb_def, ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

/-- Evaluation of `jointERPMF` at edge index `e`. -/
@[simp, grind =]
theorem jointERPMF_apply {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e')
    (e : Fin (Nat.choose n 2)) :
    jointERPMF hZ e = ENNReal.ofReal (jointERProb N₁ N₂ e) := by
  simp [jointERPMF]

/-- Real-valued probability `(jointERPMF hZ e).toReal = jointERProb N₁ N₂ e`. -/
theorem jointERPMF_toReal {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e')
    (e : Fin (Nat.choose n 2)) :
    (jointERPMF hZ e).toReal = jointERProb N₁ N₂ e := by
  rw [jointERPMF_apply, ENNReal.toReal_ofReal (jointERProb_nonneg N₁ N₂ e)]

/-- Product probability measure on `Fin r → Fin (Nat.choose n 2)` for `r` independent edge draws
with replacement from `jointERPMF hZ`. -/
def jointERMeasure {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e') (r : ℕ) :
    Measure (Fin r → Fin (Nat.choose n 2)) :=
  Measure.pi fun _ : Fin r ↦ (jointERPMF hZ).toMeasure

/-- Definitional expansion of `jointERMeasure`. -/
theorem jointERMeasure_def {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e') (r : ℕ) :
    jointERMeasure hZ r = Measure.pi fun _ : Fin r ↦ (jointERPMF hZ).toMeasure := by
  rfl

/-- `jointERMeasure hZ r` is a probability measure on `Fin r → Fin (Nat.choose n 2)`. -/
instance instIsProbabilityMeasureJointERMeasure {n : ℕ} {N₁ N₂ : ResistorNetwork (Fin n)}
    (hZ : 0 < ∑ e' : Fin (Nat.choose n 2), jointERWeight N₁ N₂ e') (r : ℕ) :
    IsProbabilityMeasure (jointERMeasure hZ r) := by
  rw [jointERMeasure_def]
  infer_instance

end JointEffectiveResistance

end Papers.arxiv_2610_29466

end
