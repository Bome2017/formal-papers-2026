module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SpectralGraph.CaoHong
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_15757.BalancedGraph

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Adjacency Structure, Rayleigh--Ritz Bounds, and Odd-Parity Spectrum

This module formalizes Section 2.1 (`lem:adjacency-structure`, `lem:regular-spectral-inequality`),
the odd-parity case of Section 2.2 (`thm:main`), and the triangle worked example (`ex:triangle`)
from Julius A. Zeiss, *"Optimal entanglement-assisted source coding under a balanced-difference
promise"* (`arXiv:2609.15757v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_apply_eq_zero_or_one`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_diag`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_transpose`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_mulVec_ones`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_translate`,
  `Papers.«arxiv-2609.15757».adjMatrix_balancedHadamardGraph_coordPerm`.
* `Papers.«arxiv-2609.15757».minAdjEigenvalue`,
  `Papers.«arxiv-2609.15757».dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset`,
  `Papers.«arxiv-2609.15757».isLeast_rayleighQuotient_minAdjEigenvalue`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_eq_sInf_rayleighQuotient`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_eq_sInf_edgeFinset`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_mul_dotProduct_self_le`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_mul_re_star_dotProduct_self_le`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_add_regular_proj_le_re_quadForm`,
  `Papers.«arxiv-2609.15757».posSemidef_adjMatrix_sub_minAdjEigenvalue_real`,
  `Papers.«arxiv-2609.15757».posSemidef_adjMatrix_sub_minAdjEigenvalue_complex`.
* `Papers.«arxiv-2609.15757».minAdjEigenvalue_balancedHadamardGraph_of_odd`.
* `Papers.«arxiv-2609.15757».minAdjEigenvalue_triangle`,
  `Papers.«arxiv-2609.15757».triangle_eigenvalues₀`.

## Source correspondence

* `\label{lem:adjacency-structure}` (`\label{eq:adjacency-structure}`,
  `\label{eq:adjacency-symmetries}`): `adjMatrix_balancedHadamardGraph_apply_eq_zero_or_one`,
  `adjMatrix_balancedHadamardGraph_diag`, `adjMatrix_balancedHadamardGraph_transpose`,
  `adjMatrix_balancedHadamardGraph_mulVec_ones`, `adjMatrix_balancedHadamardGraph_translate`,
  `adjMatrix_balancedHadamardGraph_coordPerm`.
* `\label{lem:regular-spectral-inequality}` (`\label{item:rayleigh-ritz}`,
  `\label{item:regular-neighbor-average}`, `\label{item:regular-spectral-bound}`,
  `\label{eq:rayleigh-ritz}`, `\label{eq:neighbor-average}`,
  `\label{eq:regular-spectral-quadratic}`, `\label{eq:regular-spectral-operator}`):
  `minAdjEigenvalue`, `minAdjEigenvalue_mul_dotProduct_self_le`,
  `exists_eigenvector_minAdjEigenvalue`, `dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset`,
  `dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset`,
  `isLeast_rayleighQuotient_minAdjEigenvalue`, `minAdjEigenvalue_eq_sInf_rayleighQuotient`,
  `minAdjEigenvalue_eq_sInf_edgeFinset`, `minAdjEigenvalue_mul_re_star_dotProduct_self_le`,
  `adjMatrix_mulVec_ones_of_regular`, `inv_degree_smul_adjMatrix_mulVec_apply`, `normConstVec`,
  `minAdjEigenvalue_add_regular_proj_le_re_quadForm`,
  `posSemidef_adjMatrix_sub_minAdjEigenvalue_real`,
  `posSemidef_adjMatrix_sub_minAdjEigenvalue_complex`.
* `\label{thm:main}` (odd-parity case): `minAdjEigenvalue_balancedHadamardGraph_of_odd`.
* `\label{ex:triangle}`: `triangle_adjMatrix_mulVec`, `triangle_adjMatrix_mulVec_ones`,
  `triangle_adjMatrix_mulVec_of_sum_eq_zero`, `triangle_zeroSum_linearIndependent`,
  `minAdjEigenvalue_triangle`, `triangle_eigenvalues₀`.
-/

@[expose] public section

open scoped Finset Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2609_15757

/-! ### 1. Adjacency Matrix Structure (Lemma 2.3) -/

/-- Every entry of the adjacency matrix of `balancedHadamardGraph q ℓ n` is `0` or `1`. -/
theorem adjMatrix_balancedHadamardGraph_apply_eq_zero_or_one (R : Type*) [Semiring R]
    (q ℓ n : ℕ) (u v : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix R u v = 0 ∨
      (balancedHadamardGraph q ℓ n).adjMatrix R u v = 1 := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The diagonal entries of the adjacency matrix of `balancedHadamardGraph q ℓ n` are all zero. -/
theorem adjMatrix_balancedHadamardGraph_diag (R : Type*) [Semiring R] (q ℓ n : ℕ)
    (u : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix R u u = 0 := by
  simp [SimpleGraph.adjMatrix_apply]

/-- The adjacency matrix of `balancedHadamardGraph q ℓ n` is symmetric. -/
theorem adjMatrix_balancedHadamardGraph_transpose (R : Type*) [Semiring R] (q ℓ n : ℕ) :
    ((balancedHadamardGraph q ℓ n).adjMatrix R)ᵀ = (balancedHadamardGraph q ℓ n).adjMatrix R :=
  (balancedHadamardGraph q ℓ n).isSymm_adjMatrix

/-- The all-ones vector is an eigenvector of `(balancedHadamardGraph q ℓ n).adjMatrix R` with
eigenvalue `balancedDegree q ℓ n`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_ones (R : Type*) [Semiring R] {q ℓ n : ℕ}
    (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) [NeZero q] :
    (balancedHadamardGraph q ℓ n).adjMatrix R *ᵥ (fun _ ↦ (1 : R)) =
      (balancedDegree q ℓ n : R) • (fun _ ↦ (1 : R)) := by
  ext u
  have hreg := isRegularOfDegree_balancedHadamardGraph hq hℓ hn
  simpa using
    (balancedHadamardGraph q ℓ n).adjMatrix_mulVec_const_apply_of_regular (a := (1 : R)) hreg
      (v := u)

/-- Translation invariance of the adjacency matrix entries of `balancedHadamardGraph q ℓ n`. -/
theorem adjMatrix_balancedHadamardGraph_translate (R : Type*) [Semiring R] (q ℓ n : ℕ)
    (u v t : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix R (u + t) (v + t) =
      (balancedHadamardGraph q ℓ n).adjMatrix R u v := by
  have h : (balancedHadamardGraph q ℓ n).Adj (u + t) (v + t) ↔
      (balancedHadamardGraph q ℓ n).Adj u v :=
    (translationIso q ℓ n t).map_rel_iff
  simp [SimpleGraph.adjMatrix_apply, h]

/-- Coordinate-permutation invariance of the adjacency matrix entries of
`balancedHadamardGraph q ℓ n`. -/
theorem adjMatrix_balancedHadamardGraph_coordPerm (R : Type*) [Semiring R] (q ℓ n : ℕ)
    (π : Equiv.Perm (Fin n)) (u v : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).adjMatrix R (coordPermAction π u) (coordPermAction π v) =
      (balancedHadamardGraph q ℓ n).adjMatrix R u v := by
  have h : (balancedHadamardGraph q ℓ n).Adj (coordPermAction π u) (coordPermAction π v) ↔
      (balancedHadamardGraph q ℓ n).Adj u v :=
    (coordPermIso q ℓ n π).map_rel_iff
  simp [SimpleGraph.adjMatrix_apply, h]

/-! ### 2. Rayleigh--Ritz and Regular Spectral Inequalities (Lemma 2.4) -/

section SpectralBounds

variable {V : Type*} [Fintype V]

/-- The least adjacency eigenvalue $\tau = \lambda_{\min}(G)$ of a nonempty finite simple graph
`G` (reusing `SimpleGraph.adjMinEigenvalue`). -/
noncomputable abbrev minAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjMinEigenvalue

/-- Spectral characterization of `minAdjEigenvalue` as the last ordered adjacency eigenvalue. -/
theorem minAdjEigenvalue_def [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  G.adjMinEigenvalue_def.trans (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue_eq_eigenvalues₀_last

/-- Real Rayleigh--Ritz quadratic form lower bound:
`minAdjEigenvalue G * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)` for all `f : V → ℝ`. -/
theorem minAdjEigenvalue_mul_dotProduct_self_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    minAdjEigenvalue G * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) :=
  G.adjMinEigenvalue_mul_dotProduct_le f

/-- Existence of a unit real eigenvector attaining `minAdjEigenvalue G`. -/
theorem exists_eigenvector_minAdjEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℝ, f ≠ 0 ∧ f ⬝ᵥ f = 1 ∧ G.adjMatrix ℝ *ᵥ f = minAdjEigenvalue G • f ∧
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = minAdjEigenvalue G * (f ⬝ᵥ f) := by
  classical
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let f : V → ℝ := (hA.eigenvectorBasis (e last)).ofLp
  have hnorm : f ⬝ᵥ f = 1 := by
    have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e last))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [f, dotProduct, sq] using hsq
  have heig : G.adjMatrix ℝ *ᵥ f = minAdjEigenvalue G • f := by
    have h := hA.mulVec_eigenvectorBasis (e last)
    rwa [hA.eigenvalues_apply_equivOfCardEq, ← minAdjEigenvalue_def G] at h
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨f, hf_ne, hnorm, heig, ?_⟩
  rw [heig, dotProduct_smul, smul_eq_mul]

/-- The real adjacency quadratic form `f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)` equals the sum of `f u * f v` over
all oriented edges `v ∈ G.neighborFinset u`. -/
theorem dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u * f v := by
  simp [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, Finset.mul_sum]

/-- Twice the sum over unordered edges in `G.edgeFinset` equals the real adjacency quadratic form
`f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)`. -/
theorem dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ f u * f v, fun _ _ ↦ mul_comm _ _⟩
  let S : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hS : (∑ u : V, ∑ v ∈ G.neighborFinset u, f u * f v) = ∑ p ∈ S, g s(p.1, p.2) := by
    simp only [S, Finset.sum_filter, Fintype.sum_prod_type, g, Sym2.lift_mk]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset, hS]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2))
    (t := G.edgeFinset) (fun p hp ↦ by simpa [S, SimpleGraph.mem_edgeFinset] using hp),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv_adj : G.Adj u v := by simpa using he
    have huv_ne : (u, v) ≠ (v, u) := fun h ↦ G.ne_of_adj huv_adj (congrArg Prod.fst h)
    have hfilt : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv_adj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv_adj.symm, Or.inr ⟨rfl, rfl⟩⟩
    dsimp only [g]
    rw [hfilt, Finset.sum_pair huv_ne, Sym2.lift_mk, Sym2.lift_mk]
    ring

/-- The least adjacency eigenvalue `minAdjEigenvalue G` is the minimum of the Rayleigh quotient
`(f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) / (f ⬝ᵥ f)` over all nonzero `f : V → ℝ`. -/
theorem isLeast_rayleighQuotient_minAdjEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast
      ((fun f : {f : V → ℝ // f ≠ 0} ↦
          (f.1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ f.1)) / (f.1 ⬝ᵥ f.1)) '' Set.univ)
      (minAdjEigenvalue G) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf_ne, hnorm, _, hquad⟩ := exists_eigenvector_minAdjEigenvalue G
    refine ⟨⟨f, hf_ne⟩, Set.mem_univ _, ?_⟩
    dsimp only
    rw [hquad, hnorm, mul_one, div_one]
  · rintro _ ⟨⟨f, hf_ne⟩, _, rfl⟩
    have hpos : 0 < f ⬝ᵥ f := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (f u)) fun h0 ↦ hf_ne ?_
      ext u
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun v _ ↦ mul_self_nonneg (f v)).mp h0.symm u (Finset.mem_univ u))
    exact (le_div_iff₀ hpos).mpr (minAdjEigenvalue_mul_dotProduct_self_le G f)

/-- Infimum formulation of the Rayleigh--Ritz characterization of `minAdjEigenvalue G`. -/
theorem minAdjEigenvalue_eq_sInf_rayleighQuotient [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      sInf ((fun f : {f : V → ℝ // f ≠ 0} ↦
        (f.1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ f.1)) / (f.1 ⬝ᵥ f.1)) '' Set.univ) :=
  (isLeast_rayleighQuotient_minAdjEigenvalue G).csInf_eq.symm

/-- Edge-sum Rayleigh--Ritz characterization of `minAdjEigenvalue G`. -/
theorem minAdjEigenvalue_eq_sInf_edgeFinset [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      sInf ((fun f : {f : V → ℝ // f ≠ 0} ↦
        (2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f.1 u * f.1 v, fun _ _ ↦ mul_comm _ _⟩ e) /
          (∑ u : V, f.1 u ^ 2)) '' Set.univ) := by
  rw [minAdjEigenvalue_eq_sInf_rayleighQuotient G]
  congr 1
  refine Set.image_congr fun f _ ↦ ?_
  rw [dotProduct_adjMatrix_mulVec_eq_two_mul_sum_edgeFinset G f.1]
  simp only [dotProduct, sq]

/-- Decomposition of the real part of the complex adjacency quadratic form into the sum of the real
adjacency quadratic forms of the real and imaginary parts of `f`. -/
private lemma re_star_dotProduct_adjMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℂ) :
    (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re =
      (fun u ↦ (f u).re) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun u ↦ (f u).re) +
        (fun u ↦ (f u).im) ⬝ᵥ (G.adjMatrix ℝ *ᵥ fun u ↦ (f u).im) := by
  rw [dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset,
    dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset, ← Finset.sum_add_distrib]
  simp only [dotProduct, SimpleGraph.adjMatrix_mulVec_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [Complex.mul_re]

/-- Decomposition of `(star f ⬝ᵥ f).re` into the real inner products of the real and imaginary parts
of `f`. -/
private lemma re_star_dotProduct_self (f : V → ℂ) :
    (star f ⬝ᵥ f).re =
      (fun u ↦ (f u).re) ⬝ᵥ (fun u ↦ (f u).re) + (fun u ↦ (f u).im) ⬝ᵥ (fun u ↦ (f u).im) := by
  simp only [dotProduct, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Complex.mul_re]

/-- Complex Rayleigh--Ritz quadratic form lower bound:
`minAdjEigenvalue G * (star f ⬝ᵥ f).re ≤ (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re` for all
`f : V → ℂ`. -/
theorem minAdjEigenvalue_mul_re_star_dotProduct_self_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℂ) :
    minAdjEigenvalue G * (star f ⬝ᵥ f).re ≤ (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re := by
  rw [re_star_dotProduct_self, re_star_dotProduct_adjMatrix_mulVec, mul_add]
  exact add_le_add (minAdjEigenvalue_mul_dotProduct_self_le G _)
    (minAdjEigenvalue_mul_dotProduct_self_le G _)

/-- If `G` is `D`-regular, the all-ones vector is an eigenvector of `G.adjMatrix R` with eigenvalue
`D`. -/
theorem adjMatrix_mulVec_ones_of_regular (R : Type*) [Semiring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) :
    G.adjMatrix R *ᵥ (fun _ : V ↦ (1 : R)) = (D : R) • (fun _ : V ↦ (1 : R)) := by
  ext u
  simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : R)) hreg (v := u)

/-- Neighbor-averaging formula for `(D : ℂ)⁻¹ • (G.adjMatrix ℂ *ᵥ f)`. -/
theorem inv_degree_smul_adjMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (f : V → ℂ) (u : V) :
    ((D : ℂ)⁻¹ • (G.adjMatrix ℂ *ᵥ f)) u = (D : ℂ)⁻¹ * ∑ v ∈ G.neighborFinset u, f v := by
  simp [SimpleGraph.adjMatrix_mulVec_apply]

variable (V) in
/-- The normalized constant vector $e = N^{-1/2} \mathbf{1} \in \mathbb{C}^V$. -/
noncomputable def normConstVec : V → ℂ :=
  fun _ ↦ (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ)

variable (V) in
/-- Definitional expansion of `normConstVec`. -/
theorem normConstVec_def :
    normConstVec V = fun _ ↦ (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) :=
  rfl

/-- Evaluation of `normConstVec` at any vertex `u : V`. -/
@[simp]
theorem normConstVec_apply (u : V) :
    normConstVec V u = (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) :=
  rfl

/-- The normalized constant vector `normConstVec V` has unit norm:
`star (normConstVec V) ⬝ᵥ normConstVec V = 1`. -/
@[simp]
theorem star_normConstVec_dotProduct_self [Nonempty V] :
    star (normConstVec V) ⬝ᵥ normConstVec V = 1 := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card V) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [dotProduct, Pi.star_apply, normConstVec_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact_mod_cast (by
    calc (Fintype.card V : ℝ) * ((Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹)
      _ = (Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V)) *
            ((Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹) := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := by field_simp [hsqrt_ne] :
    (Fintype.card V : ℝ) * ((Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹) = 1)

/-- If `G` is `D`-regular, `normConstVec V` is an eigenvector of `G.adjMatrix ℂ` with eigenvalue
`D`. -/
theorem adjMatrix_mulVec_normConstVec {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) :
    G.adjMatrix ℂ *ᵥ normConstVec V = (D : ℂ) • normConstVec V := by
  ext u
  simpa [normConstVec, mul_comm] using
    G.adjMatrix_mulVec_const_apply_of_regular (a := (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ))
      hreg (v := u)

/-- For any `D`-regular graph `G`, the shifted Hoffman matrix
`G.adjMatrix ℝ - minAdjEigenvalue G • 1 - ((D - minAdjEigenvalue G) / |V|) • J` is positive
semidefinite. -/
theorem posSemidef_adjMatrix_sub_minAdjEigenvalue_real [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) :
    (G.adjMatrix ℝ - minAdjEigenvalue G • (1 : Matrix V V ℝ) -
      (((D : ℝ) - minAdjEigenvalue G) / (Fintype.card V : ℝ)) •
        Matrix.of (fun _ _ : V ↦ (1 : ℝ))).PosSemidef := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let μ := minAdjEigenvalue G
  let J : Matrix V V ℝ := Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let M : Matrix V V ℝ := G.adjMatrix ℝ - μ • (1 : Matrix V V ℝ) - (((D : ℝ) - μ) / n) • J
  have hJ_symm : J.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have hM_herm : M.IsHermitian :=
    (hA.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _))).sub
      (hJ_symm.isHermitian.smul (IsSelfAdjoint.all _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  let s : ℝ := ∑ u : V, x u
  let c : ℝ := s / n
  let y : V → ℝ := fun u ↦ x u - c
  have hy_sum : (∑ u : V, y u) = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c, s, n]
    field_simp [hn_ne]
    ring
  have hRayleigh : μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) :=
    minAdjEigenvalue_mul_dotProduct_self_le G y
  have hAy_sum : (∑ v : V, (G.adjMatrix ℝ *ᵥ y) v) = 0 := by
    have hones : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = (G.adjMatrix ℝ *ᵥ 1) ⬝ᵥ y := by
      have := hA.star_dotProduct_mulVec_comm (1 : V → ℝ) y
      simpa [dotProduct_comm] using this
    have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = Function.const V (D : ℝ) := by
      ext v
      simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    have h1 : (∑ v : V, (G.adjMatrix ℝ *ᵥ y) v) = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      simp [dotProduct]
    rw [h1, hones, hA1]
    simp [dotProduct, ← Finset.mul_sum, hy_sum]
  have hx_eq : ∀ u : V, x u = y u + c := fun u ↦ by simp [y]
  have hJ_quad : x ⬝ᵥ (J *ᵥ x) = s * s := by
    simp [J, dotProduct, Matrix.mulVec, ← Finset.sum_mul, s]
  have h1_quad : x ⬝ᵥ ((1 : Matrix V V ℝ) *ᵥ x) = y ⬝ᵥ y + c * c * n := by
    simp only [Matrix.one_mulVec]
    have hxx : x ⬝ᵥ x = ∑ u : V, (y u + c) * (y u + c) := by
      simp [dotProduct, hx_eq]
    rw [hxx]
    have hexp : ∀ u : V, (y u + c) * (y u + c) = y u * y u + 2 * c * y u + c * c :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hy_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [dotProduct, n]
    ring
  have hA_quad : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) + (D : ℝ) * c * c * n := by
    have hx_vec : x = y + Function.const V c := funext hx_eq
    have hAc : G.adjMatrix ℝ *ᵥ Function.const V c = Function.const V ((D : ℝ) * c) := by
      ext v
      exact G.adjMatrix_mulVec_const_apply_of_regular hreg
    rw [hx_vec, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hAc]
    have hcy : Function.const V c ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
      rw [dotProduct]
      simp only [Function.const_apply, ← Finset.mul_sum, hAy_sum, mul_zero]
    have hyc : y ⬝ᵥ Function.const V ((D : ℝ) * c) = 0 := by
      rw [dotProduct]
      simp only [Function.const_apply, ← Finset.sum_mul, hy_sum, zero_mul]
    have hcc : Function.const V c ⬝ᵥ Function.const V ((D : ℝ) * c) = (D : ℝ) * c * c * n := by
      simp [dotProduct, Function.const_apply, n]
      ring
    rw [hcy, hyc, hcc]
    ring
  have hM_quad : star x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - μ * (y ⬝ᵥ y) := by
    simp only [M, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hA_quad, h1_quad, hJ_quad]
    have hcs : c * n = s := div_mul_cancel₀ s hn_ne
    have hss : s * s = (c * n) * (c * n) := by rw [hcs]
    rw [hss]
    field_simp [hn_ne]
    ring
  rw [hM_quad]
  linarith

/-- Real quadratic form inequality for a `D`-regular graph `G`:
`minAdjEigenvalue G * (x ⬝ᵥ x) + ((D - minAdjEigenvalue G) / |V|) * (∑ u, x u)^2 ≤
  x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)`. -/
theorem minAdjEigenvalue_add_regular_proj_le_real_quadForm [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (x : V → ℝ) :
    minAdjEigenvalue G * (x ⬝ᵥ x) +
      (((D : ℝ) - minAdjEigenvalue G) / (Fintype.card V : ℝ)) * (∑ u : V, x u) ^ 2 ≤
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  classical
  have hpsd := (posSemidef_adjMatrix_sub_minAdjEigenvalue_real hreg).dotProduct_mulVec_nonneg x
  have hJ : x ⬝ᵥ (Matrix.of (fun _ _ : V ↦ (1 : ℝ)) *ᵥ x) = (∑ u : V, x u) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, ← Finset.sum_mul, sq]
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hJ] at hpsd
  linarith

/-- Decomposition of `Complex.normSq (star (normConstVec V) ⬝ᵥ f)` into the squared sums of the
real and imaginary parts of `f` divided by `Fintype.card V`. -/
private lemma normSq_star_normConstVec_dotProduct [Nonempty V] (f : V → ℂ) :
    Complex.normSq (star (normConstVec V) ⬝ᵥ f) =
      ((∑ u : V, (f u).re) ^ 2 + (∑ u : V, (f u).im) ^ 2) / (Fintype.card V : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hre : (star (normConstVec V) ⬝ᵥ f).re =
      (Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).re := by
    rw [dotProduct, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.star_apply, normConstVec_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : (star (normConstVec V) ⬝ᵥ f).im =
      (Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).im := by
    rw [dotProduct, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.star_apply, normConstVec_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [Complex.normSq_apply, hre, him]
  calc ((Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).re) *
        ((Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).re) +
      ((Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).im) *
        ((Real.sqrt (Fintype.card V))⁻¹ * ∑ u : V, (f u).im)
    _ = ((Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹) *
          ((∑ u : V, (f u).re) ^ 2 + (∑ u : V, (f u).im) ^ 2) := by ring
    _ = (Fintype.card V : ℝ)⁻¹ * ((∑ u : V, (f u).re) ^ 2 + (∑ u : V, (f u).im) ^ 2) := by
        rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    _ = ((∑ u : V, (f u).re) ^ 2 + (∑ u : V, (f u).im) ^ 2) / (Fintype.card V : ℝ) := by
        rw [div_eq_inv_mul]

/-- Complex regular-graph spectral projection inequality: for any `D`-regular graph `G` and any
`f : V → ℂ`,
`minAdjEigenvalue G * (star f ⬝ᵥ f).re +
  (D - minAdjEigenvalue G) * Complex.normSq (star (normConstVec V) ⬝ᵥ f) ≤
  (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re`. -/
theorem minAdjEigenvalue_add_regular_proj_le_re_quadForm [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (f : V → ℂ) :
    minAdjEigenvalue G * (star f ⬝ᵥ f).re +
      ((D : ℝ) - minAdjEigenvalue G) * Complex.normSq (star (normConstVec V) ⬝ᵥ f) ≤
      (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re := by
  have hx := minAdjEigenvalue_add_regular_proj_le_real_quadForm hreg (fun u ↦ (f u).re)
  have hy := minAdjEigenvalue_add_regular_proj_le_real_quadForm hreg (fun u ↦ (f u).im)
  rw [re_star_dotProduct_self, re_star_dotProduct_adjMatrix_mulVec,
    normSq_star_normConstVec_dotProduct]
  have hring :
      minAdjEigenvalue G *
          (((fun u ↦ (f u).re) ⬝ᵥ fun u ↦ (f u).re) +
            ((fun u ↦ (f u).im) ⬝ᵥ fun u ↦ (f u).im)) +
        ((D : ℝ) - minAdjEigenvalue G) *
          (((∑ u : V, (f u).re) ^ 2 + (∑ u : V, (f u).im) ^ 2) / (Fintype.card V : ℝ)) =
      (minAdjEigenvalue G * ((fun u ↦ (f u).re) ⬝ᵥ fun u ↦ (f u).re) +
        (((D : ℝ) - minAdjEigenvalue G) / (Fintype.card V : ℝ)) * (∑ u : V, (f u).re) ^ 2) +
      (minAdjEigenvalue G * ((fun u ↦ (f u).im) ⬝ᵥ fun u ↦ (f u).im) +
        (((D : ℝ) - minAdjEigenvalue G) / (Fintype.card V : ℝ)) * (∑ u : V, (f u).im) ^ 2) := by
    ring
  rw [hring]
  exact add_le_add hx hy

/-- The rank-one projection matrix
`ee^* = Matrix.vecMulVec (normConstVec V) (star (normConstVec V))`
onto the constant vectors equals `(|V| : ℝ)⁻¹ • J`. -/
theorem vecMulVec_normConstVec_eq_inv_card_smul_allOnes [Nonempty V] :
    Matrix.vecMulVec (normConstVec V) (star (normConstVec V)) =
      (((Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) • Matrix.of (fun _ _ : V ↦ (1 : ℂ)) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  ext u v
  simp only [Matrix.vecMulVec_apply, normConstVec_apply, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le] :
    (Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹ = (Fintype.card V : ℝ)⁻¹)

/-- Complex operator inequality $A_G \succeq \tau I + (D - \tau) e e^*$ for a `D`-regular graph `G`:
the complex matrix
`G.adjMatrix ℂ - (minAdjEigenvalue G : ℂ) • 1 -
  ((D : ℂ) - (minAdjEigenvalue G : ℂ)) • Matrix.vecMulVec (normConstVec V) (star (normConstVec V))`
is positive semidefinite. -/
theorem posSemidef_adjMatrix_sub_minAdjEigenvalue_complex [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) :
    (G.adjMatrix ℂ - (minAdjEigenvalue G : ℂ) • (1 : Matrix V V ℂ) -
      ((D : ℂ) - (minAdjEigenvalue G : ℂ)) •
        Matrix.vecMulVec (normConstVec V) (star (normConstVec V))).PosSemidef := by
  let M : Matrix V V ℂ :=
    G.adjMatrix ℂ - (minAdjEigenvalue G : ℂ) • (1 : Matrix V V ℂ) -
      ((D : ℂ) - (minAdjEigenvalue G : ℂ)) •
        Matrix.vecMulVec (normConstVec V) (star (normConstVec V))
  have hM_herm : M.IsHermitian := by
    ext u v
    simp only [M, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm, Matrix.one_apply, eq_comm,
      Matrix.vecMulVec_apply, Pi.star_apply, normConstVec_apply, smul_eq_mul, star_sub, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
    split_ifs <;> simp [mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun f ↦ ?_
  have hself : star (star f ⬝ᵥ (M *ᵥ f)) = star f ⬝ᵥ (M *ᵥ f) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hM_herm.eq, Matrix.dotProduct_mulVec]
  have hvec :
      star f ⬝ᵥ (Matrix.vecMulVec (normConstVec V) (star (normConstVec V)) *ᵥ f) =
        (Complex.normSq (star (normConstVec V) ⬝ᵥ f) : ℂ) := by
    have hmul :
        Matrix.vecMulVec (normConstVec V) (star (normConstVec V)) *ᵥ f =
          (star (normConstVec V) ⬝ᵥ f) • normConstVec V := by
      ext u
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        normConstVec_apply, Complex.star_def, Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hstar : star f ⬝ᵥ normConstVec V = star (star (normConstVec V) ⬝ᵥ f) := by
      rw [← Matrix.star_dotProduct]
    rw [hmul, dotProduct_smul, smul_eq_mul, hstar, Complex.star_def, Complex.mul_conj]
  have hre :
      (star f ⬝ᵥ (M *ᵥ f)).re =
        (star f ⬝ᵥ (G.adjMatrix ℂ *ᵥ f)).re -
          minAdjEigenvalue G * (star f ⬝ᵥ f).re -
          ((D : ℝ) - minAdjEigenvalue G) * Complex.normSq (star (normConstVec V) ⬝ᵥ f) := by
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, hvec]
  rw [Complex.le_def]
  refine ⟨?_, (Complex.conj_eq_iff_im.mp hself).symm⟩
  rw [Complex.zero_re, hre]
  linarith [minAdjEigenvalue_add_regular_proj_le_re_quadForm hreg f]

end SpectralBounds

/-! ### 3. Odd-Parity Least Adjacency Eigenvalue (Theorem 2.6, Odd Case) -/

section OddParitySpectrum

variable {V : Type*} [Fintype V] [Nonempty V]

omit [Nonempty V] in
/-- If `f : V → ℝ` is a nonzero eigenvector of `G.adjMatrix ℝ` with eigenvalue `μ`, then
`minAdjEigenvalue G ≤ μ`. -/
theorem minAdjEigenvalue_le_of_mulVec_eq_smul {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → ℝ} (hf : f ≠ 0) {μ : ℝ} (heig : G.adjMatrix ℝ *ᵥ f = μ • f) :
    minAdjEigenvalue G ≤ μ := by
  have hpos : 0 < f ⬝ᵥ f := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (f u)) fun h0 ↦ hf ?_
    ext u
    have hu : f u * f u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_self_nonneg (f v)).mp h0.symm u
        (Finset.mem_univ u)
    exact mul_self_eq_zero.mp hu
  have hray := minAdjEigenvalue_mul_dotProduct_self_le G f
  rw [heig, dotProduct_smul, smul_eq_mul] at hray
  exact le_of_mul_le_mul_right hray hpos

/-- For any `D`-regular simple graph `G`, every adjacency eigenvalue is at least `-D`, so
`-(D : ℝ) ≤ minAdjEigenvalue G`. -/
theorem neg_degree_le_minAdjEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) :
    -(D : ℝ) ≤ minAdjEigenvalue G := by
  obtain ⟨f, _, hnorm, _, hquad⟩ := exists_eigenvector_minAdjEigenvalue G
  have hsum_sq :
      0 ≤ ∑ u : V, ∑ v ∈ G.neighborFinset u, (f u + f v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _
  have hterm1 :
      (∑ u : V, ∑ _v ∈ G.neighborFinset u, f u * f u) = (D : ℝ) * (f ⬝ᵥ f) := by
    calc (∑ u : V, ∑ _v ∈ G.neighborFinset u, f u * f u)
      _ = ∑ u : V, (D : ℝ) * (f u * f u) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact congrArg (fun d : ℕ ↦ (d : ℝ) * (f u * f u)) (hreg u)
      _ = (D : ℝ) * (f ⬝ᵥ f) := by rw [← Finset.mul_sum, dotProduct]
  have hterm3 :
      (∑ u : V, ∑ v ∈ G.neighborFinset u, f v * f v) = (D : ℝ) * (f ⬝ᵥ f) := by
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let g : V → ℝ := fun v ↦ f v * f v
    have h1 : (∑ u : V, ∑ v ∈ G.neighborFinset u, f v * f v) =
        (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
      simp [g, dotProduct, SimpleGraph.adjMatrix_mulVec_apply]
    have hcomm : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) = (G.adjMatrix ℝ *ᵥ 1) ⬝ᵥ g := by
      have := hA.star_dotProduct_mulVec_comm (1 : V → ℝ) g
      simpa [dotProduct_comm] using this
    have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = Function.const V (D : ℝ) := by
      ext v
      simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    rw [h1, hcomm, hA1]
    simp [g, dotProduct, ← Finset.mul_sum]
  have hexp :
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (f u + f v) ^ 2) =
        2 * (D : ℝ) * (f ⬝ᵥ f) + 2 * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
    have hpt : ∀ u v : V, (f u + f v) ^ 2 = f u * f u + 2 * (f u * f v) + f v * f v :=
      fun _ _ ↦ by ring
    have hterm2 :
      (∑ u : V, ∑ v ∈ G.neighborFinset u, 2 * (f u * f v)) =
        2 * (f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)) := by
      rw [dotProduct_adjMatrix_mulVec_eq_sum_neighborFinset, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hterm1, hterm2, hterm3]
    ring
  rw [hexp, hquad, hnorm, mul_one, mul_one] at hsum_sq
  linarith

/-- The odd-parity sign vector $f(x) = (-1)^{b(x)}$ on `Fin n → ZMod q`. -/
def oddBipartitionSign {q n : ℕ} (x : Fin n → ZMod q) : ℝ :=
  (-1 : ℝ) ^ oddBipartitionLabel x

/-- Definitional expansion of `oddBipartitionSign`. -/
theorem oddBipartitionSign_def {q n : ℕ} (x : Fin n → ZMod q) :
    oddBipartitionSign x = (-1 : ℝ) ^ oddBipartitionLabel x :=
  rfl

/-- At every word `x`, `oddBipartitionSign x ≠ 0`. -/
theorem oddBipartitionSign_ne_zero {q n : ℕ} (x : Fin n → ZMod q) :
    oddBipartitionSign x ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- Across any edge `{u, v}` of `balancedHadamardGraph q ℓ n` in the odd-parity regime,
`oddBipartitionSign v = -oddBipartitionSign u`. -/
theorem oddBipartitionSign_eq_neg_of_adj {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) {u v : Fin n → ZMod q}
    (huv : (balancedHadamardGraph q ℓ n).Adj u v) :
    oddBipartitionSign v = -oddBipartitionSign u := by
  have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd huv
  unfold oddBipartitionSign
  rw [hflip]
  rcases oddBipartitionLabel_eq_zero_or_one u with h | h <;> simp [h]

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)`, `oddBipartitionSign` is an eigenvector of
`(balancedHadamardGraph q ℓ n).adjMatrix ℝ` with eigenvalue `-(balancedDegree q ℓ n : ℝ)`. -/
theorem adjMatrix_balancedHadamardGraph_mulVec_oddBipartitionSign {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ)) [NeZero q] :
    (balancedHadamardGraph q ℓ n).adjMatrix ℝ *ᵥ oddBipartitionSign =
      -(balancedDegree q ℓ n : ℝ) • oddBipartitionSign := by
  ext u
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have hcongr :
      ∑ v ∈ (balancedHadamardGraph q ℓ n).neighborFinset u, oddBipartitionSign v =
        ∑ _v ∈ (balancedHadamardGraph q ℓ n).neighborFinset u, (-oddBipartitionSign u) :=
    Finset.sum_congr rfl fun v hv ↦
      oddBipartitionSign_eq_neg_of_adj hq hℓ hodd
        (((balancedHadamardGraph q ℓ n).mem_neighborFinset u v).mp hv)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degree,
    isRegularOfDegree_balancedHadamardGraph hq hℓ hn u]
  simp [Pi.smul_apply, smul_eq_mul]

/-- Odd-parity case of the main spectral theorem: for `2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ`, and
`Odd ((q - 1) * ℓ)`, the least adjacency eigenvalue of `balancedHadamardGraph q ℓ n` is
`-(balancedDegree q ℓ n : ℝ)`. -/
theorem minAdjEigenvalue_balancedHadamardGraph_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ)) [NeZero q] :
    minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -(balancedDegree q ℓ n : ℝ) := by
  have hreg := isRegularOfDegree_balancedHadamardGraph hq hℓ hn
  have hf_ne : (oddBipartitionSign : (Fin n → ZMod q) → ℝ) ≠ 0 := by
    intro h0
    exact oddBipartitionSign_ne_zero (0 : Fin n → ZMod q) (congrFun h0 0)
  exact le_antisymm
    (minAdjEigenvalue_le_of_mulVec_eq_smul hf_ne
      (adjMatrix_balancedHadamardGraph_mulVec_oddBipartitionSign hq hℓ hn hodd))
    (neg_degree_le_minAdjEigenvalue hreg)

end OddParitySpectrum

/-! ### 4. Worked Example: The Triangle (`ex:triangle`) -/

section TriangleExample

/-- Neighbor-sum action of the adjacency matrix of the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))` on
`![a, b, c]`. -/
theorem triangle_adjMatrix_mulVec (a b c : ℝ) :
    (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ ![a, b, c] = ![b + c, a + c, a + b] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]

/-- The all-ones vector `![1, 1, 1]` is an eigenvector of the triangle adjacency matrix with
eigenvalue `2`. -/
theorem triangle_adjMatrix_mulVec_ones :
    (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ ![(1 : ℝ), 1, 1] =
      (2 : ℝ) • ![(1 : ℝ), 1, 1] := by
  rw [triangle_adjMatrix_mulVec]
  ext i
  fin_cases i <;> norm_num

/-- Every zero-sum vector `f : Fin 3 → ℝ` satisfies
`(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ f = (-1 : ℝ) • f`. -/
theorem triangle_adjMatrix_mulVec_of_sum_eq_zero {f : Fin 3 → ℝ} (hf : f 0 + f 1 + f 2 = 0) :
    (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ f = (-1 : ℝ) • f := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply] <;>
    linarith

/-- The zero-sum basis vectors `(1, -1, 0)` and `(1, 0, -1)` together with `(1, 1, 1)` are linearly
independent in `ℝ^3`, and the former two span the 2-dimensional `-1` eigenspace. -/
theorem triangle_zeroSum_linearIndependent :
    LinearIndependent ℝ ![ ![(1 : ℝ), 1, 1], ![(1 : ℝ), -1, 0], ![(1 : ℝ), 0, -1] ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hk : ∀ k : Fin 3,
      c 0 * ![![(1 : ℝ), 1, 1], ![(1 : ℝ), -1, 0], ![(1 : ℝ), 0, -1]] 0 k +
        c 1 * ![![(1 : ℝ), 1, 1], ![(1 : ℝ), -1, 0], ![(1 : ℝ), 0, -1]] 1 k +
        c 2 * ![![(1 : ℝ), 1, 1], ![(1 : ℝ), -1, 0], ![(1 : ℝ), 0, -1]] 2 k = 0 := by
    intro k
    have := congrFun hc k
    simpa only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using this
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  norm_num at h0 h1 h2
  intro i
  fin_cases i <;> dsimp <;> linarith

/-- The least adjacency eigenvalue of the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))` is `-1`. -/
theorem minAdjEigenvalue_triangle :
    minAdjEigenvalue (⊤ : SimpleGraph (Fin 3)) = -1 := by
  refine le_antisymm ?_ ?_
  · let f : Fin 3 → ℝ := ![1, -1, 0]
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have : f 0 = 0 := congrFun h0 0
      norm_num [f] at this
    have heig : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ f = (-1 : ℝ) • f :=
      triangle_adjMatrix_mulVec_of_sum_eq_zero (by norm_num [f])
    exact minAdjEigenvalue_le_of_mulVec_eq_smul hf_ne heig
  · obtain ⟨f, _, hnorm, _, hquad⟩ :=
      exists_eigenvector_minAdjEigenvalue (⊤ : SimpleGraph (Fin 3))
    have hsq : 0 ≤ (f 0 + f 1 + f 2) ^ 2 := sq_nonneg _
    have hid :
        f ⬝ᵥ ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ f) + f ⬝ᵥ f =
          (f 0 + f 1 + f 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
      ring
    rw [hquad, hnorm, mul_one] at hid
    linarith

/-- The full adjacency spectrum of the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))`, ordered in
descending order, is `(2, -1, -1)`. -/
theorem triangle_eigenvalues₀ :
    ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ =
      ![2, -1, -1] := by
  let hA := ((⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix (α := ℝ)).isHermitian
  have hmem : ∀ i : Fin (Fintype.card (Fin 3)),
      hA.eigenvalues₀ i = 2 ∨ hA.eigenvalues₀ i = -1 := by
    intro i
    let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    set μ : ℝ := hA.eigenvalues₀ i
    let v : Fin 3 → ℝ := (hA.eigenvectorBasis (e i)).ofLp
    have hnorm : v ⬝ᵥ v = 1 := by
      have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e i))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [v, dotProduct, sq] using hsq
    have heig : (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ v = μ • v := by
      have h := hA.mulVec_eigenvectorBasis (e i)
      rw [hA.eigenvalues_apply_equivOfCardEq] at h
      exact h
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hnorm; exact zero_ne_one hnorm
    by_cases hsum : v 0 + v 1 + v 2 = 0
    · right
      have hneg := triangle_adjMatrix_mulVec_of_sum_eq_zero hsum
      have heq : μ • v = (-1 : ℝ) • v := heig.symm.trans hneg
      have hsub : (μ + 1) • v = 0 := by
        ext k
        have hk := congrFun heq k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        linarith
      rcases smul_eq_zero.mp hsub with hzero | hv0
      · linarith
      · exact (hv_ne hv0).elim
    · left
      have hrow : ∀ k : Fin 3,
          (∑ j : Fin 3, ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ k j) * v j) = μ * v k := by
        intro k
        have hk := congrFun heig k
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hk
      have h0 := hrow 0
      have h1 := hrow 1
      have h2 := hrow 2
      simp only [Fin.sum_univ_three, SimpleGraph.adjMatrix_apply, Fin.isValue] at h0 h1 h2
      norm_num [SimpleGraph.adjMatrix_apply] at h0 h1 h2
      have htot : (v 0 + v 1 + v 2) * (μ - 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left hsum)
  set l0 : ℝ := hA.eigenvalues₀ 0
  set l1 : ℝ := hA.eigenvalues₀ 1
  set l2 : ℝ := hA.eigenvalues₀ 2
  have h2 : l2 = -1 := (minAdjEigenvalue_def _).symm.trans minAdjEigenvalue_triangle
  have htrace : l0 + l1 + l2 = 0 := by
    have ht := hA.trace_eq_sum_eigenvalues
    have htr0 : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).trace = 0 := by
      simp [Matrix.trace]
    rw [htr0] at ht
    have hsum : (∑ j : Fin 3, hA.eigenvalues j) = l0 + l1 + l2 := by
      simp only [Matrix.IsHermitian.eigenvalues]
      rw [Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin 3)).symm hA.eigenvalues₀,
        ← Equiv.sum_comp (finCongr (Fintype.card_fin 3)).symm hA.eigenvalues₀,
        Fin.sum_univ_three]
      rfl
    have ht' : (0 : ℝ) = ∑ j : Fin 3, hA.eigenvalues j := by
      simpa using ht
    linarith [ht', hsum]
  have hanti01 : l1 ≤ l0 :=
    hA.eigenvalues₀_antitone (by simp)
  have hm0 : l0 = 2 ∨ l0 = -1 := hmem 0
  have hm1 : l1 = 2 ∨ l1 = -1 := hmem 1
  have h012 : l0 = 2 ∧ l1 = -1 := by
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
    · exfalso; linarith
    · exact ⟨h0, h1⟩
    · exfalso; linarith
    · exfalso; linarith
  ext i
  fin_cases i
  · exact h012.1
  · exact h012.2
  · exact h2

end TriangleExample

end Papers.arxiv_2609_15757
