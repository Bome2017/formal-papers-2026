module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao,
   "Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian
   Groups", arXiv:2610.28177v1, https://arxiv.org/abs/2610.28177v1. Original paper copyright (c)
   2026 Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Analysis.Fourier.WienerNorm
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Core Definitions for $k$-Partite Cayley Hypergraphs and Fourier Spectral Decomposition

This module provides the foundational definitions from Bao–Fan–Liao,
*Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups*
(`arXiv:2610.28177v1`), modeled on canonical hypergraph (`Hypergraph`), tensor (`Hypermatrix`),
multivariate polynomial (`MvPolynomial`), and finite abelian character (`AddChar`) types.

## Main declarations

- `Hypergraph.poly`, `Hypergraph.kCay`, `SimpleGraph.biCay`, `Hypergraph.kCayFourier`:
  hypergraph polynomials, $k$-partite Cayley hypergraphs $\mathrm{k\text{-}Cay}(G, S)$,
  bipartite Bi-Cayley graphs $\mathrm{BiCay}(G, S)$, and Fourier-dual hypergraphs $\widetilde{K}$.
- `Hypermatrix.allModeMatrixProd`, `Hypermatrix.IsEEigenpair`, `Hypermatrix.specE`,
  `Hypermatrix.IsZEigenpair`, `Hypermatrix.specZ`: tensor all-mode matrix products, complex
  E-eigenpairs/E-spectra, and real Z-eigenpairs/Z-spectra.
- `MvPolynomial.rectLinearSubst`, `MvPolynomial.IsDirectSum`: rectangular linear variable
  substitutions and direct-sum decompositions of higher-degree forms.
- `AddChar.fourierInnerProd`, `AddChar.fourierInnerProd_eq_fourierTransform`,
  `AddChar.kCayLinearForm`, `AddChar.normalizedFourierMatrix`, `Matrix.blockDiagUniform`,
  `AddChar.normalizedFourierBlock`, `AddChar.rootOfUnitySums`, `AddChar.walshChar`,
  `Matrix.walshHadamardMatrix`, `AddCommGroup.IsElementaryAbelianTwoGroup`:
  normalized inner products, Fourier coordinates, sums of roots of unity, Walsh characters,
  Walsh–Hadamard matrices, and elementary abelian $2$-groups.

## Source correspondence

- `arXiv:2610.28177v1` (Sections 2, 3, and 4):
  - Equations (2.1)–(2.2): `Hypergraph.poly`
  - Section 2.1 ($\mathrm{k\text{-}Cay}(G, S)$): `Hypergraph.kCay`, `SimpleGraph.biCay`
  - Equation (2.3) and Section 2.2: `Hypermatrix.allModeMatrixProd`,
    `Hypermatrix.IsEEigenpair`, `Hypermatrix.specE`, `Hypermatrix.IsZEigenpair`,
    `Hypermatrix.specZ`
  - Section 2.3: `MvPolynomial.rectLinearSubst`, `MvPolynomial.IsDirectSum`
  - Equations (3.2), (3.7), and (3.9):
    `AddChar.fourierInnerProd`, `AddChar.fourierInnerProd_eq_fourierTransform`,
    `AddChar.kCayLinearForm`, `AddChar.normalizedFourierMatrix`, `Matrix.blockDiagUniform`,
    `AddChar.normalizedFourierBlock`
  - Section 3.2 ($\widetilde{K}$): `Hypergraph.kCayFourier`
  - Section 4 ($2G \subseteq S$, $\Sigma_s$, Walsh–Hadamard):
    `AddCommGroup.IsElementaryAbelianTwoGroup`, `AddChar.rootOfUnitySums`, `AddChar.walshChar`,
    `Matrix.walshHadamardMatrix`
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix Hypergraph

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Hypergraph Polynomials and Cayley Hypergraphs -/

namespace Hypergraph

section Polynomial

variable {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]

/-- The hypergraph polynomial $f_H(\bm{x}) = \sum_{e \in E(H)} \prod_{v \in e} x_v$
over a commutative semiring `R`. -/
noncomputable def poly (H : Hypergraph V) : MvPolynomial V R :=
  ∑ e ∈ H.edgeFinset, ∏ v ∈ e, MvPolynomial.X v

/-- Definitional formula for `Hypergraph.poly`. -/
theorem poly_def (H : Hypergraph V) :
    poly R H = ∑ e ∈ H.edgeFinset, ∏ v ∈ e, MvPolynomial.X v := rfl

/-- Evaluation of `Hypergraph.poly` at a vector `x : V → R`. -/
@[simp, grind =]
theorem eval_poly (H : Hypergraph V) (x : V → R) :
    MvPolynomial.eval x (poly R H) = ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
  simp [poly_def]

end Polynomial

section CayleyHypergraphs

variable (G : Type*) [AddCommGroup G]

/-- The $k$-partite Cayley hypergraph $\mathrm{k\text{-}Cay}(G, S)$ associated with
an additive abelian group `G` and subgroup `S ≤ G`. Its vertex set has `k` parts `{i} × G`
(`i : Fin k`) and its hyperedges are `{(i, g i) | i : Fin k}` with `∑ i, g i ∈ S`. -/
def kCay (S : AddSubgroup G) (k : ℕ) : Hypergraph (Fin k × G) where
  vertexSet := Set.univ
  edgeSet :=
    {e : Set (Fin k × G) | ∃ g : Fin k → G, (∑ i : Fin k, g i) ∈ S ∧
      e = Set.range fun i : Fin k ↦ (i, g i)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional constructor formula for `Hypergraph.kCay`. -/
theorem kCay_def (S : AddSubgroup G) (k : ℕ) :
    kCay G S k =
      { vertexSet := Set.univ
        edgeSet := {e : Set (Fin k × G) | ∃ g : Fin k → G, (∑ i : Fin k, g i) ∈ S ∧
          e = Set.range fun i : Fin k ↦ (i, g i)}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- Vertex set of `Hypergraph.kCay G S k`. -/
@[simp, grind =]
theorem kCay_vertexSet (S : AddSubgroup G) (k : ℕ) : V(kCay G S k) = Set.univ := rfl

/-- Hyperedge set of `Hypergraph.kCay G S k`. -/
theorem kCay_edgeSet (S : AddSubgroup G) (k : ℕ) :
    E(kCay G S k) =
      {e : Set (Fin k × G) | ∃ g : Fin k → G, (∑ i : Fin k, g i) ∈ S ∧
        e = Set.range fun i : Fin k ↦ (i, g i)} := rfl

/-- The dual $k$-partite hypergraph $\widetilde{K}$ on vertex set `Fin k × AddChar G ℂ`,
whose hyperedges are `{(i, χ) | i : Fin k}` for `χ ∈ S.orthogonalAnnihilator`. -/
def kCayFourier (S : AddSubgroup G) (k : ℕ) : Hypergraph (Fin k × AddChar G ℂ) where
  vertexSet := Set.univ
  edgeSet :=
    {e : Set (Fin k × AddChar G ℂ) | ∃ χ ∈ S.orthogonalAnnihilator,
      e = Set.range fun i : Fin k ↦ (i, χ)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional constructor formula for `Hypergraph.kCayFourier`. -/
theorem kCayFourier_def (S : AddSubgroup G) (k : ℕ) :
    kCayFourier G S k =
      { vertexSet := Set.univ
        edgeSet := {e : Set (Fin k × AddChar G ℂ) | ∃ χ ∈ S.orthogonalAnnihilator,
          e = Set.range fun i : Fin k ↦ (i, χ)}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- Vertex set of `Hypergraph.kCayFourier G S k`. -/
@[simp, grind =]
theorem kCayFourier_vertexSet (S : AddSubgroup G) (k : ℕ) :
    V(kCayFourier G S k) = Set.univ := rfl

/-- Hyperedge set of `Hypergraph.kCayFourier G S k`. -/
theorem kCayFourier_edgeSet (S : AddSubgroup G) (k : ℕ) :
    E(kCayFourier G S k) =
      {e : Set (Fin k × AddChar G ℂ) | ∃ χ ∈ S.orthogonalAnnihilator,
        e = Set.range fun i : Fin k ↦ (i, χ)} := rfl

end CayleyHypergraphs

section CayleyHypergraphLemmas

variable {G : Type*} [AddCommGroup G]

/-- Membership characterization for hyperedges of `Hypergraph.kCay G S k`. -/
@[simp, grind =]
theorem mem_kCay_edgeSet_iff {S : AddSubgroup G} {k : ℕ} {e : Set (Fin k × G)} :
    e ∈ E(kCay G S k) ↔
      ∃ g : Fin k → G, (∑ i : Fin k, g i) ∈ S ∧ e = Set.range fun i : Fin k ↦ (i, g i) :=
  Iff.rfl

/-- Canonical edge constructor inside `Hypergraph.kCay G S k` from a tuple `g : Fin k → G`
with `∑ i, g i ∈ S`. -/
theorem range_mem_kCay_edgeSet {S : AddSubgroup G} {k : ℕ} {g : Fin k → G}
    (hg : (∑ i : Fin k, g i) ∈ S) :
    (Set.range fun i : Fin k ↦ (i, g i)) ∈ E(kCay G S k) :=
  ⟨g, hg, rfl⟩

/-- Membership characterization for hyperedges of `Hypergraph.kCayFourier G S k`. -/
@[simp, grind =]
theorem mem_kCayFourier_edgeSet_iff {S : AddSubgroup G} {k : ℕ}
    {e : Set (Fin k × AddChar G ℂ)} :
    e ∈ E(kCayFourier G S k) ↔
      ∃ χ ∈ S.orthogonalAnnihilator, e = Set.range fun i : Fin k ↦ (i, χ) :=
  Iff.rfl

end CayleyHypergraphLemmas

end Hypergraph

namespace SimpleGraph

/-- The bipartite Bi-Cayley graph $\mathrm{BiCay}(G, S)$ on vertex set `G × Fin 2`,
joining `(g, 0)` to `(s + g, 1)` for `g : G` and `s ∈ S`. -/
def biCay (G : Type*) [AddCommGroup G] (S : Set G) : SimpleGraph (G × Fin 2) where
  Adj u v := (u.2 = 0 ∧ v.2 = 1 ∧ v.1 - u.1 ∈ S) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ u.1 - v.1 ∈ S)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hs⟩ | ⟨hu, hv, hs⟩
    · exact Or.inr ⟨hv, hu, hs⟩
    · exact Or.inl ⟨hv, hu, hs⟩⟩
  loopless := ⟨by
    rintro ⟨g, i⟩ (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩) <;> exact absurd (h0.symm.trans h1) (by decide)⟩

/-- Definitional adjacency formula for `SimpleGraph.biCay`. -/
theorem biCay_def (G : Type*) [AddCommGroup G] (S : Set G) :
    biCay G S =
      { Adj := fun u v ↦
          (u.2 = 0 ∧ v.2 = 1 ∧ v.1 - u.1 ∈ S) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ u.1 - v.1 ∈ S)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hu, hv, hs⟩ | ⟨hu, hv, hs⟩ <;> [exact Or.inr ⟨hv, hu, hs⟩;
            exact Or.inl ⟨hv, hu, hs⟩]⟩
        loopless := ⟨fun ⟨_, _⟩ h ↦ by
          rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ <;>
            exact absurd (h0.symm.trans h1) (by decide)⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.biCay`. -/
@[simp, grind =]
theorem biCay_adj {G : Type*} [AddCommGroup G] {S : Set G} {u v : G × Fin 2} :
    (biCay G S).Adj u v ↔
      (u.2 = 0 ∧ v.2 = 1 ∧ v.1 - u.1 ∈ S) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ u.1 - v.1 ∈ S) :=
  Iff.rfl

/-- Explicit left-to-right adjacency criterion for `SimpleGraph.biCay`:
`(g, 0)` is adjacent to `(h, 1)` iff `h - g ∈ S`. -/
@[grind =]
theorem biCay_adj_zero_one {G : Type*} [AddCommGroup G] {S : Set G} {g h : G} :
    (biCay G S).Adj (g, 0) (h, 1) ↔ h - g ∈ S := by
  simp [biCay_adj]

end SimpleGraph

/-! ### Section 2: Tensor Mode Products and E- and Z-Eigenpairs -/

namespace Hypermatrix

section ModeProduct

variable {r : ℕ} {V W R : Type*} [Fintype V] [CommSemiring R]

/-- The all-mode matrix product $P^r \mathcal{A}$ of an order-`r` hypermatrix `A` on `V`
by a matrix `P : Matrix W V R`:
$$(P^r \mathcal{A})_{i_1 \dots i_r} =
\sum_{j_1, \dots, j_r \in V} P_{i_1 j_1} \cdots P_{i_r j_r} \mathcal{A}_{j_1 \dots j_r}.$$ -/
def allModeMatrixProd (P : Matrix W V R) (A : Hypermatrix r V R) : Hypermatrix r W R :=
  fun i ↦ ∑ j : Fin r → V, (∏ l : Fin r, P (i l) (j l)) * A j

/-- Definitional formula for `Hypermatrix.allModeMatrixProd`. -/
theorem allModeMatrixProd_def (P : Matrix W V R) (A : Hypermatrix r V R) :
    allModeMatrixProd P A =
      fun i ↦ ∑ j : Fin r → V, (∏ l : Fin r, P (i l) (j l)) * A j := rfl

/-- Entrywise evaluation formula for `Hypermatrix.allModeMatrixProd`. -/
@[simp, grind =]
theorem allModeMatrixProd_apply (P : Matrix W V R) (A : Hypermatrix r V R) (i : Fin r → W) :
    allModeMatrixProd P A i = ∑ j : Fin r → V, (∏ l : Fin r, P (i l) (j l)) * A j := rfl

end ModeProduct

section EEigenpairs

variable {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]

/-- A pair `(lam, x)` is an *E-eigenpair* of an order-`r` hypermatrix `A` over `R` if `x ≠ 0`,
`A.contract x = lam • x`, and `∑ i, x i ^ 2 = 1`
(bilinear normalization $\bm{x}^\top\bm{x} = 1$). -/
def IsEEigenpair (A : Hypermatrix r V R) (lam : R) (x : V → R) : Prop :=
  x ≠ 0 ∧ A.contract x = lam • x ∧ ∑ i : V, x i ^ 2 = 1

/-- Definitional formula for `Hypermatrix.IsEEigenpair`. -/
theorem isEEigenpair_def (A : Hypermatrix r V R) (lam : R) (x : V → R) :
    IsEEigenpair A lam x = (x ≠ 0 ∧ A.contract x = lam • x ∧ ∑ i : V, x i ^ 2 = 1) := rfl

/-- Equivalence characterization of `Hypermatrix.IsEEigenpair`. -/
@[simp, grind =]
theorem isEEigenpair_iff {A : Hypermatrix r V R} {lam : R} {x : V → R} :
    IsEEigenpair A lam x ↔ x ≠ 0 ∧ A.contract x = lam • x ∧ ∑ i : V, x i ^ 2 = 1 := Iff.rfl

/-- The E-spectrum $\mathrm{Spec}_E(\mathcal{A}) \subseteq R$ of an order-`r` hypermatrix
`A`: the set of scalars `lam : R` admitting a normalized E-eigenvector `x : V → R`. -/
def specE (A : Hypermatrix r V R) : Set R :=
  {lam : R | ∃ x : V → R, IsEEigenpair A lam x}

/-- Definitional formula for `Hypermatrix.specE`. -/
theorem specE_def (A : Hypermatrix r V R) :
    specE A = {lam : R | ∃ x : V → R, IsEEigenpair A lam x} := rfl

/-- Membership characterization for `Hypermatrix.specE`. -/
@[simp, grind =]
theorem mem_specE_iff {A : Hypermatrix r V R} {lam : R} :
    lam ∈ specE A ↔ ∃ x : V → R, IsEEigenpair A lam x := Iff.rfl

end EEigenpairs

section ZEigenpairs

variable {r : ℕ} {V : Type*} [Fintype V]

/-- A pair `(lam, x)` is a *Z-eigenpair* (real E-eigenpair) of a real order-`r` hypermatrix
`A : Hypermatrix r V ℝ` if it is a real E-eigenpair of `A`. -/
def IsZEigenpair (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  IsEEigenpair A lam x

/-- Definitional formula for `Hypermatrix.IsZEigenpair`. -/
theorem isZEigenpair_def (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    IsZEigenpair A lam x = IsEEigenpair A lam x := rfl

/-- Equivalence characterization of `Hypermatrix.IsZEigenpair`. -/
@[simp, grind =]
theorem isZEigenpair_iff {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} :
    IsZEigenpair A lam x ↔ x ≠ 0 ∧ A.contract x = lam • x ∧ ∑ i : V, x i ^ 2 = 1 :=
  Iff.rfl

/-- A real pair `(lam, x)` is a Z-eigenpair of `A` iff `((lam : ℂ), (fun i ↦ (x i : ℂ)))` is a
complex E-eigenpair of `A.toComplex`. -/
theorem isZEigenpair_iff_toComplex {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ} :
    IsZEigenpair A lam x ↔ IsEEigenpair A.toComplex (lam : ℂ) (fun i ↦ (x i : ℂ)) := by
  simp only [isZEigenpair_iff, isEEigenpair_iff]
  refine ⟨fun ⟨hne, hcon, hnorm⟩ ↦ ?_, fun ⟨hne, hcon, hnorm⟩ ↦ ?_⟩
  · refine ⟨fun h0 ↦ hne (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i)),
      funext fun i ↦ ?_, ?_⟩
    · rw [Hypermatrix.contract_toComplex, hcon]; simp
    · norm_cast
  · refine ⟨fun h0 ↦ hne (funext fun i ↦ by simp [congrFun h0 i]), funext fun i ↦ ?_, ?_⟩
    · have hi := congrFun hcon i
      rw [Hypermatrix.contract_toComplex, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul] at hi
      exact Complex.ofReal_injective hi
    · have hnorm' : ((∑ i : V, x i ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using hnorm
      exact Complex.ofReal_injective hnorm'

/-- The Z-spectrum $\mathrm{Spec}_Z(\mathcal{A}) \subseteq \mathbb{R}$ of a real order-`r`
hypermatrix `A`. -/
def specZ (A : Hypermatrix r V ℝ) : Set ℝ :=
  {lam : ℝ | ∃ x : V → ℝ, IsZEigenpair A lam x}

/-- Definitional formula for `Hypermatrix.specZ`. -/
theorem specZ_def (A : Hypermatrix r V ℝ) :
    specZ A = {lam : ℝ | ∃ x : V → ℝ, IsZEigenpair A lam x} := rfl

/-- Membership characterization for `Hypermatrix.specZ`. -/
@[simp, grind =]
theorem mem_specZ_iff {A : Hypermatrix r V ℝ} {lam : ℝ} :
    lam ∈ specZ A ↔ ∃ x : V → ℝ, IsZEigenpair A lam x := Iff.rfl

end ZEigenpairs

end Hypermatrix

/-! ### Section 3: Linear Substitutions and Direct-Sum Polynomials -/

namespace MvPolynomial

section LinearSubst

variable {σ τ R K : Type*}

/-- Rectangular linear change of variables substituting `X i ↦ ∑ j : τ, C (A i j) * X j` for a
matrix `A : Matrix σ τ R`. Evaluating the resulting polynomial at `y : τ → R` equals evaluating the
original polynomial at `A *ᵥ y`. -/
noncomputable def rectLinearSubst [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  MvPolynomial.aeval fun i ↦ ∑ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Definitional formula for `MvPolynomial.rectLinearSubst`. -/
theorem rectLinearSubst_def [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) :
    rectLinearSubst A =
      MvPolynomial.aeval fun i ↦ ∑ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j := rfl

/-- Action of `MvPolynomial.rectLinearSubst A` on a single variable `X i`. -/
@[simp, grind =]
theorem rectLinearSubst_X [Fintype τ] [CommSemiring R] (A : Matrix σ τ R) (i : σ) :
    rectLinearSubst A (MvPolynomial.X i) = ∑ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j := by
  simp [rectLinearSubst_def]

/-- Evaluating `MvPolynomial.rectLinearSubst A f` at `y` equals evaluating `f` at `A *ᵥ y`. -/
@[simp, grind =]
theorem eval_rectLinearSubst [Fintype τ] [CommSemiring R] (A : Matrix σ τ R)
    (f : MvPolynomial σ R) (y : τ → R) :
    MvPolynomial.eval y (rectLinearSubst A f) = MvPolynomial.eval (A *ᵥ y) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, Matrix.mulVec, dotProduct]

/-- For a square matrix `A : Matrix σ σ R`, `MvPolynomial.rectLinearSubst A` agrees with
`MvPolynomial.linearSubst A`. -/
theorem rectLinearSubst_eq_linearSubst [Fintype σ] [CommSemiring R] (A : Matrix σ σ R) :
    rectLinearSubst A = MvPolynomial.linearSubst A :=
  MvPolynomial.algHom_ext fun i ↦ by simp

/-- A higher-degree homogeneous form `f : MvPolynomial σ K` (`3 ≤ d`, `char K = 0 ∨ d < char K`)
is a *direct sum* if, after an invertible linear change of variables `M : Matrix σ σ K`, it
becomes a sum of `t ≥ 2` nonzero homogeneous degree-`d` polynomials in pairwise disjoint
variable sets. -/
def IsDirectSum [Fintype σ] [Field K] (f : MvPolynomial σ K) : Prop :=
  ∃ d : ℕ, 3 ≤ d ∧ (ringChar K = 0 ∨ d < ringChar K) ∧ f.IsHomogeneous d ∧
    ∃ (M : Matrix σ σ K), Function.Bijective M.mulVec ∧
      ∃ (t : ℕ) (g : Fin t → MvPolynomial σ K),
        2 ≤ t ∧
        (∀ a, g a ≠ 0 ∧ (g a).IsHomogeneous d) ∧
        Pairwise (fun a b ↦ Disjoint (MvPolynomial.vars (g a)) (MvPolynomial.vars (g b))) ∧
        MvPolynomial.linearSubst M f = ∑ a : Fin t, g a

/-- Definitional formula for `MvPolynomial.IsDirectSum`. -/
theorem isDirectSum_def [Fintype σ] [Field K] (f : MvPolynomial σ K) :
    IsDirectSum f =
      (∃ d : ℕ, 3 ≤ d ∧ (ringChar K = 0 ∨ d < ringChar K) ∧ f.IsHomogeneous d ∧
        ∃ (M : Matrix σ σ K), Function.Bijective M.mulVec ∧
          ∃ (t : ℕ) (g : Fin t → MvPolynomial σ K),
            2 ≤ t ∧
            (∀ a, g a ≠ 0 ∧ (g a).IsHomogeneous d) ∧
            Pairwise (fun a b ↦ Disjoint (MvPolynomial.vars (g a)) (MvPolynomial.vars (g b))) ∧
            MvPolynomial.linearSubst M f = ∑ a : Fin t, g a) := rfl

/-- Equivalence characterization of `MvPolynomial.IsDirectSum`. -/
@[simp, grind =]
theorem isDirectSum_iff [Fintype σ] [Field K] {f : MvPolynomial σ K} :
    IsDirectSum f ↔
      ∃ d : ℕ, 3 ≤ d ∧ (ringChar K = 0 ∨ d < ringChar K) ∧ f.IsHomogeneous d ∧
        ∃ (M : Matrix σ σ K), Function.Bijective M.mulVec ∧
          ∃ (t : ℕ) (g : Fin t → MvPolynomial σ K),
            2 ≤ t ∧
            (∀ a, g a ≠ 0 ∧ (g a).IsHomogeneous d) ∧
            Pairwise (fun a b ↦ Disjoint (MvPolynomial.vars (g a)) (MvPolynomial.vars (g b))) ∧
            MvPolynomial.linearSubst M f = ∑ a : Fin t, g a :=
  Iff.rfl

end LinearSubst

end MvPolynomial

/-! ### Section 4: Normalized Fourier Coordinates, Sums of Roots, and Walsh–Hadamard Matrices -/

namespace Matrix

section BlockDiagUniform

variable {α m n : Type*}

/-- Block diagonal matrix with `k` identical copies of `M : Matrix m n α` on `Fin k × m` by
`Fin k × n`. -/
def blockDiagUniform [Zero α] (k : ℕ) (M : Matrix m n α) : Matrix (Fin k × m) (Fin k × n) α :=
  Matrix.of fun ik jl ↦ if ik.1 = jl.1 then M ik.2 jl.2 else 0

/-- Definitional formula for `Matrix.blockDiagUniform`. -/
theorem blockDiagUniform_def [Zero α] (k : ℕ) (M : Matrix m n α) :
    blockDiagUniform k M = Matrix.of fun ik jl ↦ if ik.1 = jl.1 then M ik.2 jl.2 else 0 := rfl

/-- Entry evaluation formula for `Matrix.blockDiagUniform`. -/
@[simp, grind =]
theorem blockDiagUniform_apply [Zero α] (k : ℕ) (M : Matrix m n α) (i₁ i₂ : Fin k) (x : m)
    (y : n) :
    blockDiagUniform k M (i₁, x) (i₂, y) = if i₁ = i₂ then M x y else 0 := rfl

/-- Diagonal block evaluation for `Matrix.blockDiagUniform`. -/
theorem blockDiagUniform_apply_same [Zero α] (k : ℕ) (M : Matrix m n α) (i : Fin k) (x : m)
    (y : n) :
    blockDiagUniform k M (i, x) (i, y) = M x y := by
  simp [blockDiagUniform_apply]

/-- Off-diagonal block vanishing for `Matrix.blockDiagUniform`. -/
theorem blockDiagUniform_apply_ne [Zero α] (k : ℕ) (M : Matrix m n α) {i₁ i₂ : Fin k}
    (h : i₁ ≠ i₂) (x : m) (y : n) :
    blockDiagUniform k M (i₁, x) (i₂, y) = 0 := by
  simp [blockDiagUniform_apply, h]

end BlockDiagUniform

end Matrix

namespace AddChar

section InnerProd

variable (G : Type*) [Fintype G]

/-- Normalized inner product on $\mathbb{C}^G$:
$\langle \phi, \psi \rangle = |G|^{-1} \sum_{g \in G} \phi(g)\overline{\psi(g)}$. -/
noncomputable def fourierInnerProd (ϕ ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ϕ g * star (ψ g)

/-- Definitional formula for `AddChar.fourierInnerProd`. -/
theorem fourierInnerProd_def (ϕ ψ : G → ℂ) :
    fourierInnerProd G ϕ ψ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ϕ g * star (ψ g) := rfl

end InnerProd

section FourierCoords

variable (G : Type*) [AddCommGroup G] [Fintype G]

/-- The normalized inner product `AddChar.fourierInnerProd G Φ (χ : G → ℂ)` coincides with the
expectation-normalized Fourier transform `AddChar.fourierTransform Φ χ`. -/
theorem fourierInnerProd_eq_fourierTransform (Φ : G → ℂ) (χ : AddChar G ℂ) :
    fourierInnerProd G Φ (χ : G → ℂ) = AddChar.fourierTransform Φ χ := by
  rw [fourierInnerProd_def, AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, Complex.star_def]

end FourierCoords

/-- The Fourier linear form $L_{i, \chi} = \sum_{g \in G} \chi(g) x_{i, g}$ in
`MvPolynomial (Fin k × G) ℂ`. -/
noncomputable def kCayLinearForm {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (i : Fin k) (χ : AddChar G ℂ) : MvPolynomial (Fin k × G) ℂ :=
  ∑ g : G, MvPolynomial.C (χ g) * MvPolynomial.X (i, g)

/-- Definitional formula for `AddChar.kCayLinearForm`. -/
theorem kCayLinearForm_def {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (i : Fin k) (χ : AddChar G ℂ) :
    kCayLinearForm i χ = ∑ g : G, MvPolynomial.C (χ g) * MvPolynomial.X (i, g) := rfl

/-- Evaluation of `AddChar.kCayLinearForm i χ` at `x : Fin k × G → ℂ`. -/
@[simp, grind =]
theorem eval_kCayLinearForm {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    (i : Fin k) (χ : AddChar G ℂ) (x : Fin k × G → ℂ) :
    MvPolynomial.eval x (kCayLinearForm i χ) = ∑ g : G, χ g * x (i, g) := by
  simp [kCayLinearForm_def]

section NormalizedFourier

variable (G : Type*) [AddCommGroup G] [Fintype G]

/-- Normalized Fourier matrix
$U = \bigl(|G|^{-1/2} \chi(g)\bigr)_{\chi \in \widehat{G}, g \in G}$. -/
noncomputable def normalizedFourierMatrix : Matrix (AddChar G ℂ) G ℂ :=
  Matrix.of fun χ g ↦ (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * χ g

/-- Definitional formula for `AddChar.normalizedFourierMatrix`. -/
theorem normalizedFourierMatrix_def :
    normalizedFourierMatrix G =
      Matrix.of fun χ g ↦ (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * χ g := rfl

/-- Entry evaluation formula for `AddChar.normalizedFourierMatrix`. -/
@[simp, grind =]
theorem normalizedFourierMatrix_apply (χ : AddChar G ℂ) (g : G) :
    normalizedFourierMatrix G χ g =
      (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * χ g := rfl

/-- Block-diagonal normalized Fourier matrix $P = \mathrm{diag}(U, \dots, U)$ across `k`
vertex parts. -/
noncomputable def normalizedFourierBlock (k : ℕ) :
    Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℂ :=
  Matrix.blockDiagUniform k (normalizedFourierMatrix G)

/-- Definitional formula for `AddChar.normalizedFourierBlock`. -/
theorem normalizedFourierBlock_def (k : ℕ) :
    normalizedFourierBlock G k = Matrix.blockDiagUniform k (normalizedFourierMatrix G) := rfl

/-- Entry evaluation formula for `AddChar.normalizedFourierBlock`. -/
@[simp, grind =]
theorem normalizedFourierBlock_apply (k : ℕ) (i₁ i₂ : Fin k) (χ : AddChar G ℂ) (g : G) :
    normalizedFourierBlock G k (i₁, χ) (i₂, g) =
      if i₁ = i₂ then normalizedFourierMatrix G χ g else 0 := by
  simp [normalizedFourierBlock_def]

end NormalizedFourier

/-- The set $\Sigma_s(m) = \bigl\{\sum_{i=1}^s \omega_i \neq 0 : \omega_i^m = 1\bigr\}$ of
nonzero `s`-term sums of `m`-th roots of unity. -/
def rootOfUnitySums (m s : ℕ) : Set ℂ :=
  {ζ : ℂ | ∃ ω : Fin s → ℂ, (∀ i : Fin s, ω i ^ m = 1) ∧ ζ = ∑ i : Fin s, ω i ∧ ζ ≠ 0}

/-- Definitional formula for `AddChar.rootOfUnitySums`. -/
theorem rootOfUnitySums_def (m s : ℕ) :
    rootOfUnitySums m s =
      {ζ : ℂ | ∃ ω : Fin s → ℂ, (∀ i : Fin s, ω i ^ m = 1) ∧ ζ = ∑ i : Fin s, ω i ∧ ζ ≠ 0} :=
  rfl

/-- Membership characterization for `AddChar.rootOfUnitySums`. -/
@[simp, grind =]
theorem mem_rootOfUnitySums_iff {m s : ℕ} {ζ : ℂ} :
    ζ ∈ rootOfUnitySums m s ↔
      ∃ ω : Fin s → ℂ, (∀ i : Fin s, ω i ^ m = 1) ∧ ζ = ∑ i : Fin s, ω i ∧ ζ ≠ 0 :=
  Iff.rfl

private lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have mod2 (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rw [← pow_add, mod2 (a + b).val, mod2 (a.val + b.val),
    show (a + b).val % 2 = (a.val + b.val) % 2 by revert a b; decide]

/-- The Walsh character $\chi_g(h) = (-1)^{g \cdot h}$ on $\mathbb{F}_2^m = (\mathrm{Fin}\;m \to
\mathrm{ZMod}\;2)$. -/
def walshChar {m : ℕ} (g : Fin m → ZMod 2) : AddChar (Fin m → ZMod 2) ℂ where
  toFun h := (-1 : ℂ) ^ (g ⬝ᵥ h).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [dotProduct_add]
    exact neg_one_pow_val_add (g ⬝ᵥ a) (g ⬝ᵥ b)

/-- Definitional formula for `AddChar.walshChar`. -/
theorem walshChar_def {m : ℕ} (g : Fin m → ZMod 2) :
    (walshChar g : (Fin m → ZMod 2) → ℂ) = fun h ↦ (-1 : ℂ) ^ (g ⬝ᵥ h).val := rfl

/-- Pointwise evaluation formula for `AddChar.walshChar`. -/
@[simp, grind =]
theorem walshChar_apply {m : ℕ} (g h : Fin m → ZMod 2) :
    walshChar g h = (-1 : ℂ) ^ (g ⬝ᵥ h).val := rfl

end AddChar

namespace Matrix

/-- The normalized real Walsh–Hadamard matrix
$2^{-m/2}\bigl((-1)^{g \cdot h}\bigr)_{g, h \in \mathbb{Z}_2^m}$. -/
noncomputable def walshHadamardMatrix (m : ℕ) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ :=
  Matrix.of fun g h ↦ (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (-1 : ℝ) ^ (g ⬝ᵥ h).val

/-- Definitional formula for `Matrix.walshHadamardMatrix`. -/
theorem walshHadamardMatrix_def (m : ℕ) :
    walshHadamardMatrix m =
      Matrix.of fun g h ↦ (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (-1 : ℝ) ^ (g ⬝ᵥ h).val := rfl

/-- Entry evaluation formula for `Matrix.walshHadamardMatrix`. -/
@[simp, grind =]
theorem walshHadamardMatrix_apply (m : ℕ) (g h : Fin m → ZMod 2) :
    walshHadamardMatrix m g h = (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (-1 : ℝ) ^ (g ⬝ᵥ h).val := rfl

end Matrix

namespace AddCommGroup

/-- An additive abelian group `A` is an *elementary abelian $2$-group* if every nonzero element
has additive order `2` (including the trivial group). -/
def IsElementaryAbelianTwoGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, x ≠ 0 → addOrderOf x = 2

/-- Definitional formula for `AddCommGroup.IsElementaryAbelianTwoGroup`. -/
theorem isElementaryAbelianTwoGroup_def (A : Type*) [AddCommGroup A] :
    IsElementaryAbelianTwoGroup A = ∀ x : A, x ≠ 0 → addOrderOf x = 2 := rfl

/-- Characterization of `AddCommGroup.IsElementaryAbelianTwoGroup`. -/
@[simp, grind =]
theorem isElementaryAbelianTwoGroup_iff {A : Type*} [AddCommGroup A] :
    IsElementaryAbelianTwoGroup A ↔ ∀ x : A, x ≠ 0 → addOrderOf x = 2 := Iff.rfl

end AddCommGroup

end Papers.arxiv_2610_28177
