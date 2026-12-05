module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions and Spectral Foundations for Quantum Relative `α`-Entropies

This module formalizes the foundational definitions, spectral representations, Schatten-norm
identities, doubly stochastic eigenbasis overlap matrices, and support-subspace characterizations
from `arXiv:2604.06908v1` (`Quantum_relative_alpha_enropy.tex`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_06908.quantumRelAlphaEntropyReal` and
  `Papers.arxiv_2604_06908.quantumRelAlphaEntropy`: finite-branch real formula and extended-real
  quantum relative `α`-entropy `S_α(ρ ‖ σ)`.
- `Papers.arxiv_2604_06908.IsSpectralDecomp`: orthonormal eigenbasis spectral decomposition
  predicate for positive semidefinite matrices, together with functional-calculus, real-power, and
  trace formulas (`trace_mul_rpow_sub_one_of_isSpectralDecomp`,
  `re_trace_mul_rpow_sub_one_of_isSpectralDecomp`, `re_trace_mul_rpow_sub_one`,
  `quantumRelAlphaEntropyReal_eq_spectral_sum`).
- `Papers.arxiv_2604_06908.overlapMatrix` and
  `Papers.arxiv_2604_06908.overlapMatrix_mem_doublyStochastic`: doubly stochastic transition
  matrix `M_{ij} = ‖⟪x_i, y_j⟫‖²` between two orthonormal eigenbases.
- `Papers.arxiv_2604_06908.schattenNorm_rpow_eq_re_trace_rpow`,
  `Papers.arxiv_2604_06908.quantumRelAlphaEntropyReal_eq_trace_rpow`, and
  `Papers.arxiv_2604_06908.quantumRelAlphaEntropyReal_eq_schattenNorm`: trace and Schatten
  `α`-norm rewrites of `S_α(ρ ‖ σ)`.
- `Papers.arxiv_2604_06908.supportSubspace`, `Papers.arxiv_2604_06908.kerSubspace`,
  `Papers.arxiv_2604_06908.IsHermitian.supportSubspace_le_iff_ortho`, and
  `Papers.arxiv_2604_06908.supportSubspace_le_iff_basis_inner_eq_zero`: support-subspace,
  kernel-subspace, and eigenbasis orthogonality characterizations.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`:
- Definition 1, Equations `(quantumjonesetal)` and
  `(1:quantumjones1)`: `quantumRelAlphaEntropyReal`, `quantumRelAlphaEntropy`,
  `schattenNorm_rpow_eq_re_trace_rpow`, `quantumRelAlphaEntropyReal_eq_trace_rpow`,
  `quantumRelAlphaEntropyReal_eq_schattenNorm`.
- Lemma 2, Equations `(1eq:traceeq)` and `(quantumjones2)`:
  `IsSpectralDecomp`, `trace_mul_rpow_sub_one_of_isSpectralDecomp`,
  `re_trace_mul_rpow_sub_one_of_isSpectralDecomp`, `re_trace_mul_rpow_sub_one`,
  `quantumRelAlphaEntropyReal_eq_spectral_sum`, `overlapMatrix`,
  `overlapMatrix_mem_doublyStochastic`.
- Lemma 3: `supportSubspace`, `kerSubspace`,
  `kerSubspace_le_iff_ker_mulVecLin_le`, `IsHermitian.kerSubspace_eq_orthogonal_supportSubspace`,
  `IsHermitian.supportSubspace_eq_orthogonal_kerSubspace`,
  `IsSpectralDecomp.mem_kerSubspace_basis_iff`, `IsSpectralDecomp.mem_supportSubspace_basis_iff`,
  `IsHermitian.supportSubspace_le_iff_kerSubspace_le`,
  `IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le`,
  `quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le`,
  `IsHermitian.supportSubspace_le_iff_inner_eq_zero`,
  `IsHermitian.supportSubspace_le_iff_ortho`,
  `supportSubspace_le_iff_basis_inner_eq_zero`,
  `supportSubspace_le_iff_eigenval_inner_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix Filter Topology
open scoped InnerProductSpace MatrixOrder ComplexOrder

/-! ### Quantum Relative `α`-Entropy -/

section QuantumRelAlphaEntropy

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Real-valued formula for the quantum relative `α`-entropy on the support-dominated branch:
`α / (1 - α) * log (re Tr(ρ σ^(α - 1))) - 1 / (1 - α) * log (re Tr(ρ^α)) + log (re Tr(σ^α))`. -/
noncomputable def quantumRelAlphaEntropyReal (α : ℝ) (ρ σ : Matrix n n 𝕜) : ℝ :=
  α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace) -
    1 / (1 - α) * Real.log (RCLike.re (ρ ^ α).trace) +
    Real.log (RCLike.re (σ ^ α).trace)

/-- Definitional expansion of `quantumRelAlphaEntropyReal`. -/
theorem quantumRelAlphaEntropyReal_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace) -
        1 / (1 - α) * Real.log (RCLike.re (ρ ^ α).trace) +
        Real.log (RCLike.re (σ ^ α).trace) := by
  rfl

/-- Extended-real quantum relative `α`-entropy `S_α(ρ ‖ σ)`, equal to
`quantumRelAlphaEntropyReal α ρ σ` when `ker σ ≤ ker ρ` (equivalently `supp ρ ≤ supp σ` for
Hermitian matrices) and `⊤` otherwise. -/
noncomputable def quantumRelAlphaEntropy (α : ℝ) (ρ σ : Matrix n n 𝕜) : EReal :=
  let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
    Classical.propDecidable _
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    (quantumRelAlphaEntropyReal α ρ σ : EReal)
  else ⊤

/-- Definitional expansion of `quantumRelAlphaEntropy`. -/
theorem quantumRelAlphaEntropy_def (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumRelAlphaEntropy α ρ σ =
      (let _ : Decidable (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :=
        Classical.propDecidable _
      if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
        (quantumRelAlphaEntropyReal α ρ σ : EReal)
      else ⊤) := by
  rw [quantumRelAlphaEntropy]

/-- On the support-dominated branch `ker σ ≤ ker ρ`, `quantumRelAlphaEntropy` coerces
`quantumRelAlphaEntropyReal`. -/
theorem quantumRelAlphaEntropy_of_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropy α ρ σ = (quantumRelAlphaEntropyReal α ρ σ : EReal) := by
  classical
  rw [quantumRelAlphaEntropy_def]
  dsimp only
  exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- Outside the support-dominated branch `ker σ ≤ ker ρ`, `quantumRelAlphaEntropy` equals `⊤`. -/
theorem quantumRelAlphaEntropy_of_not_ker_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropy α ρ σ = ⊤ := by
  classical
  rw [quantumRelAlphaEntropy_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- `quantumRelAlphaEntropy α ρ σ` equals `⊤` if and only if `¬(ker σ ≤ ker ρ)`. -/
@[simp]
theorem quantumRelAlphaEntropy_eq_top_iff {α : ℝ} {ρ σ : Matrix n n 𝕜} :
    quantumRelAlphaEntropy α ρ σ = ⊤ ↔
      ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  classical
  rw [quantumRelAlphaEntropy_def]
  dsimp only
  split_ifs with h <;> simp [h]

/-- `quantumRelAlphaEntropy α ρ σ` never takes the value `⊥`. -/
@[simp]
theorem quantumRelAlphaEntropy_ne_bot (α : ℝ) (ρ σ : Matrix n n 𝕜) :
    quantumRelAlphaEntropy α ρ σ ≠ ⊥ := by
  classical
  rw [quantumRelAlphaEntropy_def]
  dsimp only
  split_ifs <;> simp

end QuantumRelAlphaEntropy

/-! ### Orthonormal Spectral Decompositions, Trace Identities, and Overlap Matrices -/

section SpectralDecomp

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `IsSpectralDecomp A p x` states that the matrix `A` acts diagonally with nonnegative real
eigenvalues `p : n → ℝ` on the orthonormal basis `x` of `EuclideanSpace 𝕜 n`, i.e.
`A = ∑ᵢ pᵢ |xᵢ⟩⟨xᵢ|` with `pᵢ ≥ 0`. -/
structure IsSpectralDecomp
    (A : Matrix n n 𝕜) (p : n → ℝ) (x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) : Prop where
  /-- Every eigenvalue `p i` is nonnegative. -/
  nonneg : ∀ i, 0 ≤ p i
  /-- Each basis vector `x i` is an eigenvector of `A.toEuclideanLin` with eigenvalue `p i`. -/
  toEuclideanLin_apply : ∀ i, A.toEuclideanLin (x i) = (p i : 𝕜) • x i

/-- Characterization of `IsSpectralDecomp` as a conjunction of nonnegativity and the eigenvector
equations. -/
theorem isSpectralDecomp_iff
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)} :
    IsSpectralDecomp A p x ↔
      (∀ i, 0 ≤ p i) ∧ ∀ i, A.toEuclideanLin (x i) = (p i : 𝕜) • x i :=
  ⟨fun h ↦ ⟨h.nonneg, h.toEuclideanLin_apply⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every positive semidefinite matrix admits its canonical `IsSpectralDecomp` given by
`hA.1.eigenvalues` and `hA.1.eigenvectorBasis`. -/
theorem PosSemidef.isSpectralDecomp
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    IsSpectralDecomp A hA.1.eigenvalues hA.1.eigenvectorBasis :=
  ⟨hA.eigenvalues_nonneg, hA.1.toEuclideanLin_eigenvectorBasis⟩

private lemma trace_eq_sum_inner_orthonormalBasis
    (M : Matrix n n 𝕜) (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    M.trace = ∑ i, ⟪b i, M.toEuclideanLin (b i)⟫_𝕜 := by
  let e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := EuclideanSpace.basisFun n 𝕜
  have hM : M.trace = ∑ k, ⟪e k, M.toEuclideanLin (e k)⟫_𝕜 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [diag_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
    have hek : (e k).ofLp = Pi.single k 1 := by simp [e]
    simp [hek, mulVec_single, dotProduct, Pi.single_apply]
  rw [hM]
  have expand (k : n) :
      ⟪e k, M.toEuclideanLin (e k)⟫_𝕜 =
        ∑ i, ⟪b i, e k⟫_𝕜 * ⟪e k, M.toEuclideanLin (b i)⟫_𝕜 := by
    nth_rw 2 [← b.sum_repr' (e k)]
    simp only [map_sum, LinearMap.map_smul, inner_sum, inner_smul_right]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact e.sum_inner_mul_inner (b i) (M.toEuclideanLin (b i))

/-- Any matrix admitting an `IsSpectralDecomp` is Hermitian. -/
theorem IsSpectralDecomp.isHermitian
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) : A.IsHermitian := by
  rw [← isSymmetric_toEuclideanLin_iff]
  intro u v
  have hu : A.toEuclideanLin u = ∑ i, ⟪x i, u⟫_𝕜 • (p i : 𝕜) • x i := by
    conv_lhs => rw [← x.sum_repr' u]
    simp only [map_sum, LinearMap.map_smul, hx.toEuclideanLin_apply]
  have hv : A.toEuclideanLin v = ∑ i, ⟪x i, v⟫_𝕜 • (p i : 𝕜) • x i := by
    conv_lhs => rw [← x.sum_repr' v]
    simp only [map_sum, LinearMap.map_smul, hx.toEuclideanLin_apply]
  rw [hu, hv, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    RCLike.conj_ofReal, inner_conj_symm]
  ring

/-- Any matrix admitting an `IsSpectralDecomp` is positive semidefinite. -/
theorem IsSpectralDecomp.posSemidef
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) : A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hx.isHermitian, fun v ↦ ?_⟩
  let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  have hinner : star v ⬝ᵥ A *ᵥ v = ⟪u, A.toEuclideanLin u⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner]
  have hu : A.toEuclideanLin u = ∑ i, ⟪x i, u⟫_𝕜 • (p i : 𝕜) • x i := by
    conv_lhs => rw [← x.sum_repr' u]
    simp only [map_sum, LinearMap.map_smul, hx.toEuclideanLin_apply]
  rw [hu, inner_sum]
  have hsum :
      ∑ i, ⟪u, ⟪x i, u⟫_𝕜 • (p i : 𝕜) • x i⟫_𝕜 =
        ∑ i, ((p i * ‖⟪x i, u⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm u (x i),
      mul_left_comm (⟪x i, u⟫_𝕜), mul_comm ⟪x i, u⟫_𝕜 _, RCLike.conj_mul,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
  rw [hsum, ← RCLike.ofReal_sum, RCLike.nonneg_iff]
  refine ⟨?_, by simp⟩
  simp only [RCLike.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx.nonneg i) (sq_nonneg _)

/-- Under `IsSpectralDecomp A p x`, `A.trace = ∑ i, (p i : 𝕜)`. -/
theorem IsSpectralDecomp.trace_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) :
    A.trace = ∑ i, (p i : 𝕜) := by
  rw [trace_eq_sum_inner_orthonormalBasis A x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx.toEuclideanLin_apply i, inner_smul_right, inner_self_eq_norm_sq_to_K, x.norm_eq_one i,
    RCLike.ofReal_one, one_pow, mul_one]

/-- Under `IsSpectralDecomp A p x`, `RCLike.re A.trace = ∑ i, p i`. -/
theorem IsSpectralDecomp.re_trace_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) :
    RCLike.re A.trace = ∑ i, p i := by
  rw [hx.trace_eq_sum, map_sum]
  simp only [RCLike.ofReal_re]

section SpectralCFC

/-- Under `IsSpectralDecomp A p x`, the continuous functional calculus `cfc f A` acts on each
basis vector `x i` with eigenvalue `f (p i)`. -/
theorem IsSpectralDecomp.toEuclideanLin_cfc_apply
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (f : ℝ → ℝ) (i : n) :
    (cfc f A).toEuclideanLin (x i) = (f (p i) : 𝕜) • x i :=
  hx.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hx.toEuclideanLin_apply i)

/-- Under `IsSpectralDecomp A p x`, the matrix real power `A ^ r` acts on each basis vector `x i`
with eigenvalue `p i ^ r`. -/
theorem IsSpectralDecomp.toEuclideanLin_rpow_apply
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (r : ℝ) (i : n) :
    (A ^ r).toEuclideanLin (x i) = ((p i ^ r : ℝ) : 𝕜) • x i := by
  have h0 : 0 ≤ A := nonneg_iff_posSemidef.mpr hx.posSemidef
  rw [CFC.rpow_eq_cfc_real h0]
  exact hx.toEuclideanLin_cfc_apply (fun t : ℝ ↦ t ^ r) i

/-- If `IsSpectralDecomp A p x`, then `A ^ r` has spectral decomposition with eigenvalues
`fun i ↦ p i ^ r` on the same orthonormal basis `x`. -/
theorem IsSpectralDecomp.rpow
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (r : ℝ) :
    IsSpectralDecomp (A ^ r) (fun i ↦ p i ^ r) x :=
  ⟨fun i ↦ Real.rpow_nonneg (hx.nonneg i) r, hx.toEuclideanLin_rpow_apply r⟩

/-- Under `IsSpectralDecomp A p x`, `(cfc f A).trace = ∑ i, (f (p i) : 𝕜)`. -/
theorem IsSpectralDecomp.trace_cfc_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (p i) : 𝕜) := by
  rw [trace_eq_sum_inner_orthonormalBasis (cfc f A) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx.toEuclideanLin_cfc_apply f i, inner_smul_right, inner_self_eq_norm_sq_to_K,
    x.norm_eq_one i, RCLike.ofReal_one, one_pow, mul_one]

/-- Under `IsSpectralDecomp A p x`, `RCLike.re (cfc f A).trace = ∑ i, f (p i)`. -/
theorem IsSpectralDecomp.re_trace_cfc_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (f : ℝ → ℝ) :
    RCLike.re (cfc f A).trace = ∑ i, f (p i) := by
  rw [hx.trace_cfc_eq_sum f, map_sum]
  simp only [RCLike.ofReal_re]

/-- Under `IsSpectralDecomp A p x`, `(A ^ r).trace = ∑ i, ((p i ^ r : ℝ) : 𝕜)`. -/
theorem IsSpectralDecomp.trace_rpow_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (r : ℝ) :
    (A ^ r).trace = ∑ i, ((p i ^ r : ℝ) : 𝕜) :=
  (hx.rpow r).trace_eq_sum

/-- Under `IsSpectralDecomp A p x`, `RCLike.re (A ^ r).trace = ∑ i, p i ^ r`. -/
theorem IsSpectralDecomp.re_trace_rpow_eq_sum
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (r : ℝ) :
    RCLike.re (A ^ r).trace = ∑ i, p i ^ r :=
  (hx.rpow r).re_trace_eq_sum

private lemma toEuclideanLin_mul_apply (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  simp [toLpLin_apply, mulVec_mulVec]

/-- General two-basis functional-calculus trace identity: if `IsSpectralDecomp ρ p x` and
`IsSpectralDecomp σ q y`, then
`Tr(cfc f ρ * cfc g σ) = ∑ᵢ ∑ⱼ f(pᵢ) g(qⱼ) ‖⟪xᵢ, yⱼ⟫‖²`. -/
theorem trace_cfc_mul_cfc_of_isSpectralDecomp
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (f g : ℝ → ℝ) :
    (cfc f ρ * cfc g σ).trace =
      ∑ i, ∑ j, ((f (p i) * g (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [trace_eq_sum_inner_orthonormalBasis (cfc f ρ * cfc g σ) y]
  have hstep (j : n) :
      ⟪y j, (cfc f ρ * cfc g σ).toEuclideanLin (y j)⟫_𝕜 =
        ∑ i, ((f (p i) * g (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hmul :
        (cfc f ρ * cfc g σ).toEuclideanLin (y j) =
          (g (q j) : 𝕜) • (cfc f ρ).toEuclideanLin (y j) := by
      rw [toEuclideanLin_mul_apply, hy.toEuclideanLin_cfc_apply g j, LinearMap.map_smul]
    rw [hmul, inner_smul_right]
    have hparseval := x.sum_inner_mul_inner (y j) ((cfc f ρ).toEuclideanLin (y j))
    rw [← hparseval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsymm : ⟪x i, (cfc f ρ).toEuclideanLin (y j)⟫_𝕜 = (f (p i) : 𝕜) * ⟪x i, y j⟫_𝕜 := by
      have hH : (cfc f ρ).IsHermitian :=
        isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (R := ℝ) f ρ)
      rw [← isSymmetric_toEuclideanLin_iff.mpr hH (x i) (y j),
        hx.toEuclideanLin_cfc_apply f i, inner_smul_left, RCLike.conj_ofReal]
    rw [hsymm, ← inner_conj_symm (y j) (x i)]
    calc
      (g (q j) : 𝕜) * (starRingEnd 𝕜 ⟪x i, y j⟫_𝕜 * ((f (p i) : 𝕜) * ⟪x i, y j⟫_𝕜)) =
          (f (p i) : 𝕜) * (g (q j) : 𝕜) * (starRingEnd 𝕜 ⟪x i, y j⟫_𝕜 * ⟪x i, y j⟫_𝕜) := by
        ring
      _ = ((f (p i) * g (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_pow]
  simp_rw [hstep]
  exact Finset.sum_comm

/-- Real-part version of `trace_cfc_mul_cfc_of_isSpectralDecomp`. -/
theorem re_trace_cfc_mul_cfc_of_isSpectralDecomp
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (f g : ℝ → ℝ) :
    RCLike.re (cfc f ρ * cfc g σ).trace =
      ∑ i, ∑ j, f (p i) * g (q j) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  rw [trace_cfc_mul_cfc_of_isSpectralDecomp hx hy f g]
  simp only [map_sum, RCLike.ofReal_re]

/-- Spectral trace identity for `Tr(ρ * σ ^ (α - 1))` over `𝕜`. -/
theorem trace_mul_rpow_sub_one_of_isSpectralDecomp
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (α : ℝ) :
    (ρ * σ ^ (α - 1)).trace =
      ∑ i, ∑ j, ((p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  have hρ_id : cfc (id : ℝ → ℝ) ρ = ρ := cfc_id' ℝ ρ hx.isHermitian.isSelfAdjoint
  have hσ_rpow : σ ^ (α - 1) = cfc (fun t : ℝ ↦ t ^ (α - 1)) σ :=
    CFC.rpow_eq_cfc_real (nonneg_iff_posSemidef.mpr hy.posSemidef)
  rw [← hρ_id, hσ_rpow, trace_cfc_mul_cfc_of_isSpectralDecomp hx hy id (fun t : ℝ ↦ t ^ (α - 1))]
  rfl

/-- Real spectral trace identity for `re Tr(ρ * σ ^ (α - 1))`. -/
theorem re_trace_mul_rpow_sub_one_of_isSpectralDecomp
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (α : ℝ) :
    RCLike.re (ρ * σ ^ (α - 1)).trace =
      ∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  rw [trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α]
  simp only [map_sum, RCLike.ofReal_re]

/-- Canonical eigenbasis specialization of the spectral trace identity for arbitrary positive
semidefinite matrices `ρ` and `σ`. -/
theorem re_trace_mul_rpow_sub_one
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (α : ℝ) :
    RCLike.re (ρ * σ ^ (α - 1)).trace =
      ∑ i, ∑ j, hρ.1.eigenvalues i * hσ.1.eigenvalues j ^ (α - 1) *
        ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 :=
  re_trace_mul_rpow_sub_one_of_isSpectralDecomp
    (PosSemidef.isSpectralDecomp hρ) (PosSemidef.isSpectralDecomp hσ) α

/-- Spectral representation of `quantumRelAlphaEntropyReal` for arbitrary spectral decompositions
`IsSpectralDecomp ρ p x` and `IsSpectralDecomp σ q y`. -/
theorem quantumRelAlphaEntropyReal_eq_spectral_sum
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (α : ℝ) :
    quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2) -
        1 / (1 - α) * Real.log (∑ i, p i ^ α) +
        Real.log (∑ j, q j ^ α) := by
  rw [quantumRelAlphaEntropyReal_def, re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α,
    hx.re_trace_rpow_eq_sum α, hy.re_trace_rpow_eq_sum α]

end SpectralCFC

end SpectralDecomp

/-! ### Doubly Stochastic Overlap Matrix -/

section OverlapMatrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Eigenbasis overlap matrix `M_{ij} = ‖⟪xᵢ, yⱼ⟫‖²` associated with two orthonormal bases `x`
and `y` of `EuclideanSpace 𝕜 n`. -/
noncomputable def overlapMatrix
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ‖⟪x i, y j⟫_𝕜‖ ^ 2

/-- Definitional expansion of `overlapMatrix`. -/
theorem overlapMatrix_def
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    overlapMatrix x y = Matrix.of fun i j ↦ ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  rfl

/-- Entrywise formula for `overlapMatrix`. -/
@[simp]
theorem overlapMatrix_apply
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (i j : n) :
    overlapMatrix x y i j = ‖⟪x i, y j⟫_𝕜‖ ^ 2 := by
  rfl

/-- Every entry of `overlapMatrix x y` is nonnegative. -/
theorem overlapMatrix_nonneg
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (i j : n) :
    0 ≤ overlapMatrix x y i j :=
  sq_nonneg _

/-- Each row of `overlapMatrix x y` sums to `1` by Parseval's identity. -/
theorem sum_overlapMatrix_right
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (i : n) :
    ∑ j, overlapMatrix x y i j = 1 := by
  have hsymm : ∑ j, overlapMatrix x y i j = ∑ j, ‖⟪y j, x i⟫_𝕜‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [overlapMatrix_apply, norm_inner_symm]
  rw [hsymm, y.sum_sq_norm_inner_right (x i), x.norm_eq_one i, one_pow]

/-- Each column of `overlapMatrix x y` sums to `1` by Parseval's identity. -/
theorem sum_overlapMatrix_left
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (j : n) :
    ∑ i, overlapMatrix x y i j = 1 := by
  have hsymm : ∑ i, overlapMatrix x y i j = ∑ i, overlapMatrix y x j i :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [overlapMatrix_apply, norm_inner_symm]
  rw [hsymm, sum_overlapMatrix_right]

/-- The overlap matrix `overlapMatrix x y` of two orthonormal bases is doubly stochastic. -/
theorem overlapMatrix_mem_doublyStochastic [DecidableEq n]
    (x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    overlapMatrix x y ∈ doublyStochastic ℝ n :=
  mem_doublyStochastic_iff_sum.mpr
    ⟨overlapMatrix_nonneg x y, sum_overlapMatrix_right x y, sum_overlapMatrix_left x y⟩

end OverlapMatrix

/-! ### Positivity of Spectral Traces and Schatten-Norm Rewrite -/

/-- Under kernel inclusion `ker σ ≤ ker ρ`, if `⟪x i, y j⟫ ≠ 0` and `q j = 0`, then `p i = 0`. -/
theorem eigenval_eq_zero_of_ker_le_of_inner_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {i j : n} (hij : ⟪x i, y j⟫_𝕜 ≠ 0) (hq : q j = 0) :
    p i = 0 := by
  have hσyj : σ.toEuclideanLin (y j) = 0 := by
    rw [hy.toEuclideanLin_apply j, hq, RCLike.ofReal_zero, zero_smul]
  have hmem_σ : (y j).ofLp ∈ LinearMap.ker σ.mulVecLin := by
    rw [LinearMap.mem_ker]
    exact congrArg WithLp.ofLp hσyj
  have hmem_ρ : (y j).ofLp ∈ LinearMap.ker ρ.mulVecLin := hker hmem_σ
  have hρyj : ρ.toEuclideanLin (y j) = 0 := by
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply]
    exact LinearMap.mem_ker.mp hmem_ρ
  have h0 : (p i : 𝕜) * ⟪x i, y j⟫_𝕜 = 0 := by
    calc
      (p i : 𝕜) * ⟪x i, y j⟫_𝕜 = ⟪(p i : 𝕜) • x i, y j⟫_𝕜 := by
        rw [inner_smul_left, RCLike.conj_ofReal]
      _ = ⟪ρ.toEuclideanLin (x i), y j⟫_𝕜 := by rw [hx.toEuclideanLin_apply i]
      _ = ⟪x i, ρ.toEuclideanLin (y j)⟫_𝕜 :=
        isSymmetric_toEuclideanLin_iff.mpr hx.isHermitian (x i) (y j)
      _ = 0 := by rw [hρyj, inner_zero_right]
  exact RCLike.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hij)

/-- If `ρ ≠ 0` and `ker σ ≤ ker ρ`, then `σ ≠ 0`. -/
theorem ne_zero_of_ne_zero_of_ker_le {𝕜 m n : Type*} [CommSemiring 𝕜] [Fintype n]
    {ρ σ : Matrix m n 𝕜} (hρ0 : ρ ≠ 0)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    σ ≠ 0 := by
  rintro rfl
  apply hρ0
  ext i j
  classical
  have hmem : Pi.single j (1 : 𝕜) ∈ LinearMap.ker (0 : Matrix m n 𝕜).mulVecLin := by simp
  have hρv := LinearMap.mem_ker.mp (hker hmem)
  simpa [mulVec_single] using congrFun hρv i

/-- For a nonzero matrix `A` and `0 < α`, the Schatten `α`-quasinorm is strictly positive. -/
theorem schattenNorm_pos_of_ne_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {α : ℝ} (hα : 0 < α) {A : Matrix m n 𝕜} (hA0 : A ≠ 0) :
    0 < schattenNorm α A :=
  lt_of_le_of_ne (schattenNorm_nonneg α A) (Ne.symm (mt (schattenNorm_eq_zero_iff hα).mp hA0))

section SpectralCFC

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For a nonzero positive semidefinite matrix `ρ` and any `α : ℝ`, `0 < re Tr(ρ ^ α)`. -/
theorem re_trace_rpow_pos_of_posSemidef_ne_zero
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (α : ℝ) :
    0 < RCLike.re (ρ ^ α).trace := by
  rw [(PosSemidef.isSpectralDecomp hρ).re_trace_rpow_eq_sum α]
  have heig_ne : hρ.1.eigenvalues ≠ 0 := mt hρ.1.eigenvalues_eq_zero_iff.mp hρ0
  obtain ⟨i₀, hi₀⟩ : ∃ i, hρ.1.eigenvalues i ≠ 0 := Function.ne_iff.mp heig_ne
  have hpos : 0 < hρ.1.eigenvalues i₀ :=
    lt_of_le_of_ne (hρ.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (hρ.eigenvalues_nonneg i) α)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos hpos α⟩

/-- Under kernel inclusion `ker σ ≤ ker ρ`, if `ρ` is nonzero and `ρ, σ` are positive
semidefinite, then `0 < re Tr(ρ * σ ^ (α - 1))` for every `α : ℝ`. -/
theorem re_trace_mul_rpow_pos_of_ker_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) (α : ℝ) :
    0 < RCLike.re (ρ * σ ^ (α - 1)).trace := by
  have hx := PosSemidef.isSpectralDecomp hρ
  have hy := PosSemidef.isSpectralDecomp hσ
  rw [re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α]
  have heig_ne : hρ.1.eigenvalues ≠ 0 := mt hρ.1.eigenvalues_eq_zero_iff.mp hρ0
  obtain ⟨i₀, hi₀⟩ : ∃ i, hρ.1.eigenvalues i ≠ 0 := Function.ne_iff.mp heig_ne
  have hpi₀ : 0 < hρ.1.eigenvalues i₀ :=
    lt_of_le_of_ne (hρ.eigenvalues_nonneg i₀) (Ne.symm hi₀)
  have hsum1 : ∑ j, ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 :=
    sum_overlapMatrix_right hρ.1.eigenvectorBasis hσ.1.eigenvectorBasis i₀
  have hex_j : ∃ j, ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 ≠ 0 := by
    by_contra! hall
    have : (0 : ℝ) = 1 := by simpa [hall] using hsum1.symm
    norm_num at this
  obtain ⟨j₀, hj₀_sq⟩ := hex_j
  have hj₀_inner : ⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j₀⟫_𝕜 ≠ 0 := by
    intro h0; simp [h0] at hj₀_sq
  have hqj₀_ne : hσ.1.eigenvalues j₀ ≠ 0 := fun hq0 ↦
    hi₀ (eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hj₀_inner hq0)
  have hqj₀ : 0 < hσ.1.eigenvalues j₀ :=
    lt_of_le_of_ne (hσ.eigenvalues_nonneg j₀) (Ne.symm hqj₀_ne)
  have hsq_pos : 0 < ‖⟪hρ.1.eigenvectorBasis i₀, hσ.1.eigenvectorBasis j₀⟫_𝕜‖ ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj₀_sq)
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hρ.eigenvalues_nonneg i)
      (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) _)) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.sum_pos' (fun j _ ↦
    mul_nonneg (mul_nonneg (hρ.eigenvalues_nonneg i₀)
      (Real.rpow_nonneg (hσ.eigenvalues_nonneg j) _)) (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀,
      mul_pos (mul_pos hpi₀ (Real.rpow_pos_of_pos hqj₀ (α - 1))) hsq_pos⟩

/-- For a positive semidefinite matrix `A` and `0 < α`,
`schattenNorm α A ^ α = RCLike.re (A ^ α).trace`. -/
theorem schattenNorm_rpow_eq_re_trace_rpow
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {α : ℝ} (hα : 0 < α) :
    schattenNorm α A ^ α = RCLike.re (A ^ α).trace := by
  have htr_nn : 0 ≤ RCLike.re (A ^ α).trace := by
    rw [(PosSemidef.isSpectralDecomp hA).re_trace_rpow_eq_sum α]
    exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hA.eigenvalues_nonneg i) α
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hA, ← Real.rpow_mul htr_nn,
    one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Single-logarithm trace-power rewrite of `quantumRelAlphaEntropyReal` on the support-dominated
branch for `0 < α`, `α ≠ 1`, and nonzero positive semidefinite `ρ`. -/
theorem quantumRelAlphaEntropyReal_eq_trace_rpow
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (RCLike.re (ρ * σ ^ (α - 1)).trace *
        (RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) *
        (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α))) := by
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hT : 0 < RCLike.re (ρ * σ ^ (α - 1)).trace :=
    re_trace_mul_rpow_pos_of_ker_le hρ hρ0 hσ hker α
  have hA : 0 < RCLike.re (ρ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hρ hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hσ hσ0 α
  have hAr : 0 < (RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) :=
    Real.rpow_pos_of_pos hA _
  have hBr : 0 < (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α)) :=
    Real.rpow_pos_of_pos hB _
  rw [quantumRelAlphaEntropyReal_def, Real.log_mul (mul_pos hT hAr).ne' hBr.ne',
    Real.log_mul hT.ne' hAr.ne', Real.log_rpow hA, Real.log_rpow hB]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [h1α, hα0]
  ring

/-- Schatten `α`-norm rewrite of `quantumRelAlphaEntropyReal` on the support-dominated branch for
`0 < α`, `α ≠ 1`, and nonzero positive semidefinite `ρ`. -/
theorem quantumRelAlphaEntropyReal_eq_schattenNorm
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hρ0 : ρ ≠ 0) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    quantumRelAlphaEntropyReal α ρ σ =
      α / (1 - α) * Real.log (RCLike.re
        (((schattenNorm α ρ)⁻¹ • ρ) * (((schattenNorm α σ)⁻¹ • σ) ^ (α - 1))).trace) := by
  have hσ0 : σ ≠ 0 := ne_zero_of_ne_zero_of_ker_le hρ0 hker
  have hA : 0 < RCLike.re (ρ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hρ hρ0 α
  have hB : 0 < RCLike.re (σ ^ α).trace :=
    re_trace_rpow_pos_of_posSemidef_ne_zero hσ hσ0 α
  have hsnσ_inv_nn : 0 ≤ (schattenNorm α σ)⁻¹ := inv_nonneg.mpr (schattenNorm_nonneg α σ)
  rw [Matrix.PosSemidef.smul_rpow hσ hsnσ_inv_nn (α - 1), smul_mul_smul_comm, trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
    sub_zero]
  have hρ_inv : (schattenNorm α ρ)⁻¹ = (RCLike.re (ρ ^ α).trace) ^ (-(1 / α)) := by
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hρ, ← Real.rpow_neg hA.le]
  have hσ_inv :
      ((schattenNorm α σ)⁻¹) ^ (α - 1) = (RCLike.re (σ ^ α).trace) ^ (-((α - 1) / α)) := by
    rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hσ, ← Real.rpow_neg hB.le,
      ← Real.rpow_mul hB.le]
    congr 1
    ring
  rw [hρ_inv, hσ_inv, quantumRelAlphaEntropyReal_eq_trace_rpow hα hα1 hρ hρ0 hσ hker]
  congr 2
  ring

end SpectralCFC

/-! ### Support and Kernel Subspaces and Orthogonality Characterizations -/

section SupportCharacterization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Support subspace `supp(A) = range(A.toEuclideanLin)` of a matrix `A` acting on
`EuclideanSpace 𝕜 n`. -/
noncomputable def supportSubspace (A : Matrix n n 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  LinearMap.range A.toEuclideanLin

/-- Definitional expansion of `supportSubspace`. -/
theorem supportSubspace_def (A : Matrix n n 𝕜) :
    supportSubspace A = LinearMap.range A.toEuclideanLin := by
  rfl

/-- Membership in `supportSubspace A` as membership in the range of `A.toEuclideanLin`. -/
@[simp]
theorem mem_supportSubspace_iff {A : Matrix n n 𝕜} {v : EuclideanSpace 𝕜 n} :
    v ∈ supportSubspace A ↔ ∃ u : EuclideanSpace 𝕜 n, A.toEuclideanLin u = v :=
  LinearMap.mem_range

/-- Kernel subspace `ker(A) = ker(A.toEuclideanLin)` of a matrix `A` acting on
`EuclideanSpace 𝕜 n`. -/
noncomputable def kerSubspace (A : Matrix n n 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  LinearMap.ker A.toEuclideanLin

/-- Definitional expansion of `kerSubspace`. -/
theorem kerSubspace_def (A : Matrix n n 𝕜) :
    kerSubspace A = LinearMap.ker A.toEuclideanLin := by
  rfl

/-- Membership in `kerSubspace A` iff `A.toEuclideanLin v = 0`. -/
@[simp]
theorem mem_kerSubspace_iff {A : Matrix n n 𝕜} {v : EuclideanSpace 𝕜 n} :
    v ∈ kerSubspace A ↔ A.toEuclideanLin v = 0 :=
  LinearMap.mem_ker

/-- Kernel inclusion on `EuclideanSpace 𝕜 n` is equivalent to kernel inclusion for `mulVecLin`. -/
theorem kerSubspace_le_iff_ker_mulVecLin_le {ρ σ : Matrix n n 𝕜} :
    kerSubspace σ ≤ kerSubspace ρ ↔ LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  constructor
  · intro h v hv
    let u : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
    have huσ : u ∈ kerSubspace σ := by
      rw [mem_kerSubspace_iff]
      apply WithLp.ofLp_injective 2
      rw [toLpLin_apply, WithLp.ofLp_toLp]
      exact LinearMap.mem_ker.mp hv
    have huρ : ρ.toEuclideanLin u = 0 := mem_kerSubspace_iff.mp (h huσ)
    rw [LinearMap.mem_ker]
    exact congrArg WithLp.ofLp huρ
  · intro h u hu
    have hvσ : u.ofLp ∈ LinearMap.ker σ.mulVecLin := by
      rw [LinearMap.mem_ker]
      exact congrArg WithLp.ofLp (mem_kerSubspace_iff.mp hu)
    have hvρ := h hvσ
    rw [mem_kerSubspace_iff]
    apply WithLp.ofLp_injective 2
    rw [toLpLin_apply]
    exact LinearMap.mem_ker.mp hvρ

/-- For a Hermitian matrix `A`, `kerSubspace A` equals the orthogonal complement of
`supportSubspace A`. -/
theorem IsHermitian.kerSubspace_eq_orthogonal_supportSubspace
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    kerSubspace A = (supportSubspace A)ᗮ := by
  rw [kerSubspace_def, supportSubspace_def]
  exact ((isSymmetric_toEuclideanLin_iff.mpr hA).orthogonal_range).symm

/-- For a Hermitian matrix `A`, `supportSubspace A` equals the orthogonal complement of
`kerSubspace A`. -/
theorem IsHermitian.supportSubspace_eq_orthogonal_kerSubspace
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    supportSubspace A = (kerSubspace A)ᗮ := by
  rw [IsHermitian.kerSubspace_eq_orthogonal_supportSubspace hA, Submodule.orthogonal_orthogonal]

/-- Under `IsSpectralDecomp A p x`, an eigenbasis vector `x i` lies in `kerSubspace A` if and
only if its eigenvalue `p i` vanishes. -/
theorem IsSpectralDecomp.mem_kerSubspace_basis_iff
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (i : n) :
    x i ∈ kerSubspace A ↔ p i = 0 := by
  rw [mem_kerSubspace_iff, hx.toEuclideanLin_apply i, smul_eq_zero]
  have hne : x i ≠ 0 := by
    intro h0
    have h1 : ‖x i‖ = 1 := x.norm_eq_one i
    simp [h0] at h1
  simp [hne]

/-- Under `IsSpectralDecomp A p x`, an eigenbasis vector `x i` lies in `supportSubspace A` if and
only if its eigenvalue `p i` is nonzero. -/
theorem IsSpectralDecomp.mem_supportSubspace_basis_iff
    {A : Matrix n n 𝕜} {p : n → ℝ} {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp A p x) (i : n) :
    x i ∈ supportSubspace A ↔ p i ≠ 0 := by
  constructor
  · intro hmem hp0
    obtain ⟨u, hu⟩ := mem_supportSubspace_iff.mp hmem
    have h0 : ⟪x i, x i⟫_𝕜 = 0 := by
      calc
        ⟪x i, x i⟫_𝕜 = ⟪x i, A.toEuclideanLin u⟫_𝕜 := by rw [hu]
        _ = ⟪A.toEuclideanLin (x i), u⟫_𝕜 :=
          (isSymmetric_toEuclideanLin_iff.mpr hx.isHermitian (x i) u).symm
        _ = 0 := by
          rw [hx.toEuclideanLin_apply i, hp0, RCLike.ofReal_zero, zero_smul, inner_zero_left]
    have hxi0 : x i = 0 := inner_self_eq_zero.mp h0
    have h1 : ‖x i‖ = 1 := x.norm_eq_one i
    simp [hxi0] at h1
  · intro hp_ne
    refine mem_supportSubspace_iff.mpr ⟨(p i : 𝕜)⁻¹ • x i, ?_⟩
    rw [LinearMap.map_smul, hx.toEuclideanLin_apply i,
      inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hp_ne)]

/-- For Hermitian matrices `ρ` and `σ`, support inclusion `supportSubspace ρ ≤ supportSubspace σ`
is equivalent to reverse kernel inclusion `kerSubspace σ ≤ kerSubspace ρ`. -/
theorem IsHermitian.supportSubspace_le_iff_kerSubspace_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    supportSubspace ρ ≤ supportSubspace σ ↔ kerSubspace σ ≤ kerSubspace ρ := by
  constructor
  · intro h
    rw [IsHermitian.kerSubspace_eq_orthogonal_supportSubspace hσ,
      IsHermitian.kerSubspace_eq_orthogonal_supportSubspace hρ]
    exact Submodule.orthogonal_le h
  · intro h
    rw [IsHermitian.supportSubspace_eq_orthogonal_kerSubspace hρ,
      IsHermitian.supportSubspace_eq_orthogonal_kerSubspace hσ]
    exact Submodule.orthogonal_le h

/-- For Hermitian matrices `ρ` and `σ`, `supportSubspace ρ ≤ supportSubspace σ` is equivalent to
`LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin`. -/
theorem IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    supportSubspace ρ ≤ supportSubspace σ ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
  (IsHermitian.supportSubspace_le_iff_kerSubspace_le hρ hσ).trans
    kerSubspace_le_iff_ker_mulVecLin_le

/-- For Hermitian matrices `ρ` and `σ`, `quantumRelAlphaEntropy α ρ σ < ⊤` if and only if
`supportSubspace ρ ≤ supportSubspace σ`. -/
theorem quantumRelAlphaEntropy_lt_top_iff_supportSubspace_le {α : ℝ} {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    quantumRelAlphaEntropy α ρ σ < ⊤ ↔ supportSubspace ρ ≤ supportSubspace σ := by
  rw [lt_top_iff_ne_top, ne_eq, quantumRelAlphaEntropy_eq_top_iff, not_not,
    ← IsHermitian.supportSubspace_le_iff_ker_mulVecLin_le hρ hσ]

/-- For Hermitian `σ`, `supportSubspace ρ ≤ supportSubspace σ` if and only if
`supportSubspace ρ` and `kerSubspace σ` are orthogonal submodules. -/
theorem IsHermitian.supportSubspace_le_iff_ortho
    {ρ σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    supportSubspace ρ ≤ supportSubspace σ ↔
      Submodule.IsOrtho (supportSubspace ρ) (kerSubspace σ) := by
  rw [IsHermitian.supportSubspace_eq_orthogonal_kerSubspace hσ, Submodule.isOrtho_iff_le]

/-- For Hermitian `σ`, `supportSubspace ρ ≤ supportSubspace σ` if and only if
`kerSubspace σ ≤ (supportSubspace ρ)ᗮ`. -/
theorem IsHermitian.supportSubspace_le_iff_kerSubspace_le_orthogonal
    {ρ σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    supportSubspace ρ ≤ supportSubspace σ ↔ kerSubspace σ ≤ (supportSubspace ρ)ᗮ := by
  rw [IsHermitian.supportSubspace_le_iff_ortho hσ, Submodule.isOrtho_comm,
    Submodule.isOrtho_iff_le]

/-- For Hermitian `σ`, `supportSubspace ρ ≤ supportSubspace σ` if and only if every vector in
`supportSubspace ρ` is orthogonal to every vector in `kerSubspace σ`. -/
theorem IsHermitian.supportSubspace_le_iff_inner_eq_zero
    {ρ σ : Matrix n n 𝕜} (hσ : σ.IsHermitian) :
    supportSubspace ρ ≤ supportSubspace σ ↔
      ∀ u ∈ supportSubspace ρ, ∀ v ∈ kerSubspace σ, ⟪u, v⟫_𝕜 = 0 := by
  rw [IsHermitian.supportSubspace_le_iff_ortho hσ, Submodule.isOrtho_iff_inner_eq]

/-- Eigenbasis characterization of support inclusion: under `IsSpectralDecomp ρ p x` and
`IsSpectralDecomp σ q y`, `supportSubspace ρ ≤ supportSubspace σ` if and only if `⟪x i, y j⟫ = 0`
for all `x i ∈ supportSubspace ρ` and `y j ∈ kerSubspace σ`. -/
theorem supportSubspace_le_iff_basis_inner_eq_zero
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) :
    supportSubspace ρ ≤ supportSubspace σ ↔
      ∀ i j, x i ∈ supportSubspace ρ → y j ∈ kerSubspace σ → ⟪x i, y j⟫_𝕜 = 0 := by
  rw [IsHermitian.supportSubspace_le_iff_inner_eq_zero hy.isHermitian]
  constructor
  · intro h i j hxi hyj
    exact h (x i) hxi (y j) hyj
  · intro h u hu v hv
    rw [← x.sum_repr' u, ← y.sum_repr' v, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    by_cases hp : p i = 0
    · obtain ⟨w, rfl⟩ := mem_supportSubspace_iff.mp hu
      have hxu : ⟪x i, ρ.toEuclideanLin w⟫_𝕜 = 0 := by
        rw [← isSymmetric_toEuclideanLin_iff.mpr hx.isHermitian (x i) w,
          hx.toEuclideanLin_apply i, hp, RCLike.ofReal_zero, zero_smul, inner_zero_left]
      simp [hxu]
    · have hxi : x i ∈ supportSubspace ρ := (hx.mem_supportSubspace_basis_iff i).mpr hp
      by_cases hq : q j = 0
      · have hyj : y j ∈ kerSubspace σ := (hy.mem_kerSubspace_basis_iff j).mpr hq
        simp [h i j hxi hyj]
      · have hσv : σ.toEuclideanLin v = 0 := mem_kerSubspace_iff.mp hv
        have hyv0 : (q j : 𝕜) * ⟪y j, v⟫_𝕜 = 0 := by
          calc
            (q j : 𝕜) * ⟪y j, v⟫_𝕜 = ⟪(q j : 𝕜) • y j, v⟫_𝕜 := by
              rw [inner_smul_left, RCLike.conj_ofReal]
            _ = ⟪σ.toEuclideanLin (y j), v⟫_𝕜 := by rw [hy.toEuclideanLin_apply j]
            _ = ⟪y j, σ.toEuclideanLin v⟫_𝕜 :=
              isSymmetric_toEuclideanLin_iff.mpr hy.isHermitian (y j) v
            _ = 0 := by rw [hσv, inner_zero_right]
        have hyv : ⟪y j, v⟫_𝕜 = 0 :=
          (mul_eq_zero.mp hyv0).resolve_left (RCLike.ofReal_ne_zero.mpr hq)
        simp [hyv]

/-- Eigenvalue form of the eigenbasis support-inclusion characterization: under
`IsSpectralDecomp ρ p x` and `IsSpectralDecomp σ q y`, `supportSubspace ρ ≤ supportSubspace σ`
if and only if `⟪x i, y j⟫ = 0` whenever `p i ≠ 0` and `q j = 0`. -/
theorem supportSubspace_le_iff_eigenval_inner_eq_zero
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) :
    supportSubspace ρ ≤ supportSubspace σ ↔
      ∀ i j, p i ≠ 0 → q j = 0 → ⟪x i, y j⟫_𝕜 = 0 := by
  rw [supportSubspace_le_iff_basis_inner_eq_zero hx hy]
  simp_rw [hx.mem_supportSubspace_basis_iff, hy.mem_kerSubspace_basis_iff]

end SupportCharacterization

end Papers.arxiv_2604_06908
