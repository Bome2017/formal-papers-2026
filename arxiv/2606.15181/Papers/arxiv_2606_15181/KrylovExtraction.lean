module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmad F. Taha, Mohamad H. Kazma, and
Abdallah A. Albustami, "Revisiting The PBH Test: Fast Uncontrollability Certificates via Krylov
Methods", arXiv:2606.15181 (v1), https://arxiv.org/abs/2606.15181v1. Original paper copyright (c)
2026 Ahmad F. Taha, Mohamad H. Kazma, and Abdallah A. Albustami, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2606_15181.InfeasibilityCertificates

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Krylov Spectral Extraction of Uncontrollable Modes from Infeasibility Certificates

This module formalizes Section IV (Krylov rank saturation, least-squares minimal-polynomial fitting,
spectral extraction of uncontrollable modes, conjugate-pair recovery for real systems, and Krylov
dimension bounds) of Taha, Kazma, and Albustami, *Revisiting The PBH Test: Fast Uncontrollability
Certificates via Krylov Methods* (`arXiv:2606.15181v1`).

Given $A \in K^{n \times n}$ and $y \in K^n$, $K_j(A^\top, y) = [y, A^\top y, \dots,
(A^\top)^{j-1} y]$ spans $\mathcal{K}_j(A^\top, y)$. When $y \neq 0$, $r = \dim_K K_{A^\top}(y)$ is
both the least $k \ge 1$ with $A^\top \mathcal{K}_k \subseteq \mathcal{K}_k$ and the least $j \ge 1$
with $\mathrm{rank}(K_{j+1}) = \mathrm{rank}(K_j)$, and solving $K_r c = (A^\top)^r y$ recovers the
monic minimal polynomial $P(z) = z^r - \sum_{i=0}^{r-1} c_i z^i$ of $A^\top|_{\mathcal{K}_r}$. Over
an algebraically closed field $K$, decomposing $y = \sum_{\lambda \in \mathcal{I}_y} v_\lambda$ into
generalized-eigenspace components splits $\mathcal{K}_r = \bigoplus_{\lambda \in \mathcal{I}_y}
K_{A^\top}(v_\lambda)$ and factors $P(X) = \prod_{\lambda \in \mathcal{I}_y} (X -
\lambda)^{m_\lambda}$ ($m_\lambda \ge 1$), identifying the eigenvalues of $A^\top|_{\mathcal{K}_r}$
and roots of $P$ with $\mathcal{I}_y$ and recovering Popov–Belevitch–Hautus (PBH) uncontrollable
modes (with conjugate-pair symmetry for real data).

## Main declarations

- **Krylov iteration matrix, minimal invariant order, and polynomial extraction**:
  `Matrix.krylovIterMatrix`, `Matrix.range_krylovIterMatrix_eq_krylovSubspace`,
  `Matrix.minimalKrylovOrder`, `Matrix.krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule`,
  `Matrix.isLeast_krylovSubspace_invariant_of_ne_zero`,
  `Matrix.isLeast_krylovIterMatrix_rank_eq_of_ne_zero`,
  `Matrix.existsUnique_krylovIterMatrix_mulVec_eq_pow`, `Matrix.extractedMinimalPoly`,
  `Matrix.natDegree_extractedMinimalPoly_eq_minimalKrylovOrder`,
  `Matrix.extractedMinimalPoly_eq_charpoly_restrict`,
  `Matrix.aeval_A_transpose_extractedMinimalPoly_eq_zero_iff`,
  `Matrix.extractedMinimalPoly_eq_X_pow_sub_sum`.
- **Generalized-eigenspace decomposition and spectral extraction**:
  `Matrix.genEigenspaceDecomp`, `Matrix.contributingEigenvalues`, `Matrix.jordanAnnihilatorOrder`,
  `Matrix.krylovSubspace_eq_biSup_krylovSubmodule_genEigenspaceDecomp`,
  `Matrix.extractedMinimalPoly_eq_prod_jordan_factors`,
  `Matrix.isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues`,
  `Matrix.hasEigenvalue_restrict_krylovSubspace_iff_mem_contributingEigenvalues`,
  `Matrix.krylovSubspace_le_ker_transpose`,
  `Matrix.exists_isPBHUncontrollableVec_mem_krylovSubspace`,
  `Matrix.isPBHUncontrollableMode_of_mem_contributingEigenvalues`.
- **Scalar-extension invariance and conjugate-pair recovery**:
  `Matrix.minimalKrylovOrder_map_ofReal`, `Matrix.extractedMinimalPoly_map_ofReal`,
  `Matrix.aeval_extractedMinimalPoly_real_eq_zero_iff`,
  `Matrix.star_mem_contributingEigenvalues_map_ofReal_iff`,
  `Matrix.real_certificate_spectral_extraction`.
- **Krylov dimension bounds, diagonalizable equality, and Jordan counterexample**:
  `Matrix.card_contributingEigenvalues_le_minimalKrylovOrder`,
  `Matrix.minimalKrylovOrder_le_finrank_ker_transpose`,
  `Matrix.minimalKrylovOrder_eq_card_contributingEigenvalues_of_eigenbasis`,
  `Matrix.jordanCounterexampleA`, `Matrix.jordanCounterexampleB`,
  `Matrix.jordanCounterexampleDeltaX`, `Matrix.jordanCounterexampleCert`,
  `Matrix.jordanCounterexample_discrepancy`.

## Source correspondence

- `\label{alg:extractionKry}`, `\label{alg:extraction}`: `Matrix.krylovIterMatrix`,
  `Matrix.minimalKrylovOrder`, `Matrix.isLeast_krylovIterMatrix_rank_eq_of_ne_zero`,
  `Matrix.existsUnique_krylovIterMatrix_mulVec_eq_pow`, `Matrix.extractedMinimalPoly`,
  `Matrix.extractedMinimalPoly_eq_X_pow_sub_sum`.
- `\label{sec:extraction}`, `\label{thm:extraction}`: `Matrix.genEigenspaceDecomp`,
  `Matrix.contributingEigenvalues`, `Matrix.jordanAnnihilatorOrder`,
  `Matrix.krylovSubspace_eq_biSup_krylovSubmodule_genEigenspaceDecomp`,
  `Matrix.extractedMinimalPoly_eq_prod_jordan_factors`,
  `Matrix.hasEigenvalue_restrict_krylovSubspace_iff_mem_contributingEigenvalues`,
  `Matrix.isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues`,
  `Matrix.isPBHUncontrollableMode_of_mem_contributingEigenvalues`,
  `Matrix.exists_isPBHUncontrollableVec_mem_krylovSubspace`.
- `\label{rem:complex}`: `Matrix.minimalKrylovOrder_map_ofReal`,
  `Matrix.extractedMinimalPoly_map_ofReal`, `Matrix.aeval_extractedMinimalPoly_real_eq_zero_iff`,
  `Matrix.star_mem_contributingEigenvalues_map_ofReal_iff`,
  `Matrix.real_certificate_spectral_extraction`.
- `\label{rem:convergence}`: `Matrix.card_contributingEigenvalues_le_minimalKrylovOrder`,
  `Matrix.minimalKrylovOrder_le_finrank_ker_transpose`,
  `Matrix.minimalKrylovOrder_eq_card_contributingEigenvalues_of_eigenbasis`,
  `Matrix.jordanCounterexample_discrepancy`.

-/

@[expose] public section

open Polynomial Matrix

namespace Papers.arxiv_2606_15181

/-! ### 1. Krylov iteration matrix, minimal invariant order, and extracted minimal polynomial -/

section KrylovIterMatrixCommRing
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma mulVecLin_pow_apply (M : Matrix n n R) (k : ℕ) (v : n → R) :
    ((M.mulVecLin : Module.End R (n → R)) ^ k) v = (M ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, mulVecLin_apply, mulVec_mulVec, ← pow_succ']

private lemma transpose_map_pow {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R)
    (k : ℕ) : (A.map f)ᵀ ^ k = (Aᵀ ^ k).map f := by
  rw [← transpose_map]; simpa only [f.mapMatrix_apply] using (map_pow f.mapMatrix Aᵀ k).symm

/-- The $j$-column Krylov iteration matrix
$K_j(A^\top, y) = [y, A^\top y, \dots, (A^\top)^{j-1} y] \in R^{n \times \mathrm{Fin}\,j}$. -/
def krylovIterMatrix (A : Matrix n n R) (y : n → R) (j : ℕ) : Matrix n (Fin j) R :=
  Matrix.of fun i t ↦ ((Aᵀ ^ (t : ℕ)) *ᵥ y) i
/-- Definitional entry formula for `Matrix.krylovIterMatrix`. -/
theorem krylovIterMatrix_def (A : Matrix n n R) (y : n → R) (j : ℕ) :
    krylovIterMatrix A y j = Matrix.of fun i (t : Fin j) ↦ ((Aᵀ ^ (t : ℕ)) *ᵥ y) i := rfl
@[simp, grind =] lemma krylovIterMatrix_apply (A : Matrix n n R) (y : n → R) (j : ℕ) (i : n)
    (t : Fin j) : krylovIterMatrix A y j i t = ((Aᵀ ^ (t : ℕ)) *ᵥ y) i := rfl

/-- Mapping matrix and vector entries along a ring homomorphism commutes with
`Matrix.krylovIterMatrix`. -/
theorem krylovIterMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R)
    (y : n → R) (j : ℕ) :
    krylovIterMatrix (A.map f) (fun i ↦ f (y i)) j = (krylovIterMatrix A y j).map f := by
  ext i t; simp [krylovIterMatrix_apply, transpose_map_pow, Matrix.mulVec, dotProduct]

/-- Multiplying `Matrix.krylovIterMatrix A y j` by $c : \mathrm{Fin}\,j \to R$ forms
$\sum_{t < j} c_t (A^\top)^t y$. -/
theorem krylovIterMatrix_mulVec (A : Matrix n n R) (y : n → R) (j : ℕ) (c : Fin j → R) :
    krylovIterMatrix A y j *ᵥ c = ∑ t : Fin j, c t • ((Aᵀ ^ (t : ℕ)) *ᵥ y) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Over any commutative ring, the column space of `Matrix.krylovIterMatrix A y j` equals
$\mathcal{K}_j(A^\top, y)$. -/
theorem range_krylovIterMatrix_eq_krylovSubspace (A : Matrix n n R) (y : n → R) (j : ℕ) :
    LinearMap.range (krylovIterMatrix A y j).mulVecLin =
      Module.End.krylovSubspace Aᵀ.mulVecLin y j := by
  rw [range_mulVecLin, Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, by rwa [mulVecLin_pow_apply]⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hk⟩, by rw [← hx, mulVecLin_pow_apply]; rfl⟩⟩

/-- Over any commutative ring, the rank of `Matrix.krylovIterMatrix A y j` equals
$\mathrm{finrank}_R\,\mathcal{K}_j(A^\top, y)$. -/
theorem rank_krylovIterMatrix_eq_finrank_krylovSubspace (A : Matrix n n R) (y : n → R) (j : ℕ) :
    (krylovIterMatrix A y j).rank =
      Module.finrank R (Module.End.krylovSubspace Aᵀ.mulVecLin y j) := by
  rw [Matrix.rank, range_krylovIterMatrix_eq_krylovSubspace]

end KrylovIterMatrixCommRing

private lemma aeval_X_sub_C_end {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (lam : K) :
    aeval f (X - C lam) = f - lam • (1 : Module.End K V) := by
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

section MinimalKrylovOrder
variable {K n : Type*} [Field K] [Fintype n]

/-- Minimal $A^\top$-invariant Krylov subspace order $r = \dim_K K_{A^\top}(y)$ generated by
$y \in K^n$. -/
noncomputable def minimalKrylovOrder (A : Matrix n n K) (y : n → K) : ℕ :=
  Module.finrank K (Module.End.krylovSubmodule Aᵀ.mulVecLin y)
/-- Definitional formula for `Matrix.minimalKrylovOrder`. -/
theorem minimalKrylovOrder_def (A : Matrix n n K) (y : n → K) :
    minimalKrylovOrder A y = Module.finrank K (Module.End.krylovSubmodule Aᵀ.mulVecLin y) := rfl
@[simp, grind =] lemma minimalKrylovOrder_zero (A : Matrix n n K) :
    minimalKrylovOrder A 0 = 0 := by
  rw [minimalKrylovOrder_def, Module.End.krylovSubmodule_zero_right, finrank_bot]

/-- The minimal Krylov order vanishes if and only if $y = 0$. -/
theorem minimalKrylovOrder_eq_zero_iff {A : Matrix n n K} {y : n → K} :
    minimalKrylovOrder A y = 0 ↔ y = 0 := by
  rw [minimalKrylovOrder_def, Submodule.finrank_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Module.End.krylovSubmodule_zero_right Aᵀ.mulVecLin⟩
  have hy := Module.End.mem_krylovSubmodule_self Aᵀ.mulVecLin y; rwa [h, Submodule.mem_bot] at hy

/-- Every nonzero vector $y \in K^n$ has strictly positive minimal Krylov order. -/
theorem minimalKrylovOrder_pos_of_ne_zero {A : Matrix n n K} {y : n → K} (hy : y ≠ 0) :
    0 < minimalKrylovOrder A y :=
  Nat.pos_of_ne_zero (mt minimalKrylovOrder_eq_zero_iff.mp hy)

/-- The minimal Krylov order is at most $|n|$. -/
theorem minimalKrylovOrder_le_card (A : Matrix n n K) (y : n → K) :
    minimalKrylovOrder A y ≤ Fintype.card n := by
  rw [minimalKrylovOrder_def, ← Module.finrank_fintype_fun_eq_card K]; exact Submodule.finrank_le _

/-- At $r = \mathrm{minimalKrylovOrder}\,A\,y$, $\mathcal{K}_r(A^\top, y)$ coincides with the full
Krylov orbit submodule $K_{A^\top}(y)$. -/
theorem krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule (A : Matrix n n K) (y : n → K) :
    Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y) =
      Module.End.krylovSubmodule Aᵀ.mulVecLin y := by
  rw [minimalKrylovOrder_def]; exact Module.End.krylovSubspace_finrank_eq_krylovSubmodule _ y

/-- The Krylov subspace of order `minimalKrylovOrder A y` is $A^\top$-invariant. -/
theorem map_krylovSubspace_minimalKrylovOrder_le (A : Matrix n n K) (y : n → K) :
    (Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y)).map Aᵀ.mulVecLin ≤
      Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y) := by
  rw [krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule]
  exact Submodule.map_le_iff_le_comap.mpr
    (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y)

/-- The dimension of $\mathcal{K}_r(A^\top, y)$ at $r = \mathrm{minimalKrylovOrder}\,A\,y$ equals
$r$. -/
theorem finrank_krylovSubspace_minimalKrylovOrder (A : Matrix n n K) (y : n → K) :
    Module.finrank K (Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y)) =
      minimalKrylovOrder A y := by
  rw [krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule, minimalKrylovOrder_def]

/-- For $y \neq 0$, `minimalKrylovOrder A y` is the least $k \ge 1$ such that
$\mathcal{K}_k(A^\top, y)$ is $A^\top$-invariant. -/
theorem isLeast_krylovSubspace_invariant_of_ne_zero {A : Matrix n n K} {y : n → K} (hy : y ≠ 0) :
    IsLeast {k : ℕ | 1 ≤ k ∧ (Module.End.krylovSubspace Aᵀ.mulVecLin y k).map Aᵀ.mulVecLin ≤
      Module.End.krylovSubspace Aᵀ.mulVecLin y k} (minimalKrylovOrder A y) := by
  classical
  refine ⟨⟨minimalKrylovOrder_pos_of_ne_zero hy, map_krylovSubspace_minimalKrylovOrder_le A y⟩,
    fun k ⟨hk, hinv⟩ ↦ ?_⟩
  have hle := (Module.End.krylovSubmodule_le_iff_mem (Submodule.map_le_iff_le_comap.mp hinv)).mpr
    (Module.End.mem_krylovSubspace_self hk)
  calc minimalKrylovOrder A y
      ≤ Module.finrank K (Module.End.krylovSubspace Aᵀ.mulVecLin y k) := Submodule.finrank_mono hle
    _ = (krylovIterMatrix A y k).rank :=
        (rank_krylovIterMatrix_eq_finrank_krylovSubspace A y k).symm
    _ ≤ k := by simpa using (krylovIterMatrix A y k).rank_le_card_width

/-- The monic minimal polynomial of $A^\top$ restricted to the Krylov submodule $K_{A^\top}(y)$. -/
noncomputable def extractedMinimalPoly (A : Matrix n n K) (y : n → K) : K[X] :=
  minpoly K (Aᵀ.mulVecLin.restrict (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y))
/-- Definitional formula for `Matrix.extractedMinimalPoly`. -/
theorem extractedMinimalPoly_def (A : Matrix n n K) (y : n → K) :
    extractedMinimalPoly A y = minpoly K (Aᵀ.mulVecLin.restrict
      (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y)) := rfl

private lemma isCyclicVector_restrict_krylovSubmodule (A : Matrix n n K) (y : n → K) :
    Module.End.IsCyclicVector
      (Aᵀ.mulVecLin.restrict (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y))
      ⟨y, Module.End.mem_krylovSubmodule_self Aᵀ.mulVecLin y⟩ := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  set W := f.krylovSubmodule y
  let g : Module.End K W := f.restrict (f.krylovSubmodule_mem_invtSubmodule y)
  let yW : W := ⟨y, f.mem_krylovSubmodule_self y⟩
  have hmap : (g.krylovSubmodule yW).map W.subtype = W :=
    Module.End.map_krylovSubmodule_of_intertwine (ψ := W.subtype) (f := g) (g := f)
      (LinearMap.ext fun _ ↦ rfl) yW
  rw [Module.End.isCyclicVector_def, eq_top_iff]; rintro ⟨x, hx⟩ -
  have hx_map : x ∈ (g.krylovSubmodule yW).map W.subtype := by rw [hmap]; exact hx
  rcases Submodule.mem_map.mp hx_map with ⟨z, hz, hzx⟩
  have hzx' : z = ⟨x, hx⟩ := Subtype.ext hzx; exact hzx' ▸ hz

private lemma coe_aeval_restrict_krylovSubmodule (A : Matrix n n K) (y : n → K) (P : K[X])
    (x : Module.End.krylovSubmodule Aᵀ.mulVecLin y) :
    ((aeval (Aᵀ.mulVecLin.restrict
      (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y) :
      Module.End K (Module.End.krylovSubmodule Aᵀ.mulVecLin y)) P x :
      Module.End.krylovSubmodule Aᵀ.mulVecLin y) : n → K) =
      aeval (Aᵀ.mulVecLin : Module.End K (n → K)) P (x : n → K) := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  let g : Module.End K (f.krylovSubmodule y) := f.restrict (f.krylovSubmodule_mem_invtSubmodule y)
  change ((aeval g P x : f.krylovSubmodule y) : n → K) = aeval f P (x : n → K)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial k a =>
    have hpow : ∀ m : ℕ, (((g ^ m) x : f.krylovSubmodule y) : n → K) = (f ^ m) (x : n → K) :=
      fun m ↦ Nat.rec rfl (fun m ih ↦ by
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg f ih) m
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, SetLike.val_smul, hpow k]

@[simp] lemma extractedMinimalPoly_zero (A : Matrix n n K) : extractedMinimalPoly A 0 = 1 := by
  rw [extractedMinimalPoly_def]
  have : Subsingleton (Module.End.krylovSubmodule Aᵀ.mulVecLin (0 : n → K)) := by
    rw [Module.End.krylovSubmodule_zero_right]; infer_instance
  exact minpoly.subsingleton K _

/-- `Matrix.extractedMinimalPoly A y` is always monic. -/
theorem extractedMinimalPoly_monic (A : Matrix n n K) (y : n → K) :
    (extractedMinimalPoly A y).Monic := by
  rw [extractedMinimalPoly_def]; exact minpoly.monic (LinearMap.isIntegral _)

/-- The degree of `Matrix.extractedMinimalPoly A y` equals `Matrix.minimalKrylovOrder A y`. -/
theorem natDegree_extractedMinimalPoly_eq_minimalKrylovOrder (A : Matrix n n K) (y : n → K) :
    (extractedMinimalPoly A y).natDegree = minimalKrylovOrder A y := by
  rw [extractedMinimalPoly_def, minimalKrylovOrder_def]
  exact (isCyclicVector_restrict_krylovSubmodule A y).natDegree_minpoly_eq_finrank

/-- Because $y$ is cyclic for $A^\top|_{K_{A^\top}(y)}$, `Matrix.extractedMinimalPoly A y` equals
the characteristic polynomial of $A^\top|_{K_{A^\top}(y)}$. -/
theorem extractedMinimalPoly_eq_charpoly_restrict (A : Matrix n n K) (y : n → K) :
    extractedMinimalPoly A y = (Aᵀ.mulVecLin.restrict
      (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y)).charpoly := by
  rw [extractedMinimalPoly_def]
  exact (isCyclicVector_restrict_krylovSubmodule A y).minpoly_eq_charpoly

/-- A polynomial $P \in K[X]$ annihilates $y$ under $A^\top$ if and only if
`Matrix.extractedMinimalPoly A y` divides $P$. -/
theorem aeval_A_transpose_extractedMinimalPoly_eq_zero_iff (A : Matrix n n K) (y : n → K)
    (P : K[X]) :
    aeval (Aᵀ.mulVecLin : Module.End K (n → K)) P y = 0 ↔ extractedMinimalPoly A y ∣ P := by
  let g : Module.End K (Module.End.krylovSubmodule Aᵀ.mulVecLin y) :=
    Aᵀ.mulVecLin.restrict (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y)
  let yW : Module.End.krylovSubmodule Aᵀ.mulVecLin y :=
    ⟨y, Module.End.mem_krylovSubmodule_self Aᵀ.mulVecLin y⟩
  have hcyc : g.IsCyclicVector yW := isCyclicVector_restrict_krylovSubmodule A y
  have hcoe := coe_aeval_restrict_krylovSubmodule A y P yW
  change ((aeval g P yW : Module.End.krylovSubmodule Aᵀ.mulVecLin y) : n → K) = _ at hcoe
  rw [← hcoe, ZeroMemClass.coe_eq_zero, ← Module.End.mem_krylovAnnihilator_iff,
    hcyc.krylovAnnihilator_eq_span_minpoly, Ideal.mem_span_singleton, ← extractedMinimalPoly_def]

/-- Evaluating `Matrix.extractedMinimalPoly A y` at $A^\top$ annihilates $y$. -/
theorem aeval_A_transpose_extractedMinimalPoly_eq_zero (A : Matrix n n K) (y : n → K) :
    aeval (Aᵀ.mulVecLin : Module.End K (n → K)) (extractedMinimalPoly A y) y = 0 :=
  (aeval_A_transpose_extractedMinimalPoly_eq_zero_iff A y _).mpr dvd_rfl

end MinimalKrylovOrder

section MinimalKrylovOrderMatrix
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Rank-saturation characterization: for $y \neq 0$, `minimalKrylovOrder A y` is the least
$j \ge 1$ such that $\mathrm{rank}(K_{j+1}(A^\top, y)) = \mathrm{rank}(K_j(A^\top, y))$. -/
theorem isLeast_krylovIterMatrix_rank_eq_of_ne_zero {A : Matrix n n K} {y : n → K} (hy : y ≠ 0) :
    IsLeast {j : ℕ | 1 ≤ j ∧ (krylovIterMatrix A y (j + 1)).rank = (krylovIterMatrix A y j).rank}
      (minimalKrylovOrder A y) := by
  have hset : {j : ℕ | 1 ≤ j ∧
      (krylovIterMatrix A y (j + 1)).rank = (krylovIterMatrix A y j).rank} =
      {k : ℕ | 1 ≤ k ∧ (Module.End.krylovSubspace Aᵀ.mulVecLin y k).map Aᵀ.mulVecLin ≤
        Module.End.krylovSubspace Aᵀ.mulVecLin y k} := by
    ext j; simp only [Set.mem_ofPred_eq, rank_krylovIterMatrix_eq_finrank_krylovSubspace]
    refine and_congr_right fun hj ↦ ?_
    rw [← Module.End.krylovSubspace_succ_eq_self_iff (f := Aᵀ.mulVecLin) hj]
    exact ⟨fun h ↦ (Submodule.eq_of_le_of_finrank_eq
        (Module.End.krylovSubspace_mono Aᵀ.mulVecLin y (Nat.le_succ j)) h.symm).symm,
      fun h ↦ by rw [h]⟩
  rw [hset]; exact isLeast_krylovSubspace_invariant_of_ne_zero hy

/-- At $r = \mathrm{minimalKrylovOrder}\,A\,y$, the linear system
$K_r(A^\top, y) c = (A^\top)^r y$ admits a unique exact solution $c : \mathrm{Fin}\,r \to K$. -/
theorem existsUnique_krylovIterMatrix_mulVec_eq_pow (A : Matrix n n K) (y : n → K) :
    ∃! c : Fin (minimalKrylovOrder A y) → K,
      krylovIterMatrix A y (minimalKrylovOrder A y) *ᵥ c = (Aᵀ ^ minimalKrylovOrder A y) *ᵥ y := by
  set r := minimalKrylovOrder A y
  have hrank : (krylovIterMatrix A y r).rank = Fintype.card (Fin r) := by
    rw [rank_krylovIterMatrix_eq_finrank_krylovSubspace, finrank_krylovSubspace_minimalKrylovOrder,
      Fintype.card_fin]
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective (krylovIterMatrix A y r)).mp hrank
  have hmem : (Aᵀ ^ r) *ᵥ y ∈ LinearMap.range (krylovIterMatrix A y r).mulVecLin := by
    rw [range_krylovIterMatrix_eq_krylovSubspace,
      krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule, ← mulVecLin_pow_apply]
    exact Module.End.pow_apply_mem_krylovSubmodule Aᵀ.mulVecLin y r
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hmem
  exact ⟨c, hc, fun c' hc' ↦ hinj (hc'.trans hc.symm)⟩

/-- Exact polynomial recovery from the Krylov linear relation: if $K_r(A^\top, y) c = (A^\top)^r y$
for $r = \mathrm{minimalKrylovOrder}\,A\,y$, then
`extractedMinimalPoly A y` equals $X^r - \sum_{i < r} c_i X^i$. -/
theorem extractedMinimalPoly_eq_X_pow_sub_sum {A : Matrix n n K} {y : n → K}
    {c : Fin (minimalKrylovOrder A y) → K}
    (hc : krylovIterMatrix A y (minimalKrylovOrder A y) *ᵥ c =
      (Aᵀ ^ minimalKrylovOrder A y) *ᵥ y) :
    extractedMinimalPoly A y = X ^ minimalKrylovOrder A y -
      ∑ i : Fin (minimalKrylovOrder A y), C (c i) * X ^ (i : ℕ) := by
  have hmon_deg : ∀ (r : ℕ) (d : Fin r → K),
      (X ^ r - ∑ i : Fin r, C (d i) * X ^ (i : ℕ)).Monic ∧
        (X ^ r - ∑ i : Fin r, C (d i) * X ^ (i : ℕ)).natDegree ≤ r := fun r d ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hS_lt : (∑ i : Fin r, C (d i) * X ^ (i : ℕ)).degree < (X ^ r : K[X]).degree := by
        rw [degree_X_pow]; refine (degree_sum_le Finset.univ _).trans_lt ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun i _ ↦
          (degree_C_mul_X_pow_le i.1 (d i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)
      exact ⟨(monic_X_pow r).sub_of_left hS_lt, (natDegree_sub_le _ _).trans
        (max_le (natDegree_X_pow r).le
          (natDegree_le_of_degree_le (hS_lt.le.trans (degree_X_pow r).le)))⟩
  have hQ := hmon_deg (minimalKrylovOrder A y) c
  have haeval : aeval (Aᵀ.mulVecLin : Module.End K (n → K))
      (X ^ minimalKrylovOrder A y -
        ∑ i : Fin (minimalKrylovOrder A y), C (c i) * X ^ (i : ℕ)) y = 0 := by
    rw [map_sub, map_pow, aeval_X, map_sum, LinearMap.sub_apply, LinearMap.sum_apply,
      mulVecLin_pow_apply]
    have hsum : (∑ x : Fin (minimalKrylovOrder A y),
        (aeval (Aᵀ.mulVecLin : Module.End K (n → K)) (C (c x) * X ^ (x : ℕ))) y) =
        krylovIterMatrix A y (minimalKrylovOrder A y) *ᵥ c := by
      rw [krylovIterMatrix_mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, LinearMap.smul_apply, mulVecLin_pow_apply]
    rw [hsum, hc, sub_self]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (extractedMinimalPoly_monic A y) hQ.1
    ((aeval_A_transpose_extractedMinimalPoly_eq_zero_iff A y _).mp haeval)
    (hQ.2.trans (natDegree_extractedMinimalPoly_eq_minimalKrylovOrder A y).symm.le)).symm

end MinimalKrylovOrderMatrix

/-! ### 2. Generalized-eigenspace decomposition and spectral extraction of uncontrollable modes -/

section SpectralExtractionAlgClosed
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n]

/-- Over an algebraically closed field, every state vector $y \in K^n$ decomposes uniquely as a
finitely supported sum $y = \sum_\lambda v_\lambda$ with $v_\lambda \in E_\infty(A^\top, \lambda)$.
-/
theorem existsUnique_genEigenspace_finsupp (A : Matrix n n K) (y : n → K) :
    ∃! v : K →₀ (n → K), (∀ lam : K, v lam ∈ Module.End.maxGenEigenspace Aᵀ.mulVecLin lam) ∧
      v.sum (fun _ x ↦ x) = y := by
  classical
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  have htop : y ∈ ⨆ lam : K, f.maxGenEigenspace lam := by
    rw [f.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  obtain ⟨v, hv_mem, hv_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  refine ⟨v, ⟨hv_mem, hv_sum⟩, fun w ⟨hw_mem, hw_sum⟩ ↦ ?_⟩
  let s : Finset K := v.support ∪ w.support
  have hsum_eq : ∑ lam ∈ s, w lam = ∑ lam ∈ s, v lam := by
    have hv_s : v.sum (fun _ x ↦ x) = ∑ lam ∈ s, v lam :=
      Finsupp.sum_of_support_subset v Finset.subset_union_left (fun _ x ↦ x) (fun _ _ ↦ rfl)
    have hw_s : w.sum (fun _ x ↦ x) = ∑ lam ∈ s, w lam :=
      Finsupp.sum_of_support_subset w Finset.subset_union_right (fun _ x ↦ x) (fun _ _ ↦ rfl)
    rw [← hw_s, hw_sum, ← hv_sum, hv_s]
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq f.maxGenEigenspace).mp
    f.independent_maxGenEigenspace s w v (fun lam _ ↦ ⟨hw_mem lam, hv_mem lam⟩) hsum_eq
  refine Finsupp.ext fun lam ↦ ?_
  by_cases hlam : lam ∈ s
  · exact hind lam hlam
  · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hlam (Finset.mem_union_right _ h)),
      Finsupp.notMem_support_iff.mp (fun h ↦ hlam (Finset.mem_union_left _ h))]

/-- Canonical primary generalized-eigenspace decomposition $v : K \to_0 (n \to K)$ of $y$ with
respect to $A^\top$. -/
noncomputable def genEigenspaceDecomp (A : Matrix n n K) (y : n → K) : K →₀ (n → K) :=
  (existsUnique_genEigenspace_finsupp A y).choose
/-- Each component `genEigenspaceDecomp A y lam` belongs to $E_\infty(A^\top, \lambda)$. -/
theorem genEigenspaceDecomp_mem_maxGenEigenspace (A : Matrix n n K) (y : n → K) (lam : K) :
    genEigenspaceDecomp A y lam ∈ Module.End.maxGenEigenspace Aᵀ.mulVecLin lam :=
  (existsUnique_genEigenspace_finsupp A y).choose_spec.1.1 lam
/-- Summing `genEigenspaceDecomp A y` over its support recovers $y$. -/
theorem sum_genEigenspaceDecomp (A : Matrix n n K) (y : n → K) :
    (genEigenspaceDecomp A y).sum (fun _ x ↦ x) = y :=
  (existsUnique_genEigenspace_finsupp A y).choose_spec.1.2

/-- Uniqueness characterization of `Matrix.genEigenspaceDecomp A y`. -/
theorem eq_genEigenspaceDecomp_iff {A : Matrix n n K} {y : n → K} {v : K →₀ (n → K)} :
    v = genEigenspaceDecomp A y ↔
      (∀ lam : K, v lam ∈ Module.End.maxGenEigenspace Aᵀ.mulVecLin lam) ∧
        v.sum (fun _ x ↦ x) = y :=
  ⟨fun h ↦ h ▸ (existsUnique_genEigenspace_finsupp A y).choose_spec.1,
    (existsUnique_genEigenspace_finsupp A y).choose_spec.2 v⟩

/-- Every $A^\top$-invariant subspace $W$ containing $y$ also contains every component
`genEigenspaceDecomp A y lam`. -/
theorem genEigenspaceDecomp_mem_of_invariant {A : Matrix n n K} {y : n → K}
    {W : Submodule K (n → K)} (hW : ∀ x ∈ W, Aᵀ.mulVecLin x ∈ W) (hy : y ∈ W) (lam : K) :
    genEigenspaceDecomp A y lam ∈ W := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  have hy_inf : y ∈ ⨆ μ : K, (W ⊓ f.maxGenEigenspace μ) := by
    rwa [← Submodule.eq_iSup_inf_genEigenspace ⊤ hW f.iSup_maxGenEigenspace_eq_top]
  obtain ⟨m, hm_mem, hm_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy_inf
  exact (eq_genEigenspaceDecomp_iff.mpr ⟨fun μ ↦ (hm_mem μ).2, hm_sum⟩) ▸ (hm_mem lam).1

/-- Every component `genEigenspaceDecomp A y lam` belongs to $K_{A^\top}(y)$. -/
theorem genEigenspaceDecomp_mem_krylovSubmodule (A : Matrix n n K) (y : n → K) (lam : K) :
    genEigenspaceDecomp A y lam ∈ Module.End.krylovSubmodule Aᵀ.mulVecLin y :=
  genEigenspaceDecomp_mem_of_invariant (fun _ hx ↦ Module.End.apply_mem_krylovSubmodule hx)
    (Module.End.mem_krylovSubmodule_self Aᵀ.mulVecLin y) lam

/-- The finite set $\mathcal{I}_y$ of eigenvalues whose generalized eigenspace contributes a nonzero
component to $y = \sum_{\lambda \in \mathcal{I}_y} v_\lambda$. -/
noncomputable def contributingEigenvalues (A : Matrix n n K) (y : n → K) : Finset K :=
  (genEigenspaceDecomp A y).support
/-- Definitional formula for `Matrix.contributingEigenvalues`. -/
theorem contributingEigenvalues_def (A : Matrix n n K) (y : n → K) :
    contributingEigenvalues A y = (genEigenspaceDecomp A y).support := rfl
@[simp, grind =] lemma mem_contributingEigenvalues_iff {A : Matrix n n K} {y : n → K} {lam : K} :
    lam ∈ contributingEigenvalues A y ↔ genEigenspaceDecomp A y lam ≠ 0 := Finsupp.mem_support_iff
@[simp] lemma contributingEigenvalues_zero (A : Matrix n n K) :
    contributingEigenvalues A 0 = ∅ := by
  have h0 : (0 : K →₀ (n → K)) = genEigenspaceDecomp A 0 :=
    eq_genEigenspaceDecomp_iff.mpr ⟨fun _ ↦ zero_mem _, Finsupp.sum_zero_index⟩
  rw [contributingEigenvalues_def, ← h0, Finsupp.support_zero]

/-- Summing `genEigenspaceDecomp A y` over `contributingEigenvalues A y` recovers $y$. -/
theorem sum_contributingEigenvalues_genEigenspaceDecomp (A : Matrix n n K) (y : n → K) :
    ∑ lam ∈ contributingEigenvalues A y, genEigenspaceDecomp A y lam = y :=
  sum_genEigenspaceDecomp A y

/-- Direct-sum cyclic decomposition: $\mathcal{K}_r(A^\top, y)$ equals the supremum of the cyclic
Krylov submodules generated by $v_\lambda$ for $\lambda \in \mathcal{I}_y$. -/
theorem krylovSubspace_eq_biSup_krylovSubmodule_genEigenspaceDecomp (A : Matrix n n K)
    (y : n → K) :
    Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y) =
      ⨆ lam ∈ contributingEigenvalues A y,
        Module.End.krylovSubmodule Aᵀ.mulVecLin (genEigenspaceDecomp A y lam) := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  rw [krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule]
  refine le_antisymm ?_ (iSup₂_le fun lam _ ↦
    (f.krylovSubmodule_le_iff_mem (f.krylovSubmodule_mem_invtSubmodule y)).mpr
      (genEigenspaceDecomp_mem_krylovSubmodule A y lam))
  let S := ⨆ lam ∈ contributingEigenvalues A y, f.krylovSubmodule (genEigenspaceDecomp A y lam)
  have hS_inv : S ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule, ← Submodule.map_le_iff_le_comap, Submodule.map_iSup]
    refine iSup_le fun lam ↦ ?_; rw [Submodule.map_iSup]; refine iSup_le fun hlam ↦ ?_
    exact (Submodule.map_le_iff_le_comap.mpr (f.krylovSubmodule_mem_invtSubmodule _)).trans
      (le_iSup₂_of_le lam hlam le_rfl)
  refine (f.krylovSubmodule_le_iff_mem hS_inv).mpr ?_
  rw [← sum_contributingEigenvalues_genEigenspaceDecomp A y]
  exact Submodule.sum_mem S fun lam hlam ↦
    Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam (f.mem_krylovSubmodule_self _))

/-- The cyclic Krylov submodules $K_{A^\top}(v_\lambda)$ are supremum-independent across
$\lambda \in \mathcal{I}_y$. -/
theorem supIndep_krylovSubmodule_genEigenspaceDecomp (A : Matrix n n K) (y : n → K) :
    (contributingEigenvalues A y).SupIndep fun lam ↦
      Module.End.krylovSubmodule Aᵀ.mulVecLin (genEigenspaceDecomp A y lam) := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  refine (f.independent_maxGenEigenspace.supIndep' (contributingEigenvalues A y)).mono fun lam _ ↦
    (f.krylovSubmodule_le_iff_mem (f.genEigenspace_mem_invtSubmodule lam ⊤)).mpr
      (genEigenspaceDecomp_mem_maxGenEigenspace A y lam)

/-- Exponent $m_\lambda = \dim_K K_{A^\top}(v_\lambda)$ of $(X - \lambda)$ in the minimal polynomial
of $A^\top$ restricted to $\mathcal{K}_r(A^\top, y)$. -/
noncomputable def jordanAnnihilatorOrder (A : Matrix n n K) (y : n → K) (lam : K) : ℕ :=
  minimalKrylovOrder A (genEigenspaceDecomp A y lam)
/-- Definitional formula for `Matrix.jordanAnnihilatorOrder`. -/
theorem jordanAnnihilatorOrder_def (A : Matrix n n K) (y : n → K) (lam : K) :
    jordanAnnihilatorOrder A y lam = minimalKrylovOrder A (genEigenspaceDecomp A y lam) := rfl
/-- Every contributing eigenvalue $\lambda \in \mathcal{I}_y$ has $m_\lambda \ge 1$. -/
theorem one_le_jordanAnnihilatorOrder_of_mem_contributingEigenvalues {A : Matrix n n K}
    {y : n → K} {lam : K} (hlam : lam ∈ contributingEigenvalues A y) :
    1 ≤ jordanAnnihilatorOrder A y lam :=
  minimalKrylovOrder_pos_of_ne_zero (mem_contributingEigenvalues_iff.mp hlam)

omit [IsAlgClosed K] in
private lemma extractedMinimalPoly_of_mem_maxGenEigenspace {A : Matrix n n K} {v : n → K}
    {lam : K} (hv : v ∈ Module.End.maxGenEigenspace Aᵀ.mulVecLin lam) :
    extractedMinimalPoly A v = (X - C lam) ^ minimalKrylovOrder A v := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace lam v).mp hv
  have haeval : aeval f ((X - C lam) ^ k) v = 0 := by rw [map_pow, aeval_X_sub_C_end]; exact hk
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow (irreducible_X_sub_C lam).prime k).mp
    ((aeval_A_transpose_extractedMinimalPoly_eq_zero_iff A v _).mp haeval)
  have heq := eq_of_monic_of_associated (extractedMinimalPoly_monic A v)
    ((monic_X_sub_C lam).pow j) hassoc
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_extractedMinimalPoly_eq_minimalKrylovOrder, natDegree_pow, natDegree_X_sub_C,
    mul_one] at hdeg
  exact hdeg.symm ▸ heq

/-- The extracted minimal polynomial of a single component $v_\lambda$ equals
$(X - \lambda)^{m_\lambda}$. -/
theorem extractedMinimalPoly_genEigenspaceDecomp (A : Matrix n n K) (y : n → K) (lam : K) :
    extractedMinimalPoly A (genEigenspaceDecomp A y lam) =
      (X - C lam) ^ jordanAnnihilatorOrder A y lam :=
  extractedMinimalPoly_of_mem_maxGenEigenspace (genEigenspaceDecomp_mem_maxGenEigenspace A y lam)

/-- Primary factorization of the extracted minimal polynomial:
$P(X) = \prod_{\lambda \in \mathcal{I}_y} (X - \lambda)^{m_\lambda}$. -/
theorem extractedMinimalPoly_eq_prod_jordan_factors (A : Matrix n n K) (y : n → K) :
    extractedMinimalPoly A y =
      ∏ lam ∈ contributingEigenvalues A y, (X - C lam) ^ jordanAnnihilatorOrder A y lam := by
  classical
  set s := contributingEigenvalues A y
  let p : K → K[X] := fun lam ↦ (X - C lam) ^ jordanAnnihilatorOrder A y lam
  have hmon_prod : (∏ lam ∈ s, p lam).Monic :=
    monic_prod_of_monic s p fun lam _ ↦ (monic_X_sub_C lam).pow _
  have hdvd1 : extractedMinimalPoly A y ∣ ∏ lam ∈ s, p lam := by
    rw [← aeval_A_transpose_extractedMinimalPoly_eq_zero_iff,
      ← sum_contributingEigenvalues_genEigenspaceDecomp A y, map_sum]
    refine Finset.sum_eq_zero fun lam hlam ↦ ?_
    rw [aeval_A_transpose_extractedMinimalPoly_eq_zero_iff,
      extractedMinimalPoly_genEigenspaceDecomp]
    exact Finset.dvd_prod_of_mem p hlam
  have hdvd2 : (∏ lam ∈ s, p lam) ∣ extractedMinimalPoly A y := by
    refine Finset.prod_dvd_of_coprime (t := s)
      (fun lam₁ _ lam₂ _ hne ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr hne).isUnit).pow) fun lam _ ↦ ?_
    dsimp only [p]
    rw [← extractedMinimalPoly_genEigenspaceDecomp,
      ← aeval_A_transpose_extractedMinimalPoly_eq_zero_iff]
    obtain ⟨Q, hQ⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp
      (genEigenspaceDecomp_mem_krylovSubmodule A y lam)
    rw [← hQ, ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
      aeval_A_transpose_extractedMinimalPoly_eq_zero, map_zero]
  exact eq_of_monic_of_associated (extractedMinimalPoly_monic A y) hmon_prod
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- The minimal Krylov order equals $\sum_{\lambda \in \mathcal{I}_y} m_\lambda$. -/
theorem minimalKrylovOrder_eq_sum_jordanAnnihilatorOrder (A : Matrix n n K) (y : n → K) :
    minimalKrylovOrder A y =
      ∑ lam ∈ contributingEigenvalues A y, jordanAnnihilatorOrder A y lam := by
  rw [← natDegree_extractedMinimalPoly_eq_minimalKrylovOrder,
    extractedMinimalPoly_eq_prod_jordan_factors,
    natDegree_prod _ _ fun lam _ ↦ ((monic_X_sub_C lam).pow _).ne_zero]
  exact Finset.sum_congr rfl fun lam _ ↦ by rw [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- A scalar $\lambda \in K$ is a root of `Matrix.extractedMinimalPoly A y` if and only if
$\lambda \in \mathcal{I}_y$. -/
theorem isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues (A : Matrix n n K)
    (y : n → K) (lam : K) :
    (extractedMinimalPoly A y).IsRoot lam ↔ lam ∈ contributingEigenvalues A y := by
  rw [Polynomial.IsRoot.def, extractedMinimalPoly_eq_prod_jordan_factors, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨μ, hμ, hzero⟩ ↦ ?_, fun hlam ↦ ⟨lam, hlam, ?_⟩⟩
  · simp only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hzero
    exact hzero.1 ▸ hμ
  · simp [Nat.ne_of_gt (one_le_jordanAnnihilatorOrder_of_mem_contributingEigenvalues hlam)]

/-- **Spectral Extraction Theorem**: the eigenvalues of $A^\top$ restricted to the minimal
$A^\top$-invariant Krylov subspace $\mathcal{K}_r(A^\top, y)$ are precisely $\mathcal{I}_y$. -/
theorem hasEigenvalue_restrict_krylovSubspace_iff_mem_contributingEigenvalues
    (A : Matrix n n K) (y : n → K)
    (hInv : ∀ x ∈ Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y),
      Aᵀ.mulVecLin x ∈ Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y))
    (lam : K) :
    Module.End.HasEigenvalue (Aᵀ.mulVecLin.restrict hInv) lam ↔
      lam ∈ contributingEigenvalues A y := by
  let e := LinearEquiv.ofEq _ _ (krylovSubspace_minimalKrylovOrder_eq_krylovSubmodule A y)
  have hconj : (e.conjAlgEquiv K) (Aᵀ.mulVecLin.restrict hInv) =
      Aᵀ.mulVecLin.restrict (Module.End.krylovSubmodule_mem_invtSubmodule Aᵀ.mulVecLin y) := by
    ext x; simp [e]
  have hmin : minpoly K (Aᵀ.mulVecLin.restrict hInv) = extractedMinimalPoly A y := by
    rw [extractedMinimalPoly_def, ← hconj]
    exact (minpoly.algEquiv_eq (e.conjAlgEquiv K) (Aᵀ.mulVecLin.restrict hInv)).symm
  rw [Module.End.hasEigenvalue_iff_isRoot, hmin,
    isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues]

/-- Geometric characterization: $\lambda \in \mathcal{I}_y$ if and only if
$E_\infty(A^\top, \lambda)$ has nontrivial intersection with $K_{A^\top}(y)$. -/
theorem mem_contributingEigenvalues_iff_not_disjoint (A : Matrix n n K) (y : n → K) (lam : K) :
    lam ∈ contributingEigenvalues A y ↔
      ¬ Disjoint (Module.End.maxGenEigenspace Aᵀ.mulVecLin lam)
        (Module.End.krylovSubmodule Aᵀ.mulVecLin y) := by
  rw [Submodule.disjoint_def]; push Not
  refine ⟨fun hlam ↦ ⟨genEigenspaceDecomp A y lam,
      genEigenspaceDecomp_mem_maxGenEigenspace A y lam,
      genEigenspaceDecomp_mem_krylovSubmodule A y lam,
      mem_contributingEigenvalues_iff.mp hlam⟩, fun ⟨x, hx_gen, hx_kry, hx_ne⟩ ↦ ?_⟩
  rw [← isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues, ← dvd_iff_isRoot]
  have hdvd_x : X - C lam ∣ extractedMinimalPoly A x := by
    rw [extractedMinimalPoly_of_mem_maxGenEigenspace hx_gen]
    exact dvd_pow_self _ (Nat.ne_of_gt (minimalKrylovOrder_pos_of_ne_zero hx_ne))
  refine hdvd_x.trans ((aeval_A_transpose_extractedMinimalPoly_eq_zero_iff A x _).mp ?_)
  obtain ⟨Q, rfl⟩ := Module.End.mem_krylovSubmodule_iff_exists_aeval.mp hx_kry
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp,
    aeval_A_transpose_extractedMinimalPoly_eq_zero, map_zero]

end SpectralExtractionAlgClosed

section KrylovKerTranspose
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- For $N \ge |n|$ and $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$, $K_{A^\top}(y)$ lies in
$\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$. -/
theorem krylovSubmodule_le_ker_transpose {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {y : n → R} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0) :
    Module.End.krylovSubmodule Aᵀ.mulVecLin y ≤
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin :=
  (Module.End.krylovSubmodule_le_iff_mem (Submodule.map_le_iff_le_comap.mp
    (map_transpose_mulVecLin_ker_transpose_horizonControllabilityMatrix_le hN))).mpr hy

/-- For $N \ge |n|$ and $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$, every finite Krylov subspace
$\mathcal{K}_k(A^\top, y)$ lies in $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$. -/
theorem krylovSubspace_le_ker_transpose {A : Matrix n n R} {B : Matrix n m R} {N : ℕ}
    {y : n → R} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0) (k : ℕ) :
    Module.End.krylovSubspace Aᵀ.mulVecLin y k ≤
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin := by
  refine le_trans ?_ (krylovSubmodule_le_ker_transpose hN hy)
  rw [← Module.End.iSup_krylovSubspace_eq_krylovSubmodule Aᵀ.mulVecLin y]
  exact le_iSup (fun j ↦ Module.End.krylovSubspace Aᵀ.mulVecLin y j) k

end KrylovKerTranspose

section SpectralExtractionPBH
variable {K n m : Type*} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n]

/-- For $N \ge |n|$ and $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$, every component
`genEigenspaceDecomp A y lam` lies in $\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$. -/
theorem genEigenspaceDecomp_mem_ker_transpose {A : Matrix n n K} {B : Matrix n m K} {N : ℕ}
    {y : n → K} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0) (lam : K) :
    genEigenspaceDecomp A y lam ∈
      LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin :=
  krylovSubmodule_le_ker_transpose hN hy (genEigenspaceDecomp_mem_krylovSubmodule A y lam)

/-- For $N \ge |n|$ and $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$, every
$\lambda \in \mathcal{I}_y$ admits a PBH uncontrollable left eigenvector in
$\mathcal{K}_r(A^\top, y)$. -/
theorem exists_isPBHUncontrollableVec_mem_krylovSubspace_of_mulVec_eq_zero {A : Matrix n n K}
    {B : Matrix n m K} {N : ℕ} {y : n → K} {lam : K} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0)
    (hlam : lam ∈ contributingEigenvalues A y) :
    ∃ w : n → K, IsPBHUncontrollableVec A B lam w ∧
      w ∈ Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y) := by
  have hInv := Submodule.map_le_iff_le_comap.mp (map_krylovSubspace_minimalKrylovOrder_le A y)
  obtain ⟨w₀, hw₀⟩ := ((hasEigenvalue_restrict_krylovSubspace_iff_mem_contributingEigenvalues
    A y hInv lam).mpr hlam).exists_hasEigenvector
  refine ⟨(w₀ : n → K), isPBHUncontrollableVec_iff.mpr ⟨fun h0 ↦ hw₀.2 (Subtype.ext h0),
    congrArg Subtype.val hw₀.apply_eq_smul, ?_⟩, w₀.2⟩
  have hw_ker : (horizonControllabilityMatrix A B N)ᵀ *ᵥ (w₀ : n → K) = 0 :=
    krylovSubspace_le_ker_transpose hN hy (minimalKrylovOrder A y) w₀.2
  obtain ⟨i, -⟩ : ∃ i : n, (w₀ : n → K) i ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hw₀.2 (Subtype.ext h0)
  simpa using (transpose_horizonControllabilityMatrix_mulVec_eq_zero_iff.mp hw_ker) 0
    (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i⟩) hN)

/-- Uncontrollable eigenvector recovery from an infeasibility certificate: for $N \ge |n|$ and
`IsInfeasibilityCertificate A B N Δx y`, every $\lambda \in \mathcal{I}_y$ admits a PBH
uncontrollable left eigenvector inside $\mathcal{K}_r(A^\top, y)$. -/
theorem exists_isPBHUncontrollableVec_mem_krylovSubspace {A : Matrix n n K} {B : Matrix n m K}
    {N : ℕ} {Δx y : n → K} {lam : K} (hN : Fintype.card n ≤ N)
    (hy : IsInfeasibilityCertificate A B N Δx y) (hlam : lam ∈ contributingEigenvalues A y) :
    ∃ w : n → K, IsPBHUncontrollableVec A B lam w ∧
      w ∈ Module.End.krylovSubspace Aᵀ.mulVecLin y (minimalKrylovOrder A y) :=
  exists_isPBHUncontrollableVec_mem_krylovSubspace_of_mulVec_eq_zero hN
    (isInfeasibilityCertificate_iff.mp hy).1 hlam

/-- Every contributing eigenvalue $\lambda \in \mathcal{I}_y$ of $y \in
\ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$ ($N \ge |n|$) is a PBH uncontrollable mode. -/
theorem isPBHUncontrollableMode_of_mem_contributingEigenvalues {A : Matrix n n K}
    {B : Matrix n m K} {N : ℕ} {y : n → K} {lam : K} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0)
    (hlam : lam ∈ contributingEigenvalues A y) :
    IsPBHUncontrollableMode A B lam := by
  obtain ⟨w, hw, -⟩ :=
    exists_isPBHUncontrollableVec_mem_krylovSubspace_of_mulVec_eq_zero hN hy hlam
  exact isPBHUncontrollableMode_iff.mpr ⟨w, hw⟩

end SpectralExtractionPBH

/-! ### 3. Scalar-extension invariance and complex conjugate-pair extraction for real systems -/

section ScalarExtensionInvariance
variable {n : Type*} [Fintype n]

/-- Scalar-extension invariance of `Matrix.minimalKrylovOrder` along any homomorphism between
fields. -/
theorem minimalKrylovOrder_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : Matrix n n K) (y : n → K) :
    minimalKrylovOrder (A.map f) (fun i ↦ f (y i)) = minimalKrylovOrder A y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · rw [show (fun i : n ↦ f ((0 : n → K) i)) = 0 from funext fun _ ↦ map_zero f,
      minimalKrylovOrder_zero, minimalKrylovOrder_zero]
  · have hyL : (fun i ↦ f (y i)) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h0 ↦ hi (f.injective (by simpa using congrFun h0 i))
    have h1 := isLeast_krylovIterMatrix_rank_eq_of_ne_zero (A := A) hy
    have h2 := isLeast_krylovIterMatrix_rank_eq_of_ne_zero (A := A.map f) hyL
    have hset : {j : ℕ | 1 ≤ j ∧
        (krylovIterMatrix (A.map f) (fun i ↦ f (y i)) (j + 1)).rank =
          (krylovIterMatrix (A.map f) (fun i ↦ f (y i)) j).rank} =
        {j : ℕ | 1 ≤ j ∧
          (krylovIterMatrix A y (j + 1)).rank = (krylovIterMatrix A y j).rank} := by
      ext j; simp only [Set.mem_ofPred_eq, krylovIterMatrix_map, Matrix.rank_map]
    rw [hset] at h2; exact h2.unique h1

/-- Complexification of a real system $(A, y)$ preserves `Matrix.minimalKrylovOrder`. -/
theorem minimalKrylovOrder_map_ofReal (A : Matrix n n ℝ) (y : n → ℝ) :
    minimalKrylovOrder (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) = minimalKrylovOrder A y :=
  minimalKrylovOrder_map (algebraMap ℝ ℂ) A y

/-- Scalar-extension invariance of `Matrix.extractedMinimalPoly` along any homomorphism between
fields. -/
theorem extractedMinimalPoly_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : Matrix n n K) (y : n → K) :
    (extractedMinimalPoly A y).map f = extractedMinimalPoly (A.map f) (fun i ↦ f (y i)) := by
  classical
  set P := extractedMinimalPoly A y; set yL : n → L := fun i ↦ f (y i)
  have hdeg : (P.map f).natDegree ≤ (extractedMinimalPoly (A.map f) yL).natDegree := by
    rw [(extractedMinimalPoly_monic A y).natDegree_map f,
      natDegree_extractedMinimalPoly_eq_minimalKrylovOrder,
      natDegree_extractedMinimalPoly_eq_minimalKrylovOrder, minimalKrylovOrder_map]
  have haeval : aeval ((A.map f)ᵀ.mulVecLin : Module.End L (n → L)) (P.map f) yL = 0 := by
    have hcomm : ∀ Q : K[X],
        aeval ((A.map f)ᵀ.mulVecLin : Module.End L (n → L)) (Q.map f) yL =
          fun i ↦ f (aeval (Aᵀ.mulVecLin : Module.End K (n → K)) Q y i) := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
        ext i; exact (map_add f _ _).symm
      | monomial k a =>
        ext i
        rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_mul_assoc, one_mul, LinearMap.smul_apply, LinearMap.smul_apply,
          mulVecLin_pow_apply, mulVecLin_pow_apply, transpose_map_pow]
        simp [Matrix.mulVec, dotProduct, yL]
    rw [hcomm P, aeval_A_transpose_extractedMinimalPoly_eq_zero]; ext i; exact map_zero f
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (extractedMinimalPoly_monic (A.map f) yL) ((extractedMinimalPoly_monic A y).map f)
    ((aeval_A_transpose_extractedMinimalPoly_eq_zero_iff (A.map f) yL _).mp haeval) hdeg

/-- Complexification commutes with `Matrix.extractedMinimalPoly` for real matrices and vectors. -/
theorem extractedMinimalPoly_map_ofReal (A : Matrix n n ℝ) (y : n → ℝ) :
    (extractedMinimalPoly A y).map (algebraMap ℝ ℂ) =
      extractedMinimalPoly (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) :=
  extractedMinimalPoly_map (algebraMap ℝ ℂ) A y

/-- A complex scalar $\lambda \in \mathbb{C}$ is a root of the real polynomial
`extractedMinimalPoly A y` if and only if $\lambda$ belongs to `contributingEigenvalues` of the
complexified pair. -/
theorem aeval_extractedMinimalPoly_real_eq_zero_iff (A : Matrix n n ℝ) (y : n → ℝ) (lam : ℂ) :
    aeval lam (extractedMinimalPoly A y) = 0 ↔
      lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, extractedMinimalPoly_map_ofReal]
  exact isRoot_extractedMinimalPoly_iff_mem_contributingEigenvalues _ _ lam

/-- Complex conjugate-pair symmetry: for real $(A, y)$, $\lambda \in \mathbb{C}$ contributes to the
complexified certificate if and only if $\bar{\lambda}$ (`star lam`) contributes. -/
theorem star_mem_contributingEigenvalues_map_ofReal_iff (A : Matrix n n ℝ) (y : n → ℝ)
    (lam : ℂ) :
    lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) ↔
      star lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) := by
  rw [← aeval_extractedMinimalPoly_real_eq_zero_iff, ← aeval_extractedMinimalPoly_real_eq_zero_iff]
  have hconj : aeval (star lam) (extractedMinimalPoly A y) =
      star (aeval lam (extractedMinimalPoly A y)) :=
    Polynomial.aeval_algHom_apply Complex.conjAe lam (extractedMinimalPoly A y)
  rw [hconj, star_eq_zero]

end ScalarExtensionInvariance

section RealCertificateExtraction
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Unconditional spectral extraction and conjugate-pair recovery for a real system $(A, B)$ and a
real infeasibility certificate $y$ at horizon $N \ge |n|$. -/
theorem real_certificate_spectral_extraction {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ}
    {Δx y : n → ℝ} (hN : Fintype.card n ≤ N) (hy : IsInfeasibilityCertificate A B N Δx y)
    (lam : ℂ) :
    (aeval lam (extractedMinimalPoly A y) = 0 ↔
      lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ))) ∧
    (lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) →
      IsPBHUncontrollableMode (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) lam) ∧
    (lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ)) ↔
      star lam ∈ contributingEigenvalues (A.map (algebraMap ℝ ℂ)) (fun i ↦ (y i : ℂ))) := by
  refine ⟨aeval_extractedMinimalPoly_real_eq_zero_iff A y lam, fun hlam ↦ ?_,
    star_mem_contributingEigenvalues_map_ofReal_iff A y lam⟩
  have hy0 := (isInfeasibilityCertificate_iff.mp hy).1
  have hyC : (horizonControllabilityMatrix (A.map (algebraMap ℝ ℂ))
      (B.map (algebraMap ℝ ℂ)) N)ᵀ *ᵥ (fun i ↦ (y i : ℂ)) = 0 := by
    rw [horizonControllabilityMatrix_map, ← transpose_map]
    ext p; simpa [Matrix.mulVec, dotProduct] using congrArg (algebraMap ℝ ℂ) (congrFun hy0 p)
  exact isPBHUncontrollableMode_of_mem_contributingEigenvalues hN hyC hlam

end RealCertificateExtraction

/-! ### 4. Krylov dimension bounds, diagonalizable equality, and Jordan-block counterexample -/

section KrylovDimensionBounds
variable {K n : Type*} [Field K] [IsAlgClosed K] [Fintype n]

/-- General lower bound on the Krylov saturation order: $|\mathcal{I}_y| \le
\mathrm{minimalKrylovOrder}\,A\,y$. -/
theorem card_contributingEigenvalues_le_minimalKrylovOrder (A : Matrix n n K) (y : n → K) :
    (contributingEigenvalues A y).card ≤ minimalKrylovOrder A y := by
  rw [minimalKrylovOrder_eq_sum_jordanAnnihilatorOrder, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ hlam ↦
    one_le_jordanAnnihilatorOrder_of_mem_contributingEigenvalues hlam

/-- Diagonalizable equality: when $A^\top$ admits a basis $w$ of eigenvectors,
`minimalKrylovOrder A y` equals $|\mathcal{I}_y|$. -/
theorem minimalKrylovOrder_eq_card_contributingEigenvalues_of_eigenbasis {A : Matrix n n K}
    (w : Module.Basis n K (n → K)) (μ : n → K) (hw : ∀ i : n, Aᵀ *ᵥ w i = μ i • w i)
    (y : n → K) :
    minimalKrylovOrder A y = (contributingEigenvalues A y).card := by
  let f : Module.End K (n → K) := Aᵀ.mulVecLin
  have hpow : ∀ (lam : K) (k : ℕ) (i : n),
      ((f - lam • (1 : Module.End K (n → K))) ^ k) (w i) = (μ i - lam) ^ k • w i := fun lam k i ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, show f (w i) = μ i • w i from hw i, ← sub_smul, smul_smul, pow_succ]
  have hdeg_le : ∀ lam ∈ contributingEigenvalues A y, jordanAnnihilatorOrder A y lam ≤ 1 := by
    intro lam _
    set v := genEigenspaceDecomp A y lam
    obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace lam v).mp
      (genEigenspaceDecomp_mem_maxGenEigenspace A y lam)
    let c := w.repr v
    have hv_eq : ∑ i : n, c i • w i = v := w.sum_repr v
    have hk_sum : ∑ i : n, (c i * (μ i - lam) ^ k) • w i = 0 := by
      have h1 : ((f - lam • (1 : Module.End K (n → K))) ^ k) (∑ i : n, c i • w i) = 0 := by
        rwa [hv_eq]
      rw [map_sum] at h1; simpa only [map_smul, hpow, smul_smul] using h1
    have hc0 : ∀ i : n, c i * (μ i - lam) = 0 := fun i ↦ by
      rcases mul_eq_zero.mp (Fintype.linearIndependent_iff.mp w.linearIndependent _ hk_sum i)
        with h0 | h0
      · simp [h0]
      · simp [eq_zero_of_pow_eq_zero h0]
    have haeval : aeval f (X - C lam) v = 0 := by
      rw [aeval_X_sub_C_end, ← hv_eq, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hstep := hpow lam 1 i; simp only [pow_one] at hstep
      rw [map_smul, hstep, smul_smul, hc0 i, zero_smul]
    calc jordanAnnihilatorOrder A y lam
        = (extractedMinimalPoly A v).natDegree :=
          (natDegree_extractedMinimalPoly_eq_minimalKrylovOrder A v).symm
      _ ≤ (X - C lam).natDegree := Polynomial.natDegree_le_of_dvd
          ((aeval_A_transpose_extractedMinimalPoly_eq_zero_iff A v _).mp haeval)
          (X_sub_C_ne_zero lam)
      _ = 1 := natDegree_X_sub_C lam
  rw [minimalKrylovOrder_eq_sum_jordanAnnihilatorOrder, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun lam hlam ↦ le_antisymm (hdeg_le lam hlam)
    (one_le_jordanAnnihilatorOrder_of_mem_contributingEigenvalues hlam)

end KrylovDimensionBounds

section KrylovSubspaceUpperBound
variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- General subspace upper bound: for $N \ge |n|$ and $\boldsymbol{\mathcal{C}}_N(A, B)^\top y = 0$,
`minimalKrylovOrder A y` is at most $\dim_K \ker(\boldsymbol{\mathcal{C}}_N(A, B)^\top)$. -/
theorem minimalKrylovOrder_le_finrank_ker_transpose {A : Matrix n n K} {B : Matrix n m K}
    {N : ℕ} {y : n → K} (hN : Fintype.card n ≤ N)
    (hy : (horizonControllabilityMatrix A B N)ᵀ *ᵥ y = 0) :
    minimalKrylovOrder A y ≤
      Module.finrank K (LinearMap.ker (horizonControllabilityMatrix A B N)ᵀ.mulVecLin) :=
  Submodule.finrank_mono (krylovSubmodule_le_ker_transpose hN hy)

end KrylovSubspaceUpperBound

section JordanCounterexample

/-- Three-state real matrix $\mathrm{blkdiag}\bigl(1, \begin{bsmallmatrix} 2 & 1 \\ 0 & 2
\end{bsmallmatrix}\bigr)$ with a $2 \times 2$ Jordan block at $\lambda = 2$. -/
def jordanCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 2, 1], ![0, 0, 2]]
/-- Definitional formula for `Matrix.jordanCounterexampleA`. -/
theorem jordanCounterexampleA_def :
    jordanCounterexampleA = Matrix.of (![![1, 0, 0], ![0, 2, 1], ![0, 0, 2]] :
      Fin 3 → Fin 3 → ℝ) := rfl
@[simp, grind =] lemma jordanCounterexampleA_apply (i j : Fin 3) :
    jordanCounterexampleA i j =
      (![![1, 0, 0], ![0, 2, 1], ![0, 0, 2]] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- Single-input actuation matrix $[1, 0, 0]^\top$ leaving the $\lambda = 2$ Jordan block
unactuated. -/
def jordanCounterexampleB : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
/-- Definitional formula for `Matrix.jordanCounterexampleB`. -/
theorem jordanCounterexampleB_def :
    jordanCounterexampleB = Matrix.of fun (i : Fin 3) (_ : Fin 1) ↦ if i = 0 then 1 else 0 := rfl
@[simp, grind =] lemma jordanCounterexampleB_apply (i : Fin 3) (j : Fin 1) :
    jordanCounterexampleB i j = if i = 0 then 1 else 0 := rfl

/-- Target displacement $\Delta x = [0, 1, 0]^\top$ for the Jordan counterexample. -/
def jordanCounterexampleDeltaX : Fin 3 → ℝ := ![0, 1, 0]
/-- Definitional formula for `Matrix.jordanCounterexampleDeltaX`. -/
theorem jordanCounterexampleDeltaX_def :
    jordanCounterexampleDeltaX = (![0, 1, 0] : Fin 3 → ℝ) := rfl
@[simp, grind =] lemma jordanCounterexampleDeltaX_apply (i : Fin 3) :
    jordanCounterexampleDeltaX i = (![0, 1, 0] : Fin 3 → ℝ) i := rfl

/-- Infeasibility certificate $y = [0, 1, 0]^\top$ (a grade-2 generalized left eigenvector at
$\lambda = 2$) for the Jordan counterexample. -/
def jordanCounterexampleCert : Fin 3 → ℝ := ![0, 1, 0]
/-- Definitional formula for `Matrix.jordanCounterexampleCert`. -/
theorem jordanCounterexampleCert_def :
    jordanCounterexampleCert = (![0, 1, 0] : Fin 3 → ℝ) := rfl
@[simp, grind =] lemma jordanCounterexampleCert_apply (i : Fin 3) :
    jordanCounterexampleCert i = (![0, 1, 0] : Fin 3 → ℝ) i := rfl

private lemma jordanCounterexampleA_pow_mul_B (k : ℕ) :
    jordanCounterexampleA ^ k * jordanCounterexampleB = jordanCounterexampleB := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]; ext i j; fin_cases j
    fin_cases i <;> simp [Matrix.mul_apply]

/-- The extracted minimal polynomial of `jordanCounterexampleCert` under
`jordanCounterexampleAᵀ` is $(X - 2)^2$. -/
theorem extractedMinimalPoly_jordanCounterexample :
    extractedMinimalPoly jordanCounterexampleA jordanCounterexampleCert = (X - C 2) ^ 2 := by
  set A := jordanCounterexampleA; set y := jordanCounterexampleCert
  let f : Module.End ℝ (Fin 3 → ℝ) := Aᵀ.mulVecLin
  have hy1 : (f - (2 : ℝ) • (1 : Module.End ℝ (Fin 3 → ℝ))) y = ![0, 0, 1] := by
    ext i; change (Aᵀ *ᵥ y) i - 2 * y i = (![0, 0, 1] : Fin 3 → ℝ) i
    fin_cases i <;> simp [A, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hy2 : ((f - (2 : ℝ) • (1 : Module.End ℝ (Fin 3 → ℝ))) ^ 2) y = 0 := by
    rw [sq, mul_apply_eq_comp, hy1]; ext i
    change (Aᵀ *ᵥ (![0, 0, 1] : Fin 3 → ℝ)) i - 2 * (![0, 0, 1] : Fin 3 → ℝ) i = 0
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdvd2 : extractedMinimalPoly A y ∣ (X - C (2 : ℝ)) ^ 2 := by
    rw [← aeval_A_transpose_extractedMinimalPoly_eq_zero_iff, map_pow, aeval_X_sub_C_end]
    exact hy2
  obtain ⟨j, hj_le, hassoc⟩ := (dvd_prime_pow (irreducible_X_sub_C (2 : ℝ)).prime 2).mp hdvd2
  have heq := eq_of_monic_of_associated (extractedMinimalPoly_monic A y)
    ((monic_X_sub_C 2).pow j) hassoc
  have hj_ne0 : j ≠ 0 := by
    rintro rfl; have hy0 := aeval_A_transpose_extractedMinimalPoly_eq_zero A y
    rw [heq, pow_zero, map_one, one_apply_eq_self] at hy0
    have h1 := congrFun hy0 1; simp [y] at h1
  have hj_ne1 : j ≠ 1 := by
    rintro rfl; have hy0 := aeval_A_transpose_extractedMinimalPoly_eq_zero A y
    rw [heq, pow_one, aeval_X_sub_C_end, hy1] at hy0
    have h2 := congrFun hy0 2; simp at h2
  exact (show j = 2 by omega) ▸ heq

/-- Concrete three-state Jordan counterexample: $B \neq 0$, $y = [0, 1, 0]^\top$ is a valid real
infeasibility certificate at horizon $N = 3$, $\lambda = 2$ is the unique complex PBH uncontrollable
mode of $(A, B)$ and the unique contributing eigenvalue of $y$, yet
`minimalKrylovOrder A y = 2 > 1 = |\mathcal{I}_y|`. -/
theorem jordanCounterexample_discrepancy :
    jordanCounterexampleB ≠ 0 ∧
    IsInfeasibilityCertificate jordanCounterexampleA jordanCounterexampleB 3
      jordanCounterexampleDeltaX jordanCounterexampleCert ∧
    (∀ lam : ℂ, IsPBHUncontrollableMode
      (jordanCounterexampleA.map (algebraMap ℝ ℂ))
      (jordanCounterexampleB.map (algebraMap ℝ ℂ)) lam ↔ lam = 2) ∧
    contributingEigenvalues (jordanCounterexampleA.map (algebraMap ℝ ℂ))
      (fun i ↦ (jordanCounterexampleCert i : ℂ)) = {2} ∧
    minimalKrylovOrder jordanCounterexampleA jordanCounterexampleCert = 2 ∧
    (contributingEigenvalues (jordanCounterexampleA.map (algebraMap ℝ ℂ))
      (fun i ↦ (jordanCounterexampleCert i : ℂ))).card <
      minimalKrylovOrder jordanCounterexampleA jordanCounterexampleCert := by
  have hB_ne : jordanCounterexampleB ≠ 0 := fun h ↦ by simpa using congrFun (congrFun h 0) 0
  have hcert : IsInfeasibilityCertificate jordanCounterexampleA jordanCounterexampleB 3
      jordanCounterexampleDeltaX jordanCounterexampleCert := by
    rw [isInfeasibilityCertificate_iff_forall_pow]
    refine ⟨fun k _ ↦ ?_, by simp [dotProduct, Fin.sum_univ_three]⟩
    ext j; fin_cases j
    rw [← transpose_pow, ← transpose_mul, jordanCounterexampleA_pow_mul_B]
    simp [Matrix.mulVec, dotProduct]
  have hmode : ∀ lam : ℂ, IsPBHUncontrollableMode
      (jordanCounterexampleA.map (algebraMap ℝ ℂ))
      (jordanCounterexampleB.map (algebraMap ℝ ℂ)) lam ↔ lam = 2 := fun lam ↦ by
    rw [isPBHUncontrollableMode_iff]; refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hlam ↦ ?_⟩
    · rcases isPBHUncontrollableVec_iff.mp hw with ⟨hw_ne, hAw, hBw⟩
      have hw0 : w 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 0
      have hAw1 := congrFun hAw 1; have hAw2 := congrFun hAw 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, transpose_apply, map_apply,
        jordanCounterexampleA_apply, Pi.smul_apply, smul_eq_mul] at hAw1 hAw2
      by_contra hne
      have h2lam : (2 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hw1 : w 1 = 0 := by
        have h1 : (2 - lam) * w 1 = 0 := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero,
            map_ofNat] at hAw1
          linear_combination hAw1
        exact (mul_eq_zero.mp h1).resolve_left h2lam
      have hw2 : w 2 = 0 := by
        have h2 : (2 - lam) * w 2 = 0 := by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one,
            map_ofNat] at hAw2
          linear_combination hAw2 - hw1
        exact (mul_eq_zero.mp h2).resolve_left h2lam
      exact hw_ne (funext fun i ↦ by fin_cases i; exacts [hw0, hw1, hw2])
    · subst hlam
      refine ⟨![0, 0, 1], isPBHUncontrollableVec_iff.mpr ⟨fun h ↦ by simpa using congrFun h 2,
        ?_, ?_⟩⟩
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · ext j; fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcontrib : contributingEigenvalues (jordanCounterexampleA.map (algebraMap ℝ ℂ))
      (fun i ↦ (jordanCounterexampleCert i : ℂ)) = {2} := by
    ext lam
    rw [← aeval_extractedMinimalPoly_real_eq_zero_iff, extractedMinimalPoly_jordanCounterexample,
      Finset.mem_singleton]
    simp [sub_eq_zero]
  have hord : minimalKrylovOrder jordanCounterexampleA jordanCounterexampleCert = 2 := by
    rw [← natDegree_extractedMinimalPoly_eq_minimalKrylovOrder,
      extractedMinimalPoly_jordanCounterexample, natDegree_pow, natDegree_X_sub_C, mul_one]
  exact ⟨hB_ne, hcert, hmode, hcontrib, hord, by rw [hcontrib, hord]; simp⟩

end JordanCounterexample

end Papers.arxiv_2606_15181
