/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando De Terán, Froilán M. Dopico,
   "Generic real Jordan canonical forms", arXiv:2601.15033, https://arxiv.org/abs/2601.15033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockRealSchur
public import PaperLib.Analysis.Matrix.EigenvalueContinuity
public import PaperLib.LinearAlgebra.JordanNormalForm.RealExistence
public import PaperLib.LinearAlgebra.JordanNormalForm.RealUniqueness

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Definitions for Generic Real Jordan Canonical Forms

Formalizes the core definitions and structural lemmas from Section 2 and
Section 3 of De Terán and Dopico, *Generic real Jordan canonical forms*
(`arXiv:2601.15033`):

1. **Real Jordan blocks** (`realJordanBlock k a b`, `\eqref{jordanblocks}`): `2k × 2k` blocks
   $C_k(a, b)$ built on canonical `Matrix.complexRealJordanBlock k a (-b)` and
   `Matrix.realModalBlock a b`, together with `Matrix.upperJordanBlock k μ` for $J_k(\mu)$.
2. **Real similarity orbit, tangent space, and codimension** (`realOrbit`, `\eqref{orbit}`;
   `orbitTangentSpace`, `centralizerSubspace`, `orbitCodim`, `\eqref{eq.codimorb}`): proves
   `orbitCodim_eq_finrank_centralizer`.
3. **Grouped RJCF matrices, real similarity bundles, and bundle codimension** (`groupedRJCFMatrix`,
   `\eqref{rjcf}`; `realBundle`, `\eqref{bundle}` with the sharp repair $a_i \in \mathbb{R}$,
   $b_i > 0$; `bundleCodim`, `\eqref{eq.codimbund}`; `genericRJCFMatrix` and canonical generic seed
   data).

## Main declarations

* `Papers.arxiv_2601_15033.realJordanBlock`
* `Papers.arxiv_2601_15033.realOrbit`
* `Papers.arxiv_2601_15033.commutatorMap`
* `Papers.arxiv_2601_15033.orbitTangentSpace`
* `Papers.arxiv_2601_15033.centralizerSubspace`
* `Papers.arxiv_2601_15033.orbitCodim`
* `Papers.arxiv_2601_15033.orbitCodim_eq_finrank_centralizer`
* `Papers.arxiv_2601_15033.groupedRJCFMatrix`
* `Papers.arxiv_2601_15033.realBundle`
* `Papers.arxiv_2601_15033.distinctRealEigCount`
* `Papers.arxiv_2601_15033.distinctConjPairCount`
* `Papers.arxiv_2601_15033.bundleCodim`
* `Papers.arxiv_2601_15033.genericRJCFMatrix`
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2601_15033

/-! ### 1. Real Jordan Blocks -/

section Blocks

/-- A `2k × 2k` real Jordan block $C_k(a, b)$ associated with the conjugate eigenvalue pair
$a \pm b i$, with $2 × 2$ diagonal blocks `Matrix.realModalBlock a b` and $I_2$ on the first
superdiagonal (`\eqref{jordanblocks}`). -/
def realJordanBlock (k : ℕ) (a b : ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.complexRealJordanBlock k a (-b)

/-- Definitional expansion of `realJordanBlock`. -/
theorem realJordanBlock_def (k : ℕ) (a b : ℝ) :
    realJordanBlock k a b = Matrix.complexRealJordanBlock k a (-b) := by
  rfl

/-- Entrywise evaluation of `realJordanBlock`. -/
@[simp, grind =]
theorem realJordanBlock_apply (k : ℕ) (a b : ℝ) (i j : Fin (2 * k)) :
    realJordanBlock k a b i j =
      if (j : ℕ) / 2 = (i : ℕ) / 2 then
        Matrix.realModalBlock a b ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
          ⟨(j : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
      else if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2 then
        1
      else 0 := by
  rw [realJordanBlock_def, Matrix.complexRealJordanBlock_apply]
  split_ifs with hd
  · have hrot : Matrix.complexRealRotationBlock a (-b) = Matrix.realModalBlock a b := by
      ext u v
      fin_cases u <;> fin_cases v <;> simp
    rw [hrot]
  · rfl
  · rfl

/-- For `k = 1`, `realJordanBlock 1 a b` reindexes to `Matrix.realModalBlock a b`. -/
theorem realJordanBlock_one (a b : ℝ) :
    (realJordanBlock 1 a b).reindex (finCongr (mul_one 2)) (finCongr (mul_one 2)) =
      Matrix.realModalBlock a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- `realJordanBlock k a b` is similar over `ℝ` to `Matrix.complexRealJordanBlock k a b`. -/
theorem isSimilar_realJordanBlock_complexRealJordanBlock (k : ℕ) (a b : ℝ) :
    Matrix.IsSimilar (realJordanBlock k a b) (Matrix.complexRealJordanBlock k a b) := by
  simpa [realJordanBlock_def] using
    (Matrix.isSimilar_complexRealJordanBlock_neg_imag k a b).symm

/-- Characteristic polynomial of `realJordanBlock k a b`. -/
theorem charpoly_realJordanBlock (k : ℕ) (a b : ℝ) :
    (realJordanBlock k a b).charpoly = ((X - C a) ^ 2 + C (b ^ 2)) ^ k := by
  rw [realJordanBlock_def, Matrix.charpoly_complexRealJordanBlock]
  simp

/-- Complexified characteristic polynomial of `realJordanBlock k a b`. -/
theorem charpoly_realJordanBlock_map_complex (k : ℕ) (a b : ℝ) :
    ((realJordanBlock k a b).map (algebraMap ℝ ℂ)).charpoly =
      ((X - C ((a : ℂ) + (b : ℂ) * Complex.I)) *
        (X - C ((a : ℂ) - (b : ℂ) * Complex.I))) ^ k := by
  rw [Matrix.charpoly_map, charpoly_realJordanBlock, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  congr 1
  simp only [Complex.coe_algebraMap]
  push_cast
  simp only [map_sub, map_add, map_mul, map_pow]
  have h1 : (X - C (a : ℂ)) ^ 2 + C (b : ℂ) ^ 2 =
      X ^ 2 - 2 * C (a : ℂ) * X + (C (a : ℂ) ^ 2 + C (b : ℂ) ^ 2) := by
    ring
  have h2 : (X - (C (a : ℂ) + C (b : ℂ) * C Complex.I)) *
      (X - (C (a : ℂ) - C (b : ℂ) * C Complex.I)) =
      X ^ 2 - 2 * C (a : ℂ) * X + (C (a : ℂ) ^ 2 - C (b : ℂ) ^ 2 * C Complex.I ^ 2) := by
    ring
  have hI : C (Complex.I : ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [h1, h2, hI]
  ring

end Blocks

/-! ### 2. Real Similarity Orbit, Tangent Space, and Codimension (`\eqref{orbit}`,
`\eqref{eq.codimorb}`) -/

section OrbitAndCodimension

/-- The real similarity orbit
$\mathcal{O}_{\mathbb{R}}(A) = \{P^{-1} A P : P \in GL_n(\mathbb{R})\}$ (`\eqref{orbit}`). -/
def realOrbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {B : Matrix (Fin n) (Fin n) ℝ | ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, P.inv * A * P.val = B}

/-- Definitional expansion of `realOrbit`. -/
theorem realOrbit_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realOrbit A =
      {B : Matrix (Fin n) (Fin n) ℝ |
        ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, P.inv * A * P.val = B} := by
  rfl

/-- Membership in `realOrbit A` via `P⁻¹ A P`. -/
theorem mem_realOrbit_iff_exists_inv_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    B ∈ realOrbit A ↔ ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, P.inv * A * P.val = B := by
  rfl

/-- Membership in `realOrbit A` is equivalent to `Matrix.IsSimilar A B`. -/
@[simp, grind =]
theorem mem_realOrbit_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    B ∈ realOrbit A ↔ Matrix.IsSimilar A B := by
  rw [mem_realOrbit_iff_exists_inv_mul, Matrix.isSimilar_iff]
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P⁻¹, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P⁻¹, hP⟩

/-- A matrix lies in its own real similarity orbit. -/
theorem mem_realOrbit_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : A ∈ realOrbit A :=
  (mem_realOrbit_iff A A).mpr (Matrix.IsSimilar.refl A)

/-- Similar matrices have identical real similarity orbits. -/
theorem realOrbit_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : realOrbit A = realOrbit B := by
  ext M
  simp only [mem_realOrbit_iff]
  exact ⟨fun hAM ↦ h.symm.trans hAM, fun hBM ↦ h.trans hBM⟩

/-- Every matrix in `realOrbit A` has the same characteristic polynomial as `A`. -/
theorem mem_realOrbit_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : B ∈ realOrbit A) : B.charpoly = A.charpoly :=
  ((mem_realOrbit_iff A B).mp h).charpoly_eq.symm

/-- The linear commutator map $X \mapsto X A - A X$ on $M_n(\mathbb{R})$. -/
def commutatorMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun X := X * A - A * X
  map_add' X Y := by rw [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c X := by simp [smul_sub]

/-- Definitional expansion of `commutatorMap`. -/
theorem commutatorMap_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (commutatorMap A : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun X ↦ X * A - A * X := by
  rfl

/-- Evaluation of `commutatorMap`. -/
@[simp, grind =]
theorem commutatorMap_apply {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    commutatorMap A X = X * A - A * X := by
  rfl

/-- The tangent space $\mathcal{T}_A = \{XA - AX : X \in \mathbb{R}^{n \times n}\}$ at `A`. -/
def orbitTangentSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.range (commutatorMap A)

/-- Definitional expansion of `orbitTangentSpace`. -/
theorem orbitTangentSpace_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    orbitTangentSpace A = LinearMap.range (commutatorMap A) := by
  rfl

/-- Membership characterization for `orbitTangentSpace A`. -/
@[simp, grind =]
theorem mem_orbitTangentSpace_iff {n : ℕ} (A Y : Matrix (Fin n) (Fin n) ℝ) :
    Y ∈ orbitTangentSpace A ↔ ∃ X : Matrix (Fin n) (Fin n) ℝ, X * A - A * X = Y := by
  simp [orbitTangentSpace_def]

/-- The centralizer $\{X \in \mathbb{R}^{n \times n} : X A - A X = 0\}$ as a real subspace. -/
def centralizerSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.ker (commutatorMap A)

/-- Definitional expansion of `centralizerSubspace`. -/
theorem centralizerSubspace_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    centralizerSubspace A = LinearMap.ker (commutatorMap A) := by
  rfl

/-- Membership characterization for `centralizerSubspace A`. -/
@[simp, grind =]
theorem mem_centralizerSubspace_iff {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ centralizerSubspace A ↔ X * A - A * X = 0 := by
  simp [centralizerSubspace_def]

/-- The codimension $\mathrm{codim}_{\mathbb{R}}(\mathcal{O}_{\mathbb{R}}(A)) =
n^2 - \dim_{\mathbb{R}}(\mathcal{T}_A)$. -/
def orbitCodim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  n ^ 2 - Module.finrank ℝ (orbitTangentSpace A)

/-- Definitional expansion of `orbitCodim`. -/
theorem orbitCodim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    orbitCodim A = n ^ 2 - Module.finrank ℝ (orbitTangentSpace A) := by
  rfl

/-- Guard bound ensuring `Module.finrank ℝ (orbitTangentSpace A) ≤ n ^ 2`. -/
theorem finrank_orbitTangentSpace_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (orbitTangentSpace A) ≤ n ^ 2 := by
  have hle := Submodule.finrank_le (orbitTangentSpace A)
  simpa [Module.finrank_matrix, Fintype.card_fin, sq] using hle

/-- Equation `\eqref{eq.codimorb}`: $\mathrm{codim}_{\mathbb{R}}\, \mathcal{O}_{\mathbb{R}}(A) =
\dim_{\mathbb{R}} \{X \in \mathbb{R}^{n \times n} : X A - A X = 0\}$. -/
theorem orbitCodim_eq_finrank_centralizer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    orbitCodim A = Module.finrank ℝ (centralizerSubspace A) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (commutatorMap A)
  have hdim : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  rw [hdim] at hrk
  rw [orbitCodim_def, orbitTangentSpace_def, centralizerSubspace_def]
  omega

/-- Similar matrices have linearly isomorphic centralizer subspaces, hence equal `finrank`. -/
theorem finrank_centralizerSubspace_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) :
    Module.finrank ℝ (centralizerSubspace A) = Module.finrank ℝ (centralizerSubspace B) := by
  obtain ⟨P, hP⟩ := h
  have hmul (M N : Matrix (Fin n) (Fin n) ℝ) :
      (P.val * M * P.inv) * (P.val * N * P.inv) = P.val * (M * N) * P.inv := by
    calc (P.val * M * P.inv) * (P.val * N * P.inv)
        = P.val * (M * ((P.inv * P.val) * N)) * P.inv := by simp only [Matrix.mul_assoc]
      _ = P.val * (M * N) * P.inv := by rw [P.inv_val, Matrix.one_mul]
  have hcancelL (M : Matrix (Fin n) (Fin n) ℝ) :
      P.inv * (P.val * M * P.inv) * P.val = M := by
    calc P.inv * (P.val * M * P.inv) * P.val
        = (P.inv * P.val) * M * (P.inv * P.val) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]
  have hcancelR (M : Matrix (Fin n) (Fin n) ℝ) :
      P.val * (P.inv * M * P.val) * P.inv = M := by
    calc P.val * (P.inv * M * P.val) * P.inv
        = (P.val * P.inv) * M * (P.val * P.inv) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [P.val_inv, Matrix.one_mul, Matrix.mul_one]
  have hPA : ∀ X, P.val * X * P.inv ∈ centralizerSubspace B ↔ X ∈ centralizerSubspace A := by
    intro X
    simp only [mem_centralizerSubspace_iff, sub_eq_zero]
    rw [← hP, hmul X A, hmul A X]
    constructor
    · intro hcomm
      have h2 := congrArg (fun M ↦ P.inv * M * P.val) hcomm
      simpa only [hcancelL] using h2
    · intro hcomm
      rw [hcomm]
  let e : centralizerSubspace A ≃ₗ[ℝ] centralizerSubspace B :=
    { toFun := fun ⟨X, hX⟩ ↦ ⟨P.val * X * P.inv, (hPA X).mpr hX⟩
      invFun := fun ⟨Y, hY⟩ ↦ ⟨P.inv * Y * P.val, by
        apply (hPA _).mp
        rwa [hcancelR]⟩
      left_inv := fun ⟨X, _⟩ ↦ Subtype.ext (hcancelL X)
      right_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (hcancelR Y)
      map_add' := fun ⟨X₁, _⟩ ⟨X₂, _⟩ ↦ Subtype.ext (by
        simp [Matrix.add_mul, Matrix.mul_add])
      map_smul' := fun c ⟨X, _⟩ ↦ Subtype.ext (by simp) }
  exact e.finrank_eq

/-- Similar matrices have the same orbit codimension. -/
theorem orbitCodim_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : orbitCodim A = orbitCodim B := by
  rw [orbitCodim_eq_finrank_centralizer, orbitCodim_eq_finrank_centralizer,
    finrank_centralizerSubspace_eq_of_isSimilar h]

end OrbitAndCodimension

/-! ### 3. Grouped RJCF, Real Bundles (`\eqref{rjcf}`, `\eqref{bundle}`), and Generic Bundles -/

section Bundles

/-- Grouped real Jordan canonical form matrix (`\eqref{rjcf}`):
$\bigoplus_{i=1}^r \left(\bigoplus_{j=1}^{d_i} C_{\ell_{j,i}}(a_i, b_i)\right) \oplus
\bigoplus_{i=1}^s \left(\bigoplus_{j=1}^{e_i} J_{k_{j,i}}(c_i)\right)$. -/
def groupedRJCFMatrix {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let J_c : Matrix (Fin (∑ i, ∑ j, 2 * ℓ i j)) (Fin (∑ i, ∑ j, 2 * ℓ i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, 2 * ℓ i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ 2 * ℓ i j) rfl fun j ↦
        realJordanBlock (ℓ i j) (a i) (b i)
  let J_r : Matrix (Fin (∑ i, ∑ j, k i j)) (Fin (∑ i, ∑ j, k i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, k i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ k i j) rfl fun j ↦
        Matrix.upperJordanBlock (k i j) (c i)
  (Matrix.fromBlocks J_c 0 0 J_r).reindex
    (finSumFinEquiv.trans (finCongr hsum)) (finSumFinEquiv.trans (finCongr hsum))

/-- Definitional expansion of `groupedRJCFMatrix`. -/
theorem groupedRJCFMatrix_def {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    groupedRJCFMatrix d ℓ a b e k c hsum =
      let J_c : Matrix (Fin (∑ i, ∑ j, 2 * ℓ i j)) (Fin (∑ i, ∑ j, 2 * ℓ i j)) ℝ :=
        Matrix.sigmaBlockDiag (fun i ↦ ∑ j, 2 * ℓ i j) rfl fun i ↦
          Matrix.sigmaBlockDiag (fun j ↦ 2 * ℓ i j) rfl fun j ↦
            realJordanBlock (ℓ i j) (a i) (b i)
      let J_r : Matrix (Fin (∑ i, ∑ j, k i j)) (Fin (∑ i, ∑ j, k i j)) ℝ :=
        Matrix.sigmaBlockDiag (fun i ↦ ∑ j, k i j) rfl fun i ↦
          Matrix.sigmaBlockDiag (fun j ↦ k i j) rfl fun j ↦
            Matrix.upperJordanBlock (k i j) (c i)
      (Matrix.fromBlocks J_c 0 0 J_r).reindex
        (finSumFinEquiv.trans (finCongr hsum)) (finSumFinEquiv.trans (finCongr hsum)) := by
  rfl

private lemma sigmaBlockDiag_sigmaBlockDiag_eq_reindex {p : ℕ} (d : Fin p → ℕ)
    (m : ∀ i, Fin (d i) → ℕ) (B : ∀ i j, Matrix (Fin (m i j)) (Fin (m i j)) ℝ) :
    let e_flat : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
    let m_flat : Fin (∑ i, d i) → ℕ := fun u ↦ m (e_flat.symm u).1 (e_flat.symm u).2
    let hsum_m : ∑ u, m_flat u = ∑ i, ∑ j, m i j := by
      change ∑ u, m (e_flat.symm u).1 (e_flat.symm u).2 = _
      rw [Equiv.sum_comp e_flat.symm (fun p : Σ i, Fin (d i) ↦ m p.1 p.2), Fintype.sum_sigma]
    Matrix.IsSimilar
      (Matrix.sigmaBlockDiag (fun i ↦ ∑ j, m i j) rfl fun i ↦
        Matrix.sigmaBlockDiag (fun j ↦ m i j) rfl fun j ↦ B i j)
      (Matrix.sigmaBlockDiag m_flat hsum_m fun u ↦ B (e_flat.symm u).1 (e_flat.symm u).2) := by
  intro e_flat m_flat hsum_m
  let N := ∑ i, ∑ j, m i j
  let L_idx := Σ i : Fin p, Σ j : Fin (d i), Fin (m i j)
  let R_idx := Σ u : Fin (∑ i, d i), Fin (m_flat u)
  let eL : L_idx ≃ Fin N :=
    (Equiv.sigmaCongrRight fun i ↦ finSigmaFinEquiv).trans finSigmaFinEquiv
  let eR : R_idx ≃ Fin N := finSigmaFinEquiv.trans (finCongr hsum_m)
  have hm_eq (i : Fin p) (j : Fin (d i)) :
      m i j = m_flat (e_flat ⟨i, j⟩) := by
    dsimp only [m_flat]
    rw [e_flat.symm_apply_apply]
  let eLR : L_idx ≃ R_idx :=
    { toFun := fun ⟨i, j, x⟩ ↦ ⟨e_flat ⟨i, j⟩, finCongr (hm_eq i j) x⟩
      invFun := fun ⟨u, x⟩ ↦
        ⟨(e_flat.symm u).1, (e_flat.symm u).2, x⟩
      left_inv := fun ⟨i, j, x⟩ ↦ by
        have h : e_flat.symm (e_flat ⟨i, j⟩) = ⟨i, j⟩ := e_flat.symm_apply_apply ⟨i, j⟩
        have aux : ∀ q : Σ a : Fin p, Fin (d a), q = ⟨i, j⟩ →
            ∀ y : Fin (m q.1 q.2), (y : ℕ) = (x : ℕ) →
            (⟨q.1, ⟨q.2, y⟩⟩ : L_idx) = ⟨i, ⟨j, x⟩⟩ := by
          intro q hq y hy
          subst hq
          exact congrArg (fun z ↦ (⟨i, ⟨j, z⟩⟩ : L_idx)) (Fin.ext hy)
        exact aux _ h _ (by simp)
      right_inv := fun ⟨u, x⟩ ↦ by
        have h : e_flat ⟨(e_flat.symm u).1, (e_flat.symm u).2⟩ = u := e_flat.apply_symm_apply u
        have aux : ∀ v : Fin (∑ i, d i), v = u →
            ∀ y : Fin (m_flat v), (y : ℕ) = (x : ℕ) →
            (⟨v, y⟩ : R_idx) = ⟨u, x⟩ := by
          rintro v rfl y hy
          exact congrArg (fun z ↦ (⟨v, z⟩ : R_idx)) (Fin.ext hy)
        exact aux _ h _ (by simp) }
  let π : Fin N ≃ Fin N := eL.symm.trans (eLR.trans eR)
  have hre : (Matrix.sigmaBlockDiag (fun i ↦ ∑ j, m i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ m i j) rfl fun j ↦ B i j).reindex π π =
      Matrix.sigmaBlockDiag m_flat hsum_m fun u ↦ B (e_flat.symm u).1 (e_flat.symm u).2 := by
    ext x y
    obtain ⟨u, rfl⟩ := eR.surjective x
    obtain ⟨v, rfl⟩ := eR.surjective y
    obtain ⟨⟨i₁, j₁, a₁⟩, rfl⟩ := eLR.surjective u
    obtain ⟨⟨i₂, j₂, a₂⟩, rfl⟩ := eLR.surjective v
    have hπ₁ : π.symm (eR (eLR ⟨i₁, j₁, a₁⟩)) = eL ⟨i₁, j₁, a₁⟩ := by simp [π]
    have hπ₂ : π.symm (eR (eLR ⟨i₂, j₂, a₂⟩)) = eL ⟨i₂, j₂, a₂⟩ := by simp [π]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ₁, hπ₂]
    have hL₁ : eL ⟨i₁, j₁, a₁⟩ =
        Fin.cast rfl (finSigmaFinEquiv ⟨i₁, Fin.cast rfl (finSigmaFinEquiv ⟨j₁, a₁⟩)⟩) := rfl
    have hL₂ : eL ⟨i₂, j₂, a₂⟩ =
        Fin.cast rfl (finSigmaFinEquiv ⟨i₂, Fin.cast rfl (finSigmaFinEquiv ⟨j₂, a₂⟩)⟩) := rfl
    have hR₁ : eR (eLR ⟨i₁, j₁, a₁⟩) = Fin.cast hsum_m
        (finSigmaFinEquiv ⟨e_flat ⟨i₁, j₁⟩, finCongr (hm_eq i₁ j₁) a₁⟩) := rfl
    have hR₂ : eR (eLR ⟨i₂, j₂, a₂⟩) = Fin.cast hsum_m
        (finSigmaFinEquiv ⟨e_flat ⟨i₂, j₂⟩, finCongr (hm_eq i₂ j₂) a₂⟩) := rfl
    rw [hL₁, hL₂, hR₁, hR₂]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Matrix.sigmaBlockDiag_apply_same]
      by_cases hj : j₁ = j₂
      · subst hj
        rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same]
        have hB_cast : ∀ q : Σ i : Fin p, Fin (d i), q = ⟨i₁, j₁⟩ →
            ∀ (y₁ y₂ : Fin (m q.1 q.2)), (y₁ : ℕ) = (a₁ : ℕ) → (y₂ : ℕ) = (a₂ : ℕ) →
            B i₁ j₁ a₁ a₂ = B q.1 q.2 y₁ y₂ := by
          intro q hq y₁ y₂ h1 h2
          subst hq
          congr 1
          · exact Fin.ext h1.symm
          · exact Fin.ext h2.symm
        exact hB_cast _ (e_flat.symm_apply_apply ⟨i₁, j₁⟩) _ _ (by simp) (by simp)
      · have hne : e_flat ⟨i₁, j₁⟩ ≠ e_flat ⟨i₁, j₂⟩ := fun h ↦ by
          have := e_flat.injective h
          exact hj (eq_of_heq (Sigma.mk.inj_iff.mp this).2)
        rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ hj, Matrix.sigmaBlockDiag_apply_ne _ _ _ hne]
    · have hne : e_flat ⟨i₁, j₁⟩ ≠ e_flat ⟨i₂, j₂⟩ := fun h ↦
        hi (congrArg Sigma.fst (e_flat.injective h))
      rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ hi, Matrix.sigmaBlockDiag_apply_ne _ _ _ hne]
  rw [← hre]
  exact Matrix.IsSimilar.reindex π _

/-- A `groupedRJCFMatrix` is similar over `ℝ` to the flattened `Matrix.realJordanNormalMatrix`. -/
theorem isSimilar_groupedRJCFMatrix_realJordanNormalMatrix {r s n : ℕ}
    (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ) (a b : Fin r → ℝ)
    (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    let e_r : (Σ i, Fin (e i)) ≃ Fin (∑ i, e i) := finSigmaFinEquiv
    let e_c : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
    let r_flat : Fin (∑ i, e i) → ℕ := fun u ↦ k (e_r.symm u).1 (e_r.symm u).2
    let lam_flat : Fin (∑ i, e i) → ℝ := fun u ↦ c (e_r.symm u).1
    let s_flat : Fin (∑ i, d i) → ℕ := fun v ↦ ℓ (e_c.symm v).1 (e_c.symm v).2
    let α_flat : Fin (∑ i, d i) → ℝ := fun v ↦ a (e_c.symm v).1
    let β_flat : Fin (∑ i, d i) → ℝ := fun v ↦ b (e_c.symm v).1
    let hsum_flat : (∑ u, r_flat u) + (∑ v, 2 * s_flat v) = n := by
      have hr : ∑ u, r_flat u = ∑ i, ∑ j, k i j := by
        change ∑ u, k (e_r.symm u).1 (e_r.symm u).2 = _
        rw [Equiv.sum_comp e_r.symm (fun p : Σ i, Fin (e i) ↦ k p.1 p.2), Fintype.sum_sigma]
      have hc : ∑ v, 2 * s_flat v = ∑ i, ∑ j, 2 * ℓ i j := by
        change ∑ v, 2 * ℓ (e_c.symm v).1 (e_c.symm v).2 = _
        rw [Equiv.sum_comp e_c.symm (fun p : Σ i, Fin (d i) ↦ 2 * ℓ p.1 p.2), Fintype.sum_sigma]
      omega
    Matrix.IsSimilar (groupedRJCFMatrix d ℓ a b e k c hsum)
      (Matrix.realJordanNormalMatrix r_flat lam_flat s_flat α_flat β_flat hsum_flat) := by
  intro e_r e_c r_flat lam_flat s_flat α_flat β_flat hsum_flat
  have hr_sum : ∑ u, r_flat u = ∑ i, ∑ j, k i j := by
    change ∑ u, k (e_r.symm u).1 (e_r.symm u).2 = _
    rw [Equiv.sum_comp e_r.symm (fun p : Σ i, Fin (e i) ↦ k p.1 p.2), Fintype.sum_sigma]
  have hc_sum : ∑ v, 2 * s_flat v = ∑ i, ∑ j, 2 * ℓ i j := by
    change ∑ v, 2 * ℓ (e_c.symm v).1 (e_c.symm v).2 = _
    rw [Equiv.sum_comp e_c.symm (fun p : Σ i, Fin (d i) ↦ 2 * ℓ p.1 p.2), Fintype.sum_sigma]
  let J_c0 : Matrix (Fin (∑ i, ∑ j, 2 * ℓ i j)) (Fin (∑ i, ∑ j, 2 * ℓ i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, 2 * ℓ i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ 2 * ℓ i j) rfl fun j ↦
        realJordanBlock (ℓ i j) (a i) (b i)
  let J_r0 : Matrix (Fin (∑ i, ∑ j, k i j)) (Fin (∑ i, ∑ j, k i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, k i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ k i j) rfl fun j ↦
        Matrix.upperJordanBlock (k i j) (c i)
  have hsim_c1 : Matrix.IsSimilar J_c0
      (Matrix.sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
        realJordanBlock (s_flat v) (α_flat v) (β_flat v)) :=
    sigmaBlockDiag_sigmaBlockDiag_eq_reindex d (fun i j ↦ 2 * ℓ i j)
      (fun i j ↦ realJordanBlock (ℓ i j) (a i) (b i))
  have hsim_c2 : Matrix.IsSimilar
      (Matrix.sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
        realJordanBlock (s_flat v) (α_flat v) (β_flat v))
      (Matrix.sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
        Matrix.complexRealJordanBlock (s_flat v) (α_flat v) (β_flat v)) :=
    Matrix.isSimilar_sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
      isSimilar_realJordanBlock_complexRealJordanBlock (s_flat v) (α_flat v) (β_flat v)
  have hsim_c : Matrix.IsSimilar J_c0
      (Matrix.sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
        Matrix.complexRealJordanBlock (s_flat v) (α_flat v) (β_flat v)) :=
    hsim_c1.trans hsim_c2
  have hsim_r : Matrix.IsSimilar J_r0 (Matrix.jordanNormalMatrix r_flat lam_flat hr_sum) :=
    sigmaBlockDiag_sigmaBlockDiag_eq_reindex e k fun i j ↦ Matrix.upperJordanBlock (k i j) (c i)
  obtain ⟨Pc, hPc⟩ := hsim_c
  obtain ⟨Pr, hPr⟩ := hsim_r
  let σ : Fin (∑ i, ∑ j, 2 * ℓ i j) ⊕ Fin (∑ i, ∑ j, k i j) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum)
  let σ_flat : Fin (∑ u, r_flat u) ⊕ Fin (∑ v, 2 * s_flat v) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum_flat)
  let Pval : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks Pc.val 0 0 Pr.val).reindex σ σ
  let Pinv : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks Pc.inv 0 0 Pr.inv).reindex σ σ
  have hvi : Pval * Pinv = 1 := by
    change (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.val 0 0 Pr.val) *
      (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hiv : Pinv * Pval = 1 := by
    change (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) *
      (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.val 0 0 Pr.val) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  let J_mid : Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.fromBlocks
      (Matrix.sigmaBlockDiag (fun v ↦ 2 * s_flat v) hc_sum fun v ↦
        Matrix.complexRealJordanBlock (s_flat v) (α_flat v) (β_flat v))
      0 0 (Matrix.jordanNormalMatrix r_flat lam_flat hr_sum)).reindex σ σ
  have hstep1 : Matrix.IsSimilar (groupedRJCFMatrix d ℓ a b e k c hsum) J_mid := by
    refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
    rw [groupedRJCFMatrix_def]
    change (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.val 0 0 Pr.val) *
      (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks J_c0 0 0 J_r0) *
      (Matrix.reindexRingEquiv ℝ σ) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) = _
    rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hPc, hPr]
    rfl
  let τ : Fin (∑ i, ∑ j, 2 * ℓ i j) ⊕ Fin (∑ i, ∑ j, k i j) ≃
      Fin (∑ u, r_flat u) ⊕ Fin (∑ v, 2 * s_flat v) :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr (finCongr hr_sum.symm) (finCongr hc_sum.symm))
  let π : Fin n ≃ Fin n := σ.symm.trans (τ.trans σ_flat)
  have hstep2 : J_mid.reindex π π =
      Matrix.realJordanNormalMatrix r_flat lam_flat s_flat α_flat β_flat hsum_flat := by
    rw [Matrix.realJordanNormalMatrix_def]
    ext x y
    obtain ⟨u, rfl⟩ := σ_flat.surjective x
    obtain ⟨v, rfl⟩ := σ_flat.surjective y
    obtain ⟨lu, rfl⟩ := τ.surjective u
    obtain ⟨lv, rfl⟩ := τ.surjective v
    have hπ₁ : π.symm (σ_flat (τ lu)) = σ lu := by simp [π]
    have hπ₂ : π.symm (σ_flat (τ lv)) = σ lv := by simp [π]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ₁, hπ₂]
    dsimp only [J_mid]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply, σ.symm_apply_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, σ_flat.symm_apply_apply,
      σ_flat.symm_apply_apply]
    rcases lu with a₁ | b₁ <;> rcases lv with a₂ | b₂
    · simp only [Matrix.fromBlocks_apply₁₁, τ, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂]
      change Matrix.sigmaBlockDiag _ hc_sum _ a₁ a₂ =
        Matrix.sigmaBlockDiag (fun j ↦ 2 * s_flat j) rfl _ _ _
      simp only [Matrix.sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
    · simp [τ]
    · simp [τ]
    · simp only [Matrix.fromBlocks_apply₂₂, τ, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁]
      change Matrix.jordanNormalMatrix r_flat lam_flat hr_sum b₁ b₂ =
        Matrix.jordanNormalMatrix r_flat lam_flat rfl _ _
      simp only [Matrix.jordanNormalMatrix_def, Matrix.sigmaBlockDiag_def,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
  exact hstep1.trans (by rw [← hstep2]; exact Matrix.IsSimilar.reindex π J_mid)

/-- Characteristic polynomial of `groupedRJCFMatrix`. -/
theorem charpoly_groupedRJCFMatrix {r s n : ℕ}
    (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ) (a b : Fin r → ℝ)
    (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    (groupedRJCFMatrix d ℓ a b e k c hsum).charpoly =
      (∏ i : Fin r, ∏ j : Fin (d i), ((X - C (a i)) ^ 2 + C (b i ^ 2)) ^ ℓ i j) *
        (∏ i : Fin s, ∏ j : Fin (e i), (X - C (c i)) ^ k i j) := by
  have hsim := isSimilar_groupedRJCFMatrix_realJordanNormalMatrix d ℓ a b e k c hsum
  rw [hsim.charpoly_eq, Matrix.charpoly_realJordanNormalMatrix]
  rw [mul_comm]
  congr 1
  · change (∏ v : Fin (∑ i, d i),
        ((X - C (a (finSigmaFinEquiv.symm v).1)) ^ 2 +
          C (b (finSigmaFinEquiv.symm v).1 ^ 2)) ^
            ℓ (finSigmaFinEquiv.symm v).1 (finSigmaFinEquiv.symm v).2) = _
    rw [Equiv.prod_comp (finSigmaFinEquiv : (Σ i, Fin (d i)) ≃ Fin _).symm
      (fun p : Σ i, Fin (d i) ↦ ((X - C (a p.1)) ^ 2 + C (b p.1 ^ 2)) ^ ℓ p.1 p.2)]
    exact Fintype.prod_sigma _
  · change (∏ u : Fin (∑ i, e i),
        (X - C (c (finSigmaFinEquiv.symm u).1)) ^
          k (finSigmaFinEquiv.symm u).1 (finSigmaFinEquiv.symm u).2) = _
    rw [Equiv.prod_comp (finSigmaFinEquiv : (Σ i, Fin (e i)) ≃ Fin _).symm
      (fun p : Σ i, Fin (e i) ↦ (X - C (c p.1)) ^ k p.1 p.2)]
    exact Fintype.prod_sigma _

/-- Complexified characteristic polynomial of `groupedRJCFMatrix`. -/
theorem charpoly_groupedRJCFMatrix_map_complex {r s n : ℕ}
    (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ) (a b : Fin r → ℝ)
    (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    ((groupedRJCFMatrix d ℓ a b e k c hsum).map (algebraMap ℝ ℂ)).charpoly =
      (∏ i : Fin r, ∏ j : Fin (d i),
        ((X - C ((a i : ℂ) + (b i : ℂ) * Complex.I)) *
          (X - C ((a i : ℂ) - (b i : ℂ) * Complex.I))) ^ ℓ i j) *
        (∏ i : Fin s, ∏ j : Fin (e i), (X - C (c i : ℂ)) ^ k i j) := by
  rw [Matrix.charpoly_map, charpoly_groupedRJCFMatrix, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← charpoly_realJordanBlock (ℓ i j) (a i) (b i), ← Matrix.charpoly_map,
      charpoly_realJordanBlock_map_complex]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ by
      simp [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- The real similarity bundle $\mathcal{B}_{\mathbb{R}}(A)$ (`\eqref{bundle}`, with the sharp
repair $a_i, \tilde a_i \in \mathbb{R}$, $b_i, \tilde b_i > 0$). -/
def realBundle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M : Matrix (Fin n) (Fin n) ℝ |
    ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
      (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
      (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
      (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
      (a b : Fin r → ℝ) (c : Fin s → ℝ),
      (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
      (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
      (∀ i, 0 < b_tilde i) ∧ Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
      Function.Injective c_tilde ∧
      A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
      (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
      Function.Injective c ∧
      M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum)}

/-- Definitional expansion of `realBundle`. -/
theorem realBundle_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realBundle A =
      {M : Matrix (Fin n) (Fin n) ℝ |
        ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
          (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
          (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
          (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
          (a b : Fin r → ℝ) (c : Fin s → ℝ),
          (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
          (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
          (∀ i, 0 < b_tilde i) ∧ Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
          Function.Injective c_tilde ∧
          A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
          (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
          Function.Injective c ∧
          M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum)} := by
  rfl

/-- Membership characterization for `realBundle A`. -/
theorem mem_realBundle_iff {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ realBundle A ↔
      ∃ (r s : ℕ) (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
        (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
        (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
        (a_tilde b_tilde : Fin r → ℝ) (c_tilde : Fin s → ℝ)
        (a b : Fin r → ℝ) (c : Fin s → ℝ),
        (∀ i, 0 < d i) ∧ (∀ i j, 0 < ℓ i j) ∧
        (∀ i, 0 < e i) ∧ (∀ i j, 0 < k i j) ∧
        (∀ i, 0 < b_tilde i) ∧ Function.Injective (fun i ↦ (a_tilde i, b_tilde i)) ∧
        Function.Injective c_tilde ∧
        A ∈ realOrbit (groupedRJCFMatrix d ℓ a_tilde b_tilde e k c_tilde hsum) ∧
        (∀ i, 0 < b i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
        Function.Injective c ∧
        M ∈ realOrbit (groupedRJCFMatrix d ℓ a b e k c hsum) := by
  rfl

/-- Similar matrices have identical real similarity bundles. -/
theorem realBundle_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : realBundle A = realBundle B := by
  ext M
  simp only [mem_realBundle_iff, mem_realOrbit_iff]
  constructor <;> rintro ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a, b, c,
    hd, hℓ, he, hk, hb_t, hab_t, hc_t, hA, hb, hab, hc, hM⟩
  · exact ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a, b, c,
      hd, hℓ, he, hk, hb_t, hab_t, hc_t, hA.trans h, hb, hab, hc, hM⟩
  · exact ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, a, b, c,
      hd, hℓ, he, hk, hb_t, hab_t, hc_t, hA.trans h.symm, hb, hab, hc, hM⟩

/-- The number `s` of distinct real eigenvalues of `A : Matrix (Fin n) (Fin n) ℝ`. -/
def distinctRealEigCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (@Multiset.toFinset ℝ (Classical.decEq ℝ) A.charpoly.roots).card

/-- Definitional expansion of `distinctRealEigCount`. -/
theorem distinctRealEigCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distinctRealEigCount A =
      (@Multiset.toFinset ℝ (Classical.decEq ℝ) A.charpoly.roots).card := by
  rfl

/-- Similar matrices have the same number of distinct real eigenvalues. -/
theorem distinctRealEigCount_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : distinctRealEigCount A = distinctRealEigCount B := by
  simp only [distinctRealEigCount_def, h.charpoly_eq]

/-- The number `r` of distinct conjugate pairs of non-real eigenvalues of `A`, counted by distinct
complex eigenvalues in the open upper half-plane. -/
def distinctConjPairCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((@Multiset.toFinset ℂ (Classical.decEq ℂ)
    (A.map (algebraMap ℝ ℂ)).charpoly.roots).filter (fun z : ℂ ↦ 0 < z.im)).card

/-- Definitional expansion of `distinctConjPairCount`. -/
theorem distinctConjPairCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distinctConjPairCount A =
      ((@Multiset.toFinset ℂ (Classical.decEq ℂ)
        (A.map (algebraMap ℝ ℂ)).charpoly.roots).filter (fun z : ℂ ↦ 0 < z.im)).card := by
  rfl

/-- Similar matrices have the same number of distinct conjugate pairs of non-real eigenvalues. -/
theorem distinctConjPairCount_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : distinctConjPairCount A = distinctConjPairCount B := by
  have hmap : ((A.map (algebraMap ℝ ℂ)).charpoly) = (B.map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, h.charpoly_eq]
  simp only [distinctConjPairCount_def, hmap]

/-- The codimension of the real bundle $\mathcal{B}_{\mathbb{R}}(A)$, defined by
`\eqref{eq.codimbund}` as $\mathrm{codim}_{\mathbb{R}}\, \mathcal{O}_{\mathbb{R}}(A) - (2r + s)$. -/
def bundleCodim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  orbitCodim A - (2 * distinctConjPairCount A + distinctRealEigCount A)

/-- Definitional expansion of `bundleCodim`. -/
theorem bundleCodim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bundleCodim A = orbitCodim A - (2 * distinctConjPairCount A + distinctRealEigCount A) := by
  rfl

/-- Similar matrices have identical bundle codimension. -/
theorem bundleCodim_eq_of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : bundleCodim A = bundleCodim B := by
  rw [bundleCodim_def, bundleCodim_def, orbitCodim_eq_of_isSimilar h,
    distinctConjPairCount_eq_of_isSimilar h, distinctRealEigCount_eq_of_isSimilar h]

/-- Generic RJCF seed matrix $\bigoplus_{i=1}^t C(a_i, b_i) \oplus \bigoplus_{i=1}^{n-2t} [c_i]$
for $0 \le t \le \lfloor n / 2 \rfloor$. -/
def genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n) (a b : Fin t → ℝ)
    (c : Fin (n - 2 * t) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let J_c : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ :=
    Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) (by simp [mul_comm]) fun i ↦
      Matrix.realModalBlock (a i) (b i)
  let J_r : Matrix (Fin (n - 2 * t)) (Fin (n - 2 * t)) ℝ :=
    Matrix.diagonal c
  (Matrix.fromBlocks J_c 0 0 J_r).reindex
    (finSumFinEquiv.trans (finCongr (by omega)))
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Definitional expansion of `genericRJCFMatrix`. -/
theorem genericRJCFMatrix_def {n t : ℕ} (ht : 2 * t ≤ n) (a b : Fin t → ℝ)
    (c : Fin (n - 2 * t) → ℝ) :
    genericRJCFMatrix ht a b c =
      let J_c : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ :=
        Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) (by simp [mul_comm]) fun i ↦
          Matrix.realModalBlock (a i) (b i)
      let J_r : Matrix (Fin (n - 2 * t)) (Fin (n - 2 * t)) ℝ :=
        Matrix.diagonal c
      (Matrix.fromBlocks J_c 0 0 J_r).reindex
        (finSumFinEquiv.trans (finCongr (by omega)))
        (finSumFinEquiv.trans (finCongr (by omega))) := by
  rfl

/-- Sum guard `(∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1) + (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1) = n`
for `genericRJCFMatrix` viewed as a `groupedRJCFMatrix`. -/
theorem genericRJCFMatrix_sum_eq {n t : ℕ} (ht : 2 * t ≤ n) :
    (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1) +
      (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1) = n := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_mul]
  omega

/-- `genericRJCFMatrix` is similar to the corresponding `groupedRJCFMatrix` with single-block
counts and sizes `1`. -/
theorem isSimilar_genericRJCFMatrix_groupedRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n)
    (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ) :
    Matrix.IsSimilar (genericRJCFMatrix ht a b c)
      (groupedRJCFMatrix (fun _ : Fin t ↦ 1) (fun _ _ ↦ 1) a b
        (fun _ : Fin (n - 2 * t) ↦ 1) (fun _ _ ↦ 1) c (genericRJCFMatrix_sum_eq ht)) := by
  have hc2 : (∑ _ : Fin t, 2) = 2 * t := by simp [mul_comm]
  have hc_sum : (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1) = 2 * t := by simp [mul_comm]
  have hr1 : (∑ _ : Fin (n - 2 * t), 1) = n - 2 * t := by simp
  have hr_sum : (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1) = n - 2 * t := by simp
  let Jc1 : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ :=
    Matrix.sigmaBlockDiag (fun _ : Fin t ↦ 2) hc2 (fun i ↦ Matrix.realModalBlock (a i) (b i))
  let Jc2 : Matrix (Fin (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1))
      (Fin (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1)) ℝ :=
    Matrix.sigmaBlockDiag (fun _ : Fin t ↦ ∑ _ : Fin 1, 2 * 1) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 2 * 1) rfl fun _ ↦ realJordanBlock 1 (a i) (b i)
  have hsim_c : Matrix.IsSimilar Jc1 (Jc2.reindex (finCongr hc_sum) (finCongr hc_sum)) := by
    have hinner : ∀ i : Fin t,
        (Matrix.realModalBlock (a i) (b i)).reindex
          (finCongr (by simp : (∑ _ : Fin 1, 2 * 1) = 2).symm)
          (finCongr (by simp : (∑ _ : Fin 1, 2 * 1) = 2).symm) =
        Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 2 * 1) rfl fun _ ↦
          realJordanBlock 1 (a i) (b i) := by
      intro i
      rw [Matrix.sigmaBlockDiag_fin_one, ← realJordanBlock_one (a i) (b i)]
      ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
    have hsim1 := Matrix.isSimilar_sigmaBlockDiag_equiv hc2 hc_sum
      (fun i ↦ Matrix.realModalBlock (a i) (b i))
      (fun i ↦ Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 2 * 1) rfl fun _ ↦
        realJordanBlock 1 (a i) (b i))
      (Equiv.refl _) (fun _ ↦ by simp) hinner
    have hJc2 :
        Matrix.sigmaBlockDiag (fun _ : Fin t ↦ ∑ _ : Fin 1, 2 * 1) hc_sum (fun i ↦
          Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 2 * 1) rfl fun _ ↦
            realJordanBlock 1 (a i) (b i)) =
        Jc2.reindex (finCongr hc_sum) (finCongr hc_sum) := by
      ext x y
      simp only [Jc2, Matrix.sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_trans_apply]
      congr 2
    exact hJc2 ▸ hsim1
  have hdiag : (Matrix.diagonal c : Matrix (Fin (n - 2 * t)) (Fin (n - 2 * t)) ℝ) =
      Matrix.sigmaBlockDiag (fun _ : Fin (n - 2 * t) ↦ 1) hr1
        fun j ↦ Matrix.upperJordanBlock 1 (c j) := by
    ext u v
    have hu : Fin.cast hr1 (finSigmaFinEquiv ⟨u, 0⟩) = u := Fin.ext (by simp)
    have hv : Fin.cast hr1 (finSigmaFinEquiv ⟨v, 0⟩) = v := Fin.ext (by simp)
    conv_rhs => rw [← hu, ← hv]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.sigmaBlockDiag_apply_same]
      simp [Matrix.upperJordanBlock_apply]
    · rw [Matrix.sigmaBlockDiag_apply_ne _ _ _ huv]
      simp [huv]
  let Jr2 : Matrix (Fin (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1))
      (Fin (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1)) ℝ :=
    Matrix.sigmaBlockDiag (fun _ : Fin (n - 2 * t) ↦ ∑ _ : Fin 1, 1) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 1) rfl fun _ ↦ Matrix.upperJordanBlock 1 (c i)
  have hsim_r : Matrix.IsSimilar (Matrix.diagonal c)
      (Jr2.reindex (finCongr hr_sum) (finCongr hr_sum)) := by
    rw [hdiag]
    have hinner : ∀ j : Fin (n - 2 * t),
        (Matrix.upperJordanBlock 1 (c j)).reindex
          (finCongr (by simp : (∑ _ : Fin 1, 1) = 1).symm)
          (finCongr (by simp : (∑ _ : Fin 1, 1) = 1).symm) =
        Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 1) rfl fun _ ↦
          Matrix.upperJordanBlock 1 (c j) := by
      intro j
      rw [Matrix.sigmaBlockDiag_fin_one]
    have hsim2 := Matrix.isSimilar_sigmaBlockDiag_equiv hr1 hr_sum
      (fun j ↦ Matrix.upperJordanBlock 1 (c j))
      (fun j ↦ Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 1) rfl fun _ ↦
        Matrix.upperJordanBlock 1 (c j))
      (Equiv.refl _) (fun _ ↦ by simp) hinner
    have hJr2 :
        Matrix.sigmaBlockDiag (fun _ : Fin (n - 2 * t) ↦ ∑ _ : Fin 1, 1) hr_sum (fun i ↦
          Matrix.sigmaBlockDiag (fun _ : Fin 1 ↦ 1) rfl fun _ ↦
            Matrix.upperJordanBlock 1 (c i)) =
        Jr2.reindex (finCongr hr_sum) (finCongr hr_sum) := by
      ext x y
      simp only [Jr2, Matrix.sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_trans_apply]
      congr 2
    exact hJr2 ▸ hsim2
  obtain ⟨Pc, hPc⟩ := hsim_c
  obtain ⟨Pr, hPr⟩ := hsim_r
  let σ₁ : Fin (2 * t) ⊕ Fin (n - 2 * t) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let σ₂ : Fin (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1) ⊕ Fin (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1) ≃
      Fin n := finSumFinEquiv.trans (finCongr (genericRJCFMatrix_sum_eq ht))
  let Pval : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks Pc.val 0 0 Pr.val).reindex σ₁ σ₁
  let Pinv : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks Pc.inv 0 0 Pr.inv).reindex σ₁ σ₁
  have hvi : Pval * Pinv = 1 := by
    change (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.val 0 0 Pr.val) *
      (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hiv : Pinv * Pval = 1 := by
    change (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) *
      (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.val 0 0 Pr.val) = 1
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  let J_mid : Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.fromBlocks (Jc2.reindex (finCongr hc_sum) (finCongr hc_sum)) 0 0
      (Jr2.reindex (finCongr hr_sum) (finCongr hr_sum))).reindex σ₁ σ₁
  have hstep1 : Matrix.IsSimilar (genericRJCFMatrix ht a b c) J_mid := by
    refine ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
    rw [genericRJCFMatrix_def]
    change (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.val 0 0 Pr.val) *
      (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Jc1 0 0 (Matrix.diagonal c)) *
      (Matrix.reindexRingEquiv ℝ σ₁) (Matrix.fromBlocks Pc.inv 0 0 Pr.inv) = _
    rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hPc, hPr]
    rfl
  let τ : Fin (2 * t) ⊕ Fin (n - 2 * t) ≃
      Fin (∑ _ : Fin t, ∑ _ : Fin 1, 2 * 1) ⊕ Fin (∑ _ : Fin (n - 2 * t), ∑ _ : Fin 1, 1) :=
    Equiv.sumCongr (finCongr hc_sum.symm) (finCongr hr_sum.symm)
  let π : Fin n ≃ Fin n := σ₁.symm.trans (τ.trans σ₂)
  have hre : J_mid.reindex π π =
      groupedRJCFMatrix (fun _ : Fin t ↦ 1) (fun _ _ ↦ 1) a b
        (fun _ : Fin (n - 2 * t) ↦ 1) (fun _ _ ↦ 1) c (genericRJCFMatrix_sum_eq ht) := by
    rw [groupedRJCFMatrix_def]
    ext x y
    obtain ⟨u, rfl⟩ := σ₂.surjective x
    obtain ⟨v, rfl⟩ := σ₂.surjective y
    have hπ₁ : σ₁.symm (π.symm (σ₂ u)) = τ.symm u := by simp [π]
    have hπ₂ : σ₁.symm (π.symm (σ₂ v)) = τ.symm v := by simp [π]
    change (Matrix.fromBlocks (Jc2.reindex (finCongr hc_sum) (finCongr hc_sum)) 0 0
        (Jr2.reindex (finCongr hr_sum) (finCongr hr_sum)))
        (σ₁.symm (π.symm (σ₂ u))) (σ₁.symm (π.symm (σ₂ v))) =
      (Matrix.fromBlocks Jc2 0 0 Jr2) (σ₂.symm (σ₂ u)) (σ₂.symm (σ₂ v))
    rw [hπ₁, hπ₂, σ₂.symm_apply_apply, σ₂.symm_apply_apply]
    rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · simp only [τ, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
    · simp [τ]
    · simp [τ]
    · simp only [τ, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
  exact hstep1.trans (by rw [← hre]; exact Matrix.IsSimilar.reindex π J_mid)

/-- Characteristic polynomial of `genericRJCFMatrix`. -/
theorem charpoly_genericRJCFMatrix {n t : ℕ} (ht : 2 * t ≤ n) (a b : Fin t → ℝ)
    (c : Fin (n - 2 * t) → ℝ) :
    (genericRJCFMatrix ht a b c).charpoly =
      (∏ i : Fin t, ((X - C (a i)) ^ 2 + C (b i ^ 2))) *
        (∏ j : Fin (n - 2 * t), (X - C (c j))) := by
  have hsim := isSimilar_genericRJCFMatrix_groupedRJCFMatrix ht a b c
  rw [hsim.charpoly_eq, charpoly_groupedRJCFMatrix]
  simp

/-- Complexified characteristic polynomial of `genericRJCFMatrix`. -/
theorem charpoly_genericRJCFMatrix_map_complex {n t : ℕ} (ht : 2 * t ≤ n)
    (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ) :
    ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly =
      (∏ i : Fin t, (X - C ((a i : ℂ) + (b i : ℂ) * Complex.I)) *
        (X - C ((a i : ℂ) - (b i : ℂ) * Complex.I))) *
        (∏ j : Fin (n - 2 * t), (X - C (c j : ℂ))) := by
  have hsim := isSimilar_genericRJCFMatrix_groupedRJCFMatrix ht a b c
  have hmap : ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly =
      ((groupedRJCFMatrix (fun _ : Fin t ↦ 1) (fun _ _ ↦ 1) a b
        (fun _ : Fin (n - 2 * t) ↦ 1) (fun _ _ ↦ 1) c
        (genericRJCFMatrix_sum_eq ht)).map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map, Matrix.charpoly_map, hsim.charpoly_eq]
  rw [hmap, charpoly_groupedRJCFMatrix_map_complex]
  simp

/-- Canonical distinct real-part, positive imaginary-part, and distinct real-eigenvalue seeds for
any `t` (`2 * t ≤ n`). -/
def canonicalGenericA (t : ℕ) : Fin t → ℝ := fun _ ↦ 0

/-- Canonical distinct positive imaginary parts `1, 2, ..., t`. -/
def canonicalGenericB (t : ℕ) : Fin t → ℝ := fun i ↦ (i : ℝ) + 1

/-- Canonical distinct real eigenvalues `0, 1, ..., n - 2 * t - 1`. -/
def canonicalGenericC (n t : ℕ) : Fin (n - 2 * t) → ℝ := fun j ↦ (j : ℝ)

@[simp]
theorem canonicalGenericB_pos (t : ℕ) (i : Fin t) : 0 < canonicalGenericB t i := by
  dsimp [canonicalGenericB]
  positivity

/-- Injectivity of the canonical non-real eigenvalue-pair sequence
`(canonicalGenericA t i, canonicalGenericB t i)`. -/
theorem injective_canonicalGenericAB (t : ℕ) :
    Function.Injective (fun i : Fin t ↦ (canonicalGenericA t i, canonicalGenericB t i)) := by
  intro i j h
  have hb := congrArg Prod.snd h
  dsimp [canonicalGenericB] at hb
  exact Fin.ext (Nat.cast_injective (add_right_cancel hb))

/-- Injectivity of the canonical real eigenvalue sequence `canonicalGenericC n t`. -/
theorem injective_canonicalGenericC (n t : ℕ) :
    Function.Injective (canonicalGenericC n t) := by
  intro i j h
  dsimp [canonicalGenericC] at h
  exact Fin.ext (Nat.cast_injective h)

end Bundles

end Papers.arxiv_2601_15033

