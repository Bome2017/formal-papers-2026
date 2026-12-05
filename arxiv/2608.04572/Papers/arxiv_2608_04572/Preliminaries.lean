module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshab Chandra Bakshi, Indrajit Ghosh,
   Sumit Kumar, "A Complete Characterization of Regular Inclusions of Finite Dimensional
   $C^*$-algebras", arXiv:2608.04572, https://arxiv.org/abs/2608.04572. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.AFAlgebra.MultiMatrixHom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2608_04572.RegularMatrix

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional

/-!
# Block-Diagonal Embeddings, Artin–Wedderburn, and Spatial Inclusion

Formalizes Section 2.1–2.2 (up to concrete spatial inclusions) of Bakshi, Ghosh, and Kumar
(`arXiv:2608.04572`) under standard Lean axioms: concrete block-diagonal embeddings
(`tensorIdHom`, `blockDiagHom`, `blockCentralProj`), Artin–Wedderburn for finite-dimensional
$C^*$-algebras (`artin_wedderburn_cstar`), faithful matrix representations, concrete and spatial
inclusion (`concrete_inclusion_multiMatrix`, `spatial_inclusion_subalgebra`,
`spatial_inclusion_hom`, `spatial_inclusion_finiteDimensional`), and uniqueness of dimension and
multiplicity vectors (`spatial_inclusion_unique`).

## Main declarations

- **Block-diagonal embeddings**: `tensorIdHom`, `tensorIdSubalgebra`, `tensorIdEquiv`,
  `blockDiagHom`, `blockDiagSubalgebra`, `blockDiagEquiv`, `blockCentralProj`.
- **Artin–Wedderburn and spatial inclusion**: `artin_wedderburn_cstar`,
  `artin_wedderburn_cstar_nontrivial`, `faithful_rep_cstarMatrix`,
  `concrete_inclusion_multiMatrix`, `spatial_inclusion_subalgebra`, `spatial_inclusion_hom`,
  `spatial_inclusion_finiteDimensional`, `exists_unital_embedding_cstarMatrix`,
  `spatial_inclusion_unique`.

## Source correspondence

- `sections/prelims.tex`:
  - `\label{prop:abs-iso-concrete}`: `tensorIdHom`, `tensorIdSubalgebra`, `tensorIdEquiv`,
    `blockDiagHom`, `blockDiagSubalgebra`, `blockDiagEquiv`, `blockCentralProj`.
  - `\label{thm:artin-wedderburn}`: `artin_wedderburn_cstar`, `artin_wedderburn_cstar_nontrivial`.
  - Faithful finite-dimensional representation lemma: `faithful_rep_cstarMatrix`.
  - `\label{concrete-inclusion}`: `concrete_inclusion_multiMatrix`.
  - `\label{Spatial-inclusion}`: `spatial_inclusion_subalgebra`, `spatial_inclusion_hom`,
    `spatial_inclusion_finiteDimensional`, `exists_unital_embedding_cstarMatrix`,
    `spatial_inclusion_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2608_04572

/-! ### Section 2.1: Block-Diagonal Matrix Embeddings -/

section BlockEmbeddings

private def singleCoordStarAlgEquiv (d : ℕ) :
    CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ d) where
  toFun A _ := A
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun j ↦ by fin_cases j; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Unital $*$-homomorphism $\Phi : \mathrm{M}_d(\mathbb{C}) \to \mathrm{M}_{dp}(\mathbb{C})$
placing $p$ contiguous diagonal copies $A \otimes \mathbb{I}_p = \mathrm{diag}(A, \dots, A)$ of
$A \in \mathrm{M}_d(\mathbb{C})$. -/
def tensorIdHom (d p : ℕ) :
    CStarMatrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin (d * p)) (Fin (d * p)) ℂ :=
  (CStarMatrix.bratteliRowHom (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ d)
    (by simp [Nat.mul_comm])).comp
    { toFun := fun A _ ↦ A
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl
      map_star' := fun _ ↦ rfl }

/-- Definitional formula for `tensorIdHom`. -/
theorem tensorIdHom_def (d p : ℕ) (A : CStarMatrix (Fin d) (Fin d) ℂ) :
    tensorIdHom d p A =
      CStarMatrix.bratteliRowHom (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ d)
        (by simp [Nat.mul_comm]) (fun _ ↦ A) := rfl

/-- Concrete unital $C^*$-subalgebra $\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_p \subseteq
\mathrm{M}_{dp}(\mathbb{C})$ generated as the range of `tensorIdHom d p`. -/
def tensorIdSubalgebra (d p : ℕ) :
    StarSubalgebra ℂ (CStarMatrix (Fin (d * p)) (Fin (d * p)) ℂ) :=
  (tensorIdHom d p).range

/-- Definitional formula for `tensorIdSubalgebra`. -/
theorem tensorIdSubalgebra_def (d p : ℕ) :
    tensorIdSubalgebra d p = (tensorIdHom d p).range := rfl

/-- Membership characterization for `tensorIdSubalgebra`. -/
@[simp, grind =] theorem mem_tensorIdSubalgebra_iff {d p : ℕ}
    {X : CStarMatrix (Fin (d * p)) (Fin (d * p)) ℂ} :
    X ∈ tensorIdSubalgebra d p ↔ ∃ A : CStarMatrix (Fin d) (Fin d) ℂ, tensorIdHom d p A = X :=
  Iff.rfl

/-- Multi-block diagonal unital $*$-homomorphism
$\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C}) \to \mathrm{M}_n(\mathbb{C})$ placing $p_j$
diagonal copies of the $j$-th matrix block when $\sum_{j=1}^k d_j p_j = n$. -/
noncomputable def blockDiagHom {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n) :
    CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.bratteliRowHom p d (by simp_rw [Nat.mul_comm]; exact hn)

/-- Definitional formula for `blockDiagHom`. -/
theorem blockDiagHom_def {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n) :
    blockDiagHom d p hn =
      CStarMatrix.bratteliRowHom p d (by simp_rw [Nat.mul_comm]; exact hn) := rfl

/-- Concrete block-diagonal unital $C^*$-subalgebra
$\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_{p_j}) \subseteq
\mathrm{M}_n(\mathbb{C})$. -/
noncomputable def blockDiagSubalgebra {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) :
    StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
  (blockDiagHom d p hn).range

/-- Definitional formula for `blockDiagSubalgebra`. -/
theorem blockDiagSubalgebra_def {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n) :
    blockDiagSubalgebra d p hn = (blockDiagHom d p hn).range := rfl

/-- Membership characterization for `blockDiagSubalgebra`. -/
@[simp, grind =] theorem mem_blockDiagSubalgebra_iff {k n : ℕ} {d p : Fin k → ℕ}
    {hn : ∑ j : Fin k, d j * p j = n} {X : CStarMatrix (Fin n) (Fin n) ℂ} :
    X ∈ blockDiagSubalgebra d p hn ↔
      ∃ x : CStarMatrix.MultiMatrixCStar d, blockDiagHom d p hn x = X :=
  Iff.rfl

/-- Matrix trace of `blockDiagHom d p hn x` equals $\sum_j p_j\,\mathrm{Tr}(x_j)$. -/
theorem trace_blockDiagHom {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n)
    (x : CStarMatrix.MultiMatrixCStar d) :
    (CStarMatrix.ofMatrix.symm (blockDiagHom d p hn x)).trace =
      ∑ j : Fin k, (p j : ℂ) * (CStarMatrix.ofMatrix.symm (x j)).trace := by
  have hp : ∑ j : Fin k, p j * d j = n := by simp_rw [Nat.mul_comm]; exact hn
  let e := CStarMatrix.bratteliBlockIndexEquiv p d hp
  change ∑ b : Fin n, CStarMatrix.bratteliRowHom p d hp x b b = _
  calc ∑ b : Fin n, CStarMatrix.bratteliRowHom p d hp x b b
      = ∑ s : (Σ q : (Σ j : Fin k, Fin (p j)), Fin (d q.1)),
          Matrix.blockDiagonal' (fun q : (Σ j : Fin k, Fin (p j)) ↦
            CStarMatrix.ofMatrix.symm (x q.1)) s s :=
        Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ j : Fin k, ∑ _ : Fin (p j), ∑ l : Fin (d j), x j l l := by
        simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Matrix.blockDiagonal'_apply_eq,
          CStarMatrix.ofMatrix_symm_apply]
    _ = ∑ j : Fin k, (p j : ℂ) * (CStarMatrix.ofMatrix.symm (x j)).trace :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

/-- Matrix trace of `tensorIdHom d p A` equals $p\,\mathrm{Tr}(A)$. -/
theorem trace_tensorIdHom (d p : ℕ) (A : CStarMatrix (Fin d) (Fin d) ℂ) :
    (CStarMatrix.ofMatrix.symm (tensorIdHom d p A)).trace =
      (p : ℂ) * (CStarMatrix.ofMatrix.symm A).trace := by
  have h := trace_blockDiagHom (n := d * p) (fun _ : Fin 1 ↦ d) (fun _ : Fin 1 ↦ p)
    (by simp) (fun _ ↦ A)
  exact h.trans (Fin.sum_univ_one _)

/-- When every multiplicity $p_j$ is positive, `blockDiagHom d p hn` is injective. -/
theorem injective_blockDiagHom {k n : ℕ} {d p : Fin k → ℕ} (hp : ∀ j, 0 < p j)
    (hn : ∑ j : Fin k, d j * p j = n) :
    Function.Injective (blockDiagHom d p hn) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hstar : blockDiagHom d p hn (star x * x) = 0 := by rw [map_mul, hx, mul_zero]
  have htr0 : (CStarMatrix.ofMatrix.symm (blockDiagHom d p hn (star x * x))).trace = 0 := by
    rw [hstar]
    change (0 : Matrix (Fin n) (Fin n) ℂ).trace = 0
    exact Matrix.trace_zero _ _
  rw [trace_blockDiagHom] at htr0
  have hterm_re : ∀ j : Fin k,
      ((p j : ℂ) * (CStarMatrix.ofMatrix.symm ((star x * x) j)).trace).re =
        (p j : ℝ) * ∑ a : Fin (d j), ∑ b : Fin (d j), ‖x j b a‖ ^ 2 := fun j ↦ by
    have htr_j : (CStarMatrix.ofMatrix.symm ((star x * x) j)).trace =
        ∑ a : Fin (d j), ∑ b : Fin (d j), ((‖x j b a‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, Pi.mul_apply,
        Pi.star_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change starRingEnd ℂ (x j b a) * x j b a = ((‖x j b a‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.conj_mul]; norm_cast
    rw [htr_j]
    have hmul : (p j : ℂ) * ∑ a : Fin (d j), ∑ b : Fin (d j), ((‖x j b a‖ ^ 2 : ℝ) : ℂ) =
        (((p j : ℝ) * ∑ a : Fin (d j), ∑ b : Fin (d j), ‖x j b a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hmul, Complex.ofReal_re]
  have hsum_re : ∑ j : Fin k, (p j : ℝ) * ∑ a : Fin (d j), ∑ b : Fin (d j), ‖x j b a‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htr0
    rw [Complex.re_sum, Complex.zero_re] at hre
    exact (Finset.sum_congr rfl fun j _ ↦ (hterm_re j).symm).trans hre
  have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_re
  ext j b a
  have hj := (mul_eq_zero.mp (hzero_all j (Finset.mem_univ j))).resolve_left
    (Nat.cast_ne_zero.mpr (hp j).ne')
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hj a (Finset.mem_univ a)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha b (Finset.mem_univ b)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)

/-- When $p > 0$, `tensorIdHom d p` is injective. -/
theorem injective_tensorIdHom {d p : ℕ} (hp : 0 < p) :
    Function.Injective (tensorIdHom d p) := by
  intro A B hAB
  have hinj := injective_blockDiagHom (n := d * p) (d := fun _ : Fin 1 ↦ d)
    (p := fun _ : Fin 1 ↦ p) (fun _ ↦ hp) (by simp)
  exact congrFun (hinj (show blockDiagHom (fun _ : Fin 1 ↦ d) (fun _ : Fin 1 ↦ p) (by simp)
    (fun _ ↦ A) = blockDiagHom (fun _ : Fin 1 ↦ d) (fun _ : Fin 1 ↦ p) (by simp)
    (fun _ ↦ B) from hAB)) 0

/-- Unital $*$-isomorphism $\Phi : \mathrm{M}_d(\mathbb{C}) \simeq_{\star a}
\mathrm{M}_d(\mathbb{C}) \otimes \mathbb{I}_p$ when $p > 0$. -/
noncomputable def tensorIdEquiv (d p : ℕ) (hp : 0 < p) :
    CStarMatrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ] tensorIdSubalgebra d p :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun A ↦ ⟨tensorIdHom d p A, A, rfl⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       commutes' := fun r ↦ Subtype.ext ((tensorIdHom d p).commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star _ _) } :
      CStarMatrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] tensorIdSubalgebra d p)
    ⟨fun _ _ h ↦ injective_tensorIdHom hp (congrArg Subtype.val h),
     fun ⟨_, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

/-- Evaluation of `tensorIdEquiv` in the ambient matrix algebra. -/
@[simp, grind =] theorem coe_tensorIdEquiv_apply (d p : ℕ) (hp : 0 < p)
    (A : CStarMatrix (Fin d) (Fin d) ℂ) :
    (tensorIdEquiv d p hp A : CStarMatrix (Fin (d * p)) (Fin (d * p)) ℂ) = tensorIdHom d p A :=
  rfl

/-- Unital $*$-isomorphism $\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C}) \simeq_{\star a}
\bigoplus_{j=1}^k (\mathrm{M}_{d_j}(\mathbb{C}) \otimes \mathbb{I}_{p_j})$ when all $p_j > 0$. -/
noncomputable def blockDiagEquiv {k n : ℕ} (d p : Fin k → ℕ) (hp : ∀ j, 0 < p j)
    (hn : ∑ j : Fin k, d j * p j = n) :
    CStarMatrix.MultiMatrixCStar d ≃⋆ₐ[ℂ] blockDiagSubalgebra d p hn :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨blockDiagHom d p hn x, x, rfl⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
       commutes' := fun r ↦ Subtype.ext ((blockDiagHom d p hn).commutes r)
       map_star' := fun _ ↦ Subtype.ext (map_star _ _) } :
      CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] blockDiagSubalgebra d p hn)
    ⟨fun _ _ h ↦ injective_blockDiagHom hp hn (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Evaluation of `blockDiagEquiv` in the ambient matrix algebra. -/
@[simp, grind =] theorem coe_blockDiagEquiv_apply {k n : ℕ} (d p : Fin k → ℕ)
    (hp : ∀ j, 0 < p j) (hn : ∑ j : Fin k, d j * p j = n)
    (x : CStarMatrix.MultiMatrixCStar d) :
    (blockDiagEquiv d p hp hn x : CStarMatrix (Fin n) (Fin n) ℂ) = blockDiagHom d p hn x := rfl

/-- The $j$-th block central projection $e_j = \mathrm{blockDiagHom}(0, \dots, I_{d_j}, \dots, 0)$
inside `blockDiagSubalgebra d p hn`. -/
noncomputable def blockCentralProj {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) (j : Fin k) :
    CStarMatrix (Fin n) (Fin n) ℂ :=
  blockDiagHom d p hn (Pi.single j 1)

/-- Definitional formula for `blockCentralProj`. -/
theorem blockCentralProj_def {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n)
    (j : Fin k) : blockCentralProj d p hn j = blockDiagHom d p hn (Pi.single j 1) := rfl

/-- Every `blockCentralProj` belongs to `blockDiagSubalgebra d p hn`. -/
theorem mem_blockDiagSubalgebra_blockCentralProj {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) (j : Fin k) :
    blockCentralProj d p hn j ∈ blockDiagSubalgebra d p hn :=
  ⟨Pi.single j 1, rfl⟩

/-- Every `blockCentralProj` is a $*$-projection. -/
theorem isStarProjection_blockCentralProj {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) (j : Fin k) :
    IsStarProjection (blockCentralProj d p hn j) := by
  have hp1 : IsStarProjection (Pi.single j 1 : CStarMatrix.MultiMatrixCStar d) :=
    ⟨funext fun i ↦ by by_cases h : i = j <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp,
     funext fun i ↦ by by_cases h : i = j <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp⟩
  exact hp1.map (blockDiagHom d p hn)

/-- Distinct `blockCentralProj` projections are pairwise orthogonal. -/
theorem blockCentralProj_mul_of_ne {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) {i j : Fin k} (hij : i ≠ j) :
    blockCentralProj d p hn i * blockCentralProj d p hn j = 0 := by
  rw [blockCentralProj_def, blockCentralProj_def, ← map_mul]
  have hmul : (Pi.single i 1 : CStarMatrix.MultiMatrixCStar d) * Pi.single j 1 = 0 :=
    funext fun l ↦ by
      by_cases hli : l = i
      · subst hli; simp [Pi.mul_apply, Pi.single_eq_of_ne hij]
      · simp [Pi.mul_apply, Pi.single_eq_of_ne hli]
  rw [hmul, map_zero]

/-- The block central projections sum to the identity in $\mathrm{M}_n(\mathbb{C})$. -/
theorem sum_blockCentralProj {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n) :
    ∑ j : Fin k, blockCentralProj d p hn j = 1 := by
  simp only [blockCentralProj_def, ← map_sum]
  have hsum : (∑ j : Fin k, (Pi.single j 1 : CStarMatrix.MultiMatrixCStar d)) = 1 :=
    funext fun i ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single i
        (fun j _ hji ↦ Pi.single_eq_of_ne (Ne.symm hji) 1)
        (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]; rfl
  rw [hsum, map_one]

/-- Each `blockCentralProj` commutes with every element of `blockDiagSubalgebra d p hn`. -/
theorem mul_comm_blockCentralProj {k n : ℕ} (d p : Fin k → ℕ)
    (hn : ∑ j : Fin k, d j * p j = n) (j : Fin k) {X : CStarMatrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ blockDiagSubalgebra d p hn) :
    blockCentralProj d p hn j * X = X * blockCentralProj d p hn j := by
  obtain ⟨x, rfl⟩ := hX
  change blockDiagHom d p hn (Pi.single j 1) * blockDiagHom d p hn x =
    blockDiagHom d p hn x * blockDiagHom d p hn (Pi.single j 1)
  rw [← map_mul, ← map_mul]
  congr 1; ext i
  by_cases hij : i = j
  · subst hij; simp [Pi.mul_apply]
  · simp [Pi.mul_apply, Pi.single_eq_of_ne hij]

/-- The matrix trace of `blockCentralProj d p hn j` is $d_j p_j$. -/
theorem trace_blockCentralProj {k n : ℕ} (d p : Fin k → ℕ) (hn : ∑ j : Fin k, d j * p j = n)
    (j : Fin k) :
    (CStarMatrix.ofMatrix.symm (blockCentralProj d p hn j)).trace = ((d j * p j : ℕ) : ℂ) := by
  rw [blockCentralProj_def, trace_blockDiagHom, Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
    change (p j : ℂ) * (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ).trace = _
    rw [Matrix.trace_one, Fintype.card_fin]
    push_cast; ring
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij]
    change (p i : ℂ) * (0 : Matrix (Fin (d i)) (Fin (d i)) ℂ).trace = 0
    rw [Matrix.trace_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end BlockEmbeddings

/-! ### Section 2.2: Artin–Wedderburn and Spatial Inclusion -/

section ArtinWedderburnAndSpatial

universe u v w

/-- **Artin–Wedderburn theorem for finite-dimensional $C^*$-algebras**.
Every finite-dimensional unital complex $C^*$-algebra $B$ is $*$-isomorphic to a multi-matrix
$C^*$-algebra $\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C})$ with positive block sizes
$d_j > 0$. -/
theorem artin_wedderburn_cstar (B : Type u) [CStarAlgebra B] [FiniteDimensional ℂ B] :
    ∃ (k : ℕ) (d : Fin k → ℕ), (∀ j, 0 < d j) ∧
      Nonempty (B ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d) := by
  classical
  obtain ⟨H, instNACG, instIPS, instCS, π, hπ_iso⟩ :=
    CStarAlgebra.exists_unital_isometric_starAlgHom B
  let πRangeHom : B →⋆ₐ[ℂ] π.range :=
    { toFun := fun b ↦ ⟨π b, b, rfl⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _)
      map_zero' := Subtype.ext (map_zero π)
      map_add' := fun _ _ ↦ Subtype.ext (map_add π _ _)
      commutes' := fun r ↦ Subtype.ext (π.commutes r)
      map_star' := fun _ ↦ Subtype.ext (map_star π _) }
  let eRange : B ≃⋆ₐ[ℂ] π.range := StarAlgEquiv.ofBijective πRangeHom
    ⟨fun _ _ h ↦ hπ_iso.injective (congrArg Subtype.val h),
     fun ⟨_, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩
  have : FiniteDimensional ℂ π.range :=
    Module.Finite.equiv eRange.toAlgEquiv.toLinearEquiv
  let M : VonNeumannAlgebra H := π.range.toVonNeumannAlgebraOfFiniteDimensional
  have : FiniteDimensional ℂ M := by
    change FiniteDimensional ℂ π.range; infer_instance
  obtain ⟨k, z, hz_min, hz_orth, hz_sum⟩ := M.exists_central_decomp_of_finiteDimensional
  choose d hd v hvM hmin₀ hinit horth hv_sum hexp using
    fun j : Fin k ↦ VonNeumannAlgebra.exists_matrixUnits_of_isMinimalProj_center (hz_min j)
  have hv_left : ∀ j (a : Fin (d j)), z j * v j a = v j a := fun j a ↦ by
    rw [← hv_sum j, Finset.sum_mul, Finset.sum_eq_single a]
    · calc v j a * star (v j a) * v j a = v j a * (star (v j a) * v j a) := by rw [mul_assoc]
        _ = v j a := by
          rw [hinit j a]
          have he₀ := (hmin₀ j).2.1
          have hsub : star (v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩))) *
              (v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩))) = 0 := by
            simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
            rw [← mul_assoc (star (v j a)), hinit j a, mul_sub, mul_one, he₀.isIdempotentElem.eq,
              sub_self, mul_zero]
          have hn := CStarRing.norm_star_mul_self
            (x := v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩)))
          rw [hsub, norm_zero, ← sq] at hn
          exact (sub_eq_zero.mp
            (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm
    · intro b _ hba
      rw [mul_assoc, horth j b a hba, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ a) h
  have hunit_mul_same : ∀ (j : Fin k) (a b c e : Fin (d j)),
      (v j a * star (v j b)) * (v j c * star (v j e)) =
        if b = c then v j a * star (v j e) else 0 := fun j a b c e ↦ by
    by_cases hbc : b = c
    · subst hbc; simp only [↓reduceIte]
      calc (v j a * star (v j b)) * (v j b * star (v j e))
          = (v j a * (star (v j b) * v j b)) * star (v j e) := by simp [mul_assoc]
        _ = v j a * star (v j e) := by
          rw [hinit j b]
          have he₀ := (hmin₀ j).2.1
          have hsub : star (v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩))) *
              (v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩))) = 0 := by
            simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
            rw [← mul_assoc (star (v j a)), hinit j a, mul_sub, mul_one, he₀.isIdempotentElem.eq,
              sub_self, mul_zero]
          have hn := CStarRing.norm_star_mul_self
            (x := v j a * (1 - (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩)))
          rw [hsub, norm_zero, ← sq] at hn
          have hva : v j a * (star (v j ⟨0, hd j⟩) * v j ⟨0, hd j⟩) = v j a :=
            (sub_eq_zero.mp
              (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm
          rw [hva]
    · simp only [hbc, ↓reduceIte]
      calc (v j a * star (v j b)) * (v j c * star (v j e))
          = v j a * (star (v j b) * v j c) * star (v j e) := by simp [mul_assoc]
        _ = 0 := by rw [horth j b c hbc, mul_zero, zero_mul]
  have hunit_mul_ne : ∀ {j₁ j₂ : Fin k}, j₁ ≠ j₂ → ∀ (a : Fin (d j₁)) (b : Fin (d j₁))
      (c : Fin (d j₂)) (e : Fin (d j₂)),
      (v j₁ a * star (v j₁ b)) * (v j₂ c * star (v j₂ e)) = 0 := fun {j₁ j₂} hjne a b c e ↦ by
    have h1 : star (v j₁ b) * z j₁ = star (v j₁ b) := by
      simpa [star_mul, (hz_min j₁).2.1.isSelfAdjoint.star_eq] using congrArg star (hv_left j₁ b)
    rw [← h1, ← hv_left j₂ c]
    calc (v j₁ a * (star (v j₁ b) * z j₁)) * ((z j₂ * v j₂ c) * star (v j₂ e))
        = v j₁ a * star (v j₁ b) * (z j₁ * z j₂) * v j₂ c * star (v j₂ e) := by simp [mul_assoc]
      _ = 0 := by rw [hz_orth j₁ j₂ hjne]; simp
  let Φ : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] M :=
    { toFun := fun C ↦ ⟨∑ j : Fin k, ∑ a : Fin (d j), ∑ b : Fin (d j),
          C j a b • (v j a * star (v j b)),
        sum_mem fun j _ ↦ sum_mem fun a _ ↦ sum_mem fun b _ ↦
          SMulMemClass.smul_mem _ (mul_mem (hvM j a) (star_mem (hvM j b)))⟩
      map_one' := Subtype.ext <| by
        change (∑ j : Fin k, ∑ a : Fin (d j), ∑ b : Fin (d j),
          (1 : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) a b • (v j a * star (v j b))) = 1
        rw [← hz_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hv_sum j]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a
          (fun b _ hba ↦ by simp [CStarMatrix.one_apply_ne (Ne.symm hba)])
          (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
      map_mul' := fun C D ↦ Subtype.ext <| by
        change (∑ j : Fin k, ∑ a : Fin (d j), ∑ e : Fin (d j),
            (C j * D j) a e • (v j a * star (v j e))) =
          (∑ j₁ : Fin k, ∑ a : Fin (d j₁), ∑ b : Fin (d j₁),
            C j₁ a b • (v j₁ a * star (v j₁ b))) *
          (∑ j₂ : Fin k, ∑ c : Fin (d j₂), ∑ e : Fin (d j₂),
            D j₂ c e • (v j₂ c * star (v j₂ e)))
        symm
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single j₁]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hrhs : (∑ b : Fin (d j₁), C j₁ a b • (v j₁ a * star (v j₁ b))) *
              ∑ c : Fin (d j₁), ∑ e : Fin (d j₁), D j₁ c e • (v j₁ c * star (v j₁ e)) =
              ∑ b : Fin (d j₁), ∑ e : Fin (d j₁),
                (C j₁ a b * D j₁ b e) • (v j₁ a * star (v j₁ e)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single b]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, hunit_mul_same j₁ a b b e,
                ite_eq_left rfl]
            · intro c _ hcb; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun e _ ↦ by
                rw [smul_mul_assoc, mul_smul_comm, hunit_mul_same j₁ a b c e,
                  ite_eq_right (Ne.symm hcb), smul_zero, smul_zero]
            · exact fun h ↦ absurd (Finset.mem_univ b) h
          rw [hrhs, Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [CStarMatrix.mul_apply, Finset.sum_smul]
        · intro j₂ _ hj₂₁
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun a _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun b _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun c _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun e _ ↦ by
                  rw [smul_mul_assoc, mul_smul_comm, hunit_mul_ne (Ne.symm hj₂₁) a b c e,
                    smul_zero, smul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ j₁) h
      map_zero' := Subtype.ext (by simp)
      map_add' := fun C D ↦ Subtype.ext <| by
        change (∑ j, ∑ a, ∑ b, (C j a b + D j a b) • (v j a * star (v j b))) = _
        simp [add_smul, Finset.sum_add_distrib]
      commutes' := fun r ↦ Subtype.ext <| by
        change (∑ j : Fin k, ∑ a : Fin (d j), ∑ b : Fin (d j),
          (algebraMap ℂ (CStarMatrix.MultiMatrixCStar d) r) j a b •
            (v j a * star (v j b))) = r • (1 : H →L[ℂ] H)
        rw [← hz_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hv_sum j, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a
          (fun b _ hba ↦ by
            simp [Algebra.algebraMap_eq_smul_one, CStarMatrix.one_apply_ne (Ne.symm hba)])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun C ↦ Subtype.ext <| by
        change (∑ j, ∑ a, ∑ b, (star C) j a b • (v j a * star (v j b))) =
          star (∑ j, ∑ a, ∑ b, C j a b • (v j a * star (v j b)))
        rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [star_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [CStarMatrix.star_apply, star_smul] }
  have hΦ_z : ∀ (C : CStarMatrix.MultiMatrixCStar d) (j : Fin k),
      z j * (Φ C : H →L[ℂ] H) =
        ∑ a : Fin (d j), ∑ b : Fin (d j), C j a b • (v j a * star (v j b)) := fun C j ↦ by
    change z j * ∑ l : Fin k, ∑ a, ∑ b, C l a b • (v l a * star (v l b)) = _
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [mul_smul_comm, ← mul_assoc, hv_left j a]
    · intro l _ hlj
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun b _ ↦ by
          rw [mul_smul_comm, ← hv_left l a, ← mul_assoc (z j), ← mul_assoc (z j),
            hz_orth j l (Ne.symm hlj), zero_mul, zero_mul, smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hΦ_bij : Function.Bijective Φ := ⟨fun C D hCD ↦ funext fun j ↦ by
      obtain ⟨_, _, huniq⟩ := hexp j (Φ D).1 (Φ D).2
      have h1 : z j * (Φ D).1 = ∑ a, ∑ b, (CStarMatrix.ofMatrix.symm (C j)) a b •
          (v j a * star (v j b)) := by rw [← hCD]; exact hΦ_z C j
      have h2 : z j * (Φ D).1 = ∑ a, ∑ b, (CStarMatrix.ofMatrix.symm (D j)) a b •
          (v j a * star (v j b)) := hΦ_z D j
      exact CStarMatrix.ofMatrix.symm.injective ((huniq _ h1).trans (huniq _ h2).symm),
    fun T ↦ by
      choose C hC _ using fun j ↦ hexp j T.1 T.2
      refine ⟨fun j ↦ CStarMatrix.ofMatrix (C j), Subtype.ext ?_⟩
      calc (Φ (fun j ↦ CStarMatrix.ofMatrix (C j)) : H →L[ℂ] H)
          = ∑ j : Fin k, z j * T.1 := by
            change ∑ j : Fin k, ∑ a, ∑ b, (C j) a b • (v j a * star (v j b)) = _
            exact Finset.sum_congr rfl fun j _ ↦ (hC j).symm
        _ = T.1 := by rw [← Finset.sum_mul, hz_sum, one_mul]⟩
  let eM : M ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d := (StarAlgEquiv.ofBijective Φ hΦ_bij).symm
  exact ⟨k, d, hd, ⟨eRange.trans eM⟩⟩

/-- Nontrivial finite-dimensional $C^*$-algebras have at least one positive matrix summand ($k > 0$)
in their Artin–Wedderburn decomposition. -/
theorem artin_wedderburn_cstar_nontrivial (B : Type u) [CStarAlgebra B] [FiniteDimensional ℂ B]
    [Nontrivial B] :
    ∃ (k : ℕ) (d : Fin k → ℕ), 0 < k ∧ (∀ j, 0 < d j) ∧
      Nonempty (B ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d) := by
  obtain ⟨k, d, hd, ⟨e⟩⟩ := artin_wedderburn_cstar B
  refine ⟨k, d, ?_, hd, ⟨e⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    have hsub : Subsingleton (CStarMatrix.MultiMatrixCStar d) :=
      ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
    exact not_subsingleton B (e.injective.subsingleton)
  · exact hk

/-- Every unital faithful finite-dimensional representation $\pi : \mathrm{M}_d(\mathbb{C}) \to
\mathcal{B}(H)$ ($d > 0$) has Hilbert-space dimension $\dim_{\mathbb{C}}(H) = d p$ for some $p > 0$
and is unitarily equivalent via $u : H \simeq_{\ell_2} \mathbb{C}^{dp}$ to
$x \mapsto x \otimes I_p$. -/
theorem faithful_rep_cstarMatrix {d : ℕ} (hd : 0 < d) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (π : CStarMatrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    ∃ (p : ℕ) (_ : 0 < p) (u : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d * p))),
      Module.finrank ℂ H = d * p ∧
      ∀ x : CStarMatrix (Fin d) (Fin d) ℂ,
        u.toContinuousLinearEquiv.toContinuousLinearMap ∘L π x ∘L
          u.symm.toContinuousLinearEquiv.toContinuousLinearMap =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) := by
  let bH := stdOrthonormalBasis ℂ H
  let n : ℕ := Module.finrank ℂ H
  let u₀ : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := bH.repr
  let conjCLM : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun T ↦ u₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        u₀.symm.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun S ↦ u₀.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
        u₀.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := fun T ↦ by ext v; simp
      right_inv := fun S ↦ by ext v; simp
      map_mul' := fun T₁ T₂ ↦ by ext v; simp
      map_add' := fun T₁ T₂ ↦ by ext v; simp
      map_smul' := fun r T ↦ by ext v; simp
      map_star' := fun T ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        refine ((ContinuousLinearMap.eq_adjoint_iff
          (u₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L T.adjoint ∘L
            u₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)
          (u₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
            u₀.symm.toContinuousLinearEquiv.toContinuousLinearMap)).mpr fun x y ↦ ?_)
        simp only [ContinuousLinearMap.comp_apply]
        change ⟪u₀ (T.adjoint (u₀.symm x)), y⟫_ℂ = ⟪x, u₀ (T (u₀.symm y))⟫_ℂ
        rw [← u₀.apply_symm_apply y, u₀.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
          u₀.apply_symm_apply, ← u₀.apply_symm_apply x, u₀.inner_map_map, u₀.apply_symm_apply] }
  let φ : CStarMatrix (Fin d) (Fin d) ℂ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toStarAlgHom.comp
        (conjCLM.toStarAlgHom.comp π))
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hpos
    · exfalso
      have : Subsingleton H := Module.finrank_zero_iff.mp hn0
      have : Nontrivial (CStarMatrix (Fin d) (Fin d) ℂ) := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        infer_instance
      exact not_subsingleton _ (hπ.subsingleton)
    · exact hpos
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero n := ⟨hn_pos.ne'⟩
  let φ_mm : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ d) →⋆ₐ[ℂ]
      CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ n) :=
    (singleCoordStarAlgEquiv n).toStarAlgHom.comp
      (φ.comp (singleCoordStarAlgEquiv d).symm.toStarAlgHom)
  obtain ⟨M, hM, vU, hvU⟩ := CStarMatrix.exists_unitary_conj_bratteliMultiMatrixHom φ_mm
  let p : ℕ := M 0 0
  have hp_mul : p * d = n := by simpa using hM 0
  have hdp : d * p = n := by rw [Nat.mul_comm, hp_mul]
  have hp_pos : 0 < p := by
    rcases Nat.eq_zero_or_pos p with hp0 | hpos
    · exfalso; rw [hp0, zero_mul] at hp_mul; exact hn_pos.ne' hp_mul.symm
    · exact hpos
  have hM0 : M 0 = (fun _ : Fin 1 ↦ p) := funext fun j ↦ by fin_cases j; rfl
  let Umat : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm (vU.1 0)
  have hU_unit : Umatᴴ * Umat = 1 ∧ Umat * Umatᴴ = 1 :=
    ⟨congrArg CStarMatrix.ofMatrix.symm (congrFun (Unitary.coe_star_mul_self vU) 0),
     congrArg CStarMatrix.ofMatrix.symm (congrFun (Unitary.coe_mul_star_self vU) 0)⟩
  let toUadj : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := (Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)
      invFun := (Matrix.toEuclideanCLM (𝕜 := ℂ) Umat : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)
      left_inv := fun ξ ↦ by
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) Umat *
          Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ) ξ = ξ
        rw [← map_mul, hU_unit.2, map_one]; rfl
      right_inv := fun ξ ↦ by
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ *
          Matrix.toEuclideanCLM (𝕜 := ℂ) Umat) ξ = ξ
        rw [← map_mul, hU_unit.1, map_one]; rfl
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let uU : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearEquiv.isometryOfInner toUadj fun x y ↦ by
      have hadj : (Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ :
          EuclideanSpace ℂ (Fin n) →L[ℂ] _) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) Umat).adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose]
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ x,
        Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ y⟫_ℂ = ⟪x, y⟫_ℂ
      rw [hadj, ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
        ← hadj, ← map_mul, hU_unit.2, map_one]; rfl
  let uCast : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d * p)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hdp.symm)
  let u : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d * p)) := u₀.trans (uU.trans uCast)
  refine ⟨p, hp_pos, u, hdp.symm, fun x ↦ ?_⟩
  have hφ_x : φ x = vU.1 0 * CStarMatrix.bratteliRowHom (M 0) (fun _ : Fin 1 ↦ d) (hM 0)
      (fun _ ↦ x) * star (vU.1 0) :=
    congrFun (hvU (fun _ ↦ x)) 0
  have hφ_mat : CStarMatrix.ofMatrix.symm (φ x) =
      Umat * CStarMatrix.ofMatrix.symm
        (CStarMatrix.bratteliRowHom (M 0) (fun _ : Fin 1 ↦ d) (hM 0) (fun _ ↦ x)) * Umatᴴ :=
    congrArg CStarMatrix.ofMatrix.symm hφ_x
  have hconj_φ : conjCLM (π x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (φ x)) := by
    change conjCLM (π x) = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrixStarAlgEquiv
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (conjCLM (π x)))))
    have hof : CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrixStarAlgEquiv
          ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (conjCLM (π x)))) =
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (conjCLM (π x)) := rfl
    rw [hof, StarAlgEquiv.apply_symm_apply]
  have hbratteli_sub :
      ∀ {n' : ℕ} (hn' : d * p = n') (m₁ m₂ : Fin 1 → ℕ)
        (hm₁ : ∑ j, m₁ j * d = n') (hm₂ : ∑ j, m₂ j * d = d * p),
        m₁ = m₂ →
        ∀ (a b : Fin (d * p)),
          (CStarMatrix.ofMatrix.symm
            (CStarMatrix.bratteliRowHom m₁ (fun _ : Fin 1 ↦ d) hm₁ (fun _ ↦ x)))
            (finCongr hn' a) (finCongr hn' b) =
          (CStarMatrix.ofMatrix.symm
            (CStarMatrix.bratteliRowHom m₂ (fun _ : Fin 1 ↦ d) hm₂ (fun _ ↦ x))) a b := by
    rintro _ rfl m₁ m₂ hm₁ hm₂ rfl a b
    rfl
  have hrow_eq : ∀ a b : Fin (d * p),
      (CStarMatrix.ofMatrix.symm
        (CStarMatrix.bratteliRowHom (M 0) (fun _ : Fin 1 ↦ d) (hM 0) (fun _ ↦ x)))
        (finCongr hdp a) (finCongr hdp b) =
      (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) a b :=
    hbratteli_sub hdp (M 0) (fun _ : Fin 1 ↦ p) (hM 0) (by simp [Nat.mul_comm]) hM0
  let Bmat : Matrix (Fin n) (Fin n) ℂ :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.bratteliRowHom (M 0) (fun _ : Fin 1 ↦ d) (hM 0)
      (fun _ ↦ x))
  have hBmat_conj : Umatᴴ * (Umat * Bmat * Umatᴴ) * Umat = Bmat := by
    calc Umatᴴ * (Umat * Bmat * Umatᴴ) * Umat
        = (Umatᴴ * Umat) * Bmat * (Umatᴴ * Umat) := by simp only [Matrix.mul_assoc]
      _ = Bmat := by rw [hU_unit.1, Matrix.one_mul, Matrix.mul_one]
  have hstep1 : uU.toContinuousLinearEquiv.toContinuousLinearMap ∘L conjCLM (π x) ∘L
      uU.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℂ) Bmat := by
    have h1 : uU.toContinuousLinearEquiv.toContinuousLinearMap =
        Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ := rfl
    have h2 : uU.symm.toContinuousLinearEquiv.toContinuousLinearMap =
        Matrix.toEuclideanCLM (𝕜 := ℂ) Umat := rfl
    rw [hconj_φ, hφ_mat, h1, h2]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) Umatᴴ *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Umat * Bmat * Umatᴴ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) Umat = Matrix.toEuclideanCLM (𝕜 := ℂ) Bmat
    rw [← map_mul, ← map_mul, hBmat_conj]
  have hu_assoc : u.toContinuousLinearEquiv.toContinuousLinearMap ∘L π x ∘L
      u.symm.toContinuousLinearEquiv.toContinuousLinearMap =
      uCast.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (uU.toContinuousLinearEquiv.toContinuousLinearMap ∘L conjCLM (π x) ∘L
          uU.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        uCast.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext w j; rfl
  rw [hu_assoc, hstep1]
  refine ContinuousLinearMap.ext fun ξ ↦ PiLp.ext fun i ↦ ?_
  have hlhs_val :
      (uCast ((Matrix.toEuclideanCLM (𝕜 := ℂ) Bmat) (uCast.symm ξ))).ofLp i =
        ∑ k : Fin n, Bmat (finCongr hdp i) k *
          (uCast.symm ξ).ofLp k := by
    have h1 : ∀ w : EuclideanSpace ℂ (Fin n),
        (uCast w).ofLp i = w.ofLp (finCongr hdp i) := fun _ ↦ rfl
    rw [h1, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hrhs_val :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) ξ).ofLp i =
        ∑ j : Fin (d * p), (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) i j * ξ.ofLp j := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  change (uCast ((Matrix.toEuclideanCLM (𝕜 := ℂ) Bmat) (uCast.symm ξ))).ofLp i =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) ξ).ofLp i
  rw [hlhs_val, hrhs_val]
  refine (Fintype.sum_equiv (finCongr hdp) _ _ fun j ↦ ?_).symm
  have h2 : (uCast.symm ξ).ofLp (finCongr hdp j) = ξ.ofLp j := rfl
  have h3 : Bmat (finCongr hdp i) (finCongr hdp j) =
      (CStarMatrix.ofMatrix.symm (tensorIdHom d p x)) i j := hrow_eq i j
  rw [h2, h3]

/-- **Concrete multi-matrix spatial inclusion**. Every unital
$*$-homomorphism $\pi : \bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C}) \to \mathrm{M}_n(\mathbb{C})$
($d_j > 0$, $n > 0$) is unitarily conjugate in $\mathrm{M}_n(\mathbb{C})$ to a block-diagonal
embedding `blockDiagHom d p hn` for some $p : \mathrm{Fin}\,k \to \mathbb{N}$ with
$\sum_{j=1}^k d_j p_j = n$. -/
theorem concrete_inclusion_multiMatrix {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ j, 0 < d j)
    (hn0 : 0 < n) (π : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    ∃ (p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
      (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
      (∀ x : CStarMatrix.MultiMatrixCStar d,
        π x = (u : CStarMatrix (Fin n) (Fin n) ℂ) * blockDiagHom d p hn x *
          star (u : CStarMatrix (Fin n) (Fin n) ℂ)) ∧
      π.range.map (Unitary.conjStarAlgAut ℂ _ (star u)).toStarAlgHom =
        blockDiagSubalgebra d p hn := by
  have : ∀ j, NeZero (d j) := fun j ↦ ⟨(hd j).ne'⟩
  have : NeZero n := ⟨hn0.ne'⟩
  let π_mm : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ]
      CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ n) :=
    (singleCoordStarAlgEquiv n).toStarAlgHom.comp π
  obtain ⟨M, hM, vU, hvU⟩ := CStarMatrix.exists_unitary_conj_bratteliMultiMatrixHom π_mm
  let p : Fin k → ℕ := M 0
  have hn : ∑ j, d j * p j = n := by
    have h := hM 0
    simp_rw [Nat.mul_comm] at h ⊢
    exact h
  let u : unitary (CStarMatrix (Fin n) (Fin n) ℂ) :=
    ⟨vU.1 0, Unitary.mem_iff.mpr ⟨congrFun (Unitary.coe_star_mul_self vU) 0,
      congrFun (Unitary.coe_mul_star_self vU) 0⟩⟩
  have hconj : ∀ x : CStarMatrix.MultiMatrixCStar d,
      π x = (u : CStarMatrix (Fin n) (Fin n) ℂ) * blockDiagHom d p hn x *
        star (u : CStarMatrix (Fin n) (Fin n) ℂ) :=
    fun x ↦ congrFun (hvU x) 0
  refine ⟨p, hn, u, hconj, ?_⟩
  ext X
  simp only [StarSubalgebra.mem_map, mem_blockDiagSubalgebra_iff]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨π x, ⟨x, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    have hconj_eq :
        ((Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (star u)).toStarAlgHom)
          (π x) =
          star (u : CStarMatrix (Fin n) (Fin n) ℂ) * π x *
            (u : CStarMatrix (Fin n) (Fin n) ℂ) := by
      simp [Unitary.conjStarAlgAut_apply]
    change blockDiagHom d p hn x =
      ((Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (star u)).toStarAlgHom) (π x)
    rw [hconj_eq, hconj x]
    calc blockDiagHom d p hn x
        = (star (u : CStarMatrix (Fin n) (Fin n) ℂ) * (u : CStarMatrix (Fin n) (Fin n) ℂ)) *
            blockDiagHom d p hn x *
            (star (u : CStarMatrix (Fin n) (Fin n) ℂ) * (u : CStarMatrix (Fin n) (Fin n) ℂ)) := by
          rw [Unitary.coe_star_mul_self u, one_mul, mul_one]
      _ = star (u : CStarMatrix (Fin n) (Fin n) ℂ) *
            ((u : CStarMatrix (Fin n) (Fin n) ℂ) * blockDiagHom d p hn x *
              star (u : CStarMatrix (Fin n) (Fin n) ℂ)) *
            (u : CStarMatrix (Fin n) (Fin n) ℂ) := by simp only [mul_assoc]
  · rw [← hx]
    have hconj_eq :
        ((Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (star u)).toStarAlgHom)
          (π x) =
          star (u : CStarMatrix (Fin n) (Fin n) ℂ) * π x *
            (u : CStarMatrix (Fin n) (Fin n) ℂ) := by
      simp [Unitary.conjStarAlgAut_apply]
    change ((Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) (star u)).toStarAlgHom)
      (π x) = blockDiagHom d p hn x
    rw [hconj_eq, hconj x]
    calc star (u : CStarMatrix (Fin n) (Fin n) ℂ) *
          ((u : CStarMatrix (Fin n) (Fin n) ℂ) * blockDiagHom d p hn x *
            star (u : CStarMatrix (Fin n) (Fin n) ℂ)) * (u : CStarMatrix (Fin n) (Fin n) ℂ)
        = (star (u : CStarMatrix (Fin n) (Fin n) ℂ) * (u : CStarMatrix (Fin n) (Fin n) ℂ)) *
            blockDiagHom d p hn x *
            (star (u : CStarMatrix (Fin n) (Fin n) ℂ) * (u : CStarMatrix (Fin n) (Fin n) ℂ)) := by
          simp only [mul_assoc]
      _ = blockDiagHom d p hn x := by
          rw [Unitary.coe_star_mul_self u, one_mul, mul_one]

/-- **Spatial inclusion for unital $C^*$-subalgebras of $\mathrm{M}_n(\mathbb{C})$**.
Every unital $*$-subalgebra $S \subseteq \mathrm{M}_n(\mathbb{C})$ ($n > 0$) is conjugate via a
unitary $u \in \mathcal{U}(\mathrm{M}_n(\mathbb{C}))$ to a block diagonal subalgebra
`blockDiagSubalgebra d p hn` with positive block sizes $d_j > 0$ and positive multiplicities
$p_j > 0$. -/
theorem spatial_inclusion_subalgebra {n : ℕ} (hn0 : 0 < n)
    (S : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)) :
    ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
      (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
      (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
      S.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn := by
  have hfinM : FiniteDimensional ℂ (CStarMatrix (Fin n) (Fin n) ℂ) :=
    Module.Finite.equiv CStarMatrix.ofMatrixL.toLinearEquiv
  have hS_closed : IsClosed (S : Set (CStarMatrix (Fin n) (Fin n) ℂ)) :=
    S.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  let _ := StarSubalgebra.cstarAlgebra S (h_closed := hS_closed)
  have hfinS : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective S.subtype.toLinearMap Subtype.val_injective
  obtain ⟨k, d, hd, ⟨eS⟩⟩ := artin_wedderburn_cstar S
  let ι : S →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ := S.subtype
  let π : CStarMatrix.MultiMatrixCStar d →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    ι.comp eS.symm.toStarAlgHom
  have hπ_inj : Function.Injective π := fun x y hxy ↦
    eS.symm.injective (Subtype.ext hxy)
  have hπ_range : π.range = S := by
    ext X
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eS.symm x).2, fun hX ↦ ⟨eS ⟨X, hX⟩, by simp [π, ι]⟩⟩
  obtain ⟨p, hn, u₀, hconj, hmap⟩ := concrete_inclusion_multiMatrix hd hn0 π
  have hp_pos : ∀ j : Fin k, 0 < p j := fun j ↦ by
    by_contra hp0
    have hpj0 : p j = 0 := Nat.eq_zero_of_not_pos hp0
    let x : CStarMatrix.MultiMatrixCStar d := Pi.single j 1
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have : Nonempty (Fin (d j)) := ⟨⟨0, hd j⟩⟩
      have h1 : (1 : CStarMatrix (Fin (d j)) (Fin (d j)) ℂ) = 0 := by
        simpa [x] using congrFun h0 j
      exact one_ne_zero h1
    have hbd0 : blockDiagHom d p hn x = 0 := by
      have hstar0 : (CStarMatrix.ofMatrix.symm
          (blockDiagHom d p hn (star x * x))).trace = 0 := by
        rw [trace_blockDiagHom, Finset.sum_eq_single j]
        · simp [hpj0]
        · intro i _ hij
          simp only [x, Pi.mul_apply, Pi.star_apply, Pi.single_eq_of_ne hij, mul_zero]
          change (p i : ℂ) * (0 : Matrix (Fin (d i)) (Fin (d i)) ℂ).trace = 0
          rw [Matrix.trace_zero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [map_mul, map_star] at hstar0
      let Y := CStarMatrix.ofMatrix.symm (blockDiagHom d p hn x)
      have htrY : (Yᴴ * Y).trace = 0 := hstar0
      have hre : ∑ a : Fin n, ∑ b : Fin n, ‖Y b a‖ ^ 2 = 0 := by
        have hY : (Yᴴ * Y).trace = ∑ a : Fin n, ∑ b : Fin n, ((‖Y b a‖ ^ 2 : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          change starRingEnd ℂ (Y b a) * Y b a = ((‖Y b a‖ ^ 2 : ℝ) : ℂ)
          rw [RCLike.conj_mul]; norm_cast
        have hre0 := congrArg Complex.re (hY.symm.trans htrY)
        simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre0
      ext a b
      have hb := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hre b (Finset.mem_univ b)
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hb a
        (Finset.mem_univ a)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hπx0 : π x = 0 := by rw [hconj x, hbd0, mul_zero, zero_mul]
    exact hx_ne (hπ_inj (hπx0.trans (map_zero π).symm))
  exact ⟨k, d, p, hn, star u₀, hd, hp_pos, hπ_range ▸ hmap⟩

/-- **Spatial inclusion for unital $*$-homomorphisms into $\mathrm{M}_n(\mathbb{C})$**.
Every unital $*$-homomorphism $\pi : B \to \mathrm{M}_n(\mathbb{C})$ from a unital $C^*$-algebra
$B$ ($n > 0$) has image unitarily conjugate to a block-diagonal subalgebra
`blockDiagSubalgebra d p hn` with $d_j > 0$ and $p_j > 0$. -/
theorem spatial_inclusion_hom (B : Type u) [CStarAlgebra B] {n : ℕ} (hn0 : 0 < n)
    (π : B →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
      (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
      (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
      π.range.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn :=
  spatial_inclusion_subalgebra hn0 π.range

/-- **Finite-dimensional spatial inclusion**. For a finite-dimensional unital $C^*$-algebra $B$
and unital $\pi : B \to \mathrm{M}_n(\mathbb{C})$ ($n > 0$), $B \simeq_{\star a}
\bigoplus_{j=1}^k \mathrm{M}_{d_j}(\mathbb{C})$ ($d_j > 0$) and there exist
$p : \mathrm{Fin}\,k \to \mathbb{N}$ ($\sum_j d_j p_j = n$) and a unitary
$u \in \mathcal{U}(\mathrm{M}_n(\mathbb{C}))$ conjugating $\pi$ pointwise to `blockDiagHom`. -/
theorem spatial_inclusion_finiteDimensional (B : Type u) [CStarAlgebra B] [FiniteDimensional ℂ B]
    {n : ℕ} (hn0 : 0 < n) (π : B →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
      (e : B ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d)
      (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
      (∀ j, 0 < d j) ∧
      ∀ b : B, (u : CStarMatrix (Fin n) (Fin n) ℂ) * π b *
        star (u : CStarMatrix (Fin n) (Fin n) ℂ) = blockDiagHom d p hn (e b) := by
  obtain ⟨k, d, hd, ⟨e⟩⟩ := artin_wedderburn_cstar B
  obtain ⟨p, hn, u₀, hconj, _⟩ :=
    concrete_inclusion_multiMatrix hd hn0 (π.comp e.symm.toStarAlgHom)
  refine ⟨k, d, p, hn, e, star u₀, hd, fun b ↦ ?_⟩
  have hb := hconj (e b)
  change π (e.symm (e b)) = _ at hb
  rw [e.symm_apply_apply] at hb
  rw [hb, Unitary.coe_star, star_star]
  calc star (u₀ : CStarMatrix (Fin n) (Fin n) ℂ) *
        ((u₀ : CStarMatrix (Fin n) (Fin n) ℂ) * blockDiagHom d p hn (e b) *
          star (u₀ : CStarMatrix (Fin n) (Fin n) ℂ)) * (u₀ : CStarMatrix (Fin n) (Fin n) ℂ)
      = (star (u₀ : CStarMatrix (Fin n) (Fin n) ℂ) * (u₀ : CStarMatrix (Fin n) (Fin n) ℂ)) *
          blockDiagHom d p hn (e b) *
          (star (u₀ : CStarMatrix (Fin n) (Fin n) ℂ) * (u₀ : CStarMatrix (Fin n) (Fin n) ℂ)) := by
        simp only [mul_assoc]
    _ = blockDiagHom d p hn (e b) := by rw [Unitary.coe_star_mul_self u₀, one_mul, mul_one]

/-- **Unital matrix embedding of a nontrivial finite-dimensional $C^*$-algebra**. Every nontrivial
finite-dimensional unital complex $C^*$-algebra $B$ embeds unitally into $\mathrm{M}_n(\mathbb{C})$
for some $n > 0$ with image unitarily conjugate to a block-diagonal subalgebra with $d_j, p_j > 0$.
-/
theorem exists_unital_embedding_cstarMatrix (B : Type u) [CStarAlgebra B] [FiniteDimensional ℂ B]
    [Nontrivial B] :
    ∃ (n : ℕ) (_ : 0 < n) (π : B →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ),
      Function.Injective π ∧
      ∃ (k : ℕ) (d p : Fin k → ℕ) (hn : ∑ j, d j * p j = n)
        (u : unitary (CStarMatrix (Fin n) (Fin n) ℂ)),
        (∀ j, 0 < d j) ∧ (∀ j, 0 < p j) ∧
        π.range.map (Unitary.conjStarAlgAut ℂ _ u).toStarAlgHom = blockDiagSubalgebra d p hn := by
  obtain ⟨k, d, hk, hd, ⟨e⟩⟩ := artin_wedderburn_cstar_nontrivial B
  let p : Fin k → ℕ := fun _ ↦ 1
  let n : ℕ := ∑ j : Fin k, d j * p j
  have hn0 : 0 < n :=
    Finset.sum_pos (fun j _ ↦ Nat.mul_pos (hd j) Nat.one_pos)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  let π : B →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (blockDiagHom d p rfl).comp e.toStarAlgHom
  have hπ_inj : Function.Injective π :=
    (injective_blockDiagHom (fun _ ↦ Nat.one_pos) rfl).comp e.injective
  exact ⟨n, hn0, π, hπ_inj, spatial_inclusion_hom B hn0 π⟩

private lemma center_multiMatrix_iff {k : ℕ} {d : Fin k → ℕ}
    {z : CStarMatrix.MultiMatrixCStar d} :
    (∀ x : CStarMatrix.MultiMatrixCStar d, z * x = x * z) ↔
      ∀ j : Fin k, ∃ c : ℂ, z j = c • 1 := by
  refine ⟨fun hcomm j ↦ ?_, fun hscalar x ↦ funext fun j ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (d j) with hdj0 | hdj
    · refine ⟨0, ?_⟩
      ext a _; exact Fin.elim0 (Fin.cast hdj0 a)
    · let a₀ : Fin (d j) := ⟨0, hdj⟩
      refine ⟨z j a₀ a₀, ?_⟩
      ext a b
      have hcomm_ab : ∀ r s : Fin (d j),
          z j * CStarMatrix.stdBasis r s = CStarMatrix.stdBasis r s * z j := fun r s ↦ by
        have h1 := congrFun (hcomm (CStarMatrix.piSingleNonUnitalStarAlgHom d j
          (CStarMatrix.stdBasis r s))) j
        simpa [Pi.mul_apply] using h1
      by_cases hab : a = b
      · subst hab
        have h1 := congrFun (congrFun (hcomm_ab a a₀) a) a₀
        simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
        rw [Finset.sum_eq_single a
            (fun c _ hca ↦ by
              split_ifs with h
              · exact absurd h.1.symm hca
              · simp)
            (fun h ↦ absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single a₀
            (fun c _ hc0 ↦ by
              split_ifs with h
              · exact absurd h.2.symm hc0
              · simp)
            (fun h ↦ absurd (Finset.mem_univ a₀) h)] at h1
        simp only [and_self, ↓reduceIte, mul_one, one_mul] at h1
        simp [CStarMatrix.one_apply_eq, h1]
      · have h1 := congrFun (congrFun (hcomm_ab b b) a) b
        simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply] at h1
        rw [Finset.sum_eq_single b
            (fun c _ hcb ↦ by
              split_ifs with h
              · exact absurd h.1.symm hcb
              · simp)
            (fun h ↦ absurd (Finset.mem_univ b) h),
          Finset.sum_eq_zero
            (fun c _ ↦ by
              split_ifs with h
              · exact absurd h.1.symm hab
              · simp)] at h1
        simp only [and_self, ↓reduceIte, mul_one] at h1
        simp [CStarMatrix.one_apply_ne hab, h1]
  · obtain ⟨c, hc⟩ := hscalar j
    simp [Pi.mul_apply, hc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- **Uniqueness of dimension and multiplicity vectors up to simultaneous permutation**.
If a unital $*$-subalgebra $S \subseteq \mathrm{M}_n(\mathbb{C})$ is unitarily conjugate both to
`blockDiagSubalgebra d₁ p₁ hn₁` ($d_{1,i}, p_{1,i} > 0$) and to `blockDiagSubalgebra d₂ p₂ hn₂`
($d_{2,j}, p_{2,j} > 0$), then there is a bijection $e : \mathrm{Fin}\,k_1 \simeq \mathrm{Fin}\,k_2$
with $d_2 \circ e = d_1$ and $p_2 \circ e = p_1$. -/
theorem spatial_inclusion_unique {n k₁ k₂ : ℕ} {d₁ p₁ : Fin k₁ → ℕ} {d₂ p₂ : Fin k₂ → ℕ}
    {hn₁ : ∑ i, d₁ i * p₁ i = n} {hn₂ : ∑ j, d₂ j * p₂ j = n}
    (hd₁ : ∀ i, 0 < d₁ i) (hp₁ : ∀ i, 0 < p₁ i) (hd₂ : ∀ j, 0 < d₂ j) (hp₂ : ∀ j, 0 < p₂ j)
    {S : StarSubalgebra ℂ (CStarMatrix (Fin n) (Fin n) ℂ)}
    {u₁ u₂ : unitary (CStarMatrix (Fin n) (Fin n) ℂ)}
    (hu₁ : S.map (Unitary.conjStarAlgAut ℂ _ u₁).toStarAlgHom = blockDiagSubalgebra d₁ p₁ hn₁)
    (hu₂ : S.map (Unitary.conjStarAlgAut ℂ _ u₂).toStarAlgHom = blockDiagSubalgebra d₂ p₂ hn₂) :
    ∃ e : Fin k₁ ≃ Fin k₂, (∀ i, d₂ (e i) = d₁ i) ∧ (∀ i, p₂ (e i) = p₁ i) := by
  let w : unitary (CStarMatrix (Fin n) (Fin n) ℂ) := u₂ * star u₁
  let α := Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) w
  have hmap_bd : (blockDiagSubalgebra d₁ p₁ hn₁).map α.toStarAlgHom =
      blockDiagSubalgebra d₂ p₂ hn₂ := by
    rw [← hu₁, ← hu₂, StarSubalgebra.map_map]
    congr 1; ext X a b
    have hlhs :
        (α.toStarAlgHom.comp
          (Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) u₁).toStarAlgHom) X =
        (w : CStarMatrix (Fin n) (Fin n) ℂ) *
          ((u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * X * star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
          star (w : CStarMatrix (Fin n) (Fin n) ℂ) := by
      simp [α, Unitary.conjStarAlgAut_apply]
    have hrhs :
        (Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) u₂).toStarAlgHom X =
        (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) * X *
          star (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) := by
      simp [Unitary.conjStarAlgAut_apply]
    have heqX :
        (α.toStarAlgHom.comp
          (Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) u₁).toStarAlgHom) X =
        (Unitary.conjStarAlgAut ℂ (CStarMatrix (Fin n) (Fin n) ℂ) u₂).toStarAlgHom X := by
      rw [hlhs, hrhs]
      change ((u₂ : CStarMatrix (Fin n) (Fin n) ℂ) * star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
          ((u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * X * star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
          star ((u₂ : CStarMatrix (Fin n) (Fin n) ℂ) *
            star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) =
        (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) * X * star (u₂ : CStarMatrix (Fin n) (Fin n) ℂ)
      rw [star_mul, star_star]
      calc (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) * star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ) *
            ((u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * X *
              star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
            ((u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * star (u₂ : CStarMatrix (Fin n) (Fin n) ℂ))
          = (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) *
            (star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
            X *
            (star (u₁ : CStarMatrix (Fin n) (Fin n) ℂ) * (u₁ : CStarMatrix (Fin n) (Fin n) ℂ)) *
            star (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) := by simp only [mul_assoc]
        _ = (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) * X *
            star (u₂ : CStarMatrix (Fin n) (Fin n) ℂ) := by
            rw [Unitary.coe_star_mul_self u₁, mul_one, mul_one]
    exact congrFun (congrFun heqX a) b
  let αSubHom : blockDiagSubalgebra d₁ p₁ hn₁ →⋆ₐ[ℂ] blockDiagSubalgebra d₂ p₂ hn₂ :=
    { toFun := fun x ↦ ⟨α x.1, by rw [← hmap_bd]; exact ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one α)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul α _ _)
      map_zero' := Subtype.ext (map_zero α)
      map_add' := fun _ _ ↦ Subtype.ext (map_add α _ _)
      commutes' := fun r ↦ Subtype.ext (α.toStarAlgHom.commutes r)
      map_star' := fun _ ↦ Subtype.ext (map_star α _) }
  let αSub : blockDiagSubalgebra d₁ p₁ hn₁ ≃⋆ₐ[ℂ] blockDiagSubalgebra d₂ p₂ hn₂ :=
    StarAlgEquiv.ofBijective αSubHom
      ⟨fun x y h ↦ Subtype.ext (α.injective (congrArg Subtype.val h)),
       fun y ↦ by
        have hy : y.1 ∈ (blockDiagSubalgebra d₁ p₁ hn₁).map α.toStarAlgHom := hmap_bd.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let Φ : CStarMatrix.MultiMatrixCStar d₁ ≃⋆ₐ[ℂ] CStarMatrix.MultiMatrixCStar d₂ :=
    (blockDiagEquiv d₁ p₁ hp₁ hn₁).trans (αSub.trans (blockDiagEquiv d₂ p₂ hp₂ hn₂).symm)
  have hΦ_conj : ∀ x : CStarMatrix.MultiMatrixCStar d₁,
      blockDiagHom d₂ p₂ hn₂ (Φ x) = α (blockDiagHom d₁ p₁ hn₁ x) := fun x ↦ by
    have h1 := coe_blockDiagEquiv_apply d₂ p₂ hp₂ hn₂ (Φ x)
    have h2 : blockDiagEquiv d₂ p₂ hp₂ hn₂ (Φ x) = αSub (blockDiagEquiv d₁ p₁ hp₁ hn₁ x) := by
      change blockDiagEquiv d₂ p₂ hp₂ hn₂
        ((blockDiagEquiv d₂ p₂ hp₂ hn₂).symm (αSub (blockDiagEquiv d₁ p₁ hp₁ hn₁ x))) = _
      exact StarAlgEquiv.apply_symm_apply _ _
    rw [← h1, h2]
    rfl
  have hΦ_trace : ∀ x : CStarMatrix.MultiMatrixCStar d₁,
      (CStarMatrix.ofMatrix.symm (blockDiagHom d₂ p₂ hn₂ (Φ x))).trace =
        (CStarMatrix.ofMatrix.symm (blockDiagHom d₁ p₁ hn₁ x)).trace := fun x ↦ by
    rw [hΦ_conj x]
    have hα : α (blockDiagHom d₁ p₁ hn₁ x) =
        w.1 * blockDiagHom d₁ p₁ hn₁ x * star w.1 := by
      simp [α, Unitary.conjStarAlgAut_apply]
    rw [hα]
    have hmul : CStarMatrix.ofMatrix.symm (w.1 * blockDiagHom d₁ p₁ hn₁ x * star w.1) =
        CStarMatrix.ofMatrix.symm w.1 * CStarMatrix.ofMatrix.symm (blockDiagHom d₁ p₁ hn₁ x) *
          (CStarMatrix.ofMatrix.symm w.1)ᴴ := rfl
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hw1 : (CStarMatrix.ofMatrix.symm w.1)ᴴ * CStarMatrix.ofMatrix.symm w.1 = 1 :=
      congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self w)
    rw [hw1, Matrix.one_mul]
  have hmin_proj : ∀ (i : Fin k₁),
      ∃! j : Fin k₂, Φ (Pi.single i 1) = Pi.single j 1 := fun i ↦ by
    let z := Φ (Pi.single i 1)
    have hz_proj : IsStarProjection z := by
      have hp : IsStarProjection (Pi.single i 1 : CStarMatrix.MultiMatrixCStar d₁) :=
        ⟨funext fun l ↦ by by_cases h : l = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp,
         funext fun l ↦ by by_cases h : l = i <;> [subst h; simp [Pi.single_eq_of_ne h]]; simp⟩
      exact hp.map Φ
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hi1 := congrFun (Φ.injective (h0.trans (map_zero Φ).symm)) i
      have : Nonempty (Fin (d₁ i)) := ⟨⟨0, hd₁ i⟩⟩
      rw [Pi.single_eq_same] at hi1
      exact one_ne_zero hi1
    have hz_center : ∀ y : CStarMatrix.MultiMatrixCStar d₂, z * y = y * z := fun y ↦ by
      obtain ⟨x, rfl⟩ := Φ.surjective y
      dsimp [z]
      change Φ (Pi.single i 1) * Φ x = Φ x * Φ (Pi.single i 1)
      rw [← map_mul, ← map_mul]; congr 1
      ext l; by_cases hl : l = i
      · subst hl; simp [Pi.mul_apply]
      · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
    have hcenter := center_multiMatrix_iff.mp hz_center
    let c : Fin k₂ → ℂ := fun j ↦ (hcenter j).choose
    have hc : ∀ j, z j = c j • 1 := fun j ↦ (hcenter j).choose_spec
    have hc01 : ∀ j : Fin k₂, c j = 0 ∨ c j = 1 := fun j ↦ by
      have : Nonempty (Fin (d₂ j)) := ⟨⟨0, hd₂ j⟩⟩
      have hidem : z j * z j = z j := congrFun hz_proj.1 j
      rw [hc j, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul] at hidem
      have hsub : (c j * c j - c j) • (1 : CStarMatrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ) = 0 := by
        rw [sub_smul, hidem, sub_self]
      have hc_eq : c j * (c j - 1) = 0 := by
        have hzero : c j * c j - c j = 0 := (smul_eq_zero.mp hsub).resolve_right one_ne_zero
        linear_combination hzero
      exact (mul_eq_zero.mp hc_eq).imp id sub_eq_zero.mp
    have hex_j : ∃ j : Fin k₂, c j = 1 := by
      by_contra hall; push Not at hall
      exact hz_ne (funext fun j ↦ by rw [hc j, (hc01 j).resolve_right (hall j), zero_smul]; rfl)
    obtain ⟨j₀, hj₀⟩ := hex_j
    have huniq_j : ∀ j : Fin k₂, j ≠ j₀ → c j = 0 := fun j hne ↦ by
      by_contra hcj0
      have hcj1 : c j = 1 := (hc01 j).resolve_left hcj0
      let q₁ := Φ.symm (Pi.single j₀ 1)
      let q₂ := Φ.symm (Pi.single j 1)
      have hq1_i : q₁ * Pi.single i 1 = q₁ := Φ.injective <| by
        change Φ (q₁ * Pi.single i 1) = Φ q₁
        rw [map_mul, Φ.apply_symm_apply]
        ext l; by_cases hl : l = j₀
        · subst hl; simp [Pi.mul_apply, z, hc l, hj₀]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
      have hq2_i : q₂ * Pi.single i 1 = q₂ := Φ.injective <| by
        change Φ (q₂ * Pi.single i 1) = Φ q₂
        rw [map_mul, Φ.apply_symm_apply]
        ext l; by_cases hl : l = j
        · subst hl; simp [Pi.mul_apply, z, hc l, hcj1]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
      have hq_orth : q₁ * q₂ = 0 := Φ.injective <| by
        change Φ (q₁ * q₂) = Φ 0
        rw [map_mul, map_zero, Φ.apply_symm_apply, Φ.apply_symm_apply]
        ext l; by_cases hl : l = j₀
        · subst hl; simp [Pi.mul_apply, Pi.single_eq_of_ne hne.symm]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
      have hq1_supp : ∀ l ≠ i, q₁ l = 0 := fun l hli ↦ by
        simpa [Pi.mul_apply, Pi.single_eq_of_ne hli] using (congrFun hq1_i l).symm
      have hq2_supp : ∀ l ≠ i, q₂ l = 0 := fun l hli ↦ by
        simpa [Pi.mul_apply, Pi.single_eq_of_ne hli] using (congrFun hq2_i l).symm
      have hq1_center : ∀ a : CStarMatrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ,
          q₁ i * a = a * q₁ i := fun a ↦ by
        have hcomm_q1 : q₁ * CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i a =
            CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i a * q₁ := Φ.injective <| by
          change Φ (q₁ * CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i a) =
            Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i a * q₁)
          rw [map_mul, map_mul, Φ.apply_symm_apply]
          ext l; by_cases hl : l = j₀
          · subst hl; simp [Pi.mul_apply]
          · simp [Pi.mul_apply, Pi.single_eq_of_ne hl]
        simpa [Pi.mul_apply] using congrFun hcomm_q1 i
      have hq1_scalar : ∃ αc : ℂ, q₁ i = αc • 1 := by
        let q1_wrap : CStarMatrix.MultiMatrixCStar (fun _ : Fin 1 ↦ d₁ i) := fun _ ↦ q₁ i
        refine (center_multiMatrix_iff (d := fun _ : Fin 1 ↦ d₁ i) (z := q1_wrap)).mp
          (fun x ↦ funext fun k ↦ ?_) 0
        fin_cases k
        exact hq1_center (x 0)
      obtain ⟨αc, hαc⟩ := hq1_scalar
      have hq1_ne : q₁ ≠ 0 := fun h0 ↦ by
        have h1 := congrFun (Φ.symm.injective (h0.trans (map_zero Φ.symm).symm)) j₀
        have : Nonempty (Fin (d₂ j₀)) := ⟨⟨0, hd₂ j₀⟩⟩
        rw [Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hαc_ne : αc ≠ 0 := fun h0 ↦ hq1_ne <| funext fun l ↦ by
        by_cases hl : l = i
        · subst hl; simp [hαc, h0]
        · exact hq1_supp l hl
      have hq2_ne : q₂ ≠ 0 := fun h0 ↦ by
        have h1 := congrFun (Φ.symm.injective (h0.trans (map_zero Φ.symm).symm)) j
        have : Nonempty (Fin (d₂ j)) := ⟨⟨0, hd₂ j⟩⟩
        rw [Pi.single_eq_same] at h1
        exact one_ne_zero h1
      have hq2i_ne : q₂ i ≠ 0 := fun h0 ↦ hq2_ne <| funext fun l ↦ by
        by_cases hl : l = i
        · subst hl; exact h0
        · exact hq2_supp l hl
      have hmul_i : q₁ i * q₂ i = 0 := congrFun hq_orth i
      rw [hαc, Algebra.smul_mul_assoc, one_mul] at hmul_i
      exact hq2i_ne ((smul_eq_zero.mp hmul_i).resolve_left hαc_ne)
    have hz_eq : z = Pi.single j₀ 1 := funext fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; rw [hc j, hj₀, one_smul]; simp
      · rw [hc j, huniq_j j hj, zero_smul, Pi.single_eq_of_ne hj]
    refine ⟨j₀, hz_eq, fun j' hj' ↦ ?_⟩
    by_contra hne
    have h1 := congrFun (hz_eq.symm.trans hj') j'
    have : Nonempty (Fin (d₂ j')) := ⟨⟨0, hd₂ j'⟩⟩
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  choose f hf hf_uniq using hmin_proj
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i₁ i₂ hfeq ↦ ?_, fun j ↦ ?_⟩
    · have heq : Φ (Pi.single i₁ 1) = Φ (Pi.single i₂ 1) := by rw [hf i₁, hf i₂, hfeq]
      have h12 := Φ.injective heq
      by_contra hne
      have : Nonempty (Fin (d₁ i₁)) := ⟨⟨0, hd₁ i₁⟩⟩
      have h0 := congrFun h12 i₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
      exact one_ne_zero h0
    · have hsum1 : ∑ i : Fin k₁, Φ (Pi.single i 1) = 1 := by
        rw [← map_sum]
        have hs : (∑ i : Fin k₁, (Pi.single i 1 : CStarMatrix.MultiMatrixCStar d₁)) = 1 :=
          funext fun i ↦ by
            rw [Finset.sum_apply, Finset.sum_eq_single i
              (fun l _ hli ↦ Pi.single_eq_of_ne (Ne.symm hli) 1)
              (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same]; rfl
        rw [hs, map_one]
      by_contra hall; push Not at hall
      have h0 : (1 : CStarMatrix (Fin (d₂ j)) (Fin (d₂ j)) ℂ) = 0 := by
        have hj := congrFun hsum1 j
        simp only [Finset.sum_apply, Pi.one_apply] at hj
        rw [← hj]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hf i, Pi.single_eq_of_ne (hall i).symm]
      have : Nonempty (Fin (d₂ j)) := ⟨⟨0, hd₂ j⟩⟩
      exact one_ne_zero h0
  let e : Fin k₁ ≃ Fin k₂ := Equiv.ofBijective f hf_bij
  have hd_eq : ∀ i : Fin k₁, d₂ (e i) = d₁ i := fun i ↦ by
    have : NeZero (d₁ i) := ⟨(hd₁ i).ne'⟩
    have : NeZero (d₂ (e i)) := ⟨(hd₂ (e i)).ne'⟩
    let ψ_fwd : CStarMatrix (Fin (d₁ i)) (Fin (d₁ i)) ℂ →⋆ₐ[ℂ]
        CStarMatrix (Fin (d₂ (e i))) (Fin (d₂ (e i))) ℂ :=
      { toFun := fun A ↦ Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i A) (e i)
        map_one' := by
          have h1 : CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i 1 = Pi.single i 1 := rfl
          rw [h1, hf i]; exact Pi.single_eq_same (e i) 1
        map_mul' := fun A B ↦ by
          change Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i (A * B)) (e i) =
            Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i A) (e i) *
              Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i B) (e i)
          rw [map_mul (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i), map_mul]; rfl
        map_zero' := by simp
        map_add' := fun A B ↦ by simp [map_add]
        commutes' := fun r ↦ by
          simp only [Algebra.algebraMap_eq_smul_one, map_smul]
          have h1 : CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i 1 = Pi.single i 1 := rfl
          rw [h1, hf i]
          have hfi : f i = e i := rfl
          have hs : (Pi.single (f i) 1 : CStarMatrix.MultiMatrixCStar d₂) (e i) = 1 := by
            rw [hfi, Pi.single_eq_same]
          change r • (Pi.single (f i) 1 : CStarMatrix.MultiMatrixCStar d₂) (e i) =
            r • (1 : CStarMatrix (Fin (d₂ (e i))) (Fin (d₂ (e i))) ℂ)
          rw [hs]
        map_star' := fun A ↦ by
          rw [map_star (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i), map_star]; rfl }
    have h_other : ∀ (i' : Fin k₁), i' ≠ i →
        ∀ B : CStarMatrix (Fin (d₁ i')) (Fin (d₁ i')) ℂ,
          Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i' B) (e i) = 0 := fun i' hne B ↦ by
      have hmul : CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i' B =
          Pi.single i' 1 * CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i' B := by
        ext l a b; by_cases hl : l = i'
        · subst hl; simp [Pi.mul_apply]
        · simp [Pi.mul_apply, Pi.single_eq_of_ne hl,
            CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d₁ hl]
      rw [hmul, map_mul, hf i']
      have he_ne : e i ≠ e i' := fun h ↦ hne (e.injective h).symm
      change ((Pi.single (f i') 1 : CStarMatrix.MultiMatrixCStar d₂) *
        Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i' B)) (e i) = 0
      rw [Pi.mul_apply, Pi.single_eq_of_ne (show e i ≠ f i' from he_ne), zero_mul]
    have hψ_bij : Function.Bijective ψ_fwd := ⟨fun A B hAB ↦ by
        have hfull : Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i A) =
            Φ (CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i B) := by
          ext j a b
          by_cases hj : j = e i
          · subst hj; exact congrFun (congrFun hAB a) b
          · have hmulA : CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i A =
                Pi.single i 1 * CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i A := by
              ext l a' b'; by_cases hl : l = i
              · subst hl; simp [Pi.mul_apply]
              · simp [Pi.mul_apply, Pi.single_eq_of_ne hl,
                  CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d₁ hl]
            have hmulB : CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i B =
                Pi.single i 1 * CStarMatrix.piSingleNonUnitalStarAlgHom d₁ i B := by
              ext l a' b'; by_cases hl : l = i
              · subst hl; simp [Pi.mul_apply]
              · simp [Pi.mul_apply, Pi.single_eq_of_ne hl,
                  CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d₁ hl]
            rw [hmulA, hmulB, map_mul, map_mul, hf i]
            have h0 : (Pi.single (f i) 1 : CStarMatrix.MultiMatrixCStar d₂) j = 0 := by
              rw [Pi.single_eq_of_ne (show j ≠ f i from hj)]
            simp [Pi.mul_apply, h0]
        simpa using congrFun (Φ.injective hfull) i,
      fun Y ↦ by
        obtain ⟨x, hx⟩ := Φ.surjective (CStarMatrix.piSingleNonUnitalStarAlgHom d₂ (e i) Y)
        refine ⟨x i, ?_⟩
        have hx_sum : x = ∑ l : Fin k₁, CStarMatrix.piSingleNonUnitalStarAlgHom d₁ l (x l) := by
          ext l; rw [Finset.sum_apply, Finset.sum_eq_single l
            (fun r _ hrl ↦ by
              simp [CStarMatrix.piSingleNonUnitalStarAlgHom_apply_of_ne d₁ (Ne.symm hrl)])
            (fun h ↦ absurd (Finset.mem_univ l) h)]; simp
        have hval := congrFun hx (e i)
        change Φ x (e i) = (CStarMatrix.piSingleNonUnitalStarAlgHom d₂ (e i) Y) (e i) at hval
        rw [hx_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i
          (fun l _ hli ↦ h_other l hli (x l))
          (fun h ↦ absurd (Finset.mem_univ i) h)] at hval
        simpa [ψ_fwd] using hval⟩
    exact ((CStarMatrix.nonempty_starAlgEquiv_iff_eq (d₁ i) (d₂ (e i))).mp
      ⟨StarAlgEquiv.ofBijective ψ_fwd hψ_bij⟩).symm
  refine ⟨e, hd_eq, fun i ↦ ?_⟩
  have htr := hΦ_trace (Pi.single i 1)
  have hlhs : (CStarMatrix.ofMatrix.symm (blockDiagHom d₂ p₂ hn₂ (Φ (Pi.single i 1)))).trace =
      ((d₂ (e i) * p₂ (e i) : ℕ) : ℂ) := by
    rw [hf i]
    exact trace_blockCentralProj d₂ p₂ hn₂ (e i)
  have hrhs : (CStarMatrix.ofMatrix.symm (blockDiagHom d₁ p₁ hn₁ (Pi.single i 1))).trace =
      ((d₁ i * p₁ i : ℕ) : ℂ) :=
    trace_blockCentralProj d₁ p₁ hn₁ i
  rw [hlhs, hrhs, hd_eq i] at htr
  exact Nat.eq_of_mul_eq_mul_left (hd₁ i) (Nat.cast_injective (R := ℂ) htr)

end ArtinWedderburnAndSpatial

end Papers.arxiv_2608_04572
