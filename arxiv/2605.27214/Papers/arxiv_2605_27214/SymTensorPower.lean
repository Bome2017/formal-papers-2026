module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Caballero and Diego Villamizar, "On the cycle structure of the symmetric tensor power
of permutations", arXiv:2605.27214, https://arxiv.org/abs/2605.27214. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.SymmetricPower.Pairing
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2605_27214.Compositions
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Symmetric Tensor Powers of Matrices and Permutations, and Order Preservation

Matrix and permutation symmetric tensor powers, cycle counts, canonical cycles, and concrete
benchmarks from Sections 1–4 of Sebastian Caballero and Diego Villamizar, *"On the cycle structure
of the symmetric tensor power of permutations"* (`arXiv:2605.27214`):

1. **Matrix symmetric tensor power $A^{\odot k}$ and monomial-basis comparison**:
   `matrixSymTensorPower` over $\mathbb{C}$ (Eq. `\label{eqEntries}`),
   `matrixSymTensorPowerReal` over $\mathbb{R}$, graph adjacency powers
   `simpleGraphSymTensorPowerAdj_apply`, unnormalized `matrixSymPowerMonomial`, diagonal scaling
   conjugation via `matrixSymScaleDiag`, multiplicativity, and `trace_matrixSymTensorPower`.
2. **Permutation matrices, $\sigma^{\odot k}$, and order preservation**:
   `permSymTensorPower` (Def. 2.1), `permSymTensorPowerHom`,
   `symTensorPower_permMatrix_complex` ($A_\sigma^{\odot k} = A_{\sigma^{\odot k}}$, Prop. 2.1
   `\label{prop:diag}`), `permMatrix_eq_symTensorPower_iff` (uniqueness),
   `reindex_astaizaFinEquiv_symTensorPower_permMatrix`, and `orderOf_permSymTensorPower`
   ($\mathrm{ord}(\sigma^{\odot k}) = \mathrm{ord}(\sigma)$, Thm. 2.1 `\label{theo:order}`).
3. **Cycle counts, fixed points, canonical $\ell$-cycles, and $\mathfrak{S}_3$ benchmarks**:
   `cycleCount`, `fixCount`, `trace_permMatrix_eq_fixCount`, $k = 1$ invariance, `initialCycle`
   with conjugacy reduction `isConj_initialCycle_of_isCycle`, and benchmarks on $\mathcal{C}_{3,2}$
   and $\mathfrak{S}_3$ (Ex. `\label{ex:matrix1}`, Ex. `\label{ex:actDiag}`, Table
   `\label{tab:symtenpow3}`).

## Main declarations

- `Papers.arxiv_2605_27214.matrixSymTensorPower`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_def`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_apply`,
  `Papers.arxiv_2605_27214.matrixSymTensorPowerReal`,
  `Papers.arxiv_2605_27214.matrixSymTensorPowerReal_def`,
  `Papers.arxiv_2605_27214.matrixSymTensorPowerReal_apply`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_map_ofReal`,
  `Papers.arxiv_2605_27214.matrixSymPowerMonomial`,
  `Papers.arxiv_2605_27214.matrixSymPowerMonomial_def`,
  `Papers.arxiv_2605_27214.matrixSymPowerMonomial_apply_of_mem_orbitFinset`,
  `Papers.arxiv_2605_27214.sum_orbitFinset_prod_eq_multinomial_mul_symPowerMonomial`,
  `Papers.arxiv_2605_27214.matrixSymPowerMonomial_one`,
  `Papers.arxiv_2605_27214.matrixSymPowerMonomial_mul`,
  `Papers.arxiv_2605_27214.trace_matrixSymPowerMonomial_eq_linearMap_trace`,
  `Papers.arxiv_2605_27214.matrixSymScaleDiag`,
  `Papers.arxiv_2605_27214.val_matrixSymScaleDiag`,
  `Papers.arxiv_2605_27214.val_inv_matrixSymScaleDiag`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_eq_conj_symPowerMonomial`,
  `Papers.arxiv_2605_27214.matrixSymScaleDiag_inv_mul_symTensorPower_mul`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_one`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_mul`,
  `Papers.arxiv_2605_27214.matrixSymTensorPower_diag_eq_symPowerMonomial`,
  `Papers.arxiv_2605_27214.trace_matrixSymTensorPower`,
  `Papers.arxiv_2605_27214.simpleGraphSymTensorPower_adjMatrix_complex`,
  `Papers.arxiv_2605_27214.simpleGraphSymTensorPowerAdj_apply`,
  `Papers.arxiv_2605_27214.isSymm_simpleGraphSymTensorPowerAdj`
- `Papers.arxiv_2605_27214.permMatrix_apply`, `Papers.arxiv_2605_27214.permMatrix_mulVec`,
  `Papers.arxiv_2605_27214.permMatrix_injective`,
  `Papers.arxiv_2605_27214.permMatrix_reindex`,
  `Papers.arxiv_2605_27214.permSymTensorPower`,
  `Papers.arxiv_2605_27214.permSymTensorPower_def`,
  `Papers.arxiv_2605_27214.permSymTensorPower_apply`,
  `Papers.arxiv_2605_27214.permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.permSymTensorPower_mul`,
  `Papers.arxiv_2605_27214.permSymTensorPowerHom`,
  `Papers.arxiv_2605_27214.permSymTensorPowerHom_def`,
  `Papers.arxiv_2605_27214.permSymTensorPowerHom_apply`,
  `Papers.arxiv_2605_27214.permSymTensorPower_pow`,
  `Papers.arxiv_2605_27214.permSymTensorPower_zpow`,
  `Papers.arxiv_2605_27214.permSymTensorPower_inv`,
  `Papers.arxiv_2605_27214.permSymTensorPower_conj`,
  `Papers.arxiv_2605_27214.permSymTensorPower_isConj`,
  `Papers.arxiv_2605_27214.permSymTensorPower_permCongr`,
  `Papers.arxiv_2605_27214.symPowerMonomial_permMatrix`,
  `Papers.arxiv_2605_27214.symTensorPower_permMatrix_complex`,
  `Papers.arxiv_2605_27214.symTensorPowerReal_permMatrix_real`,
  `Papers.arxiv_2605_27214.permMatrix_eq_symTensorPower_iff`,
  `Papers.arxiv_2605_27214.reindex_astaizaFinEquiv_symTensorPower_permMatrix`,
  `Papers.arxiv_2605_27214.permSymTensorPowerHom_injective`,
  `Papers.arxiv_2605_27214.orderOf_permSymTensorPower`,
  `Papers.arxiv_2605_27214.orderOf_astaizaFinEquiv_permSymTensorPower`
- `Papers.arxiv_2605_27214.cycleCount`, `Papers.arxiv_2605_27214.cycleCount_def`,
  `Papers.arxiv_2605_27214.fixCount`, `Papers.arxiv_2605_27214.fixCount_def`,
  `Papers.arxiv_2605_27214.fixCount_eq_card_sub_support`,
  `Papers.arxiv_2605_27214.cycleCount_zero`,
  `Papers.arxiv_2605_27214.cycleCount_one_eq_fixCount`,
  `Papers.arxiv_2605_27214.cycleCount_of_ne_one`, `Papers.arxiv_2605_27214.fixCount_one`,
  `Papers.arxiv_2605_27214.cycleCount_eq_zero_of_gt_card`,
  `Papers.arxiv_2605_27214.sum_mul_cycleCount`,
  `Papers.arxiv_2605_27214.cycleCount_permCongr`,
  `Papers.arxiv_2605_27214.fixCount_permCongr`, `Papers.arxiv_2605_27214.cycleCount_conj`,
  `Papers.arxiv_2605_27214.fixCount_conj`,
  `Papers.arxiv_2605_27214.cycleCount_eq_of_isConj`,
  `Papers.arxiv_2605_27214.fixCount_eq_of_isConj`, `Papers.arxiv_2605_27214.cycleCount_inv`,
  `Papers.arxiv_2605_27214.fixCount_inv`,
  `Papers.arxiv_2605_27214.trace_permMatrix_eq_fixCount`,
  `Papers.arxiv_2605_27214.oneEquiv_permCongr_eq_permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.oneEquiv_symm_permCongr_permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.fullCycleType_permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_one`,
  `Papers.arxiv_2605_27214.initialCycle`, `Papers.arxiv_2605_27214.initialCycle_def`,
  `Papers.arxiv_2605_27214.initialCycle_apply_lt`,
  `Papers.arxiv_2605_27214.val_initialCycle_apply_lt`,
  `Papers.arxiv_2605_27214.initialCycle_apply_ge`,
  `Papers.arxiv_2605_27214.isCycle_initialCycle`,
  `Papers.arxiv_2605_27214.card_support_initialCycle`,
  `Papers.arxiv_2605_27214.cycleType_initialCycle`,
  `Papers.arxiv_2605_27214.fullCycleType_initialCycle`,
  `Papers.arxiv_2605_27214.fixCount_initialCycle`,
  `Papers.arxiv_2605_27214.cycleCount_initialCycle`,
  `Papers.arxiv_2605_27214.isConj_initialCycle_of_isCycle`,
  `Papers.arxiv_2605_27214.cycleCount_permSymTensorPower_eq_initialCycle_of_isCycle`,
  `Papers.arxiv_2605_27214.fixCount_permSymTensorPower_eq_initialCycle_of_isCycle`,
  `Papers.arxiv_2605_27214.astaizaFinThreeTwoEquiv`,
  `Papers.arxiv_2605_27214.astaizaFinEquiv_three_two_tuples`,
  `Papers.arxiv_2605_27214.astaiza_permSymTensorPower_two_finRotate_three_inv`,
  `Papers.arxiv_2605_27214.table_permSymTensorPower_two_fin_three`

## Source correspondence

- §1 Eq. `\label{eqEntries}` (`main.tex`, lines 81–98): `matrixSymTensorPower`,
  `simpleGraphSymTensorPowerAdj_apply`, `cycleCount`.
- §2 Eq. `\label{eq:PermMatrix}`, Def. 2.1, Prop. `\label{prop:diag}`, Ex. `\label{ex:matrix1}`,
  Table `\label{tab:symtenpow3}`, Ex. `\label{ex:actDiag}`, Thm. `\label{theo:order}` (`main.tex`,
  lines 104–195): `permMatrix_apply`, `symTensorPower_permMatrix_complex`,
  `table_permSymTensorPower_two_fin_three`, `orderOf_permSymTensorPower`,
  `trace_permMatrix_eq_fixCount`.
- §§3–4 (`main.tex`, lines 253, 301, 361): `fixCount`, `initialCycle`,
  `isConj_initialCycle_of_isCycle`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2605_27214

section MatrixSymTensorPower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Normalized $k$-th symmetric tensor power $A^{\odot k}$ of $A \in \mathrm{Mat}_{\alpha \times
\alpha}(\mathbb{C})$. -/
noncomputable def matrixSymTensorPower (A : Matrix α α ℂ) (k : ℕ) :
    Matrix (Sym α k) (Sym α k) ℂ :=
  Matrix.of fun i j ↦
    (((Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
        Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ)) : ℂ))⁻¹ *
      ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ)

/-- `Matrix.of` unfolding of `matrixSymTensorPower`. -/
theorem matrixSymTensorPower_def (A : Matrix α α ℂ) (k : ℕ) :
    matrixSymTensorPower A k = Matrix.of fun i j ↦
      (((Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
          Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ)) : ℂ))⁻¹ *
        ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ) := by rfl

/-- Entrywise formula for `matrixSymTensorPower`. -/
@[simp, grind =] theorem matrixSymTensorPower_apply (A : Matrix α α ℂ) (k : ℕ) (i j : Sym α k) :
    matrixSymTensorPower A k i j =
      (((Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
          Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ)) : ℂ))⁻¹ *
        ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ) := by rfl

/-- Normalized $k$-th symmetric tensor power $A^{\odot k}$ of $A \in \mathrm{Mat}_{\alpha \times
\alpha}(\mathbb{R})$. -/
noncomputable def matrixSymTensorPowerReal (A : Matrix α α ℝ) (k : ℕ) :
    Matrix (Sym α k) (Sym α k) ℝ :=
  Matrix.of fun i j ↦
    (Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
        Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ))⁻¹ *
      ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ)

/-- `Matrix.of` unfolding of `matrixSymTensorPowerReal`. -/
theorem matrixSymTensorPowerReal_def (A : Matrix α α ℝ) (k : ℕ) :
    matrixSymTensorPowerReal A k = Matrix.of fun i j ↦
      (Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
          Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ) := by rfl

/-- Entrywise formula for `matrixSymTensorPowerReal`. -/
@[simp, grind =] theorem matrixSymTensorPowerReal_apply (A : Matrix α α ℝ) (k : ℕ) (i j : Sym α k) :
    matrixSymTensorPowerReal A k i j =
      (Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
          Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ))⁻¹ *
        ∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ) := by rfl

/-- Compatibility of `matrixSymTensorPower` and `matrixSymTensorPowerReal` along $\mathbb{R} \to
\mathbb{C}$. -/
@[simp] theorem matrixSymTensorPower_map_ofReal (A : Matrix α α ℝ) (k : ℕ) :
    matrixSymTensorPower (A.map Complex.ofReal) k =
      (matrixSymTensorPowerReal A k).map Complex.ofReal := by
  ext i j; simp [matrixSymTensorPower_apply, matrixSymTensorPowerReal_apply]

end MatrixSymTensorPower

section SymPowerMonomial

variable {α : Type*} {R : Type} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- Unnormalized monomial-basis matrix of `SymmetricPower.map Aᵀ.mulVecLin` in
`(Pi.basisFun R α).symmetricPower k`. -/
noncomputable def matrixSymPowerMonomial (A : Matrix α α R) (k : ℕ) :
    Matrix (Sym α k) (Sym α k) R :=
  (LinearMap.toMatrix ((Pi.basisFun R α).symmetricPower k) ((Pi.basisFun R α).symmetricPower k)
    (SymmetricPower.map (ι := Fin k) Aᵀ.mulVecLin))ᵀ

/-- Definitional characterization of `matrixSymPowerMonomial`. -/
theorem matrixSymPowerMonomial_def (A : Matrix α α R) (k : ℕ) :
    matrixSymPowerMonomial A k =
      (LinearMap.toMatrix ((Pi.basisFun R α).symmetricPower k) ((Pi.basisFun R α).symmetricPower k)
        (SymmetricPower.map (ι := Fin k) Aᵀ.mulVecLin))ᵀ := by rfl

/-- For $p_0 \in \mathrm{Orb}(\mathbf{i})$, `matrixSymPowerMonomial A k i j` sums
$\prod_{\ell=1}^k A_{p_0(\ell), q(\ell)}$ over $q \in \mathrm{Orb}(\mathbf{j})$. -/
theorem matrixSymPowerMonomial_apply_of_mem_orbitFinset (A : Matrix α α R) (k : ℕ)
    {i : Sym α k} {p₀ : Fin k → α} (hp₀ : p₀ ∈ orbitFinset i) (j : Sym α k) :
    matrixSymPowerMonomial A k i j = ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p₀ ℓ) (q ℓ) := by
  obtain rfl := mem_orbitFinset.mp hp₀
  rw [matrixSymPowerMonomial_def, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn, SymmetricPower.map_tprod,
    Module.Basis.symmetricPower_repr_tprod_apply,
    finsum_cond_eq_sum_of_cond_iff _ (t := orbitFinset j) (fun {_} _ ↦ by simp)]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun ℓ _ ↦ by
    simp [Pi.basisFun_apply, Pi.basisFun_repr]

/-- Double-orbit sum equals $\binom{k}{\mathbf{m}(\mathbf{i})}$ times `matrixSymPowerMonomial`. -/
theorem sum_orbitFinset_prod_eq_multinomial_mul_symPowerMonomial (A : Matrix α α R) (k : ℕ)
    (i j : Sym α k) :
    (∑ p ∈ orbitFinset i, ∑ q ∈ orbitFinset j, ∏ ℓ : Fin k, A (p ℓ) (q ℓ)) =
      (Nat.multinomial Finset.univ (multiplicityVec i) : R) * matrixSymPowerMonomial A k i j := by
  rw [Finset.sum_congr rfl fun p hp ↦
      (matrixSymPowerMonomial_apply_of_mem_orbitFinset A k hp j).symm,
    Finset.sum_const, nsmul_eq_mul, card_orbitFinset_eq_multinomial]

/-- Monomial-basis symmetric power of the identity matrix is the identity matrix. -/
@[simp] theorem matrixSymPowerMonomial_one (k : ℕ) :
    matrixSymPowerMonomial (1 : Matrix α α R) k = 1 := by
  rw [matrixSymPowerMonomial_def, Matrix.transpose_one, Matrix.mulVecLin_one, SymmetricPower.map_id,
    LinearMap.toMatrix_id, Matrix.transpose_one]

/-- Multiplicativity of `matrixSymPowerMonomial`. -/
@[simp] theorem matrixSymPowerMonomial_mul (A B : Matrix α α R) (k : ℕ) :
    matrixSymPowerMonomial (A * B) k =
      matrixSymPowerMonomial A k * matrixSymPowerMonomial B k := by
  rw [matrixSymPowerMonomial_def, Matrix.transpose_mul, Matrix.mulVecLin_mul,
    SymmetricPower.map_comp,
    LinearMap.toMatrix_comp ((Pi.basisFun R α).symmetricPower k)
      ((Pi.basisFun R α).symmetricPower k) ((Pi.basisFun R α).symmetricPower k),
    Matrix.transpose_mul, ← matrixSymPowerMonomial_def, ← matrixSymPowerMonomial_def]

/-- Trace of `matrixSymPowerMonomial` equals module trace of `SymmetricPower.map Aᵀ.mulVecLin`. -/
theorem trace_matrixSymPowerMonomial_eq_linearMap_trace (A : Matrix α α R) (k : ℕ) :
    Matrix.trace (matrixSymPowerMonomial A k) =
      LinearMap.trace R (Sym[R]^k (α → R)) (SymmetricPower.map (ι := Fin k) Aᵀ.mulVecLin) := by
  rw [matrixSymPowerMonomial_def, Matrix.trace_transpose,
    LinearMap.trace_eq_matrix_trace R ((Pi.basisFun R α).symmetricPower k)]

end SymPowerMonomial

section SymScaleConjugation

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def symScaleEntry {k : ℕ} (i : Sym α k) : ℂ :=
  (Real.sqrt (Nat.multinomial Finset.univ (multiplicityVec i) : ℝ) : ℂ)
private theorem symScaleEntry_ne_zero {k : ℕ} (i : Sym α k) : symScaleEntry i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr <| Real.sqrt_ne_zero'.mpr <|
    Nat.cast_pos.mpr (multinomial_multiplicityVec_pos i)

variable (α) in
/-- Invertible diagonal matrix unit on `Sym α k` over $\mathbb{C}$ with diagonal entries
$\sqrt{\binom{k}{\mathbf{m}(\mathbf{i})}}$, conjugating $A^{\odot k}$ to
`matrixSymPowerMonomial A k`. -/
noncomputable def matrixSymScaleDiag (k : ℕ) : (Matrix (Sym α k) (Sym α k) ℂ)ˣ where
  val := Matrix.diagonal fun i : Sym α k ↦ symScaleEntry i
  inv := Matrix.diagonal fun i : Sym α k ↦ (symScaleEntry i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply_eq] using mul_inv_cancel₀ (symScaleEntry_ne_zero i)
    · simp [hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply_eq] using inv_mul_cancel₀ (symScaleEntry_ne_zero i)
    · simp [hij]

/-- Underlying diagonal matrix of `matrixSymScaleDiag`. -/
@[simp] theorem val_matrixSymScaleDiag (k : ℕ) :
    (matrixSymScaleDiag α k).val = Matrix.diagonal fun i : Sym α k ↦
      (Real.sqrt (Nat.multinomial Finset.univ (multiplicityVec i) : ℝ) : ℂ) := by rfl

/-- Underlying inverse diagonal matrix of `matrixSymScaleDiag`. -/
theorem val_inv_matrixSymScaleDiag (k : ℕ) :
    (matrixSymScaleDiag α k)⁻¹.val = Matrix.diagonal fun i : Sym α k ↦
      ((Real.sqrt (Nat.multinomial Finset.univ (multiplicityVec i) : ℝ) : ℂ))⁻¹ := by rfl

/-- Expressing $A^{\odot k}$ as the diagonal conjugation of `matrixSymPowerMonomial A k`. -/
theorem matrixSymTensorPower_eq_conj_symPowerMonomial (A : Matrix α α ℂ) (k : ℕ) :
    matrixSymTensorPower A k =
      (matrixSymScaleDiag α k).val * matrixSymPowerMonomial A k *
        (matrixSymScaleDiag α k)⁻¹.val := by
  ext i j
  rw [matrixSymTensorPower_apply, sum_orbitFinset_prod_eq_multinomial_mul_symPowerMonomial]
  simp only [val_matrixSymScaleDiag, val_inv_matrixSymScaleDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  set mi : ℝ := (Nat.multinomial Finset.univ (multiplicityVec i) : ℝ)
  set mj : ℝ := (Nat.multinomial Finset.univ (multiplicityVec j) : ℝ)
  have hmi : 0 ≤ mi := Nat.cast_nonneg _
  have hne : (Real.sqrt mi : ℂ) ≠ 0 := symScaleEntry_ne_zero i
  rw [Nat.cast_mul, Real.sqrt_mul hmi, Complex.ofReal_mul, mul_inv,
    show ((Nat.multinomial Finset.univ (multiplicityVec i) : ℂ)) =
      (Real.sqrt mi : ℂ) * (Real.sqrt mi : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hmi, Complex.ofReal_natCast]]
  calc (Real.sqrt mi : ℂ)⁻¹ * (Real.sqrt mj : ℂ)⁻¹ *
        ((Real.sqrt mi : ℂ) * (Real.sqrt mi : ℂ) * matrixSymPowerMonomial A k i j) =
      ((Real.sqrt mi : ℂ)⁻¹ * (Real.sqrt mi : ℂ)) *
        ((Real.sqrt mi : ℂ) * matrixSymPowerMonomial A k i j * (Real.sqrt mj : ℂ)⁻¹) := by ring
    _ = (Real.sqrt mi : ℂ) * matrixSymPowerMonomial A k i j * (Real.sqrt mj : ℂ)⁻¹ := by
      rw [inv_mul_cancel₀ hne, one_mul]

/-- Diagonal scaling conjugation $D^{-1} A^{\odot k} D = \mathrm{matrixSymPowerMonomial}\,A\,k$. -/
theorem matrixSymScaleDiag_inv_mul_symTensorPower_mul (A : Matrix α α ℂ) (k : ℕ) :
    (matrixSymScaleDiag α k)⁻¹.val * matrixSymTensorPower A k * (matrixSymScaleDiag α k).val =
      matrixSymPowerMonomial A k := by
  have hmul : (matrixSymScaleDiag α k)⁻¹.val * (matrixSymScaleDiag α k).val = 1 :=
    Units.inv_mul (matrixSymScaleDiag α k)
  rw [matrixSymTensorPower_eq_conj_symPowerMonomial]
  simp only [← Matrix.mul_assoc, hmul, Matrix.one_mul]; rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Symmetric tensor power of the complex identity matrix is the identity matrix. -/
@[simp] theorem matrixSymTensorPower_one (k : ℕ) :
    matrixSymTensorPower (1 : Matrix α α ℂ) k = 1 := by
  rw [matrixSymTensorPower_eq_conj_symPowerMonomial, matrixSymPowerMonomial_one, Matrix.mul_one]
  exact Units.mul_inv (matrixSymScaleDiag α k)

/-- Multiplicativity $(AB)^{\odot k} = A^{\odot k} B^{\odot k}$ over $\mathbb{C}$. -/
@[simp] theorem matrixSymTensorPower_mul (A B : Matrix α α ℂ) (k : ℕ) :
    matrixSymTensorPower (A * B) k =
      matrixSymTensorPower A k * matrixSymTensorPower B k := by
  have hmul : (matrixSymScaleDiag α k)⁻¹.val * (matrixSymScaleDiag α k).val = 1 :=
    Units.inv_mul (matrixSymScaleDiag α k)
  rw [matrixSymTensorPower_eq_conj_symPowerMonomial (A * B), matrixSymPowerMonomial_mul,
    matrixSymTensorPower_eq_conj_symPowerMonomial A,
    matrixSymTensorPower_eq_conj_symPowerMonomial B]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((matrixSymScaleDiag α k)⁻¹.val) ((matrixSymScaleDiag α k).val), hmul,
    Matrix.one_mul]

/-- Diagonal entries of $A^{\odot k}$ coincide with those of `matrixSymPowerMonomial A k`. -/
theorem matrixSymTensorPower_diag_eq_symPowerMonomial (A : Matrix α α ℂ) (k : ℕ) (i : Sym α k) :
    matrixSymTensorPower A k i i = matrixSymPowerMonomial A k i i := by
  rw [matrixSymTensorPower_eq_conj_symPowerMonomial]
  simp only [val_matrixSymScaleDiag, val_inv_matrixSymScaleDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  have hne : ((Real.sqrt (Nat.multinomial Finset.univ (multiplicityVec i) : ℝ) : ℂ)) ≠ 0 :=
    symScaleEntry_ne_zero i
  rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]

/-- Trace of $A^{\odot k}$ equals trace of `matrixSymPowerMonomial A k`. -/
@[simp] theorem trace_matrixSymTensorPower (A : Matrix α α ℂ) (k : ℕ) :
    Matrix.trace (matrixSymTensorPower A k) = Matrix.trace (matrixSymPowerMonomial A k) := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, matrixSymTensorPower_diag_eq_symPowerMonomial]

end SymScaleConjugation

section GraphAdjMatrix

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Complex symmetric tensor power of `G.adjMatrix` agrees with the cast of the real one. -/
@[simp] theorem simpleGraphSymTensorPower_adjMatrix_complex (k : ℕ) :
    matrixSymTensorPower (G.adjMatrix ℂ) k =
      (matrixSymTensorPowerReal (G.adjMatrix ℝ) k).map Complex.ofReal := by
  have hadj : G.adjMatrix ℂ = (G.adjMatrix ℝ).map Complex.ofReal := by
    ext u v; by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [hadj, matrixSymTensorPower_map_ofReal]

/-- Entrywise adjacency-counting formula for `matrixSymTensorPowerReal (G.adjMatrix ℝ) k`. -/
theorem simpleGraphSymTensorPowerAdj_apply (k : ℕ) (i j : Sym α k) :
    matrixSymTensorPowerReal (G.adjMatrix ℝ) k i j =
      (Real.sqrt ((Nat.multinomial Finset.univ (multiplicityVec i) *
          Nat.multinomial Finset.univ (multiplicityVec j) : ℕ) : ℝ))⁻¹ *
        (((orbitFinset i ×ˢ orbitFinset j).filter
          fun pq ↦ ∀ ℓ : Fin k, G.Adj (pq.1 ℓ) (pq.2 ℓ)).card : ℝ) := by
  rw [matrixSymTensorPowerReal_apply]; congr 1; rw [← Finset.sum_product']
  have hprod : ∀ pq : (Fin k → α) × (Fin k → α),
      (∏ ℓ : Fin k, (G.adjMatrix ℝ) (pq.1 ℓ) (pq.2 ℓ)) =
        if ∀ ℓ : Fin k, G.Adj (pq.1 ℓ) (pq.2 ℓ) then (1 : ℝ) else 0 := fun pq ↦ by
    by_cases h : ∀ ℓ : Fin k, G.Adj (pq.1 ℓ) (pq.2 ℓ)
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun ℓ _ ↦ by simp [SimpleGraph.adjMatrix_apply, h ℓ]
    · rw [ite_eq_right h]; push Not at h; obtain ⟨ℓ, hℓ⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [SimpleGraph.adjMatrix_apply, hℓ])
  simp_rw [hprod, Finset.sum_boole]

/-- The real $k$-th symmetric tensor power of a simple graph's adjacency matrix is symmetric. -/
theorem isSymm_simpleGraphSymTensorPowerAdj (k : ℕ) :
    (matrixSymTensorPowerReal (G.adjMatrix ℝ) k).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, simpleGraphSymTensorPowerAdj_apply,
    simpleGraphSymTensorPowerAdj_apply, mul_comm (Nat.multinomial _ (multiplicityVec j))]
  congr 2
  refine Finset.card_bij (fun pq _ ↦ (pq.2, pq.1)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_
  · intro pq hpq; simp only [Finset.mem_filter, Finset.mem_product] at hpq ⊢
    exact ⟨⟨hpq.1.2, hpq.1.1⟩, fun ℓ ↦ (hpq.2 ℓ).symm⟩
  · intro pq hpq; simp only [Finset.mem_filter, Finset.mem_product] at hpq
    exact ⟨(pq.2, pq.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpq.1.2, hpq.1.1⟩, fun ℓ ↦ (hpq.2 ℓ).symm⟩, rfl⟩

end GraphAdjMatrix

section PermMatrixAndPower

variable {α β R : Type*}

/-- Entrywise Kronecker-delta formula $(A_\sigma)_{i, j} = [\sigma(i) = j]$ for `permMatrix`. -/
theorem permMatrix_apply [DecidableEq α] [Zero R] [One R] (σ : Equiv.Perm α) (i j : α) :
    (σ.permMatrix R) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- Left action of a permutation matrix on column vectors: $A_\sigma \mathbf{v} = \mathbf{v} \circ
\sigma$. -/
theorem permMatrix_mulVec [Fintype α] [DecidableEq α] [NonAssocSemiring R]
    (σ : Equiv.Perm α) (v : α → R) : σ.permMatrix R *ᵥ v = v ∘ σ := by
  ext i; rw [Matrix.mulVec, dotProduct]
  simp_rw [permMatrix_apply, ite_mul, one_mul, zero_mul]; simp

/-- Injectivity of $\sigma \mapsto A_\sigma$ over any carrier with $1 \ne 0$. -/
theorem permMatrix_injective [DecidableEq α] [Zero R] [One R] [NeZero (1 : R)] :
    Function.Injective (fun σ : Equiv.Perm α ↦ σ.permMatrix R) := by
  intro σ τ (h : σ.permMatrix R = τ.permMatrix R); ext i
  have hi : (σ.permMatrix R) i (τ i) = (τ.permMatrix R) i (τ i) := congrFun (congrFun h i) (τ i)
  rw [permMatrix_apply, permMatrix_apply, ite_eq_left rfl] at hi
  by_contra hne; rw [ite_eq_right hne] at hi; exact NeZero.ne (1 : R) hi.symm

/-- Reindexing $A_\sigma$ along $e : \alpha \simeq \beta$ yields `(e.permCongr σ).permMatrix R`. -/
theorem permMatrix_reindex [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    (σ.permMatrix R).reindex e e = (e.permCongr σ).permMatrix R := by
  ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply, permMatrix_apply, permMatrix_apply,
    Equiv.permCongr_apply]
  by_cases h : e (σ (e.symm i)) = j
  · rw [ite_eq_left (e.eq_symm_apply.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt e.eq_symm_apply.mp h), ite_eq_right h]

/-- Diagonal action $\sigma^{\odot k} \in \mathfrak{S}_{\mathrm{Sym}\,\alpha\,k}$ via
`Sym.equivCongr`. -/
def permSymTensorPower (σ : Equiv.Perm α) (k : ℕ) : Equiv.Perm (Sym α k) := Sym.equivCongr σ

/-- `Sym.equivCongr` unfolding of `permSymTensorPower`. -/
theorem permSymTensorPower_def (σ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPower σ k = Sym.equivCongr σ := by rfl

/-- Evaluation of $\sigma^{\odot k}$ on $s \in \mathrm{Sym}\,\alpha\,k$ via `Sym.map σ`. -/
@[simp, grind =] theorem permSymTensorPower_apply (σ : Equiv.Perm α) (k : ℕ) (s : Sym α k) :
    permSymTensorPower σ k s = Sym.map σ s := by rfl

/-- The symmetric tensor power of the identity permutation is the identity permutation. -/
@[simp] theorem permSymTensorPower_one (k : ℕ) :
    permSymTensorPower (1 : Equiv.Perm α) k = 1 := by ext s; simp

/-- Multiplicativity $(\sigma \tau)^{\odot k} = \sigma^{\odot k} \tau^{\odot k}$. -/
@[simp] theorem permSymTensorPower_mul (σ τ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPower (σ * τ) k = permSymTensorPower σ k * permSymTensorPower τ k := by
  ext s; simp [Equiv.Perm.mul_apply, Sym.map_map]

/-- Group homomorphism $\mathfrak{S}_\alpha \to \mathfrak{S}_{\mathrm{Sym}\,\alpha\,k}$ sending
$\sigma \mapsto \sigma^{\odot k}$. -/
def permSymTensorPowerHom (α : Type*) (k : ℕ) : Equiv.Perm α →* Equiv.Perm (Sym α k) :=
  ⟨⟨fun σ ↦ permSymTensorPower σ k, permSymTensorPower_one k⟩,
    fun σ τ ↦ permSymTensorPower_mul σ τ k⟩

/-- Function coercion of `permSymTensorPowerHom`. -/
theorem permSymTensorPowerHom_def (α : Type*) (k : ℕ) :
    (permSymTensorPowerHom α k : Equiv.Perm α → Equiv.Perm (Sym α k)) =
      fun σ ↦ permSymTensorPower σ k := by rfl

/-- Evaluation of `permSymTensorPowerHom` at $\sigma$. -/
@[simp, grind =] theorem permSymTensorPowerHom_apply (σ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPowerHom α k σ = permSymTensorPower σ k := by rfl

/-- Compatibility of $\sigma^{\odot k}$ with natural powers. -/
@[simp] theorem permSymTensorPower_pow (σ : Equiv.Perm α) (n k : ℕ) :
    permSymTensorPower (σ ^ n) k = (permSymTensorPower σ k) ^ n :=
  map_pow (permSymTensorPowerHom α k) σ n

/-- Compatibility of $\sigma^{\odot k}$ with integer powers. -/
@[simp] theorem permSymTensorPower_zpow (σ : Equiv.Perm α) (n : ℤ) (k : ℕ) :
    permSymTensorPower (σ ^ n) k = (permSymTensorPower σ k) ^ n :=
  map_zpow (permSymTensorPowerHom α k) σ n

/-- Compatibility of $\sigma^{\odot k}$ with group inversion. -/
@[simp] theorem permSymTensorPower_inv (σ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPower σ⁻¹ k = (permSymTensorPower σ k)⁻¹ :=
  map_inv (permSymTensorPowerHom α k) σ

/-- Conjugation equivariance $(g \sigma g^{-1})^{\odot k} = g^{\odot k} \sigma^{\odot k}
(g^{\odot k})^{-1}$. -/
theorem permSymTensorPower_conj (g σ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPower (g * σ * g⁻¹) k =
      permSymTensorPower g k * permSymTensorPower σ k * (permSymTensorPower g k)⁻¹ := by simp

/-- Conjugate permutations have conjugate symmetric tensor powers. -/
theorem permSymTensorPower_isConj {σ τ : Equiv.Perm α} (h : IsConj σ τ) (k : ℕ) :
    IsConj (permSymTensorPower σ k) (permSymTensorPower τ k) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨permSymTensorPower g k, (permSymTensorPower_conj g σ k).symm⟩

/-- Naturality of `permSymTensorPower` under carrier equivalences `e : α ≃ β`. -/
theorem permSymTensorPower_permCongr (e : α ≃ β) (σ : Equiv.Perm α) (k : ℕ) :
    permSymTensorPower (e.permCongr σ) k =
      (Sym.equivCongr e).permCongr (permSymTensorPower σ k) := by
  ext s; have hfn : (⇑(e.permCongr σ) : β → β) = fun x ↦ e (σ (e.symm x)) := funext fun _ ↦ rfl
  simp [Equiv.permCongr_apply, Sym.equivCongr_apply, Sym.equivCongr_symm_apply, Sym.map_map, hfn]

/-- Monomial-basis symmetric power of $A_\sigma$ equals $A_{\sigma^{\odot k}}$ over any commutative
semiring $R$. -/
@[simp] theorem symPowerMonomial_permMatrix [Fintype α] [DecidableEq α] {R : Type} [CommSemiring R]
    (σ : Equiv.Perm α) (k : ℕ) :
    matrixSymPowerMonomial (σ.permMatrix R) k = (permSymTensorPower σ k).permMatrix R := by
  ext i j; obtain ⟨p₀, hp₀⟩ := orbitFinset_nonempty i
  rw [matrixSymPowerMonomial_apply_of_mem_orbitFinset _ k hp₀ j, permMatrix_apply]
  have hterm : ∀ q : Fin k → α, (∏ ℓ : Fin k, (σ.permMatrix R) (p₀ ℓ) (q ℓ)) =
      if q = ⇑σ ∘ p₀ then (1 : R) else 0 := fun q ↦ by
    by_cases hq : q = ⇑σ ∘ p₀
    · rw [ite_eq_left hq]; refine Finset.prod_eq_one fun ℓ _ ↦ ?_
      rw [permMatrix_apply, ite_eq_left (show σ (p₀ ℓ) = q ℓ from (congrFun hq ℓ).symm)]
    · rw [ite_eq_right hq]; obtain ⟨ℓ, hℓ⟩ := Function.ne_iff.mp hq
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ)
        (by rw [permMatrix_apply, ite_eq_right (fun h ↦ hℓ h.symm)])
  simp_rw [hterm, Finset.sum_ite_eq']
  have hmem : ⇑σ ∘ p₀ ∈ orbitFinset j ↔ permSymTensorPower σ k i = j := by
    rw [mem_orbitFinset, ← Sym.map_ofFn, mem_orbitFinset.mp hp₀, permSymTensorPower_apply]
  by_cases hij : permSymTensorPower σ k i = j
  · rw [ite_eq_left (hmem.mpr hij), ite_eq_left hij]
  · rw [ite_eq_right (mt hmem.mp hij), ite_eq_right hij]

/-- Over $\mathbb{C}$, $(A_\sigma)^{\odot k} = A_{\sigma^{\odot k}}$. -/
@[simp, grind =] theorem symTensorPower_permMatrix_complex [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (k : ℕ) :
    matrixSymTensorPower (σ.permMatrix ℂ) k = (permSymTensorPower σ k).permMatrix ℂ := by
  ext i j; rw [matrixSymTensorPower_eq_conj_symPowerMonomial, symPowerMonomial_permMatrix]
  simp only [val_matrixSymScaleDiag, val_inv_matrixSymScaleDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul]; rw [permMatrix_apply]
  by_cases hij : permSymTensorPower σ k i = j
  · subst hij
    rw [ite_eq_left rfl, permSymTensorPower_apply, multinomial_multiplicityVec_map_perm, mul_one]
    exact mul_inv_cancel₀ <| Complex.ofReal_ne_zero.mpr <|
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (multinomial_multiplicityVec_pos i))
  · rw [ite_eq_right hij, mul_zero, zero_mul]

/-- Over $\mathbb{R}$, $(A_\sigma)^{\odot k} = A_{\sigma^{\odot k}}$. -/
@[simp, grind =] theorem symTensorPowerReal_permMatrix_real [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (k : ℕ) :
    matrixSymTensorPowerReal (σ.permMatrix ℝ) k = (permSymTensorPower σ k).permMatrix ℝ := by
  apply Matrix.map_injective (f := Complex.ofReal) Complex.ofReal_injective
  change (matrixSymTensorPowerReal (σ.permMatrix ℝ) k).map Complex.ofReal =
    ((permSymTensorPower σ k).permMatrix ℝ).map Complex.ofReal
  have h1 : (σ.permMatrix ℝ).map Complex.ofReal = σ.permMatrix ℂ := by
    ext u v; rw [Matrix.map_apply, permMatrix_apply, permMatrix_apply]
    by_cases h : σ u = v <;> simp [h]
  have h2 : ((permSymTensorPower σ k).permMatrix ℝ).map Complex.ofReal =
      (permSymTensorPower σ k).permMatrix ℂ := by
    ext u v; rw [Matrix.map_apply, permMatrix_apply, permMatrix_apply, permSymTensorPower_apply]
    by_cases h : Sym.map σ u = v <;> simp [h]
  rw [← matrixSymTensorPower_map_ofReal, h1, h2, symTensorPower_permMatrix_complex]

/-- Uniqueness characterization: $A_\tau = (A_\sigma)^{\odot k}$ over $\mathbb{C}$ iff
$\tau = \sigma^{\odot k}$. -/
theorem permMatrix_eq_symTensorPower_iff [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (k : ℕ) (τ : Equiv.Perm (Sym α k)) :
    τ.permMatrix ℂ = matrixSymTensorPower (σ.permMatrix ℂ) k ↔ τ = permSymTensorPower σ k := by
  rw [symTensorPower_permMatrix_complex]; exact permMatrix_injective.eq_iff

/-- Reindexing $(A_\sigma)^{\odot k}$ along `astaizaFinEquiv n k hn` yields a
$\binom{n+k-1}{k} \times \binom{n+k-1}{k}$ permutation matrix over $\mathbb{C}$. -/
theorem reindex_astaizaFinEquiv_symTensorPower_permMatrix {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (matrixSymTensorPower (σ.permMatrix ℂ) k).reindex (astaizaFinEquiv n k hn)
        (astaizaFinEquiv n k hn) =
      ((astaizaFinEquiv n k hn).permCongr (permSymTensorPower σ k)).permMatrix ℂ := by
  rw [symTensorPower_permMatrix_complex, permMatrix_reindex]

/-- For $1 \le k$, $\sigma \mapsto \sigma^{\odot k}$ is injective. -/
theorem permSymTensorPowerHom_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (permSymTensorPowerHom α k) := by
  intro σ τ h; ext a
  simpa only [permSymTensorPowerHom_apply, permSymTensorPower_apply, symMap_replicate,
    Sym.replicate_right_inj (by omega : k ≠ 0)] using DFunLike.congr_fun h (Sym.replicate k a)

/-- For any $\sigma \in \mathfrak{S}_\alpha$ and $1 \le k$, $\mathrm{ord}(\sigma^{\odot k}) =
\mathrm{ord}(\sigma)$. -/
@[simp] theorem orderOf_permSymTensorPower (σ : Equiv.Perm α) {k : ℕ} (hk : 1 ≤ k) :
    orderOf (permSymTensorPower σ k) = orderOf σ :=
  orderOf_injective (permSymTensorPowerHom α k) (permSymTensorPowerHom_injective hk) σ

/-- Order preservation on $\mathfrak{S}_{\binom{n+k-1}{k}}$ for $1 \le n$ and $1 \le k$. -/
theorem orderOf_astaizaFinEquiv_permSymTensorPower {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin n)) :
    orderOf ((astaizaFinEquiv n k hn).permCongr (permSymTensorPower σ k)) = orderOf σ := by
  rw [← orderOf_permSymTensorPower σ hk]
  exact orderOf_injective (Equiv.permCongrHom (astaizaFinEquiv n k hn)).toMonoidHom
    (Equiv.permCongrHom (astaizaFinEquiv n k hn)).injective (permSymTensorPower σ k)

end PermMatrixAndPower

section CycleCountsAndInitialCycle

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Number $C_s(\sigma)$ of cycles of length $s$ in the full cycle decomposition of $\sigma$. -/
def cycleCount (σ : Equiv.Perm α) (s : ℕ) : ℕ := σ.fullCycleType.count s

/-- `fullCycleType` unfolding of `cycleCount`. -/
theorem cycleCount_def (σ : Equiv.Perm α) (s : ℕ) :
    cycleCount σ s = σ.fullCycleType.count s := by rfl

/-- Number $\mathrm{Fix}(\sigma)$ of fixed points of $\sigma$. -/
def fixCount (σ : Equiv.Perm α) : ℕ := (Finset.univ.filter fun x ↦ σ x = x).card

/-- Filter-cardinality unfolding of `fixCount`. -/
theorem fixCount_def (σ : Equiv.Perm α) :
    fixCount σ = (Finset.univ.filter fun x ↦ σ x = x).card := by rfl

/-- Fixed points of $\sigma$ are the complement of `σ.support`. -/
theorem fixCount_eq_card_sub_support (σ : Equiv.Perm α) :
    fixCount σ = Fintype.card α - σ.support.card := by
  have hcompl : (Finset.univ.filter fun x : α ↦ σ x = x) = σ.supportᶜ := by
    ext x; simp [Equiv.Perm.mem_support]
  rw [fixCount_def, hcompl, Finset.card_compl]

/-- Every permutation has zero cycles of length $0$. -/
@[simp, grind =] theorem cycleCount_zero (σ : Equiv.Perm α) : cycleCount σ 0 = 0 :=
  Multiset.count_eq_zero.mpr fun h0 ↦ (Equiv.Perm.pos_of_mem_fullCycleType h0).ne' rfl

/-- Number $C_1(\sigma)$ of $1$-cycles equals $\mathrm{Fix}(\sigma)$. -/
@[simp, grind =] theorem cycleCount_one_eq_fixCount (σ : Equiv.Perm α) :
    cycleCount σ 1 = fixCount σ := by
  rw [cycleCount_def, Equiv.Perm.count_one_fullCycleType, fixCount_eq_card_sub_support]

/-- For $s \ne 1$, $C_s(\sigma)$ agrees with `σ.cycleType.count s`. -/
theorem cycleCount_of_ne_one (σ : Equiv.Perm α) {s : ℕ} (hs : s ≠ 1) :
    cycleCount σ s = σ.cycleType.count s := by
  rw [cycleCount_def, Equiv.Perm.count_fullCycleType_of_ne_one σ hs]

/-- The identity permutation fixes all $|\alpha|$ points. -/
@[simp, grind =] theorem fixCount_one : fixCount (1 : Equiv.Perm α) = Fintype.card α := by
  simp [fixCount_def]

/-- No cycle of $\sigma$ has length strictly exceeding $|\alpha|$. -/
theorem cycleCount_eq_zero_of_gt_card (σ : Equiv.Perm α) {s : ℕ} (hs : Fintype.card α < s) :
    cycleCount σ s = 0 := by
  rw [cycleCount_def, Multiset.count_eq_zero]; intro hmem
  have hle := Multiset.le_sum_of_mem hmem; rw [Equiv.Perm.sum_fullCycleType] at hle; omega

/-- Partition sum identity $\sum_{s=1}^{|\alpha|} s \cdot C_s(\sigma) = |\alpha|$. -/
theorem sum_mul_cycleCount (σ : Equiv.Perm α) :
    ∑ s ∈ Finset.Icc 1 (Fintype.card α), s * cycleCount σ s = Fintype.card α := by
  have hsub : σ.fullCycleType.toFinset ⊆ Finset.Icc 1 (Fintype.card α) := fun s hs ↦ by
    rw [Multiset.mem_toFinset] at hs
    exact Finset.mem_Icc.mpr ⟨Equiv.Perm.pos_of_mem_fullCycleType hs,
      by simpa [Equiv.Perm.sum_fullCycleType] using Multiset.le_sum_of_mem hs⟩
  calc ∑ s ∈ Finset.Icc 1 (Fintype.card α), s * cycleCount σ s
      = ∑ s ∈ σ.fullCycleType.toFinset, σ.fullCycleType.count s • s := by
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun s _ ↦ by rw [cycleCount_def, smul_eq_mul, mul_comm]
        · intro s _ hs; rw [Multiset.mem_toFinset] at hs
          rw [cycleCount_def, Multiset.count_eq_zero.mpr hs, mul_zero]
    _ = σ.fullCycleType.sum := (Finset.sum_multiset_count σ.fullCycleType).symm
    _ = Fintype.card α := Equiv.Perm.sum_fullCycleType σ

/-- Invariance of `cycleCount` under carrier relabelling `e.permCongr`. -/
@[simp, grind =] theorem cycleCount_permCongr (e : α ≃ β) (σ : Equiv.Perm α) (s : ℕ) :
    cycleCount (e.permCongr σ) s = cycleCount σ s := by
  rw [cycleCount_def, cycleCount_def, Equiv.Perm.fullCycleType_permCongr]

/-- Invariance of `fixCount` under carrier relabelling `e.permCongr`. -/
@[simp, grind =] theorem fixCount_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    fixCount (e.permCongr σ) = fixCount σ := by
  rw [← cycleCount_one_eq_fixCount, ← cycleCount_one_eq_fixCount, cycleCount_permCongr]

/-- Conjugation invariance of `cycleCount`. -/
@[simp, grind =] theorem cycleCount_conj (g σ : Equiv.Perm α) (s : ℕ) :
    cycleCount (g * σ * g⁻¹) s = cycleCount σ s := by
  rw [cycleCount_def, cycleCount_def, Equiv.Perm.fullCycleType_conj]

/-- Conjugation invariance of `fixCount`. -/
@[simp, grind =] theorem fixCount_conj (g σ : Equiv.Perm α) :
    fixCount (g * σ * g⁻¹) = fixCount σ := by
  rw [← cycleCount_one_eq_fixCount, ← cycleCount_one_eq_fixCount, cycleCount_conj]

/-- Conjugate permutations have equal cycle counts $C_s$ for every length $s$. -/
theorem cycleCount_eq_of_isConj {σ τ : Equiv.Perm α} (h : IsConj σ τ) (s : ℕ) :
    cycleCount σ s = cycleCount τ s := by
  rw [cycleCount_def, cycleCount_def, Equiv.Perm.fullCycleType_eq_of_isConj h]

/-- Conjugate permutations have equal numbers of fixed points. -/
theorem fixCount_eq_of_isConj {σ τ : Equiv.Perm α} (h : IsConj σ τ) :
    fixCount σ = fixCount τ := by
  rw [← cycleCount_one_eq_fixCount, ← cycleCount_one_eq_fixCount, cycleCount_eq_of_isConj h]

/-- Inversion invariance of `cycleCount`. -/
@[simp, grind =] theorem cycleCount_inv (σ : Equiv.Perm α) (s : ℕ) :
    cycleCount σ⁻¹ s = cycleCount σ s := by
  rw [cycleCount_def, cycleCount_def, Equiv.Perm.fullCycleType_inv]

/-- Inversion invariance of `fixCount`. -/
@[simp, grind =] theorem fixCount_inv (σ : Equiv.Perm α) : fixCount σ⁻¹ = fixCount σ := by
  rw [← cycleCount_one_eq_fixCount, ← cycleCount_one_eq_fixCount, cycleCount_inv]

/-- The trace of a permutation matrix $A_\sigma$ equals the cast of $\mathrm{Fix}(\sigma)$. -/
theorem trace_permMatrix_eq_fixCount {R : Type*} [AddCommMonoidWithOne R] (σ : Equiv.Perm α) :
    Matrix.trace (σ.permMatrix R) = fixCount σ := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, permMatrix_apply]; simp [fixCount_def]

/-- Transporting $\sigma$ along `Sym.oneEquiv` gives `permSymTensorPower σ 1`. -/
theorem oneEquiv_permCongr_eq_permSymTensorPower_one {γ : Type*} (σ : Equiv.Perm γ) :
    (Sym.oneEquiv (α := γ)).permCongr σ = permSymTensorPower σ 1 := by
  ext s; obtain ⟨a, rfl⟩ := Sym.oneEquiv.surjective s
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, permSymTensorPower_apply, symMap_oneEquiv]

/-- Transporting $\sigma^{\odot 1}$ along `Sym.oneEquiv.symm` recovers $\sigma$. -/
@[simp] theorem oneEquiv_symm_permCongr_permSymTensorPower_one {γ : Type*} (σ : Equiv.Perm γ) :
    (Sym.oneEquiv (α := γ)).symm.permCongr (permSymTensorPower σ 1) = σ := by
  ext a; rw [Equiv.permCongr_apply, Equiv.symm_symm, permSymTensorPower_apply, symMap_oneEquiv,
    Equiv.symm_apply_apply]

/-- Full cycle type of $\sigma^{\odot 1}$ equals that of $\sigma$. -/
@[simp] theorem fullCycleType_permSymTensorPower_one (σ : Equiv.Perm α) :
    (permSymTensorPower σ 1).fullCycleType = σ.fullCycleType := by
  rw [← oneEquiv_permCongr_eq_permSymTensorPower_one, Equiv.Perm.fullCycleType_permCongr]

/-- Cycle counts of $\sigma^{\odot 1}$ agree with those of $\sigma$. -/
@[simp, grind =] theorem cycleCount_permSymTensorPower_one (σ : Equiv.Perm α) (s : ℕ) :
    cycleCount (permSymTensorPower σ 1) s = cycleCount σ s := by
  rw [cycleCount_def, cycleCount_def, fullCycleType_permSymTensorPower_one]

/-- Fixed-point count of $\sigma^{\odot 1}$ agrees with $\mathrm{Fix}(\sigma)$. -/
@[simp, grind =] theorem fixCount_permSymTensorPower_one (σ : Equiv.Perm α) :
    fixCount (permSymTensorPower σ 1) = fixCount σ := by
  rw [← cycleCount_one_eq_fixCount, ← cycleCount_one_eq_fixCount,
    cycleCount_permSymTensorPower_one]

/-- Canonical initial $\ell$-cycle $(0\,1\,\dots\,\ell-1)$ in $\mathfrak{S}_n$, extending
`finRotate ℓ` along `Fin.castLEOrderEmb hℓ`. -/
def initialCycle (n ℓ : ℕ) (hℓ : ℓ ≤ n) : Equiv.Perm (Fin n) :=
  (finRotate ℓ).extendDomain (Fin.castLEOrderEmb hℓ).toEmbedding.toEquivRange

/-- `extendDomain` unfolding of `initialCycle`. -/
theorem initialCycle_def (n ℓ : ℕ) (hℓ : ℓ ≤ n) :
    initialCycle n ℓ hℓ =
      (finRotate ℓ).extendDomain (Fin.castLEOrderEmb hℓ).toEmbedding.toEquivRange := by rfl

/-- Action of `initialCycle` on $i < \ell$: shifts cyclically via `finRotate ℓ`. -/
theorem initialCycle_apply_lt {n ℓ : ℕ} (hℓ : ℓ ≤ n) {i : Fin n} (hi : i.val < ℓ) :
    initialCycle n ℓ hℓ i = Fin.castLE hℓ (finRotate ℓ ⟨i.val, hi⟩) := by
  let emb := (Fin.castLEOrderEmb hℓ).toEmbedding
  have hi_mem : i ∈ Set.range emb := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have hsymm : emb.toEquivRange.symm ⟨i, hi_mem⟩ = ⟨i.val, hi⟩ :=
    emb.toEquivRange.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext (Fin.ext rfl))
  rw [initialCycle_def, Equiv.Perm.extendDomain_apply_subtype _ _ hi_mem, hsymm]; rfl

/-- Underlying natural-number formula for `initialCycle` on $i < \ell$. -/
theorem val_initialCycle_apply_lt {n ℓ : ℕ} (hℓ : ℓ ≤ n) {i : Fin n} (hi : i.val < ℓ) :
    (initialCycle n ℓ hℓ i).val = if i.val + 1 = ℓ then 0 else i.val + 1 := by
  rcases ℓ with _ | ℓ'
  · omega
  · rw [initialCycle_apply_lt hℓ hi, Fin.val_castLE, coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]; split_ifs <;> omega

/-- Action of `initialCycle` on $\ell \le i$: fixes elements outside the first $\ell$. -/
theorem initialCycle_apply_ge {n ℓ : ℕ} (hℓ : ℓ ≤ n) {i : Fin n} (hi : ℓ ≤ i.val) :
    initialCycle n ℓ hℓ i = i := by
  rw [initialCycle_def, Equiv.Perm.extendDomain_apply_not_subtype]
  rintro ⟨j, hj⟩; have hjv : j.val = i.val := by simpa using congrArg Fin.val hj
  have := j.isLt; omega

/-- For $1 < \ell \le n$, `initialCycle n ℓ hℓ` is a single cycle. -/
theorem isCycle_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) :
    (initialCycle n ℓ hℓ).IsCycle := (isCycle_finRotate_of_le hℓ1).extendDomain _

/-- Support cardinality of `initialCycle n ℓ hℓ` for $1 < \ell \le n$ equals $\ell$. -/
@[simp] theorem card_support_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) :
    (initialCycle n ℓ hℓ).support.card = ℓ := by
  rw [initialCycle_def, Equiv.Perm.card_support_extend_domain, support_finRotate_of_le hℓ1,
    Finset.card_univ, Fintype.card_fin]

/-- Nontrivial cycle type of `initialCycle n ℓ hℓ` for $1 < \ell \le n$ is $\{\ell\}$. -/
@[simp] theorem cycleType_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) :
    (initialCycle n ℓ hℓ).cycleType = {ℓ} := by
  rw [initialCycle_def, Equiv.Perm.cycleType_extendDomain, cycleType_finRotate_of_le hℓ1]

/-- Full cycle type of `initialCycle n ℓ hℓ` for $1 < \ell \le n$. -/
theorem fullCycleType_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) :
    (initialCycle n ℓ hℓ).fullCycleType = ℓ ::ₘ Multiset.replicate (n - ℓ) 1 := by
  rw [Equiv.Perm.fullCycleType_def,
    Equiv.Perm.parts_partition_of_isCycle (isCycle_initialCycle hℓ hℓ1),
    card_support_initialCycle hℓ hℓ1, Fintype.card_fin]

/-- Fixed-point count of `initialCycle n ℓ hℓ` for $1 < \ell \le n$ equals $n - \ell$. -/
@[simp] theorem fixCount_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) :
    fixCount (initialCycle n ℓ hℓ) = n - ℓ := by
  rw [fixCount_eq_card_sub_support, card_support_initialCycle hℓ hℓ1, Fintype.card_fin]

/-- Cycle counts of `initialCycle n ℓ hℓ` for $1 < \ell \le n$. -/
theorem cycleCount_initialCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) (hℓ1 : 1 < ℓ) (s : ℕ) :
    cycleCount (initialCycle n ℓ hℓ) s =
      if s = ℓ then 1 else if s = 1 then n - ℓ else 0 := by
  rw [cycleCount_def, fullCycleType_initialCycle hℓ hℓ1, Multiset.count_cons,
    Multiset.count_replicate]
  by_cases hsℓ : s = ℓ
  · subst hsℓ; have hs1 : 1 ≠ s := by omega
    simp [hs1]
  · by_cases hs1 : s = 1
    · subst hs1; simp [hsℓ]
    · simp [hsℓ, hs1, eq_comm]

/-- Every $\ell$-cycle $\sigma \in \mathfrak{S}_n$ is conjugate to `initialCycle n ℓ hℓ`. -/
theorem isConj_initialCycle_of_isCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ.IsCycle) (hcard : σ.support.card = ℓ) :
    IsConj σ (initialCycle n ℓ hℓ) := by
  have hℓ1 : 1 < ℓ := by have := Equiv.Perm.IsCycle.two_le_card_support hσ; omega
  rw [Equiv.Perm.isConj_iff_cycleType_eq, hσ.cycleType, hcard, cycleType_initialCycle hℓ hℓ1]

/-- For any $\ell$-cycle $\sigma \in \mathfrak{S}_n$, $C_s(\sigma^{\odot k})$ equals that of
`permSymTensorPower (initialCycle n ℓ hℓ) k`. -/
theorem cycleCount_permSymTensorPower_eq_initialCycle_of_isCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.IsCycle) (hcard : σ.support.card = ℓ) (k s : ℕ) :
    cycleCount (permSymTensorPower σ k) s =
      cycleCount (permSymTensorPower (initialCycle n ℓ hℓ) k) s :=
  cycleCount_eq_of_isConj
    (permSymTensorPower_isConj (isConj_initialCycle_of_isCycle hℓ hσ hcard) k) s

/-- For any $\ell$-cycle $\sigma \in \mathfrak{S}_n$, $\mathrm{Fix}(\sigma^{\odot k})$ equals that
of `permSymTensorPower (initialCycle n ℓ hℓ) k`. -/
theorem fixCount_permSymTensorPower_eq_initialCycle_of_isCycle {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.IsCycle) (hcard : σ.support.card = ℓ) (k : ℕ) :
    fixCount (permSymTensorPower σ k) =
      fixCount (permSymTensorPower (initialCycle n ℓ hℓ) k) :=
  fixCount_eq_of_isConj (permSymTensorPower_isConj (isConj_initialCycle_of_isCycle hℓ hσ hcard) k)

end CycleCountsAndInitialCycle

section Benchmarks

/-- Specialization of `astaizaFinEquiv 3 2` with codomain cast to `Fin 6`. -/
def astaizaFinThreeTwoEquiv : Sym (Fin 3) 2 ≃ Fin 6 :=
  (astaizaFinEquiv 3 2 (by decide)).trans (finCongr (by decide))

private def c32Tuple : Fin 6 → Fin 2 → Fin 3 :=
  ![![0, 0], ![1, 1], ![2, 2], ![0, 1], ![0, 2], ![1, 2]]
private theorem monotone_c32Tuple (i : Fin 6) : Monotone (c32Tuple i) := by
  fin_cases i <;> intro a b hab <;> fin_cases a <;> fin_cases b <;> revert hab <;> decide
private theorem distinctCount_ofFn_c32Tuple :
    (fun i : Fin 6 ↦ distinctCount (Sym.ofFn (c32Tuple i))) = ![1, 1, 1, 2, 2, 2] := by
  ext i; rw [distinctCount_def, Sym.coe_ofFn]; fin_cases i <;> decide

private theorem astaizaFinThreeTwoEquiv_ofFn_c32Tuple (i : Fin 6) :
    astaizaFinThreeTwoEquiv (Sym.ofFn (c32Tuple i)) = i := by
  let g : Fin 6 → Fin 6 := fun j ↦ astaizaFinThreeTwoEquiv (Sym.ofFn (c32Tuple j))
  have hg : StrictMono g := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    change (astaizaFinEquiv 3 2 (by decide) (Sym.ofFn (c32Tuple j.castSucc))).val <
      (astaizaFinEquiv 3 2 (by decide) (Sym.ofFn (c32Tuple j.succ))).val
    rw [← Fin.lt_def, astaizaFinEquiv_lt_iff,
      monotoneTupleEquiv_ofFn_of_monotone (monotone_c32Tuple j.castSucc),
      monotoneTupleEquiv_ofFn_of_monotone (monotone_c32Tuple j.succ),
      congrFun distinctCount_ofFn_c32Tuple j.castSucc, congrFun distinctCount_ofFn_c32Tuple j.succ]
    fin_cases j
    · exact Or.inr ⟨rfl, 0, fun r hr ↦ (Fin.not_lt_zero r hr).elim, by decide⟩
    · exact Or.inr ⟨rfl, 0, fun r hr ↦ (Fin.not_lt_zero r hr).elim, by decide⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨rfl, 1, fun r hr ↦ by fin_cases r <;> revert hr <;> decide, by decide⟩
    · exact Or.inr ⟨rfl, 0, fun r hr ↦ (Fin.not_lt_zero r hr).elim, by decide⟩
  have hid : g = id :=
    (Finset.orderEmbOfFin_unique (Finset.card_fin 6) (fun _ ↦ Finset.mem_univ _) hg).trans
      (Finset.orderEmbOfFin_unique (Finset.card_fin 6) (fun _ ↦ Finset.mem_univ _)
        strictMono_id).symm
  exact congrFun hid i

private theorem astaizaFinThreeTwoEquiv_symm_eq (i : Fin 6) :
    astaizaFinThreeTwoEquiv.symm i = Sym.ofFn (c32Tuple i) :=
  astaizaFinThreeTwoEquiv.injective <|
    (astaizaFinThreeTwoEquiv.apply_symm_apply i).trans
      (astaizaFinThreeTwoEquiv_ofFn_c32Tuple i).symm

/-- Explicit enumeration of $\mathcal{C}_{3,2}$ under `astaizaFinEquiv 3 2`: indices
$0, 1, 2, 3, 4, 5$ correspond to $00, 11, 22, 01, 02, 12$. -/
theorem astaizaFinEquiv_three_two_tuples :
    (fun i : Fin 6 ↦ (monotoneTupleEquiv 3 2 (astaizaFinThreeTwoEquiv.symm i)).val) =
      ![![0, 0], ![1, 1], ![2, 2], ![0, 1], ![0, 2], ![1, 2]] := by
  ext i j; rw [astaizaFinThreeTwoEquiv_symm_eq i,
    monotoneTupleEquiv_ofFn_of_monotone (monotone_c32Tuple i)]; rfl

private theorem astaiza_act_three_two_eq (σ : Equiv.Perm (Fin 3)) (v : Fin 6 → Fin 6)
    (h : ∀ i : Fin 6, (⇑σ ∘ c32Tuple i) = c32Tuple (v i) ∨
      (⇑σ ∘ c32Tuple i) ∘ Equiv.swap 0 1 = c32Tuple (v i)) :
    ⇑(astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)) = v := by
  ext i; rw [Equiv.permCongr_apply, astaizaFinThreeTwoEquiv_symm_eq,
    permSymTensorPower_apply, Sym.map_ofFn]
  rcases h i with h1 | h2
  · rw [h1, astaizaFinThreeTwoEquiv_ofFn_c32Tuple]
  · rw [← Sym.ofFn_comp_perm (Equiv.swap 0 1) (⇑σ ∘ c32Tuple i), h2,
      astaizaFinThreeTwoEquiv_ofFn_c32Tuple]

private theorem fixCount_add_prime_mul_cycleCount_fin6 {σ : Equiv.Perm (Fin 6)} {p : ℕ}
    (hp : Nat.Prime p) (hp6 : p ≤ 6) (hpow : σ ^ p = 1) :
    fixCount σ + p * cycleCount σ p = 6 := by
  have honly : ∀ s ∈ σ.fullCycleType, s = 1 ∨ s = p := fun s hs ↦ by
    rw [Equiv.Perm.fullCycleType_def] at hs
    exact (Nat.dvd_prime hp).mp
      ((Equiv.Perm.dvd_of_mem_parts_partition hs).trans (orderOf_dvd_of_pow_eq_one hpow))
  have hzero : ∀ s, s ≠ 1 → s ≠ p → cycleCount σ s = 0 := fun s h1 hp' ↦
    Multiset.count_eq_zero.mpr fun hs ↦ (honly s hs).elim h1 hp'
  have hsum := sum_mul_cycleCount σ; rw [Fintype.card_fin] at hsum
  have hpair : ({1, p} : Finset ℕ) ⊆ Finset.Icc 1 6 := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, by omega⟩
  rw [← Finset.sum_subset hpair] at hsum
  · rwa [Finset.sum_pair hp.one_lt.ne, one_mul, cycleCount_one_eq_fixCount] at hsum
  · intro s _ hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [hzero s hs.1 hs.2, mul_zero]

private theorem swap_row_spec {σ : Equiv.Perm (Fin 3)} {τ : Equiv.Perm (Fin 6)} {v : Fin 6 → Fin 6}
    (hact : ⇑(astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)) = v) (hv : v = ⇑τ)
    (hfix : fixCount τ = 2) (hpow : τ ^ 2 = 1) :
    let act := astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)
    act = τ ∧ cycleCount act 1 = 2 ∧ cycleCount act 2 = 2 := by
  have heq : astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2) = τ :=
    DFunLike.coe_injective (hact.trans hv)
  have hc := fixCount_add_prime_mul_cycleCount_fin6 Nat.prime_two (by decide) hpow
  exact ⟨heq, by rw [heq, cycleCount_one_eq_fixCount, hfix], by rw [heq]; omega⟩

private theorem rot_row_spec {σ : Equiv.Perm (Fin 3)} {v : Fin 6 → Fin 6}
    (hact : ⇑(astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)) = v)
    (hfix : (Finset.univ.filter fun x : Fin 6 ↦ v x = x).card = 0) (hpow3 : σ ^ 3 = 1) :
    let act := astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)
    ⇑act = v ∧ cycleCount act 3 = 2 ∧ fixCount act = 0 := by
  intro act
  have hf : fixCount act = 0 := by
    rw [fixCount_def]
    simpa only [show ∀ x, act x = v x from congrFun hact] using hfix
  have hp : act ^ 3 = 1 := by
    dsimp only [act]; rw [← Equiv.permCongrHom_coe, ← map_pow, ← permSymTensorPower_pow,
      hpow3, permSymTensorPower_one, map_one]
  have hc := fixCount_add_prime_mul_cycleCount_fin6 Nat.prime_three (by decide) hp
  exact ⟨hact, by omega, hf⟩

/-- Benchmark verification of $(3\,1\,2)^{\odot 2} = 3\,1\,2\,5\,6\,4$ (`![2, 0, 1, 4, 5, 3]`). -/
theorem astaiza_permSymTensorPower_two_finRotate_three_inv :
    (⇑(astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower (finRotate 3)⁻¹ 2)) :
      Fin 6 → Fin 6) = ![2, 0, 1, 4, 5, 3] :=
  astaiza_act_three_two_eq (finRotate 3)⁻¹ _ (by decide)

/-- Complete verification of all six symmetric $2$-powers $\sigma^{\odot 2}$ and their cycle counts
for $\sigma \in \mathfrak{S}_3$ in Astaiza coordinates (`Fin 6`). -/
theorem table_permSymTensorPower_two_fin_three :
    let act (σ : Equiv.Perm (Fin 3)) :=
      astaizaFinThreeTwoEquiv.permCongr (permSymTensorPower σ 2)
    (⇑(act 1) = ![0, 1, 2, 3, 4, 5] ∧ fixCount (act 1) = 6) ∧
    (act (Equiv.swap 1 2) = Equiv.swap 1 2 * Equiv.swap 3 4 ∧
      cycleCount (act (Equiv.swap 1 2)) 1 = 2 ∧ cycleCount (act (Equiv.swap 1 2)) 2 = 2) ∧
    (act (Equiv.swap 0 1) = Equiv.swap 0 1 * Equiv.swap 4 5 ∧
      cycleCount (act (Equiv.swap 0 1)) 1 = 2 ∧ cycleCount (act (Equiv.swap 0 1)) 2 = 2) ∧
    (⇑(act (finRotate 3)) = ![1, 2, 0, 5, 3, 4] ∧
      cycleCount (act (finRotate 3)) 3 = 2 ∧ fixCount (act (finRotate 3)) = 0) ∧
    (⇑(act (finRotate 3)⁻¹) = ![2, 0, 1, 4, 5, 3] ∧
      cycleCount (act (finRotate 3)⁻¹) 3 = 2 ∧ fixCount (act (finRotate 3)⁻¹) = 0) ∧
    (act (Equiv.swap 0 2) = Equiv.swap 0 2 * Equiv.swap 3 5 ∧
      cycleCount (act (Equiv.swap 0 2)) 1 = 2 ∧ cycleCount (act (Equiv.swap 0 2)) 2 = 2) := by
  intro act
  exact ⟨⟨astaiza_act_three_two_eq 1 _ (by decide), by
      dsimp only [act]
      rw [permSymTensorPower_one, ← Equiv.permCongrHom_coe, map_one, fixCount_one,
        Fintype.card_fin]⟩,
    swap_row_spec (astaiza_act_three_two_eq (Equiv.swap 1 2) ![0, 2, 1, 4, 3, 5] (by decide))
      (by decide) (by rw [fixCount_def]; decide) (by decide),
    swap_row_spec (astaiza_act_three_two_eq (Equiv.swap 0 1) ![1, 0, 2, 3, 5, 4] (by decide))
      (by decide) (by rw [fixCount_def]; decide) (by decide),
    rot_row_spec (astaiza_act_three_two_eq (finRotate 3) _ (by decide)) (by decide) (by decide),
    rot_row_spec astaiza_permSymTensorPower_two_finRotate_three_inv (by decide) (by decide),
    swap_row_spec (astaiza_act_three_two_eq (Equiv.swap 0 2) ![2, 1, 0, 5, 4, 3] (by decide))
      (by decide) (by rw [fixCount_def]; decide) (by decide)⟩

end Benchmarks

end Papers.arxiv_2605_27214
