module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_08848.SurfaceEFIE
public import Papers.arxiv_2607_08848.PrimalBasis
public import Papers.arxiv_2607_08848.KnotRefinement

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sparse Matrix Factorization and Bézier Mesh Non-Alignment

Formalizes Section III.E (`\label{implement}`, sparse dual/primal factorizations Eqs. (39)–(41),
and Bézier mesh alignment vs. non-alignment) of Hofmann, Eibert, Andriulli, and
Adrian (`arXiv:2607.08848v1`).

## Main declarations

* **Sparse factorizations (Eqs. (39)–(41))**: `realToComplexMatrix`,
  `vectorPotentialMatrix_sparse_factorization`, `dualScalarPotentialMatrix_sparse_factorization`,
  `dualEfieMatrix_sparse_factorization`, `primalEfieMatrix_sparse_factorization`,
  `mixedGramMatrix_sparse_factorization`.
* **Lowest-order (`p_u = p_v = 1`) knot insertion**:
  `basis_p1_uniform_subdivision`, `currySchoenberg_p0_uniform_subdivision`,
  `primalKnotInsertionMatrixP1`, `primalBasis_p1_eq_sum_refinedBasis`,
  `primalBasisDiv_p1_eq_sum_refinedBasisDiv`, `paramDiv_primalBasis_p1_eq_sum_paramDiv`,
  `lowest_order_gram_factorization`.
* **Higher-order Bézier mesh non-alignment (`p ≥ 2`)**: `clippedRefinedKnot_piecewise_closed`,
  `primalUniformKnot_notMem_range_clippedRefinedKnot_of_even`,
  `bezier_mesh_nonalignment_two_five`.

## Source correspondence & errata

* `main.tex`, Section III.E. Source discrepancies: None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_08848

/-! ### 1. Sparse Matrix Factorization and Lowest-Order Knot Insertion (Eqs. (39)–(41)) -/

section SparseFactorization

/-- Entrywise lifting `Matrix ι κ ℝ → Matrix ι κ ℂ` via `Complex.ofReal`. -/
def realToComplexMatrix {ι κ : Type*} (B : Matrix ι κ ℝ) : Matrix ι κ ℂ := B.map Complex.ofReal
theorem realToComplexMatrix_def {ι κ : Type*} (B : Matrix ι κ ℝ) :
    realToComplexMatrix B = B.map Complex.ofReal := rfl
@[simp, grind =] theorem realToComplexMatrix_apply {ι κ : Type*} (B : Matrix ι κ ℝ) (i : ι)
    (j : κ) : realToComplexMatrix B i j = (B i j : ℂ) := rfl
@[simp, grind =] theorem transpose_realToComplexMatrix {ι κ : Type*} (B : Matrix ι κ ℝ) :
    (realToComplexMatrix B)ᵀ = realToComplexMatrix Bᵀ := rfl

/-- Inner and outer square integrability of the vector-potential kernel for basis `ghat`. -/
abbrev VecKernelIntegrable (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ιRef : Type*} (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ (a b : Fin nA) (p : ℝ × ℝ) (r s : ιRef), IntegrableOn (fun q : ℝ × ℝ ↦
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      ((dotProduct ((patches a).piolaMap (ghat r a) (ofPair p))
          ((patches b).piolaMap (ghat s b) (ofPair q)) *
        (patches b).areaDensity (ofPair q) * (patches a).areaDensity (ofPair p) : ℝ) : ℂ))
    unitSquare2D) ∧
  (∀ (a b : Fin nA) (r s : ιRef), IntegrableOn (fun p : ℝ × ℝ ↦ ∫ q in unitSquare2D,
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      ((dotProduct ((patches a).piolaMap (ghat r a) (ofPair p))
          ((patches b).piolaMap (ghat s b) (ofPair q)) *
        (patches b).areaDensity (ofPair q) * (patches a).areaDensity (ofPair p) : ℝ) : ℂ))
    unitSquare2D)

/-- Inner and outer square integrability of the scalar-potential kernel for basis `ghat`. -/
abbrev ScalarKernelIntegrable (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ιRef : Type*} (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ (a b : Fin nA) (p : ℝ × ℝ) (r s : ιRef), IntegrableOn (fun q : ℝ × ℝ ↦
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      ((paramDiv (ghat r a) (ofPair p) : ℂ) * (paramDiv (ghat s b) (ofPair q) : ℂ)))
    unitSquare2D) ∧
  (∀ (a b : Fin nA) (r s : ιRef), IntegrableOn (fun p : ℝ × ℝ ↦ ∫ q in unitSquare2D,
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      ((paramDiv (ghat r a) (ofPair p) : ℂ) * (paramDiv (ghat s b) (ofPair q) : ℂ)))
    unitSquare2D)

/-- Iterated interval integrability of the mixed Gram kernel for basis `ghat`. -/
abbrev GramKernelIntegrable {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ιRef : Type*} (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  (∀ (a : Fin nA) (u : ℝ) (r s : ιRef), IntervalIntegrable (fun v : ℝ ↦
    dotProduct (crossProduct ((patches a).unitNormal ![u, v])
        ((patches a).piolaMap (ghat r a) ![u, v]))
      ((patches a).piolaMap (ghat s a) ![u, v]) * (patches a).areaDensity ![u, v]) volume 0 1) ∧
  (∀ (a : Fin nA) (r s : ιRef), IntervalIntegrable (fun u : ℝ ↦ ∫ v in (0 : ℝ)..1,
    dotProduct (crossProduct ((patches a).unitNormal ![u, v])
        ((patches a).piolaMap (ghat r a) ![u, v]))
      ((patches a).piolaMap (ghat s a) ![u, v]) * (patches a).areaDensity ![u, v]) volume 0 1)

private lemma realMul_mul_realMulTranspose_apply {ι ιRef : Type*} [Fintype ιRef]
    (R B : Matrix ι ιRef ℝ) (M : Matrix ιRef ιRef ℂ) (m n : ι) :
    (realToComplexMatrix R * M * (realToComplexMatrix B)ᵀ) m n =
      ∑ r : ιRef, ∑ s : ιRef, (R m r : ℂ) * (M r s * (B n s : ℂ)) := by
  rw [Matrix.mul_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [realToComplexMatrix_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma piolaMap_finsetSum {ι : Type*} (s : Finset ι) (P : CurvilinearPatch)
    (w : ι → ℝ) (g : ι → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) :
    P.piolaMap (fun x ↦ ∑ r ∈ s, w r • g r x) uv = ∑ r ∈ s, w r • P.piolaMap (g r) uv := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) = 0 from rfl, P.piolaMap_zero]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfun : (fun x ↦ w a • g a x + ∑ r ∈ s, w r • g r x) =
        (w a • g a) + (fun x ↦ ∑ r ∈ s, w r • g r x) := rfl
    rw [hfun, P.piolaMap_add, P.piolaMap_smul, ih]

private lemma piolaMap_row_sum {ιRef : Type*} [Fintype ιRef] (P : CurvilinearPatch)
    (w : ιRef → ℝ) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (g : ιRef → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcomb : ∀ uv, f uv = ∑ r : ιRef, w r • g r uv) (uv : Fin 2 → ℝ) :
    P.piolaMap f uv = ∑ r : ιRef, w r • P.piolaMap (g r) uv := by
  rw [show f = fun x ↦ ∑ r : ιRef, w r • g r x from funext hcomb]
  exact piolaMap_finsetSum Finset.univ P w g uv

private lemma integrable_finsetSum' {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finsetSum' {ι : Type*} (s : Finset ι) (a b : ℝ)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [hfun]; exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finsetSum' {ι : Type*} (s : Finset ι) (a b : ℝ)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finsetSum' s a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_unitSquare2D_double_sum {ιRef : Type*} [Fintype ιRef]
    (c₁ c₂ : ιRef → ℂ) (F : ιRef → ιRef → (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hint_in : ∀ p r s, IntegrableOn (fun q ↦ F r s p q) unitSquare2D)
    (hint_out : ∀ r s, IntegrableOn (fun p ↦ ∫ q in unitSquare2D, F r s p q) unitSquare2D) :
    (∫ p in unitSquare2D, ∫ q in unitSquare2D,
      ∑ r : ιRef, ∑ s : ιRef, (c₁ r * c₂ s) * F r s p q) =
      ∑ r : ιRef, ∑ s : ιRef,
        c₁ r * ((∫ p in unitSquare2D, ∫ q in unitSquare2D, F r s p q) * c₂ s) := by
  have hinner (p : ℝ × ℝ) : (∫ q in unitSquare2D,
      ∑ r : ιRef, ∑ s : ιRef, (c₁ r * c₂ s) * F r s p q) =
      ∑ r : ιRef, ∑ s : ιRef, c₁ r * ((∫ q in unitSquare2D, F r s p q) * c₂ s) := by
    rw [integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum' Finset.univ fun s _ ↦ (hint_in p r s).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun s _ ↦ (hint_in p r s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul]; ring
  simp_rw [hinner]
  rw [integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum' Finset.univ fun s _ ↦ ((hint_out r s).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun s _ ↦ ((hint_out r s).mul_const _).const_mul _]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_const_mul, integral_mul_const]

private lemma intervalIntegral_unit_double_sum {ιRef : Type*} [Fintype ιRef]
    (c₁ c₂ : ιRef → ℝ) (F : ιRef → ιRef → ℝ → ℝ → ℝ)
    (hint_in : ∀ u r s, IntervalIntegrable (fun v ↦ F r s u v) volume 0 1)
    (hint_out : ∀ r s, IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, F r s u v) volume 0 1) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∑ r : ιRef, ∑ s : ιRef, (c₁ r * c₂ s) * F r s u v) =
      ∑ r : ιRef, ∑ s : ιRef,
        c₁ r * ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, F r s u v) * c₂ s) := by
  have hinner (u : ℝ) :
      (∫ v in (0 : ℝ)..1, ∑ r : ιRef, ∑ s : ιRef, (c₁ r * c₂ s) * F r s u v) =
        ∑ r : ιRef, ∑ s : ιRef, c₁ r * ((∫ v in (0 : ℝ)..1, F r s u v) * c₂ s) := by
    rw [intervalIntegral_finsetSum' Finset.univ 0 1 fun r _ ↦
      intervalIntegrable_finsetSum' Finset.univ 0 1 fun s _ ↦ (hint_in u r s).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral_finsetSum' Finset.univ 0 1 fun s _ ↦ (hint_in u r s).const_mul _]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hinner]
  rw [intervalIntegral_finsetSum' Finset.univ 0 1 fun r _ ↦
    intervalIntegrable_finsetSum' Finset.univ 0 1 fun s _ ↦
      ((hint_out r s).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [intervalIntegral_finsetSum' Finset.univ 0 1 fun s _ ↦
    ((hint_out r s).mul_const _).const_mul _]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

private lemma sum_comm_univ {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) : (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

private lemma sparse_double_unitSquare2D_sum {nA : ℕ} {ιRef : Type*} [Fintype ιRef]
    (c₁ c₂ : ιRef → ℂ) (L : Fin nA → Fin nA → (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (R : Fin nA → Fin nA → ιRef → ιRef → (ℝ × ℝ) → (ℝ × ℝ) → ℂ)
    (hpt : ∀ a b p q, L a b p q = ∑ r : ιRef, ∑ s : ιRef, (c₁ r * c₂ s) * R a b r s p q)
    (hint_in : ∀ a b p r s, IntegrableOn (fun q ↦ R a b r s p q) unitSquare2D)
    (hint_out : ∀ a b r s, IntegrableOn (fun p ↦ ∫ q in unitSquare2D, R a b r s p q) unitSquare2D) :
    (∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D, L a b p q) =
      ∑ r : ιRef, ∑ s : ιRef, c₁ r *
        ((∑ a : Fin nA, ∑ b : Fin nA,
          ∫ p in unitSquare2D, ∫ q in unitSquare2D, R a b r s p q) * c₂ s) := by
  have hS : MeasurableSet unitSquare2D := measurableSet_Icc.prod measurableSet_Icc
  have hint_ab (a b : Fin nA) : (∫ p in unitSquare2D, ∫ q in unitSquare2D, L a b p q) =
      ∑ r : ιRef, ∑ s : ιRef,
        c₁ r * ((∫ p in unitSquare2D, ∫ q in unitSquare2D, R a b r s p q) * c₂ s) := by
    rw [setIntegral_congr_fun hS fun p _ ↦ setIntegral_congr_fun hS fun q _ ↦ hpt a b p q]
    exact integral_unitSquare2D_double_sum c₁ c₂ (R a b) (hint_in a b) (hint_out a b)
  simp_rw [hint_ab]
  have hswap1 (a : Fin nA) :
      (∑ b : Fin nA, ∑ r : ιRef, ∑ s : ιRef,
        c₁ r * ((∫ p in unitSquare2D, ∫ q in unitSquare2D, R a b r s p q) * c₂ s)) =
      ∑ r : ιRef, ∑ s : ιRef, ∑ b : Fin nA,
        c₁ r * ((∫ p in unitSquare2D, ∫ q in unitSquare2D, R a b r s p q) * c₂ s) := by
    rw [sum_comm_univ]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sum_comm_univ]
  simp_rw [hswap1]
  rw [sum_comm_univ]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sum_comm_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- **Sparse vector-potential factorization**:
$\mathbf{T}_{\mathrm{A}, \tilde k}(\tilde{\mathbf{f}}) = \mathbf{B}
\bar{\mathbf{T}}_{\mathrm{A}, \tilde k} \mathbf{B}^\mathrm{T}$ whenever
$\tilde{\mathbf{f}}_m = \sum_r B_{mr} \bar{\mathbf{f}}_r$. -/
theorem vectorPotentialMatrix_sparse_factorization (ktilde : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) {ι ιRef : Type*} [Fintype ιRef]
    (B : Matrix ι ιRef ℝ) (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcomb : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      ftildeHat m a uv = ∑ r : ιRef, B m r • ghat r a uv)
    (hintA : VecKernelIntegrable ktilde patches ghat) :
    vectorPotentialMatrix ktilde patches ftildeHat =
      realToComplexMatrix B * vectorPotentialMatrix ktilde patches ghat *
        (realToComplexMatrix B)ᵀ := by
  ext m n; rw [vectorPotentialMatrix_apply, realMul_mul_realMulTranspose_apply]
  simp only [vectorPotentialMatrix_apply]
  refine sparse_double_unitSquare2D_sum (fun r ↦ (B m r : ℂ)) (fun s ↦ (B n s : ℂ)) _ _
    (fun a b p q ↦ ?_) hintA.1 hintA.2
  rw [piolaMap_row_sum (patches a) (B m) (ftildeHat m a) (fun r ↦ ghat r a) (hcomb m a),
    piolaMap_row_sum (patches b) (B n) (ftildeHat n b) (fun s ↦ ghat s b) (hcomb n b)]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sum_comm_univ (α := Fin 3) (β := ιRef), sum_comm_univ (α := ιRef) (β := ιRef)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm_univ (α := Fin 3) (β := ιRef)]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Sparse scalar-potential factorization**:
$\widetilde{\mathbf{T}}_{\Phi, \tilde k} = \mathbf{B} \bar{\mathbf{T}}_{\Phi, \tilde k}
\mathbf{B}^\mathrm{T}$ whenever
$\widehat{\mathrm{div}}\,\tilde{\mathbf{f}}_m = \sum_r B_{mr}
\widehat{\mathrm{div}}\,\bar{\mathbf{f}}_r$. -/
theorem dualScalarPotentialMatrix_sparse_factorization (ktilde : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) {ι ιRef : Type*} [Fintype ιRef]
    (B : Matrix ι ιRef ℝ) (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hdiv : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      paramDiv (ftildeHat m a) uv = ∑ r : ιRef, B m r * paramDiv (ghat r a) uv)
    (hintP : ScalarKernelIntegrable ktilde patches ghat) :
    dualScalarPotentialMatrix ktilde patches ftildeHat =
      realToComplexMatrix B * scalarPotentialMatrix ktilde patches ghat *
        (realToComplexMatrix B)ᵀ := by
  ext m n
  rw [dualScalarPotentialMatrix_def, scalarPotentialMatrix_apply, scalarPotentialChargeForm_def,
    realMul_mul_realMulTranspose_apply]
  simp only [scalarPotentialMatrix_apply, scalarPotentialChargeForm_def, mul_neg, neg_mul,
    Finset.sum_neg_distrib]
  congr 1
  refine sparse_double_unitSquare2D_sum (fun r ↦ (B m r : ℂ)) (fun s ↦ (B n s : ℂ)) _ _
    (fun a b p q ↦ ?_) hintP.1 hintP.2
  rw [hdiv m a (ofPair p), hdiv n b (ofPair q), Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Eq. (39) — Exact sparse dual EFIE factorization**:
$\widetilde{\mathbf{T}}_{\tilde k} = \mathbf{B} \bar{\mathbf{T}}_{\tilde k}
\mathbf{B}^\mathrm{T}$. -/
theorem dualEfieMatrix_sparse_factorization (ktilde : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) {ι ιRef : Type*} [Fintype ιRef]
    (B : Matrix ι ιRef ℝ) (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcomb : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      ftildeHat m a uv = ∑ r : ιRef, B m r • ghat r a uv)
    (hdiv : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      paramDiv (ftildeHat m a) uv = ∑ r : ιRef, B m r * paramDiv (ghat r a) uv)
    (hintA : VecKernelIntegrable ktilde patches ghat)
    (hintP : ScalarKernelIntegrable ktilde patches ghat) :
    dualEfieMatrix ktilde patches ftildeHat =
      realToComplexMatrix B *
        efieMatrix ktilde (vectorPotentialMatrix ktilde patches ghat)
          (scalarPotentialMatrix ktilde patches ghat) *
        (realToComplexMatrix B)ᵀ := by
  rw [dualEfieMatrix_def, efieMatrix_def, efieMatrix_def,
    vectorPotentialMatrix_sparse_factorization ktilde patches B ftildeHat ghat hcomb hintA,
    dualScalarPotentialMatrix_sparse_factorization ktilde patches B ftildeHat ghat hdiv hintP]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Eq. (40) — Primal knot-insertion EFIE factorization**:
$\mathbf{T}_k = \mathbf{R} \bar{\mathbf{T}}_k \mathbf{R}^\mathrm{T}$ whenever
$\hat{\mathbf{f}}_m = \sum_r R_{mr} \hat{\mathbf{g}}_r$. -/
theorem primalEfieMatrix_sparse_factorization (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) {ι ιRef : Type*} [Fintype ιRef]
    (R : Matrix ι ιRef ℝ) (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcomb : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      fhat m a uv = ∑ r : ιRef, R m r • ghat r a uv)
    (hdiv : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      paramDiv (fhat m a) uv = ∑ r : ιRef, R m r * paramDiv (ghat r a) uv)
    (hintA : VecKernelIntegrable k patches ghat)
    (hintP : ScalarKernelIntegrable k patches ghat) :
    efieMatrix k (vectorPotentialMatrix k patches fhat) (scalarPotentialMatrix k patches fhat) =
      realToComplexMatrix R *
        efieMatrix k (vectorPotentialMatrix k patches ghat)
          (scalarPotentialMatrix k patches ghat) *
        (realToComplexMatrix R)ᵀ :=
  dualEfieMatrix_sparse_factorization k patches R fhat ghat hcomb hdiv hintA hintP

/-- **Eq. (41) — Mixed Gram matrix factorization**:
$\mathbf{G} = \mathbf{R} \bar{\mathbf{G}} \mathbf{B}^\mathrm{T}$ when both primal and dual bases
expand in the refined basis $\hat{\mathbf{g}}$. -/
theorem mixedGramMatrix_sparse_factorization {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) {ι ιRef : Type*} [Fintype ιRef]
    (R B : Matrix ι ιRef ℝ) (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (ghat : ιRef → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcombP : ∀ (m : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      fhat m a uv = ∑ r : ιRef, R m r • ghat r a uv)
    (hcombD : ∀ (n : ι) (a : Fin nA) (uv : Fin 2 → ℝ),
      ftildeHat n a uv = ∑ s : ιRef, B n s • ghat s a uv)
    (hintG : GramKernelIntegrable patches ghat) :
    mixedGramMatrix patches fhat ftildeHat =
      realToComplexMatrix R * mixedGramMatrix patches ghat ghat *
        (realToComplexMatrix B)ᵀ := by
  ext m n; rw [mixedGramMatrix_apply, realMul_mul_realMulTranspose_apply]
  simp only [mixedGramMatrix_apply, CurvilinearPatch.patchGramEntry_def]
  have hpatch (a : Fin nA) :
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        dotProduct (crossProduct ((patches a).unitNormal ![u, v])
            ((patches a).piolaMap (fhat m a) ![u, v]))
          ((patches a).piolaMap (ftildeHat n a) ![u, v]) * (patches a).areaDensity ![u, v]) =
      ∑ r : ιRef, ∑ s : ιRef, (R m r * B n s) *
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          dotProduct (crossProduct ((patches a).unitNormal ![u, v])
              ((patches a).piolaMap (ghat r a) ![u, v]))
            ((patches a).piolaMap (ghat s a) ![u, v]) * (patches a).areaDensity ![u, v]) := by
    have hpt (u v : ℝ) :
        dotProduct (crossProduct ((patches a).unitNormal ![u, v])
            ((patches a).piolaMap (fhat m a) ![u, v]))
          ((patches a).piolaMap (ftildeHat n a) ![u, v]) * (patches a).areaDensity ![u, v] =
        ∑ r : ιRef, ∑ s : ιRef, (R m r * B n s) *
          (dotProduct (crossProduct ((patches a).unitNormal ![u, v])
              ((patches a).piolaMap (ghat r a) ![u, v]))
            ((patches a).piolaMap (ghat s a) ![u, v]) * (patches a).areaDensity ![u, v]) := by
      rw [piolaMap_row_sum (patches a) (R m) (fhat m a) (fun r ↦ ghat r a) (hcombP m a),
        piolaMap_row_sum (patches a) (B n) (ftildeHat n a) (fun s ↦ ghat s a) (hcombD n a),
        map_sum, sum_dotProduct]
      simp_rw [map_smul, smul_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral_unit_double_sum (R m) (B n) _ (hintG.1 a) (hintG.2 a)]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hpatch, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sum_comm_univ (α := Fin nA) (β := ιRef)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm_univ (α := Fin nA) (β := ιRef)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma hat_basis_one_eval {k : ℕ → ℝ} (i : ℕ) (h1 : k i < k (i + 1))
    (h2 : k (i + 1) < k (i + 2)) (x : ℝ) :
    BSpline.basis k 1 i x =
      if k i ≤ x ∧ x < k (i + 1) then (x - k i) / (k (i + 1) - k i)
      else if k (i + 1) ≤ x ∧ x < k (i + 2) then (k (i + 2) - x) / (k (i + 2) - k (i + 1))
      else 0 := by
  simp only [BSpline.basis_succ_apply, Nat.add_zero, show i + 1 + 1 = i + 2 by omega,
    BSpline.basis_zero_apply]
  rw [ite_eq_right (fun h ↦ absurd h h1.ne'), ite_eq_right (fun h ↦ absurd h h2.ne')]
  split_ifs with ha hb
  · exact absurd hb.1 (not_le.mpr ha.2)
  · ring
  · ring
  · ring

private lemma primalUniformKnot_p1_eq {N r : ℕ} (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hr2 : r ≤ N) :
    primalUniformKnot 1 N r = ((r - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) :=
  primalUniformKnot_of_mem_Icc hN ⟨hr1, hr2⟩

private lemma refinedUniformKnot_p1_eq {N r : ℕ} (hN : 2 ≤ N) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * N - 1) :
    refinedUniformKnot 1 N r = ((r - 1 : ℕ) : ℝ) / (2 * ((N - 1 : ℕ) : ℝ)) := by
  have hden2 : (((2 * N - 2 : ℕ) : ℝ)) = 2 * ((N - 1 : ℕ) : ℝ) := by
    rw [show 2 * N - 2 = 2 * (N - 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
  rw [← hden2]; exact refinedUniformKnot_of_mem_Icc (by omega) ⟨hr1, hr2⟩

private lemma hat_subdiv_algebra (a h x : ℝ) (hh : 0 < h) :
    (if a ≤ x ∧ x < a + 2 * h then (x - a) / (a + 2 * h - a)
      else if a + 2 * h ≤ x ∧ x < a + 4 * h then (a + 4 * h - x) / (a + 4 * h - (a + 2 * h))
      else 0) =
    ((1 / 2 * (if a ≤ x ∧ x < a + h then (x - a) / (a + h - a)
        else if a + h ≤ x ∧ x < a + 2 * h then (a + 2 * h - x) / (a + 2 * h - (a + h))
        else 0)) +
      (if a + h ≤ x ∧ x < a + 2 * h then (x - (a + h)) / (a + 2 * h - (a + h))
        else if a + 2 * h ≤ x ∧ x < a + 3 * h then (a + 3 * h - x) / (a + 3 * h - (a + 2 * h))
        else 0)) +
    1 / 2 * (if a + 2 * h ≤ x ∧ x < a + 3 * h then (x - (a + 2 * h)) / (a + 3 * h - (a + 2 * h))
      else if a + 3 * h ≤ x ∧ x < a + 4 * h then (a + 4 * h - x) / (a + 4 * h - (a + 3 * h))
      else 0) := by
  by_cases hx1 : x < a
  · rw [ite_eq_right (show ¬(a ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a ≤ x ∧ x < a + h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.1]),
      ite_eq_right (show ¬(a + 3 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.1])]; ring
  · by_cases hx2 : x < a + h
    · rw [ite_eq_left (show a ≤ x ∧ x < a + 2 * h from ⟨by linarith, by linarith⟩),
        ite_eq_left (show a ≤ x ∧ x < a + h from ⟨by linarith, hx2⟩),
        ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.1]),
        ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.1]),
        ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.1]),
        ite_eq_right (show ¬(a + 3 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.1])]
      ring_nf
    · by_cases hx3 : x < a + 2 * h
      · rw [ite_eq_left (show a ≤ x ∧ x < a + 2 * h from ⟨by linarith, hx3⟩),
          ite_eq_right (show ¬(a ≤ x ∧ x < a + h) from fun h ↦ by linarith [h.2]),
          ite_eq_left (show a + h ≤ x ∧ x < a + 2 * h from ⟨by linarith, hx3⟩),
          ite_eq_left (show a + h ≤ x ∧ x < a + 2 * h from ⟨by linarith, hx3⟩),
          ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.1]),
          ite_eq_right (show ¬(a + 3 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.1])]
        ring_nf
      · by_cases hx4 : x < a + 3 * h
        · rw [ite_eq_right (show ¬(a ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
            ite_eq_left (show a + 2 * h ≤ x ∧ x < a + 4 * h from ⟨by linarith, by linarith⟩),
            ite_eq_right (show ¬(a ≤ x ∧ x < a + h) from fun h ↦ by linarith [h.2]),
            ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
            ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
            ite_eq_left (show a + 2 * h ≤ x ∧ x < a + 3 * h from ⟨by linarith, hx4⟩),
            ite_eq_left (show a + 2 * h ≤ x ∧ x < a + 3 * h from ⟨by linarith, hx4⟩)]
          ring_nf
        · by_cases hx5 : x < a + 4 * h
          · rw [ite_eq_right (show ¬(a ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_left (show a + 2 * h ≤ x ∧ x < a + 4 * h from ⟨by linarith, hx5⟩),
              ite_eq_right (show ¬(a ≤ x ∧ x < a + h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_left (show a + 3 * h ≤ x ∧ x < a + 4 * h from ⟨by linarith, hx5⟩)]
            ring_nf
          · rw [ite_eq_right (show ¬(a ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a ≤ x ∧ x < a + h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + h ≤ x ∧ x < a + 2 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 2 * h ≤ x ∧ x < a + 3 * h) from fun h ↦ by linarith [h.2]),
              ite_eq_right (show ¬(a + 3 * h ≤ x ∧ x < a + 4 * h) from fun h ↦ by linarith [h.2])]
            ring

/-- **Midpoint subdivision of uniform degree-`1` hat functions**: for `1 ≤ i ≤ N - 2`,
$B_i^1(x) = \frac{1}{2}\bar{B}_{2i-1}^1(x) + \bar{B}_{2i}^1(x) + \frac{1}{2}\bar{B}_{2i+1}^1(x)$
everywhere on $\mathbb{R}$. -/
theorem basis_p1_uniform_subdivision {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2) (x : ℝ) :
    BSpline.basis (primalUniformKnot 1 N) 1 i x =
      (1 / 2 : ℝ) * BSpline.basis (refinedUniformKnot 1 N) 1 (2 * i - 1) x +
        BSpline.basis (refinedUniformKnot 1 N) 1 (2 * i) x +
        (1 / 2 : ℝ) * BSpline.basis (refinedUniformKnot 1 N) 1 (2 * i + 1) x := by
  let a : ℝ := ((i - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
  let h : ℝ := 1 / (2 * ((N - 1 : ℕ) : ℝ))
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hki : primalUniformKnot 1 N i = a := primalUniformKnot_p1_eq (by omega) hi1 (by omega)
  have hki1 : primalUniformKnot 1 N (i + 1) = a + 2 * h := by
    rw [primalUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show i + 1 - 1 = (i - 1) + 1 by omega]; dsimp [a, h]; push_cast; ring
  have hki2 : primalUniformKnot 1 N (i + 2) = a + 4 * h := by
    rw [primalUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show i + 2 - 1 = (i - 1) + 2 by omega]; dsimp [a, h]; push_cast; ring
  have hkb (m : ℕ) (hm : m ≤ 4) : refinedUniformKnot 1 N (2 * i - 1 + m) = a + (m : ℝ) * h := by
    rw [refinedUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show 2 * i - 1 + m - 1 = 2 * (i - 1) + m by omega]
    dsimp [a, h]; push_cast; field_simp [hden.ne']
  have hkb0 := hkb 0 (by decide); have hkb1 := hkb 1 (by decide); have hkb2 := hkb 2 (by decide)
  have hkb3 := hkb 3 (by decide); have hkb4 := hkb 4 (by decide)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hkb0
  simp only [Nat.cast_one, one_mul] at hkb1
  simp only [Nat.cast_ofNat] at hkb2 hkb3 hkb4
  rw [show 2 * i - 1 + 1 = 2 * i by omega] at hkb1
  rw [show 2 * i - 1 + 2 = 2 * i + 1 by omega] at hkb2
  rw [show 2 * i - 1 + 3 = 2 * i + 2 by omega] at hkb3
  rw [show 2 * i - 1 + 4 = 2 * i + 3 by omega] at hkb4
  have hlt1 : refinedUniformKnot 1 N (2 * i - 1) < refinedUniformKnot 1 N (2 * i - 1 + 1) := by
    rw [show 2 * i - 1 + 1 = 2 * i by omega]; linarith
  have hlt2 : refinedUniformKnot 1 N (2 * i - 1 + 1) < refinedUniformKnot 1 N (2 * i - 1 + 2) := by
    rw [show 2 * i - 1 + 1 = 2 * i by omega, show 2 * i - 1 + 2 = 2 * i + 1 by omega]; linarith
  rw [hat_basis_one_eval i (by linarith) (by linarith) x,
    hat_basis_one_eval (2 * i - 1) hlt1 hlt2 x,
    hat_basis_one_eval (2 * i) (by linarith) (by linarith) x,
    hat_basis_one_eval (2 * i + 1) (by linarith) (by linarith) x,
    show 2 * i - 1 + 1 = 2 * i by omega, show 2 * i - 1 + 2 = 2 * i + 1 by omega,
    show 2 * i + 1 + 1 = 2 * i + 2 by omega, show 2 * i + 1 + 2 = 2 * i + 3 by omega,
    hki, hki1, hki2, hkb0, hkb1, hkb2, hkb3, hkb4]
  exact hat_subdiv_algebra a h x hh_pos

/-- **Midpoint subdivision of uniform degree-`0` Curry–Schoenberg splines**: for `1 ≤ j ≤ N - 1`,
$b_j^0(x) = \frac{1}{2}\bar{b}_{2j-1}^0(x) + \frac{1}{2}\bar{b}_{2j}^0(x)$ on $\mathbb{R}$. -/
theorem currySchoenberg_p0_uniform_subdivision {N j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) (x : ℝ) :
    BSpline.currySchoenberg (primalUniformKnot 1 N) 0 j x =
      (1 / 2 : ℝ) * BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * j - 1) x +
        (1 / 2 : ℝ) * BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * j) x := by
  let a : ℝ := ((j - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)
  let h : ℝ := 1 / (2 * ((N - 1 : ℕ) : ℝ))
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hkj : primalUniformKnot 1 N j = a := primalUniformKnot_p1_eq (by omega) hj1 (by omega)
  have hkj1 : primalUniformKnot 1 N (j + 1) = a + 2 * h := by
    rw [primalUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show j + 1 - 1 = (j - 1) + 1 by omega]; dsimp [a, h]; push_cast; ring
  have hkb0 : refinedUniformKnot 1 N (2 * j - 1) = a := by
    rw [refinedUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show 2 * j - 1 - 1 = 2 * (j - 1) by omega]; dsimp [a, h]; push_cast; field_simp [hden.ne']
  have hkb1 : refinedUniformKnot 1 N (2 * j) = a + h := by
    rw [refinedUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show 2 * j - 1 = 2 * (j - 1) + 1 by omega]; dsimp [a, h]; push_cast; field_simp [hden.ne']
  have hkb2 : refinedUniformKnot 1 N (2 * j + 1) = a + 2 * h := by
    rw [refinedUniformKnot_p1_eq (by omega) (by omega) (by omega),
      show 2 * j + 1 - 1 = 2 * (j - 1) + 2 by omega]; dsimp [a, h]; push_cast; field_simp [hden.ne']
  have hne0 : a + 2 * h ≠ a := by linarith
  have hne1 : a + h ≠ a := by linarith
  have hne2 : a + 2 * h ≠ a + h := by linarith
  simp only [BSpline.currySchoenberg_zero_apply, show 2 * j - 1 + 1 = 2 * j by omega,
    hkj, hkj1, hkb0, hkb1, hkb2, hne0, hne1, hne2, ↓reduceIte]
  clear_value a h
  by_cases hx1 : x < a
  · rw [ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith [h.1]),
      ite_eq_right (fun h ↦ by linarith [h.1])]; ring
  · by_cases hx2 : x < a + h
    · rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_left ⟨by linarith, hx2⟩,
        ite_eq_right (fun h ↦ by linarith [h.1])]
      field_simp [hh_pos.ne']; ring
    · by_cases hx3 : x < a + 2 * h
      · rw [ite_eq_left ⟨by linarith, hx3⟩, ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_left ⟨by linarith, hx3⟩]
        field_simp [hh_pos.ne']; ring
      · rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_right (fun h ↦ by linarith [h.2])]; ring

/-- One-dimensional degree-`1` hat subdivision weights `(1/2, 1, 1/2)`. -/
noncomputable def hatWeight1D (i s : ℕ) : ℝ :=
  if s = 2 * i - 1 then 1 / 2 else if s = 2 * i then 1 else if s = 2 * i + 1 then 1 / 2 else 0

/-- One-dimensional degree-`0` Curry–Schoenberg subdivision weights `(1/2, 1/2)`. -/
noncomputable def csWeight1D (j t : ℕ) : ℝ :=
  if t = 2 * j - 1 then 1 / 2 else if t = 2 * j then 1 / 2 else 0

/-- Explicit sparse lowest-order (`p_u = p_v = 1`) primal knot-insertion matrix $\mathbf{R}_1$
expressing `primalBasis` on `(primalUniformKnot 1 Nu, primalUniformKnot 1 Nv)` in terms of
`refinedBasis` on `(refinedUniformKnot 1 Nu, refinedUniformKnot 1 Nv)`. -/
noncomputable def primalKnotInsertionMatrixP1 (Nu Nv : ℕ) :
    Matrix (PrimalDof Nu Nv) (RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) ℝ :=
  Matrix.of fun d r ↦ match d, r with
    | .uDir i j, .uDir s t => hatWeight1D (i.val + 1) s.val * csWeight1D (j.val + 1) (t.val + 1)
    | .vDir i j, .vDir s t => csWeight1D (i.val + 1) (s.val + 1) * hatWeight1D (j.val + 1) t.val
    | _, _ => 0
theorem primalKnotInsertionMatrixP1_def (Nu Nv : ℕ) :
    primalKnotInsertionMatrixP1 Nu Nv = Matrix.of fun d r ↦ match d, r with
      | .uDir i j, .uDir s t => hatWeight1D (i.val + 1) s.val * csWeight1D (j.val + 1) (t.val + 1)
      | .vDir i j, .vDir s t => csWeight1D (i.val + 1) (s.val + 1) * hatWeight1D (j.val + 1) t.val
      | _, _ => 0 := rfl
@[simp, grind =] theorem primalKnotInsertionMatrixP1_uDir_uDir (Nu Nv : ℕ)
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1))
    (s : Fin (refinedBasisCount Nu)) (t : Fin (refinedBasisCount Nv - 1)) :
    primalKnotInsertionMatrixP1 Nu Nv (.uDir i j) (.uDir s t) =
      hatWeight1D (i.val + 1) s.val * csWeight1D (j.val + 1) (t.val + 1) := rfl
@[simp, grind =] theorem primalKnotInsertionMatrixP1_vDir_vDir (Nu Nv : ℕ)
    (i : Fin (Nu - 1)) (j : Fin (Nv - 2))
    (s : Fin (refinedBasisCount Nu - 1)) (t : Fin (refinedBasisCount Nv)) :
    primalKnotInsertionMatrixP1 Nu Nv (.vDir i j) (.vDir s t) =
      csWeight1D (i.val + 1) (s.val + 1) * hatWeight1D (j.val + 1) t.val := rfl

private lemma sum_hatWeight1D (N i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2) (f : ℕ → ℝ) :
    ∑ s : Fin (refinedBasisCount N), hatWeight1D i s.val * f s.val =
      (1 / 2 : ℝ) * f (2 * i - 1) + f (2 * i) + (1 / 2 : ℝ) * f (2 * i + 1) := by
  have hN := refinedBasisCount_def N
  let s0 : Fin (refinedBasisCount N) := ⟨2 * i - 1, by omega⟩
  let s1 : Fin (refinedBasisCount N) := ⟨2 * i, by omega⟩
  let s2 : Fin (refinedBasisCount N) := ⟨2 * i + 1, by omega⟩
  have h01 : s0 ≠ s1 := Fin.ne_of_val_ne (by dsimp [s0, s1]; omega)
  have h02 : s0 ≠ s2 := Fin.ne_of_val_ne (by dsimp [s0, s2]; omega)
  have h12 : s1 ≠ s2 := Fin.ne_of_val_ne (by dsimp [s1, s2]; omega)
  have hs0 : s0 ∉ ({s1, s2} : Finset (Fin (refinedBasisCount N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  have hs1 : s1 ∉ ({s2} : Finset (Fin (refinedBasisCount N))) := Finset.notMem_singleton.mpr h12
  rw [← Finset.sum_subset (Finset.subset_univ ({s0, s1, s2} : Finset (Fin (refinedBasisCount N))))
    fun s _ hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      have hne0 : s.val ≠ 2 * i - 1 := fun h ↦ hs.1 (Fin.ext h)
      have hne1 : s.val ≠ 2 * i := fun h ↦ hs.2.1 (Fin.ext h)
      have hne2 : s.val ≠ 2 * i + 1 := fun h ↦ hs.2.2 (Fin.ext h)
      simp [hatWeight1D, hne0, hne1, hne2],
    Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_singleton]
  simp only [s0, s1, s2, hatWeight1D, ↓reduceIte, show 2 * i ≠ 2 * i - 1 by omega,
    show 2 * i + 1 ≠ 2 * i - 1 by omega, show 2 * i + 1 ≠ 2 * i by omega]; ring

private lemma sum_csWeight1D (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) (g : ℕ → ℝ) :
    ∑ t : Fin (refinedBasisCount N - 1), csWeight1D j (t.val + 1) * g (t.val + 1) =
      (1 / 2 : ℝ) * g (2 * j - 1) + (1 / 2 : ℝ) * g (2 * j) := by
  have hN := refinedBasisCount_def N
  let t0 : Fin (refinedBasisCount N - 1) := ⟨2 * j - 2, by omega⟩
  let t1 : Fin (refinedBasisCount N - 1) := ⟨2 * j - 1, by omega⟩
  have h01 : t0 ≠ t1 := Fin.ne_of_val_ne (by dsimp [t0, t1]; omega)
  have ht0 : t0 ∉ ({t1} : Finset (Fin (refinedBasisCount N - 1))) := Finset.notMem_singleton.mpr h01
  rw [← Finset.sum_subset (Finset.subset_univ ({t0, t1} : Finset (Fin (refinedBasisCount N - 1))))
    fun t _ ht ↦ by
      have ht_lt : t.val < 2 * N - 2 := Nat.lt_of_lt_of_le t.isLt (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hne0 : t.val + 1 ≠ 2 * j - 1 := fun h ↦ ht.1 (Fin.ext (by dsimp [t0]; omega))
      have hne1 : t.val + 1 ≠ 2 * j := fun h ↦ ht.2 (Fin.ext (by dsimp [t1]; omega))
      simp [csWeight1D, hne0, hne1],
    Finset.sum_insert ht0, Finset.sum_singleton]
  simp only [t0, t1, show 2 * j - 2 + 1 = 2 * j - 1 by omega,
    show 2 * j - 1 + 1 = 2 * j by omega, csWeight1D, ↓reduceIte, show 2 * j ≠ 2 * j - 1 by omega]

private lemma sum_prod_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a b : ι₁ → ℝ) (c d : ι₂ → ℝ) :
    (∑ s : ι₁, ∑ t : ι₂, (a s * c t) * (b s * d t)) =
      (∑ s : ι₁, a s * b s) * (∑ t : ι₂, c t * d t) := by
  simp_rw [show ∀ s t, (a s * c t) * (b s * d t) = (a s * b s) * (c t * d t) from fun _ _ ↦ by ring,
    ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_refinedDof_p1 {M : Type*} [AddCommMonoid M] [Module ℝ M] {Nu Nv : ℕ}
    (d : PrimalDof Nu Nv) (g : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv) → M) :
    (∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
      primalKnotInsertionMatrixP1 Nu Nv d r • g r) =
    match d with
    | .uDir i j => ∑ s : Fin (refinedBasisCount Nu), ∑ t : Fin (refinedBasisCount Nv - 1),
        (hatWeight1D (i.val + 1) s.val * csWeight1D (j.val + 1) (t.val + 1)) • g (.uDir s t)
    | .vDir i j => ∑ s : Fin (refinedBasisCount Nu - 1), ∑ t : Fin (refinedBasisCount Nv),
        (csWeight1D (i.val + 1) (s.val + 1) * hatWeight1D (j.val + 1) t.val) • g (.vDir s t) := by
  rw [RefinedDof.sum_univ]; cases d with
  | uDir i j =>
    have h2 : (∑ s : Fin (refinedBasisCount Nu - 1), ∑ t : Fin (refinedBasisCount Nv),
        primalKnotInsertionMatrixP1 Nu Nv (.uDir i j) (.vDir s t) • g (.vDir s t)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [show primalKnotInsertionMatrixP1 Nu Nv (.uDir i j) (.vDir s t) = 0 from rfl, zero_smul]
    rw [h2, add_zero]; rfl
  | vDir i j =>
    have h1 : (∑ s : Fin (refinedBasisCount Nu), ∑ t : Fin (refinedBasisCount Nv - 1),
        primalKnotInsertionMatrixP1 Nu Nv (.vDir i j) (.uDir s t) • g (.uDir s t)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [show primalKnotInsertionMatrixP1 Nu Nv (.vDir i j) (.uDir s t) = 0 from rfl, zero_smul]
    rw [h1, zero_add]; rfl

/-- **Exact lowest-order (`p_u = p_v = 1`) primal knot-insertion basis identity**:
$\hat{\mathbf{f}}_d(u, v) = \sum_r [\mathbf{R}_1]_{dr} \hat{\mathbf{g}}_r(u, v)$ everywhere on
$\mathbb{R}^2$. -/
theorem primalBasis_p1_eq_sum_refinedBasis {Nu Nv : ℕ} (d : PrimalDof Nu Nv) (uv : Fin 2 → ℝ) :
    primalBasis (primalUniformKnot 1 Nu) (primalUniformKnot 1 Nv) 1 1 d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        primalKnotInsertionMatrixP1 Nu Nv d r •
          refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r uv := by
  rw [sum_refinedDof_p1]; cases d with
  | uDir i j =>
    have hi_lt : i.val < Nu - 2 := i.isLt; have hj_lt : j.val < Nv - 1 := j.isLt
    ext c; fin_cases c
    · simp only [Fin.zero_eta, primalBasis_uDir, primalBasisU_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, refinedBasis_uDir, Nat.sub_self]
      rw [sum_prod_mul,
        sum_hatWeight1D Nu (i.val + 1) (by omega) (by omega)
          (fun s ↦ BSpline.basis (refinedUniformKnot 1 Nu) 1 s (uv 0)),
        sum_csWeight1D Nv (j.val + 1) (by omega) (by omega)
          (fun t ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nv) 0 t (uv 1)),
        basis_p1_uniform_subdivision (by omega) (by omega),
        currySchoenberg_p0_uniform_subdivision (by omega) (by omega)]
    · simp [Fin.mk_one, primalBasis_uDir, primalBasisU_one, Finset.sum_apply, refinedBasis_uDir]
  | vDir i j =>
    have hi_lt : i.val < Nu - 1 := i.isLt; have hj_lt : j.val < Nv - 2 := j.isLt
    ext c; fin_cases c
    · simp [Fin.zero_eta, primalBasis_vDir, primalBasisV_zero, Finset.sum_apply, refinedBasis_vDir]
    · simp only [Fin.mk_one, primalBasis_vDir, primalBasisV_one, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, refinedBasis_vDir, Nat.sub_self]
      rw [sum_prod_mul,
        sum_csWeight1D Nu (i.val + 1) (by omega) (by omega)
          (fun s ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nu) 0 s (uv 0)),
        sum_hatWeight1D Nv (j.val + 1) (by omega) (by omega)
          (fun t ↦ BSpline.basis (refinedUniformKnot 1 Nv) 1 t (uv 1)),
        currySchoenberg_p0_uniform_subdivision (by omega) (by omega),
        basis_p1_uniform_subdivision (by omega) (by omega)]

private lemma currySchoenberg_p0_diff_subdivision {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) :
    BSpline.currySchoenberg (primalUniformKnot 1 N) 0 i x -
        BSpline.currySchoenberg (primalUniformKnot 1 N) 0 (i + 1) x =
      (1 / 2 : ℝ) * (BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i - 1) x -
          BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i) x) +
        (BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i) x -
          BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i + 1) x) +
        (1 / 2 : ℝ) * (BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i + 1) x -
          BSpline.currySchoenberg (refinedUniformKnot 1 N) 0 (2 * i + 2) x) := by
  rw [currySchoenberg_p0_uniform_subdivision (by omega) (by omega),
    currySchoenberg_p0_uniform_subdivision (by omega) (by omega),
    show 2 * (i + 1) - 1 = 2 * i + 1 by omega, show 2 * (i + 1) = 2 * i + 2 by omega]; ring

/-- **Exact lowest-order (`p_u = p_v = 1`) primal knot-insertion `$L^2$` divergence identity**:
`primalBasisDiv` expands via `primalKnotInsertionMatrixP1` in `refinedBasisDiv` everywhere on
$\mathbb{R}^2$. -/
theorem primalBasisDiv_p1_eq_sum_refinedBasisDiv {Nu Nv : ℕ} (d : PrimalDof Nu Nv)
    (uv : Fin 2 → ℝ) :
    primalBasisDiv (primalUniformKnot 1 Nu) (primalUniformKnot 1 Nv) 1 1 d uv =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        primalKnotInsertionMatrixP1 Nu Nv d r *
          refinedBasisDiv (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r uv := by
  simp_rw [← smul_eq_mul]; rw [sum_refinedDof_p1]; cases d with
  | uDir i j =>
    have hi_lt : i.val < Nu - 2 := i.isLt; have hj_lt : j.val < Nv - 1 := j.isLt
    simp only [primalBasisDiv_uDir, primalDivU_apply, smul_eq_mul, refinedBasisDiv_uDir,
      Nat.sub_self]
    rw [sum_prod_mul,
      sum_hatWeight1D Nu (i.val + 1) (by omega) (by omega)
        (fun s ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nu) 0 s (uv 0) -
          BSpline.currySchoenberg (refinedUniformKnot 1 Nu) 0 (s + 1) (uv 0)),
      sum_csWeight1D Nv (j.val + 1) (by omega) (by omega)
        (fun t ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nv) 0 t (uv 1)),
      currySchoenberg_p0_diff_subdivision (by omega) (by omega),
      currySchoenberg_p0_uniform_subdivision (by omega) (by omega),
      show 2 * (i.val + 1) - 1 + 1 = 2 * (i.val + 1) by omega,
      show 2 * (i.val + 1) + 1 + 1 = 2 * (i.val + 1) + 2 by omega]
  | vDir i j =>
    have hi_lt : i.val < Nu - 1 := i.isLt; have hj_lt : j.val < Nv - 2 := j.isLt
    simp only [primalBasisDiv_vDir, primalDivV_apply, smul_eq_mul, refinedBasisDiv_vDir,
      Nat.sub_self]
    rw [sum_prod_mul,
      sum_csWeight1D Nu (i.val + 1) (by omega) (by omega)
        (fun s ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nu) 0 s (uv 0)),
      sum_hatWeight1D Nv (j.val + 1) (by omega) (by omega)
        (fun t ↦ BSpline.currySchoenberg (refinedUniformKnot 1 Nv) 0 t (uv 1) -
          BSpline.currySchoenberg (refinedUniformKnot 1 Nv) 0 (t + 1) (uv 1)),
      currySchoenberg_p0_uniform_subdivision (by omega) (by omega),
      currySchoenberg_p0_diff_subdivision (by omega) (by omega),
      show 2 * (j.val + 1) - 1 + 1 = 2 * (j.val + 1) by omega,
      show 2 * (j.val + 1) + 1 + 1 = 2 * (j.val + 1) + 2 by omega]

private lemma notMem_primalUniformKnot_of_notMem_refined {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : ∀ m, x ≠ refinedUniformKnot 1 N m) (m : ℕ) : x ≠ primalUniformKnot 1 N m := by
  intro heq
  by_cases hm1 : m ≤ 1
  · exact hx 0
      (by rw [refinedUniformKnot_of_le (by omega), ← primalUniformKnot_of_le hm1]; exact heq)
  · by_cases hmN : N ≤ m
    · exact hx (2 * N - 1) (by rw [refinedUniformKnot_of_ge (by omega) le_rfl,
        ← primalUniformKnot_of_ge (by omega) hmN]; exact heq)
    · refine hx (2 * m - 1) ?_
      rw [heq, primalUniformKnot_p1_eq hN (by omega) (by omega),
        refinedUniformKnot_p1_eq hN (by omega) (by omega),
        show 2 * m - 1 - 1 = 2 * (m - 1) by omega]
      push_cast; have hden : (((N - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hden]

/-- Away from refined knot lines, `paramDiv` of the lowest-order (`p_u = p_v = 1`) primal basis
equals the `primalKnotInsertionMatrixP1`-weighted sum of `paramDiv` of the refined basis. -/
theorem paramDiv_primalBasis_p1_eq_sum_paramDiv {Nu Nv : ℕ} (hNu : 2 ≤ Nu) (hNv : 2 ≤ Nv)
    (d : PrimalDof Nu Nv) {u v : ℝ}
    (hu : ∀ m, u ≠ refinedUniformKnot 1 Nu m) (hv : ∀ m, v ≠ refinedUniformKnot 1 Nv m) :
    paramDiv (primalBasis (primalUniformKnot 1 Nu) (primalUniformKnot 1 Nv) 1 1 d) ![u, v] =
      ∑ r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        primalKnotInsertionMatrixP1 Nu Nv d r *
          paramDiv (refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r)
            ![u, v] := by
  simp only [paramDiv_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [deriv_primalBasis_eq_primalBasisDiv (monotone_primalUniformKnot 1 Nu)
      (monotone_primalUniformKnot 1 Nv) le_rfl le_rfl d
      (notMem_primalUniformKnot_of_notMem_refined hNu hu)
      (notMem_primalUniformKnot_of_notMem_refined hNv hv),
    primalBasisDiv_p1_eq_sum_refinedBasisDiv]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [deriv_refinedBasis_eq_refinedBasisDiv (monotone_refinedUniformKnot 1 Nu)
    (monotone_refinedUniformKnot 1 Nv) le_rfl le_rfl r hu hv]

/-- **Lowest-order (`p_u = p_v = 1`) mixed Gram factorization (`\mathbf{G} = \mathbf{R}_1
\bar{\mathbf{G}} \mathbf{B}^\mathrm{T}`, Eq. (41))**: at `p_u = p_v = 1`, primal and refined
Bézier meshes align, so `mixedGramMatrix` factors through `primalKnotInsertionMatrixP1`. -/
theorem lowest_order_gram_factorization {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {Nu Nv : ℕ}
    (B : Matrix (PrimalDof Nu Nv) (RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) ℝ)
    (ftildeHat : PrimalDof Nu Nv → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcombD : ∀ (n : PrimalDof Nu Nv) (a : Fin nA) (uv : Fin 2 → ℝ),
      ftildeHat n a uv = ∑ s : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv),
        B n s • refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 s uv)
    (hintG : GramKernelIntegrable patches
      (fun (r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) _ ↦
        refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r)) :
    mixedGramMatrix patches
        (fun (d : PrimalDof Nu Nv) _ ↦
          primalBasis (primalUniformKnot 1 Nu) (primalUniformKnot 1 Nv) 1 1 d)
        ftildeHat =
      realToComplexMatrix (primalKnotInsertionMatrixP1 Nu Nv) *
        mixedGramMatrix patches
          (fun (r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) _ ↦
            refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r)
          (fun (r : RefinedDof (refinedBasisCount Nu) (refinedBasisCount Nv)) _ ↦
            refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 r) *
        (realToComplexMatrix B)ᵀ :=
  mixedGramMatrix_sparse_factorization patches (primalKnotInsertionMatrixP1 Nu Nv) B _ _ _
    (fun d _ uv ↦ primalBasis_p1_eq_sum_refinedBasis d uv) hcombD hintG

end SparseFactorization

/-! ### 2. Bézier Mesh Non-Alignment for Higher Orders `p ≥ 2` (Section III.E) -/

section BezierMeshNonAlignment

/-- **Closed-form piecewise rational evaluation of
`clippedRefinedKnot p N (grevilleSlopeQuot p N)`** for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem clippedRefinedKnot_piecewise_closed {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) (m : ℕ) :
    clippedRefinedKnot p N (grevilleSlopeQuot p N) m =
      if m ≤ p then 0
      else if m ≤ 2 * p then
        ((m - p : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) / (4 * (p : ℝ) * ((N - p : ℕ) : ℝ))
      else if m ≤ 2 * N - 1 - p then
        (2 * ((m - p : ℕ) : ℝ) - ((p - 1 : ℕ) : ℝ)) / (4 * ((N - p : ℕ) : ℝ))
      else if m ≤ 2 * N - 1 then
        1 - ((2 * N - 1 - m : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) /
          (4 * (p : ℝ) * ((N - p : ℕ) : ℝ))
      else 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD1_ne : (((N - p : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD2_ne : (((2 * N - 1 - p : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD2_rel : (((2 * N - 1 - p : ℕ) : ℝ)) = 2 * ((N - p : ℕ) : ℝ) + (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : p ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N),
      Nat.cast_sub (by omega : p ≤ N)]; push_cast; ring
  have hslope : grevilleSlopeQuot p N = ((p - 1 : ℕ) : ℝ) / (4 * ((N - p : ℕ) : ℝ)) :=
    (grevilleSlopeQuot_eq_closed hp hN).trans (grevilleSlopeClosed_def p N)
  have hclip : clipParam p N = (p : ℝ) / ((2 * N - 1 - p : ℕ) : ℝ) := clipParam_def p N
  have ha0 : 0 < clipParam p N := by rw [hclip]; positivity
  split_ifs with h1 h2 h3 h4
  · exact clippedRefinedKnot_of_le _ h1
  · have hle_c : refinedUniformKnot p N m ≤ clipParam p N := by
      rw [refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩, hclip]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : m - p ≤ p)) (Nat.cast_nonneg _)
    rw [clippedRefinedKnot_apply, clippedShiftMu_of_le hle_c,
      refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩,
      hslope, hclip, Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp [hp_ne, hD1_ne, hD2_ne]; rw [hD2_rel]; push_cast; ring
  · have hu_mem : refinedUniformKnot p N m ∈ Set.Icc (clipParam p N) (1 - clipParam p N) := by
      rw [refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩, hclip, one_sub_div hD2_ne]
      refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : p ≤ m - p))
        (Nat.cast_nonneg _), ?_⟩
      rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega)),
        Nat.cast_sub (by omega : p ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N),
        Nat.cast_sub (by omega : p ≤ m)]
      have : (m : ℝ) + (p : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : m + p + 1 ≤ 2 * N)
      push_cast; linarith
    rw [clippedRefinedKnot_apply, clippedShiftMu_eq_two_mul_sub_one ha0 hu_mem,
      refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩,
      hslope, Nat.cast_sub (by omega : 1 ≤ p)]
    field_simp [hD1_ne, hD2_ne]; rw [hD2_rel]; push_cast; ring
  · have hu_ge : 1 - clipParam p N ≤ refinedUniformKnot p N m := by
      rw [refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩, hclip,
        one_sub_div hD2_ne, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (by omega)),
        Nat.cast_sub (by omega : p ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N),
        Nat.cast_sub (by omega : p ≤ m)]
      have : 2 * (N : ℝ) ≤ (m : ℝ) + (p : ℝ) := by exact_mod_cast (by omega : 2 * N ≤ m + p)
      push_cast; linarith
    have ha_half : clipParam p N ≤ 1 / 2 := by
      rw [hclip, div_le_iff₀ (Nat.cast_pos.mpr (by omega)), hD2_rel,
        Nat.cast_sub (by omega : p ≤ N)]
      have : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    rw [clippedRefinedKnot_apply, clippedShiftMu_of_one_sub_le ha0 ha_half hu_ge,
      refinedUniformKnot_of_mem_Icc (by omega) ⟨by omega, by omega⟩,
      hslope, hclip, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : m ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    field_simp [hp_ne, hD1_ne, hD2_ne]
    rw [hD2_rel, Nat.cast_sub (by omega : p ≤ m), Nat.cast_sub (by omega : p ≤ N)]; push_cast; ring
  · exact clippedRefinedKnot_of_ge (by omega) (by omega) _ (by omega)

/-- **Bézier mesh non-alignment for all even degrees `p ≥ 2` (Section III.E)**: for any even
degree `p ≥ 2` and `2 * p ≤ N`, NO interior primal knot `primalUniformKnot p N j` (`p < j < N`)
lies in `Set.range (clippedRefinedKnot p N (grevilleSlopeQuot p N))`. -/
theorem primalUniformKnot_notMem_range_clippedRefinedKnot_of_even {p N j : ℕ}
    (hp : 2 ≤ p) (heven : Even p) (hN : 2 * p ≤ N) (hj1 : p < j) (hj2 : j < N) :
    primalUniformKnot p N j ∉ Set.range (clippedRefinedKnot p N (grevilleSlopeQuot p N)) := by
  rintro ⟨m, hm⟩
  have hjp : primalUniformKnot p N j = ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) :=
    primalUniformKnot_of_mem_Icc (by omega) ⟨hj1.le, hj2.le⟩
  have hD1_pos : (0 : ℝ) < ((N - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjp_pos : 0 < primalUniformKnot p N j := by
    rw [hjp]; exact div_pos (Nat.cast_pos.mpr (by omega)) hD1_pos
  have hjp_lt_one : primalUniformKnot p N j < 1 := by
    rw [hjp, div_lt_one hD1_pos]; exact Nat.cast_lt.mpr (by omega)
  rw [clippedRefinedKnot_piecewise_closed hp hN m] at hm
  rcases heven with ⟨k, rfl⟩
  have hcop : Nat.Coprime (k + k) (k + k + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  split_ifs at hm with h1 h2 h3 h4
  · linarith
  · rw [hjp, div_eq_div_iff (by positivity) hD1_pos.ne'] at hm
    have hnat : (m - (k + k)) * (k + k + 1) = (j - (k + k)) * (4 * (k + k)) := by
      exact_mod_cast (mul_right_cancel₀ hD1_pos.ne' (by linarith :
        ((m - (k + k) : ℕ) : ℝ) * ((k + k + 1 : ℕ) : ℝ) * ((N - (k + k) : ℕ) : ℝ) =
        ((j - (k + k) : ℕ) : ℝ) * (4 * ((k + k : ℕ) : ℝ)) * ((N - (k + k) : ℕ) : ℝ)))
    have hle_m := Nat.le_of_dvd (by omega : 0 < m - (k + k))
      (hcop.dvd_of_dvd_mul_right ⟨(j - (k + k)) * 4, by linarith⟩)
    have hm_eq : m - (k + k) = k + k := by omega
    rw [hm_eq] at hnat
    have hodd := Nat.mul_left_cancel (by omega : 0 < k + k) (by linarith : (k + k) * (k + k + 1) =
      (k + k) * ((j - (k + k)) * 4)); omega
  · rw [hjp, div_eq_div_iff (by positivity) hD1_pos.ne',
      Nat.cast_sub (by omega : 1 ≤ k + k)] at hm
    have hint : (2 * ((m - (k + k) : ℕ) : ℤ) - ((k + k : ℤ) - 1)) =
        4 * ((j - (k + k) : ℕ) : ℤ) := by
      exact_mod_cast (mul_right_cancel₀ hD1_pos.ne' (by push_cast at hm ⊢; linarith :
        (2 * ((m - (k + k) : ℕ) : ℝ) - (((k + k : ℕ) : ℝ) - 1)) * ((N - (k + k) : ℕ) : ℝ) =
        4 * ((j - (k + k) : ℕ) : ℝ) * ((N - (k + k) : ℕ) : ℝ)))
    omega
  · have hm_gt3 : 2 * N - 1 - (k + k) < m := Nat.lt_of_not_ge h3
    rw [hjp, one_sub_div (by positivity), div_eq_div_iff (by positivity) hD1_pos.ne'] at hm
    have hcancel : 4 * ((k + k : ℕ) : ℝ) * ((N - (k + k) : ℕ) : ℝ) -
        ((2 * N - 1 - m : ℕ) : ℝ) * ((k + k + 1 : ℕ) : ℝ) =
        ((j - (k + k) : ℕ) : ℝ) * (4 * ((k + k : ℕ) : ℝ)) := by
      apply mul_right_cancel₀ hD1_pos.ne'; linarith
    rw [Nat.cast_sub (by omega : k + k ≤ N), Nat.cast_sub (by omega : k + k ≤ j)] at hcancel
    have hnat : (2 * N - 1 - m) * (k + k + 1) = (N - j) * (4 * (k + k)) := by
      exact_mod_cast (by rw [Nat.cast_sub hj2.le]; push_cast at hcancel ⊢; linarith :
        ((2 * N - 1 - m : ℕ) : ℝ) * ((k + k + 1 : ℕ) : ℝ) =
        ((N - j : ℕ) : ℝ) * (4 * ((k + k : ℕ) : ℝ)))
    have hle_m := Nat.le_of_dvd (Nat.pos_of_mul_pos_right (hnat ▸ Nat.mul_pos (by omega : 0 < N - j)
      (by omega : 0 < 4 * (k + k)))) (hcop.dvd_of_dvd_mul_right ⟨(N - j) * 4, by linarith⟩)
    omega
  · linarith

/-- **Explicit `p = 2, N = 5` Bézier mesh non-alignment theorem (Section III.E)**:
the interior primal knots `{1/3, 2/3}` (`primalUniformKnot 2 5 3` and `primalUniformKnot 2 5 4`)
are disjoint from `Set.range (clippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5))`. -/
theorem bezier_mesh_nonalignment_two_five :
    primalUniformKnot 2 5 3 = 1 / 3 ∧ primalUniformKnot 2 5 4 = 2 / 3 ∧
      ({(1 / 3 : ℝ), 2 / 3} : Set ℝ) ∩
        Set.range (clippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) = ∅ := by
  have hk3 : primalUniformKnot 2 5 3 = 1 / 3 := by
    rw [primalUniformKnot_of_mem_Icc (by decide) ⟨by decide, by decide⟩]; norm_num
  have hk4 : primalUniformKnot 2 5 4 = 2 / 3 := by
    rw [primalUniformKnot_of_mem_Icc (by decide) ⟨by decide, by decide⟩]; norm_num
  refine ⟨hk3, hk4, Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ ?_⟩
  rcases hx1 with rfl | rfl
  · exact primalUniformKnot_notMem_range_clippedRefinedKnot_of_even
      (p := 2) (N := 5) (j := 3) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)
      (hk3.symm ▸ hx2)
  · exact primalUniformKnot_notMem_range_clippedRefinedKnot_of_even
      (p := 2) (N := 5) (j := 4) (by decide) ⟨1, rfl⟩ (by decide) (by decide) (by decide)
      (hk4.symm ▸ hx2)

end BezierMeshNonAlignment

end Papers.arxiv_2607_08848
