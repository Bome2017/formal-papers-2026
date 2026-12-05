module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.ConvexSolvers

/-!
# Standard Constrained ADMM for Skew-Constrained Stencil Learning

Formalization of the standard constrained ADMM splitting scheme in Section 3.2 (`sec:learning`,
`\eqref{eq:full-qP}`–`\eqref{eq:kkt}`, general active equality constraints `G w = h`) of
Victory C. Obieke and Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative
Operators from Noisy Data for Maxwell's Equations* (`arXiv:2601.01902v7`,
`main_inline_references.tex`).

## Main declarations

* **General equality-constrained ADMM KKT system (`\eqref{eq:kkt}`, `G w = h`)**:
  `Papers.arxiv_2601_01902.admmKKTMatrix`, `Papers.arxiv_2601_01902.admmKKTRhs`,
  `Papers.arxiv_2601_01902.isUnit_det_admmKKTMatrix`,
  `Papers.arxiv_2601_01902.admmKKTPrimal`, `Papers.arxiv_2601_01902.admmKKTDual`,
  `Papers.arxiv_2601_01902.admmKKT_mulVec_primal_dual`,
  `Papers.arxiv_2601_01902.admmKKTPrimal_kkt_stationarity`,
  `Papers.arxiv_2601_01902.admmKKTPrimal_mem_affine`,
  `Papers.arxiv_2601_01902.admmAugLag`, and
  `Papers.arxiv_2601_01902.isMinOn_admmAugLag_iff_eq_admmKKTPrimal`.
* **Skew-constrained ADMM specialization (`\eqref{eq:full-qP}`–`\eqref{eq:kkt}`)**:
  `Papers.arxiv_2601_01902.isUnit_det_admmKKTMatrix_constraintMatrix`,
  `Papers.arxiv_2601_01902.admmPrimalUpdate`, `Papers.arxiv_2601_01902.admmDualMult`,
  `Papers.arxiv_2601_01902.admmKKTMatrix_mulVec_primal_dual`,
  `Papers.arxiv_2601_01902.admmPrimalUpdate_kkt_stationarity`,
  `Papers.arxiv_2601_01902.admmPrimalUpdate_mem_eqFeasibleSet`,
  `Papers.arxiv_2601_01902.isMinOn_admmAugLag_iff_eq_admmPrimalUpdate`,
  `Papers.arxiv_2601_01902.admmStep`,
  `Papers.arxiv_2601_01902.admmStep_fixedPoint_isMinOn`, and
  `Papers.arxiv_2601_01902.admmStep_fixedPoint_eq_unique_qp_min`.

## Source correspondence

* Section 3.2 (`sec:learning`, `main_inline_references.tex:394-435`):
  * General equality-constrained ADMM KKT system `\eqref{eq:kkt}` for `G w = h` and fixed-point
    optimality for `\eqref{eq:full-qP}`: `admmKKTMatrix`, `admmKKTRhs`, `isUnit_det_admmKKTMatrix`,
    `admmKKTPrimal`, `admmKKTDual`, `admmKKT_mulVec_primal_dual`,
    `admmKKTPrimal_kkt_stationarity`, `admmKKTPrimal_mem_affine`, `admmPrimalUpdate`,
    `admmDualMult`, `admmAugLag`, `isMinOn_admmAugLag_iff_eq_admmKKTPrimal`, `admmStep`,
    `admmStep_fixedPoint_isMinOn`, `admmStep_fixedPoint_eq_unique_qp_min`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

/-! ### Private Euclidean and Algebraic Helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext i
    have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg (v j)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i))
  · rintro rfl; simp

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_add_self_expand {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end PrivateHelpers

/-! ### Standard Constrained ADMM and General KKT System (`Section 3.2`, `\eqref{eq:kkt}`) -/

section ADMM

/-- ADMM KKT saddle-point matrix `[[Aᵀ A + (lam + rho) I, Cᵀ], [C, 0]]` (`\eqref{eq:kkt}`). -/
def admmKKTMatrix {m p : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (C : Matrix p (StencilIdx R) ℝ)
    (lam rho : ℝ) : Matrix (StencilIdx R ⊕ p) (StencilIdx R ⊕ p) ℝ :=
  Matrix.fromBlocks (Aᵀ * A + (lam + rho) • 1) Cᵀ C 0

/-- Definitional formula for `admmKKTMatrix`. -/
theorem admmKKTMatrix_def {m p : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (C : Matrix p (StencilIdx R) ℝ)
    (lam rho : ℝ) :
    admmKKTMatrix A C lam rho = Matrix.fromBlocks (Aᵀ * A + (lam + rho) • 1) Cᵀ C 0 := by rfl

/-- ADMM KKT right-hand side vector `Sum.elim (Aᵀ *ᵥ b + rho • (z - u)) d` (`\eqref{eq:kkt}`). -/
def admmKKTRhs {m p : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : p → ℝ)
    (rho : ℝ) (z u : StencilIdx R → ℝ) : StencilIdx R ⊕ p → ℝ :=
  Sum.elim (Aᵀ *ᵥ b + rho • (z - u)) d

/-- Definitional formula for `admmKKTRhs`. -/
theorem admmKKTRhs_def {m p : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : p → ℝ)
    (rho : ℝ) (z u : StencilIdx R → ℝ) :
    admmKKTRhs A b d rho z u = Sum.elim (Aᵀ *ᵥ b + rho • (z - u)) d := by rfl

/-- Invertibility of the ADMM KKT matrix whenever `0 < lam + rho` and `IsUnit (C * Cᵀ).det`. -/
theorem isUnit_det_admmKKTMatrix {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) {C : Matrix p (StencilIdx R) ℝ}
    (hC : IsUnit (C * Cᵀ).det) {lam rho : ℝ} (hpos : 0 < lam + rho) :
    IsUnit (admmKKTMatrix A C lam rho).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : StencilIdx R → ℝ := v ∘ Sum.inl; let η : p → ℝ := v ∘ Sum.inr
  have hv_elim : Sum.elim w η = v := by ext (ℓ | k) <;> rfl
  rw [admmKKTMatrix_def, ← hv_elim, Matrix.fromBlocks_mulVec] at hv_mul
  have hrow1 : (Aᵀ * A + (lam + rho) • (1 : Matrix (StencilIdx R) (StencilIdx R) ℝ)) *ᵥ w +
      Cᵀ *ᵥ η = 0 := by ext ℓ; simpa using congrFun hv_mul (Sum.inl ℓ)
  have hrow2 : C *ᵥ w = 0 := by ext k; simpa using congrFun hv_mul (Sum.inr k)
  have hdot := congrArg (· ⬝ᵥ w) hrow1
  rw [zero_dotProduct, add_dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_transpose_mulVec, hrow2, dotProduct_zero,
    add_zero] at hdot
  have hAw_nn : 0 ≤ (A *ᵥ w) ⬝ᵥ (A *ᵥ w) := dotProduct_self_nonneg _
  have hw_nn : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg _
  have hw0 : w = 0 := (dotProduct_self_eq_zero_iff w).mp (by nlinarith)
  rw [hw0, Matrix.mulVec_zero, zero_add] at hrow1
  have hCC : (C * Cᵀ) *ᵥ η = 0 := by rw [← Matrix.mulVec_mulVec, hrow1, Matrix.mulVec_zero]
  have hη0 : η = 0 := by
    have hinv := congrArg ((C * Cᵀ)⁻¹ *ᵥ ·) hCC
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv; exact hinv
  apply hv_ne; rw [← hv_elim, hw0, hη0]; ext (ℓ | k) <;> rfl

/-- General ADMM primal `w`-update obtained from the KKT system `\eqref{eq:kkt}` for arbitrary
active equality constraints `G *ᵥ w = h`. -/
noncomputable def admmKKTPrimal {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) ∘ Sum.inl

/-- Definitional formula for `admmKKTPrimal`. -/
theorem admmKKTPrimal_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) :
    admmKKTPrimal A b G h lam rho z u =
      ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) ∘ Sum.inl := by rfl

/-- Pointwise evaluation of `admmKKTPrimal`. -/
@[simp, grind =] theorem admmKKTPrimal_apply {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ) (lam rho : ℝ) (z u : StencilIdx R → ℝ)
    (ℓ : StencilIdx R) :
    admmKKTPrimal A b G h lam rho z u ℓ =
      ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) (Sum.inl ℓ) := by rfl

/-- General ADMM equality-constraint Lagrange multiplier `μ` from `\eqref{eq:kkt}` for
`G *ᵥ w = h`. -/
noncomputable def admmKKTDual {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) : p → ℝ :=
  ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) ∘ Sum.inr

/-- Definitional formula for `admmKKTDual`. -/
theorem admmKKTDual_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) :
    admmKKTDual A b G h lam rho z u =
      ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) ∘ Sum.inr := by rfl

/-- Pointwise evaluation of `admmKKTDual`. -/
@[simp, grind =] theorem admmKKTDual_apply {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    (G : Matrix p (StencilIdx R) ℝ) (h : p → ℝ) (lam rho : ℝ) (z u : StencilIdx R → ℝ)
    (k : p) :
    admmKKTDual A b G h lam rho z u k =
      ((admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u) (Sum.inr k) := by rfl

/-- Exact KKT equation `\eqref{eq:kkt}` satisfied by `(admmKKTPrimal, admmKKTDual)` for any
full-row-rank active equality constraint `G *ᵥ w = h` whenever `0 < lam + rho`. -/
theorem admmKKT_mulVec_primal_dual {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    {G : Matrix p (StencilIdx R) ℝ} (hG : IsUnit (G * Gᵀ).det) (h : p → ℝ)
    {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : StencilIdx R → ℝ) :
    admmKKTMatrix A G lam rho *ᵥ
        Sum.elim (admmKKTPrimal A b G h lam rho z u) (admmKKTDual A b G h lam rho z u) =
      admmKKTRhs A b h rho z u := by
  let sol := (admmKKTMatrix A G lam rho)⁻¹ *ᵥ admmKKTRhs A b h rho z u
  have helim : Sum.elim (admmKKTPrimal A b G h lam rho z u)
      (admmKKTDual A b G h lam rho z u) = sol := by ext (ℓ | k) <;> rfl
  rw [helim, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_admmKKTMatrix A hG hpos), Matrix.one_mulVec]

/-- Stationarity component of the general KKT system `\eqref{eq:kkt}`:
`∇f(w') + ρ (w' - z + u) + Gᵀ μ' = 0`. -/
theorem admmKKTPrimal_kkt_stationarity {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    {G : Matrix p (StencilIdx R) ℝ} (hG : IsUnit (G * Gᵀ).det) (h : p → ℝ)
    {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : StencilIdx R → ℝ) :
    lsGrad A b lam (admmKKTPrimal A b G h lam rho z u) +
        rho • (admmKKTPrimal A b G h lam rho z u - z + u) +
        Gᵀ *ᵥ admmKKTDual A b G h lam rho z u = 0 := by
  have hkkt := admmKKT_mulVec_primal_dual A b hG h hpos z u
  rw [admmKKTMatrix_def, admmKKTRhs_def, Matrix.fromBlocks_mulVec] at hkkt
  have htop : (Aᵀ * A + (lam + rho) • (1 : Matrix (StencilIdx R) (StencilIdx R) ℝ)) *ᵥ
          admmKKTPrimal A b G h lam rho z u +
        Gᵀ *ᵥ admmKKTDual A b G h lam rho z u =
      Aᵀ *ᵥ b + rho • (z - u) := by ext ℓ; simpa using congrFun hkkt (Sum.inl ℓ)
  ext ℓ
  have hℓ := congrFun htop ℓ
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hℓ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hℓ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul, lsGrad_apply]
  have hlin : (Aᵀ *ᵥ (A *ᵥ admmKKTPrimal A b G h lam rho z u - b)) ℓ =
      (Aᵀ *ᵥ (A *ᵥ admmKKTPrimal A b G h lam rho z u)) ℓ - (Aᵀ *ᵥ b) ℓ := by
    rw [Matrix.mulVec_sub]; rfl
  rw [hlin]; linarith

/-- Feasibility of `admmKKTPrimal` in the affine constraint set `{w | G *ᵥ w = h}`
(`\eqref{eq:kkt}`). -/
theorem admmKKTPrimal_mem_affine {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    {G : Matrix p (StencilIdx R) ℝ} (hG : IsUnit (G * Gᵀ).det) (h : p → ℝ)
    {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : StencilIdx R → ℝ) :
    admmKKTPrimal A b G h lam rho z u ∈ {w : StencilIdx R → ℝ | G *ᵥ w = h} := by
  change G *ᵥ admmKKTPrimal A b G h lam rho z u = h
  have hkkt := admmKKT_mulVec_primal_dual A b hG h hpos z u
  rw [admmKKTMatrix_def, admmKKTRhs_def, Matrix.fromBlocks_mulVec] at hkkt
  ext k; simpa using congrFun hkkt (Sum.inr k)

/-- Invertibility of the ADMM KKT matrix for `constraintMatrix R` (`0 ≤ lam`, `0 < rho`). -/
theorem isUnit_det_admmKKTMatrix_constraintMatrix {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) :
    IsUnit (admmKKTMatrix A (constraintMatrix R) lam rho).det :=
  isUnit_det_admmKKTMatrix A (isUnit_det_constraintMatrix_mul_transpose R)
    (add_pos_of_nonneg_of_pos hlam hrho)

/-- ADMM primal `w`-update obtained from the KKT system with `constraintMatrix R`. -/
noncomputable def admmPrimalUpdate {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) : StencilIdx R → ℝ :=
  admmKKTPrimal A b (constraintMatrix R) d lam rho z u

/-- Definitional formula for `admmPrimalUpdate`. -/
theorem admmPrimalUpdate_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) :
    admmPrimalUpdate A b d lam rho z u =
      ((admmKKTMatrix A (constraintMatrix R) lam rho)⁻¹ *ᵥ
        admmKKTRhs A b d rho z u) ∘ Sum.inl := by rfl

/-- Pointwise evaluation of `admmPrimalUpdate`. -/
@[simp, grind =] theorem admmPrimalUpdate_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) (ℓ : StencilIdx R) :
    admmPrimalUpdate A b d lam rho z u ℓ =
      ((admmKKTMatrix A (constraintMatrix R) lam rho)⁻¹ *ᵥ
        admmKKTRhs A b d rho z u) (Sum.inl ℓ) := by rfl

/-- ADMM equality-constraint Lagrange multiplier `η` from the KKT system. -/
noncomputable def admmDualMult {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) : Fin (R + 1) → ℝ :=
  admmKKTDual A b (constraintMatrix R) d lam rho z u

/-- Definitional formula for `admmDualMult`. -/
theorem admmDualMult_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) :
    admmDualMult A b d lam rho z u =
      ((admmKKTMatrix A (constraintMatrix R) lam rho)⁻¹ *ᵥ
        admmKKTRhs A b d rho z u) ∘ Sum.inr := by rfl

/-- Pointwise evaluation of `admmDualMult`. -/
@[simp, grind =] theorem admmDualMult_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho : ℝ) (z u : StencilIdx R → ℝ) (k : Fin (R + 1)) :
    admmDualMult A b d lam rho z u k =
      ((admmKKTMatrix A (constraintMatrix R) lam rho)⁻¹ *ᵥ
        admmKKTRhs A b d rho z u) (Sum.inr k) := by rfl

/-- Exact KKT equation satisfied by `(admmPrimalUpdate, admmDualMult)`. -/
theorem admmKKTMatrix_mulVec_primal_dual {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (z u : StencilIdx R → ℝ) :
    admmKKTMatrix A (constraintMatrix R) lam rho *ᵥ
        Sum.elim (admmPrimalUpdate A b d lam rho z u) (admmDualMult A b d lam rho z u) =
      admmKKTRhs A b d rho z u :=
  admmKKT_mulVec_primal_dual A b (isUnit_det_constraintMatrix_mul_transpose R) d
    (add_pos_of_nonneg_of_pos hlam hrho) z u

/-- Stationarity component of the ADMM KKT system: `∇f(w') + ρ (w' - z + u) + Cᵀ η' = 0`. -/
theorem admmPrimalUpdate_kkt_stationarity {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (z u : StencilIdx R → ℝ) :
    lsGrad A b lam (admmPrimalUpdate A b d lam rho z u) +
        rho • (admmPrimalUpdate A b d lam rho z u - z + u) +
        (constraintMatrix R)ᵀ *ᵥ admmDualMult A b d lam rho z u = 0 :=
  admmKKTPrimal_kkt_stationarity A b (isUnit_det_constraintMatrix_mul_transpose R) d
    (add_pos_of_nonneg_of_pos hlam hrho) z u

/-- Feasibility of `admmPrimalUpdate` in `eqFeasibleSet R d`. -/
theorem admmPrimalUpdate_mem_eqFeasibleSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (z u : StencilIdx R → ℝ) :
    admmPrimalUpdate A b d lam rho z u ∈ eqFeasibleSet R d :=
  mem_eqFeasibleSet.mpr
    (admmKKTPrimal_mem_affine A b (isUnit_det_constraintMatrix_mul_transpose R) d
      (add_pos_of_nonneg_of_pos hlam hrho) z u)

/-- Scaled augmented Lagrangian subproblem objective for the ADMM `w`-update. -/
noncomputable def admmAugLag {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam rho : ℝ)
    (z u w : StencilIdx R → ℝ) : ℝ :=
  lsObj A b lam w + (rho / 2 : ℝ) * ((w - z + u) ⬝ᵥ (w - z + u))

/-- Definitional formula for `admmAugLag`. -/
theorem admmAugLag_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam rho : ℝ)
    (z u w : StencilIdx R → ℝ) :
    admmAugLag A b lam rho z u w =
      lsObj A b lam w + (rho / 2 : ℝ) * ((w - z + u) ⬝ᵥ (w - z + u)) := by rfl

/-- Pointwise evaluation of `admmAugLag`. -/
@[simp, grind =] theorem admmAugLag_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam rho : ℝ)
    (z u w : StencilIdx R → ℝ) :
    admmAugLag A b lam rho z u w =
      lsObj A b lam w + (rho / 2 : ℝ) * ((w - z + u) ⬝ᵥ (w - z + u)) := by rfl

private theorem admmAugLag_add_eq {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam rho : ℝ) (z u w v : StencilIdx R → ℝ) :
    admmAugLag A b lam rho z u (w + v) =
      admmAugLag A b lam rho z u w + (lsGrad A b lam w + rho • (w - z + u)) ⬝ᵥ v +
        (1 / 2 : ℝ) * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) + ((lam + rho) / 2 : ℝ) * (v ⬝ᵥ v) := by
  have hsplit : (w + v) - z + u = (w - z + u) + v := by ext ℓ; simp; ring
  have hquad : (w - z + u + v) ⬝ᵥ (w - z + u + v) =
      (w - z + u) ⬝ᵥ (w - z + u) + 2 * ((w - z + u) ⬝ᵥ v) + v ⬝ᵥ v :=
    dotProduct_add_self_expand _ _
  have hgrad_dot : (lsGrad A b lam w + rho • (w - z + u)) ⬝ᵥ v =
      lsGrad A b lam w ⬝ᵥ v + rho * ((w - z + u) ⬝ᵥ v) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [admmAugLag_apply, admmAugLag_apply, lsObj_add_eq, hsplit, hquad, hgrad_dot]; ring

private theorem admmAugLag_eq_admmKKTPrimal_add {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    {G : Matrix p (StencilIdx R) ℝ} (hG : IsUnit (G * Gᵀ).det) (h : p → ℝ)
    {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : StencilIdx R → ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ {v : StencilIdx R → ℝ | G *ᵥ v = h}) :
    admmAugLag A b lam rho z u w =
      admmAugLag A b lam rho z u (admmKKTPrimal A b G h lam rho z u) +
        (1 / 2 : ℝ) * ((A *ᵥ (w - admmKKTPrimal A b G h lam rho z u)) ⬝ᵥ
          (A *ᵥ (w - admmKKTPrimal A b G h lam rho z u))) +
        ((lam + rho) / 2 : ℝ) * ((w - admmKKTPrimal A b G h lam rho z u) ⬝ᵥ
          (w - admmKKTPrimal A b G h lam rho z u)) := by
  let w' := admmKKTPrimal A b G h lam rho z u
  let μ' := admmKKTDual A b G h lam rho z u
  have hexp := admmAugLag_add_eq A b lam rho z u w' (w - w')
  rw [show w' + (w - w') = w by ext ℓ; simp] at hexp
  have hstat : lsGrad A b lam w' + rho • (w' - z + u) = -(Gᵀ *ᵥ μ') :=
    eq_neg_of_add_eq_zero_left (admmKKTPrimal_kkt_stationarity A b hG h hpos z u)
  have hw_eq : G *ᵥ w = h := hw
  have hw'_eq : G *ᵥ w' = h := admmKKTPrimal_mem_affine A b hG h hpos z u
  have horth : (lsGrad A b lam w' + rho • (w' - z + u)) ⬝ᵥ (w - w') = 0 := by
    rw [hstat, neg_dotProduct, dotProduct_transpose_mulVec, Matrix.mulVec_sub, hw_eq, hw'_eq,
      sub_self, dotProduct_zero, neg_zero]
  rw [horth, add_zero] at hexp; exact hexp

/-- For any full-row-rank equality constraint `G *ᵥ w = h` (`\eqref{eq:kkt}`), `admmKKTPrimal` is
the unique minimizer of `admmAugLag A b lam rho z u` on `{v | G *ᵥ v = h}` whenever
`0 < lam + rho`. -/
theorem isMinOn_admmAugLag_iff_eq_admmKKTPrimal {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    {G : Matrix p (StencilIdx R) ℝ} (hG : IsUnit (G * Gᵀ).det) (h : p → ℝ)
    {lam rho : ℝ} (hpos : 0 < lam + rho) (z u : StencilIdx R → ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ {v : StencilIdx R → ℝ | G *ᵥ v = h}) :
    IsMinOn (admmAugLag A b lam rho z u) {v : StencilIdx R → ℝ | G *ᵥ v = h} w ↔
      w = admmKKTPrimal A b G h lam rho z u := by
  constructor
  · intro hmin
    have hle : admmAugLag A b lam rho z u w ≤
        admmAugLag A b lam rho z u (admmKKTPrimal A b G h lam rho z u) :=
      hmin (admmKKTPrimal_mem_affine A b hG h hpos z u)
    rw [admmAugLag_eq_admmKKTPrimal_add A b hG h hpos z u hw] at hle
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((A *ᵥ (w - admmKKTPrimal A b G h lam rho z u)) ⬝ᵥ
        (A *ᵥ (w - admmKKTPrimal A b G h lam rho z u))) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    have h2 : 0 ≤ (w - admmKKTPrimal A b G h lam rho z u) ⬝ᵥ
        (w - admmKKTPrimal A b G h lam rho z u) := dotProduct_self_nonneg _
    have hhalf : 0 < (lam + rho) / 2 := half_pos hpos
    have hmul_le : ((lam + rho) / 2) * ((w - admmKKTPrimal A b G h lam rho z u) ⬝ᵥ
        (w - admmKKTPrimal A b G h lam rho z u)) ≤ 0 := by linarith
    have hsq : (w - admmKKTPrimal A b G h lam rho z u) ⬝ᵥ
        (w - admmKKTPrimal A b G h lam rho z u) = 0 := le_antisymm (by nlinarith) h2
    exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff _).mp hsq)
  · rintro rfl v hv
    change admmAugLag A b lam rho z u (admmKKTPrimal A b G h lam rho z u) ≤
      admmAugLag A b lam rho z u v
    rw [admmAugLag_eq_admmKKTPrimal_add A b hG h hpos z u hv]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((A *ᵥ (v - admmKKTPrimal A b G h lam rho z u)) ⬝ᵥ
        (A *ᵥ (v - admmKKTPrimal A b G h lam rho z u))) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    have h2 : 0 ≤ ((lam + rho) / 2 : ℝ) * ((v - admmKKTPrimal A b G h lam rho z u) ⬝ᵥ
        (v - admmKKTPrimal A b G h lam rho z u)) :=
      mul_nonneg (by linarith) (dotProduct_self_nonneg _); linarith

/-- `admmPrimalUpdate` is the unique minimizer of `admmAugLag A b lam rho z u` on
`eqFeasibleSet R d` when `0 ≤ lam` and `0 < rho`. -/
theorem isMinOn_admmAugLag_iff_eq_admmPrimalUpdate {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {d : Fin (R + 1) → ℝ}
    {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (z u : StencilIdx R → ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R d) :
    IsMinOn (admmAugLag A b lam rho z u) (eqFeasibleSet R d) w ↔
      w = admmPrimalUpdate A b d lam rho z u := by
  rw [eqFeasibleSet_def]
  exact isMinOn_admmAugLag_iff_eq_admmKKTPrimal A b (isUnit_det_constraintMatrix_mul_transpose R) d
    (add_pos_of_nonneg_of_pos hlam hrho) z u (mem_eqFeasibleSet.mp hw)

/-- One full ADMM iteration `(w, z, u) ↦ (w', z', u')`
(`Section 3.2`, `\eqref{eq:full-qP}`–`\eqref{eq:kkt}`). -/
noncomputable def admmStep {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho M : ℝ) (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ) :=
  let w' := admmPrimalUpdate A b d lam rho state.2.1 state.2.2
  let z' := projBox M (w' + state.2.2)
  (w', z', state.2.2 + (w' - z'))

/-- Definitional formula for `admmStep`. -/
theorem admmStep_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    (lam rho M : ℝ) (w z u : StencilIdx R → ℝ) :
    admmStep A b d lam rho M (w, z, u) =
      let w' := admmPrimalUpdate A b d lam rho z u
      let z' := projBox M (w' + u)
      (w', z', u + (w' - z')) := by rfl

/-- First component of `admmStep` equals `admmPrimalUpdate`. -/
@[simp, grind =] theorem admmStep_fst {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ) (lam rho M : ℝ)
    (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (admmStep A b d lam rho M state).1 =
      admmPrimalUpdate A b d lam rho state.2.1 state.2.2 := by rfl

/-- Second component of `admmStep` equals box clipping of `w' + u`. -/
@[simp, grind =] theorem admmStep_snd_fst {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ) (lam rho M : ℝ)
    (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (admmStep A b d lam rho M state).2.1 =
      projBox M (admmPrimalUpdate A b d lam rho state.2.1 state.2.2 + state.2.2) := by rfl

/-- Third component of `admmStep` equals `u + (w' - z')`. -/
@[simp, grind =] theorem admmStep_snd_snd {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ) (lam rho M : ℝ)
    (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (admmStep A b d lam rho M state).2.2 = state.2.2 +
      (admmPrimalUpdate A b d lam rho state.2.1 state.2.2 -
        projBox M (admmPrimalUpdate A b d lam rho state.2.1 state.2.2 + state.2.2)) := by rfl

/-- Invariant of `admmStep`: the updated `w'` lies in `eqFeasibleSet R d`. -/
theorem admmStep_fst_mem_eqFeasibleSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (M : ℝ)
    (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (admmStep A b d lam rho M state).1 ∈ eqFeasibleSet R d :=
  admmPrimalUpdate_mem_eqFeasibleSet A b d hlam hrho state.2.1 state.2.2

/-- Invariant of `admmStep`: the updated `z'` lies in `boxSet R M` when `0 ≤ M`. -/
theorem admmStep_snd_fst_mem_boxSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ) (lam rho : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (state : (StencilIdx R → ℝ) × (StencilIdx R → ℝ) × (StencilIdx R → ℝ)) :
    (admmStep A b d lam rho M state).2.1 ∈ boxSet R M :=
  projBox_mem_boxSet hM _

/-- ADMM fixed-point optimality theorem (`Section 3.2`, `\eqref{eq:full-qP}`). -/
theorem admmStep_fixedPoint_isMinOn {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho M : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho) (hM : 0 ≤ M)
    {w z u : StencilIdx R → ℝ}
    (hfix : admmStep A b d lam rho M (w, z, u) = (w, z, u)) :
    w = z ∧ w ∈ qpFeasibleSet R d M ∧ IsMinOn (lsObj A b lam) (qpFeasibleSet R d M) w := by
  have hw_eq : admmPrimalUpdate A b d lam rho z u = w := by simpa using congrArg Prod.fst hfix
  have hz_eq : projBox M (admmPrimalUpdate A b d lam rho z u + u) = z := by
    simpa using congrArg (Prod.fst ∘ Prod.snd) hfix
  have hu_eq : u + (admmPrimalUpdate A b d lam rho z u -
      projBox M (admmPrimalUpdate A b d lam rho z u + u)) = u := by
    simpa using congrArg (Prod.snd ∘ Prod.snd) hfix
  have hz_w : projBox M (w + u) = z := hw_eq ▸ hz_eq; rw [hw_eq] at hu_eq; rw [hz_w] at hu_eq
  have hwz : w = z := sub_eq_zero.mp (add_eq_left.mp hu_eq)
  have hw_eqF : w ∈ eqFeasibleSet R d :=
    hw_eq ▸ admmPrimalUpdate_mem_eqFeasibleSet A b d hlam hrho z u
  have hw_box : w ∈ boxSet R M := by rw [hwz, ← hz_eq]; exact projBox_mem_boxSet hM _
  have hw_qp : w ∈ qpFeasibleSet R d M := mem_qpFeasibleSet.mpr ⟨hw_eqF, hw_box⟩
  refine ⟨hwz, hw_qp, fun v hv ↦ ?_⟩
  have hv' := mem_qpFeasibleSet.mp hv
  have hkkt := admmPrimalUpdate_kkt_stationarity A b d hlam hrho z u
  rw [hw_eq, show w - z + u = u by rw [← hwz, sub_self, zero_add]] at hkkt
  have hgrad_eq : lsGrad A b lam w =
      -(rho • u + (constraintMatrix R)ᵀ *ᵥ admmDualMult A b d lam rho z u) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hkkt)
  have hvi := sub_projBox_dotProduct_le_zero (w + u) hv'.2
  rw [show projBox M (w + u) = w from hz_w.trans hwz.symm, add_sub_cancel_left] at hvi
  have hgrad_nn : 0 ≤ lsGrad A b lam w ⬝ᵥ (v - w) := by
    rw [hgrad_eq, neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_transpose_mulVec, Matrix.mulVec_sub, mem_eqFeasibleSet.mp hv'.1,
      mem_eqFeasibleSet.mp hw_eqF, sub_self, dotProduct_zero, add_zero]
    have hnonpos : u ⬝ᵥ (v - w) ≤ 0 := hvi
    nlinarith [hrho.le]
  have hexp := lsObj_add_eq A b lam w (v - w); rw [show w + (v - w) = v by ext ℓ; simp] at hexp
  have hnn1 : 0 ≤ (1 / 2 : ℝ) * ((A *ᵥ (v - w)) ⬝ᵥ (A *ᵥ (v - w))) :=
    mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
  have hnn2 : 0 ≤ (lam / 2 : ℝ) * ((v - w) ⬝ᵥ (v - w)) :=
    mul_nonneg (by positivity) (dotProduct_self_nonneg _)
  change lsObj A b lam w ≤ lsObj A b lam v; linarith

/-- Uniqueness identification for ADMM fixed points when `0 < lam`. -/
theorem admmStep_fixedPoint_eq_unique_qp_min {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (d : Fin (R + 1) → ℝ)
    {lam rho M : ℝ} (hlam : 0 < lam) (hrho : 0 < rho) (hM : 0 ≤ M)
    {w z u wStar : StencilIdx R → ℝ}
    (hfix : admmStep A b d lam rho M (w, z, u) = (w, z, u))
    (hwStar : wStar ∈ qpFeasibleSet R d M)
    (hmin : ∀ v ∈ qpFeasibleSet R d M, lsObj A b lam wStar ≤ lsObj A b lam v) :
    w = wStar := by
  obtain ⟨_, hw_qp, hw_min⟩ := admmStep_fixedPoint_isMinOn A b d hlam.le hrho hM hfix
  exact (existsUnique_isMinOn_qp A b hlam ⟨wStar, hwStar⟩).unique
    ⟨hw_qp, fun v hv ↦ hw_min hv⟩ ⟨hwStar, hmin⟩

end ADMM

end Papers.arxiv_2601_01902
