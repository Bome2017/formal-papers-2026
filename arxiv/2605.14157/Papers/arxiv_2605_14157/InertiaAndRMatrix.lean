module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.InertiaBounds
public import Papers.arxiv_2605_14157.SpectralHelpers

/-!
# Double Saddle-Point Inertia, R-Matrix Estimates, and Classical Spectral Inclusion

Inertia of symmetric double saddle-point matrices (Lemma 2), the block R-matrix quadratic-form
technique (Section 4.3.1), and classical $2 \times 2$ saddle-point eigenvalue inclusion intervals
(Lemma 3) from Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`, Sections 4.3, 4.3.1, and
4.3.2), formalized on `(n₁ ⊕ n₂) ⊕ n₃` and `Matrix.fromBlocks` under standard Lean axioms.

## Main declarations

- **Inertia (Lemma 2)**: `inertia_arrowMatrix`, `card_pos_eigenvalues_arrowMatrix`,
  `card_neg_eigenvalues_arrowMatrix`, `inertia_tridiagMatrix`, `card_pos_eigenvalues_tridiagMatrix`,
  `card_neg_eigenvalues_tridiagMatrix`.
- **R-matrix technique (Section 4.3.1)**: `normVec`, `reducedUpperMatrix`, `reducedLowerMatrix`,
  `dotProduct_blockMatrix_le_reducedUpper`, `reducedLower_le_dotProduct_blockMatrix`,
  `eigenvalues_blockMatrix_le_maxEigenvalue_reducedUpper`,
  `minEigenvalue_reducedLower_le_eigenvalues_blockMatrix`, and block-arrow specializations
  `arrowMatrix_le_arrowReducedUpper_rayleigh`, `arrowReducedLower_le_arrowMatrix_rayleigh`,
  `eigenvalues_arrowMatrix_le_maxEigenvalue_arrowReducedUpper`,
  `minEigenvalue_arrowReducedLower_le_eigenvalues_arrowMatrix`.
- **Classical saddle-point inclusion (Lemma 3)**:
  `eigenvalues_classicalSaddlePoint_mem_Icc_union_rayleigh`,
  `eigenvalues_classicalSaddlePoint_mem_Icc_union`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3
  (Lemma 2 `\label{lem:inertia}`, lines 1165–1168), Section 4.3.1 (`\label{eqn:vtmv}`, lines
  1191–1253), and Section 4.3.2 (Lemma 3 `\label{lem:sp-eig-bounds}`, lines 1259–1274).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix
open scoped BigOperators Finset

/-! ### Lemma 2: Double Saddle-Point Matrix Inertia -/

section Inertia

private lemma card_eigenvalues_reindex_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {M : Matrix α α ℝ} {N : Matrix β β ℝ} (heq : Matrix.reindex e e M = N)
    (hM : M.IsHermitian) (hN : N.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    #{k : α | P (hM.eigenvalues k)} = #{k : β | P (hN.eigenvalues k)} := by
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  rw [card_eigenvalues_eq_card_eigenvaluesInc hM P,
    card_eigenvalues_eq_card_eigenvaluesInc hN P]
  have heigInc : (hM.reindex e).eigenvaluesInc = hN.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr heq (hM.reindex e) hN
  rw [← heigInc]
  refine Finset.card_bij (fun j _ ↦ Fin.cast hcard j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun i hi ↦ ⟨Fin.cast hcard.symm i, ?_, by ext; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [Matrix.IsHermitian.eigenvaluesInc_reindex]
    simpa using hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [Matrix.IsHermitian.eigenvaluesInc_reindex] at hi
    exact hi

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]

/-- **Lemma 2 (`\label{lem:inertia}`) for $\mathcal{A}$**: if $A_1, A_2, A_3 \succeq 0$ and
$\mathcal{A}$ is nonsingular, all eigenvalues of $\mathcal{A}$ are nonzero, with `card n₁`
positive eigenvalues and `card n₂ + card n₃` negative eigenvalues. -/
theorem inertia_arrowMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    (∀ k : (n₁ ⊕ n₂) ⊕ n₃, hM.eigenvalues k ≠ 0) ∧
      #{k : (n₁ ⊕ n₂) ⊕ n₃ | 0 < hM.eigenvalues k} = Fintype.card n₁ ∧
      #{k : (n₁ ⊕ n₂) ⊕ n₃ | hM.eigenvalues k < 0} = Fintype.card n₂ + Fintype.card n₃ := by
  classical
  let e : (n₁ ⊕ n₂) ⊕ n₃ ≃ n₁ ⊕ (n₂ ⊕ n₃) := Equiv.sumAssoc n₁ n₂ n₃
  let B : Matrix (n₂ ⊕ n₃) n₁ ℝ := Matrix.fromRows B₁ B₂
  let C : Matrix (n₂ ⊕ n₃) (n₂ ⊕ n₃) ℝ := Matrix.fromBlocks A₂ 0 0 A₃
  have heq : Matrix.reindex e e (arrowMatrix A₁ A₂ A₃ B₁ B₂) =
      Matrix.fromBlocks A₁ Bᵀ B (-C) := by
    rw [arrowMatrix_def, Matrix.fromBlocks3_def]
    ext r c
    rcases r with i | (j | k) <;> rcases c with i' | (j' | k') <;> simp [e, B, C]
  have hC : C.PosSemidef := posSemidef_fromBlocks_diag hA₂ hA₃
  have hS : (Matrix.fromBlocks A₁ Bᵀ B (-C)).IsHermitian :=
    Matrix.isHermitian_fromBlocks_saddle B hA₁.isHermitian hC.isHermitian
  have hUnitS : IsUnit (Matrix.fromBlocks A₁ Bᵀ B (-C)) := by
    rw [← heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  obtain ⟨_, hpos, hneg⟩ := Matrix.inertia_fromBlocks_saddle hA₁ hC hUnitS hS
  refine ⟨eigenvalues_ne_zero_of_isUnit hUnit hM, ?_, ?_⟩
  · rw [card_eigenvalues_reindex_eq e heq hM hS (0 < ·), hpos]
  · rw [card_eigenvalues_reindex_eq e heq hM hS (· < 0), hneg, Fintype.card_sum]

theorem card_pos_eigenvalues_arrowMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    #{k : (n₁ ⊕ n₂) ⊕ n₃ | 0 < hM.eigenvalues k} = Fintype.card n₁ :=
  (inertia_arrowMatrix B₁ B₂ hA₁ hA₂ hA₃ hUnit hM).2.1

theorem card_neg_eigenvalues_arrowMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_arrowMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    #{k : (n₁ ⊕ n₂) ⊕ n₃ | hM.eigenvalues k < 0} = Fintype.card n₂ + Fintype.card n₃ :=
  (inertia_arrowMatrix B₁ B₂ hA₁ hA₂ hA₃ hUnit hM).2.2

/-- **Lemma 2 (`\label{lem:inertia}`) for $\mathcal{T}$**: if $A_1, A_2, A_3 \succeq 0$ and
$\mathcal{T}$ is nonsingular, all eigenvalues of $\mathcal{T}$ are nonzero, with
`card n₁ + card n₃` positive eigenvalues and `card n₂` negative eigenvalues. -/
theorem inertia_tridiagMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    (∀ k : (n₁ ⊕ n₂) ⊕ n₃, hM.eigenvalues k ≠ 0) ∧
      #{k : (n₁ ⊕ n₂) ⊕ n₃ | 0 < hM.eigenvalues k} = Fintype.card n₁ + Fintype.card n₃ ∧
      #{k : (n₁ ⊕ n₂) ⊕ n₃ | hM.eigenvalues k < 0} = Fintype.card n₂ := by
  classical
  let e : (n₁ ⊕ n₂) ⊕ n₃ ≃ (n₁ ⊕ n₃) ⊕ n₂ :=
    (Equiv.sumAssoc n₁ n₂ n₃).trans
      ((Equiv.sumCongr (Equiv.refl n₁) (Equiv.sumComm n₂ n₃)).trans
        (Equiv.sumAssoc n₁ n₃ n₂).symm)
  let A₁₃ : Matrix (n₁ ⊕ n₃) (n₁ ⊕ n₃) ℝ := Matrix.fromBlocks A₁ 0 0 A₃
  let B : Matrix n₂ (n₁ ⊕ n₃) ℝ := Matrix.fromCols B₁ B₂ᵀ
  have heq : Matrix.reindex e e (tridiagMatrix A₁ A₂ A₃ B₁ B₂) =
      Matrix.fromBlocks A₁₃ Bᵀ B (-A₂) := by
    rw [tridiagMatrix_def, Matrix.fromBlocks3_def]
    ext r c
    rcases r with (i | k) | j <;> rcases c with (i' | k') | j' <;> simp [e, A₁₃, B]
  have hA₁₃ : A₁₃.PosSemidef := posSemidef_fromBlocks_diag hA₁ hA₃
  have hS : (Matrix.fromBlocks A₁₃ Bᵀ B (-A₂)).IsHermitian :=
    Matrix.isHermitian_fromBlocks_saddle B hA₁₃.isHermitian hA₂.isHermitian
  have hUnitS : IsUnit (Matrix.fromBlocks A₁₃ Bᵀ B (-A₂)) := by
    rw [← heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  obtain ⟨_, hpos, hneg⟩ := Matrix.inertia_fromBlocks_saddle hA₁₃ hA₂ hUnitS hS
  refine ⟨eigenvalues_ne_zero_of_isUnit hUnit hM, ?_, ?_⟩
  · rw [card_eigenvalues_reindex_eq e heq hM hS (0 < ·), hpos, Fintype.card_sum]
  · rw [card_eigenvalues_reindex_eq e heq hM hS (· < 0), hneg]

theorem card_pos_eigenvalues_tridiagMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    #{k : (n₁ ⊕ n₂) ⊕ n₃ | 0 < hM.eigenvalues k} = Fintype.card n₁ + Fintype.card n₃ :=
  (inertia_tridiagMatrix B₁ B₂ hA₁ hA₂ hA₃ hUnit hM).2.1

theorem card_neg_eigenvalues_tridiagMatrix {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {A₃ : Matrix n₃ n₃ ℝ} (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hA₃ : A₃.PosSemidef)
    (hUnit : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂))
    (hM : (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
      isHermitian_tridiagMatrix hA₁.isHermitian hA₂.isHermitian hA₃.isHermitian B₁ B₂) :
    #{k : (n₁ ⊕ n₂) ⊕ n₃ | hM.eigenvalues k < 0} = Fintype.card n₂ :=
  (inertia_tridiagMatrix B₁ B₂ hA₁ hA₂ hA₃ hUnit hM).2.2

end Inertia

/-! ### Section 4.3.1: R-Matrix Technique for Symmetric Block Matrices -/

section RMatrix

/-- Block Euclidean norm vector `(‖v_0‖₂, …, ‖v_{k-1}‖₂)` for a partitioned vector on
`Σ i : Fin k, d i`. -/
noncomputable def normVec {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (v : (Σ i : Fin k, d i) → ℝ) (i : Fin k) : ℝ :=
  Real.sqrt ((fun x ↦ v ⟨i, x⟩) ⬝ᵥ (fun x ↦ v ⟨i, x⟩))

theorem normVec_apply {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (v : (Σ i : Fin k, d i) → ℝ) (i : Fin k) :
    normVec v i = Real.sqrt ((fun x ↦ v ⟨i, x⟩) ⬝ᵥ (fun x ↦ v ⟨i, x⟩)) := by
  rfl

theorem normVec_nonneg {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (v : (Σ i : Fin k, d i) → ℝ) (i : Fin k) : 0 ≤ normVec v i := by
  rw [normVec_apply]
  exact Real.sqrt_nonneg _

theorem dotProduct_normVec_eq {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (v : (Σ i : Fin k, d i) → ℝ) :
    normVec v ⬝ᵥ normVec v = v ⬝ᵥ v := by
  simp only [dotProduct, normVec_apply]
  have hsq : ∀ i : Fin k,
      Real.sqrt (∑ x : d i, v ⟨i, x⟩ * v ⟨i, x⟩) *
        Real.sqrt (∑ x : d i, v ⟨i, x⟩ * v ⟨i, x⟩) =
      ∑ x : d i, v ⟨i, x⟩ * v ⟨i, x⟩ := fun i ↦
    Real.mul_self_sqrt (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (v ⟨i, x⟩))
  simp_rw [hsq]
  exact (Fintype.sum_sigma (fun p : Σ i : Fin k, d i ↦ v p * v p)).symm

/-- Upper reduced $k \times k$ matrix $R^+$ from Section 4.3.1 (`\label{eqn:vtmv}`). -/
def reducedUpperMatrix {k : ℕ} (μmax : Fin k → ℝ) (σ : Fin k → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then μmax i else σ i j

theorem reducedUpperMatrix_apply {k : ℕ} (μmax : Fin k → ℝ) (σ : Fin k → Fin k → ℝ)
    (i j : Fin k) :
    reducedUpperMatrix μmax σ i j = if i = j then μmax i else σ i j := by
  rfl

theorem isSymm_reducedUpperMatrix {k : ℕ} (μmax : Fin k → ℝ) {σ : Fin k → Fin k → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) : (reducedUpperMatrix μmax σ).IsSymm := by
  ext i j
  simp only [transpose_apply, reducedUpperMatrix_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun h0 ↦ h h0.symm
    simp [h, h', hσ j i]

/-- Lower reduced $k \times k$ matrix $R^-$ from Section 4.3.1 (`\label{eqn:vtmv}`). -/
def reducedLowerMatrix {k : ℕ} (μmin : Fin k → ℝ) (σ : Fin k → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then μmin i else -σ i j

theorem reducedLowerMatrix_apply {k : ℕ} (μmin : Fin k → ℝ) (σ : Fin k → Fin k → ℝ)
    (i j : Fin k) :
    reducedLowerMatrix μmin σ i j = if i = j then μmin i else -σ i j := by
  rfl

theorem isSymm_reducedLowerMatrix {k : ℕ} (μmin : Fin k → ℝ) {σ : Fin k → Fin k → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) : (reducedLowerMatrix μmin σ).IsSymm := by
  ext i j
  simp only [transpose_apply, reducedLowerMatrix_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun h0 ↦ h h0.symm
    simp [h, h', hσ j i]

private lemma abs_block_bilinear_le {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hB : ∀ y : β → ℝ, (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ s ^ 2 * (y ⬝ᵥ y))
    (x : α → ℝ) (y : β → ℝ) :
    |x ⬝ᵥ (B *ᵥ y)| ≤ s * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  simpa [transpose_transpose] using
    abs_dotProduct_transpose_le (B := Bᵀ) hs (by simpa [transpose_transpose] using hB) x y

private lemma dotProduct_blockSigma_eq {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (M : Matrix (Σ i : Fin k, d i) (Σ i : Fin k, d i) ℝ) (v : (Σ i : Fin k, d i) → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin k, ∑ j : Fin k,
      (fun x ↦ v ⟨i, x⟩) ⬝ᵥ ((Matrix.of fun x y ↦ M ⟨i, x⟩ ⟨j, y⟩) *ᵥ (fun y ↦ v ⟨j, y⟩)) := by
  simp only [dotProduct, mulVec]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ x : d i, v ⟨i, x⟩ * ∑ p : Σ j : Fin k, d j, M ⟨i, x⟩ p * v p
      = ∑ x : d i, ∑ j : Fin k, ∑ y : d j, v ⟨i, x⟩ * (M ⟨i, x⟩ ⟨j, y⟩ * v ⟨j, y⟩) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin k, ∑ x : d i, v ⟨i, x⟩ * ∑ y : d j, M ⟨i, x⟩ ⟨j, y⟩ * v ⟨j, y⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]

/-- **Section 4.3.1 upper R-matrix quadratic bound (`\label{eqn:vtmv}`)**:
$v^T \mathcal{M} v \le \|v\|_{\mathrm{blk}}^T R^+ \|v\|_{\mathrm{blk}}$. -/
theorem dotProduct_blockMatrix_le_reducedUpper {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (M : Matrix (Σ i : Fin k, d i) (Σ i : Fin k, d i) ℝ)
    (μmax : Fin k → ℝ) (σ : Fin k → Fin k → ℝ)
    (hdiag : ∀ i (x : d i → ℝ),
      x ⬝ᵥ ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨i, b⟩) *ᵥ x) ≤ μmax i * (x ⬝ᵥ x))
    (hoff : ∀ i j, i ≠ j → 0 ≤ σ i j ∧
      ∀ (y : d j → ℝ), ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ⬝ᵥ
          ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ≤ σ i j ^ 2 * (y ⬝ᵥ y))
    (v : (Σ i : Fin k, d i) → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ normVec v ⬝ᵥ (reducedUpperMatrix μmax σ *ᵥ normVec v) := by
  rw [dotProduct_blockSigma_eq]
  conv_rhs => simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsq : (normVec v i) ^ 2 = (fun x ↦ v ⟨i, x⟩) ⬝ᵥ (fun x ↦ v ⟨i, x⟩) := by
      rw [normVec_apply, Real.sq_sqrt (dotProduct_self_nonneg_real _)]
    have hle := hdiag i (fun x ↦ v ⟨i, x⟩)
    rw [← hsq] at hle
    simpa [reducedUpperMatrix_apply, sq, mul_assoc, mul_left_comm, mul_comm] using hle
  · obtain ⟨hσ, hB⟩ := hoff i j hij
    have hcs := (le_abs_self _).trans
      (abs_block_bilinear_le (Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) hσ hB
        (fun x ↦ v ⟨i, x⟩) (fun y ↦ v ⟨j, y⟩))
    simpa [reducedUpperMatrix_apply, hij, normVec_apply, mul_assoc, mul_left_comm, mul_comm]
      using hcs

/-- **Section 4.3.1 lower R-matrix quadratic bound (`\label{eqn:vtmv}`)**:
$\|v\|_{\mathrm{blk}}^T R^- \|v\|_{\mathrm{blk}} \le v^T \mathcal{M} v$. -/
theorem reducedLower_le_dotProduct_blockMatrix {k : ℕ} {d : Fin k → Type*} [∀ i, Fintype (d i)]
    (M : Matrix (Σ i : Fin k, d i) (Σ i : Fin k, d i) ℝ)
    (μmin : Fin k → ℝ) (σ : Fin k → Fin k → ℝ)
    (hdiag : ∀ i (x : d i → ℝ),
      μmin i * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨i, b⟩) *ᵥ x))
    (hoff : ∀ i j, i ≠ j → 0 ≤ σ i j ∧
      ∀ (y : d j → ℝ), ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ⬝ᵥ
          ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ≤ σ i j ^ 2 * (y ⬝ᵥ y))
    (v : (Σ i : Fin k, d i) → ℝ) :
    normVec v ⬝ᵥ (reducedLowerMatrix μmin σ *ᵥ normVec v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_blockSigma_eq]
  conv_lhs => simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsq : (normVec v i) ^ 2 = (fun x ↦ v ⟨i, x⟩) ⬝ᵥ (fun x ↦ v ⟨i, x⟩) := by
      rw [normVec_apply, Real.sq_sqrt (dotProduct_self_nonneg_real _)]
    have hle := hdiag i (fun x ↦ v ⟨i, x⟩)
    rw [← hsq] at hle
    simpa [reducedLowerMatrix_apply, sq, mul_assoc, mul_left_comm, mul_comm] using hle
  · obtain ⟨hσ, hB⟩ := hoff i j hij
    have hcs := (neg_le_neg (abs_block_bilinear_le (Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) hσ hB
      (fun x ↦ v ⟨i, x⟩) (fun y ↦ v ⟨j, y⟩))).trans (neg_abs_le _)
    simpa [reducedLowerMatrix_apply, hij, normVec_apply, neg_mul, mul_neg, mul_assoc,
      mul_left_comm, mul_comm] using hcs

private lemma eigenvector_norm_and_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (idx : ι) :
    let v : ι → ℝ := (hM.eigenvectorBasis idx).ofLp
    v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues idx := by
  intro v
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hsq : ‖hM.eigenvectorBasis idx‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 idx, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using hsq
  have hv_eig : v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues idx := by
    rw [hM.mulVec_eigenvectorBasis idx, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  exact ⟨hv_norm, hv_eig⟩

theorem eigenvalues_blockMatrix_le_maxEigenvalue_reducedUpper {k : ℕ} [NeZero k]
    {d : Fin k → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {M : Matrix (Σ i : Fin k, d i) (Σ i : Fin k, d i) ℝ} (hM : M.IsHermitian)
    (μmax : Fin k → ℝ) (σ : Fin k → Fin k → ℝ) (hσ : ∀ i j, σ i j = σ j i)
    (hdiag : ∀ i (x : d i → ℝ),
      x ⬝ᵥ ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨i, b⟩) *ᵥ x) ≤ μmax i * (x ⬝ᵥ x))
    (hoff : ∀ i j, i ≠ j → 0 ≤ σ i j ∧
      ∀ (y : d j → ℝ), ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ⬝ᵥ
          ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ≤ σ i j ^ 2 * (y ⬝ᵥ y))
    (hRU : (reducedUpperMatrix μmax σ).IsHermitian := isSymm_reducedUpperMatrix μmax hσ)
    (idx : Σ i : Fin k, d i) :
    hM.eigenvalues idx ≤ hRU.maxEigenvalue := by
  obtain ⟨hv_norm, hv_eig⟩ := eigenvector_norm_and_rayleigh hM idx
  set v : (Σ i : Fin k, d i) → ℝ := (hM.eigenvectorBasis idx).ofLp
  have h1 := dotProduct_blockMatrix_le_reducedUpper M μmax σ hdiag hoff v
  have h2 := hRU.dotProduct_le_maxEigenvalue_mul (normVec v)
  rw [dotProduct_normVec_eq, hv_norm, mul_one] at h2
  linarith

theorem minEigenvalue_reducedLower_le_eigenvalues_blockMatrix {k : ℕ} [NeZero k]
    {d : Fin k → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {M : Matrix (Σ i : Fin k, d i) (Σ i : Fin k, d i) ℝ} (hM : M.IsHermitian)
    (μmin : Fin k → ℝ) (σ : Fin k → Fin k → ℝ) (hσ : ∀ i j, σ i j = σ j i)
    (hdiag : ∀ i (x : d i → ℝ),
      μmin i * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨i, b⟩) *ᵥ x))
    (hoff : ∀ i j, i ≠ j → 0 ≤ σ i j ∧
      ∀ (y : d j → ℝ), ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ⬝ᵥ
          ((Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩) *ᵥ y) ≤ σ i j ^ 2 * (y ⬝ᵥ y))
    (hRL : (reducedLowerMatrix μmin σ).IsHermitian := isSymm_reducedLowerMatrix μmin hσ)
    (idx : Σ i : Fin k, d i) :
    hRL.minEigenvalue ≤ hM.eigenvalues idx := by
  obtain ⟨hv_norm, hv_eig⟩ := eigenvector_norm_and_rayleigh hM idx
  set v : (Σ i : Fin k, d i) → ℝ := (hM.eigenvectorBasis idx).ofLp
  have h1 := reducedLower_le_dotProduct_blockMatrix M μmin σ hdiag hoff v
  have h2 := hRL.minEigenvalue_mul_dotProduct_le (normVec v)
  rw [dotProduct_normVec_eq, hv_norm, mul_one] at h2
  linarith

section ArrowRMatrix

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]

theorem isSymm_arrowReducedUpper (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max).IsSymm := by
  rw [arrowReducedUpper_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isSymm_arrowReducedLower (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).IsSymm := by
  rw [arrowReducedLower_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_arrowMatrix_vec3
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) =
      x₁ ⬝ᵥ (A₁ *ᵥ x₁) + 2 * (x₂ ⬝ᵥ (B₁ *ᵥ x₁)) + 2 * (x₃ ⬝ᵥ (B₂ *ᵥ x₁)) -
        x₂ ⬝ᵥ (A₂ *ᵥ x₂) - x₃ ⬝ᵥ (A₃ *ᵥ x₃) := by
  rw [arrowMatrix_def, Matrix.fromBlocks3_mulVec_vec3, Matrix.dotProduct_vec3,
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_add, dotProduct_add,
    zero_mulVec, zero_mulVec, dotProduct_zero, dotProduct_zero,
    neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg,
    dotProduct_transpose_mulVec_comm B₁, dotProduct_transpose_mulVec_comm B₂]
  ring

theorem dotProduct_arrowReducedUpper_vec (μ₁max μ₂min μ₃min σ₁max σ₂max a b c : ℝ) :
    ![a, b, c] ⬝ᵥ (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max *ᵥ ![a, b, c]) =
      μ₁max * a ^ 2 + 2 * σ₁max * a * b + 2 * σ₂max * a * c - μ₂min * b ^ 2 - μ₃min * c ^ 2 := by
  rw [arrowReducedUpper_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem dotProduct_arrowReducedLower_vec (μ₁min μ₂max μ₃max σ₁max σ₂max a b c : ℝ) :
    ![a, b, c] ⬝ᵥ (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max *ᵥ ![a, b, c]) =
      μ₁min * a ^ 2 - 2 * σ₁max * a * b - 2 * σ₂max * a * c - μ₂max * b ^ 2 - μ₃max * c ^ 2 := by
  rw [arrowReducedLower_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem arrowMatrix_le_arrowReducedUpper_rayleigh
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x : n₁ → ℝ, x ⬝ᵥ (A₁ *ᵥ x) ≤ μ₁max * (x ⬝ᵥ x))
    (hA₂ : ∀ x : n₂ → ℝ, μ₂min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₂ *ᵥ x))
    (hA₃ : ∀ x : n₃ → ℝ, μ₃min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₃ *ᵥ x))
    (hσ₁ : 0 ≤ σ₁max) (hB₁ : ∀ y : n₂ → ℝ, (B₁ᵀ *ᵥ y) ⬝ᵥ (B₁ᵀ *ᵥ y) ≤ σ₁max ^ 2 * (y ⬝ᵥ y))
    (hσ₂ : 0 ≤ σ₂max) (hB₂ : ∀ y : n₃ → ℝ, (B₂ᵀ *ᵥ y) ⬝ᵥ (B₂ᵀ *ᵥ y) ≤ σ₂max ^ 2 * (y ⬝ᵥ y))
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) ≤
      ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)] ⬝ᵥ
        (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max *ᵥ
          ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]) := by
  rw [dotProduct_arrowMatrix_vec3, dotProduct_arrowReducedUpper_vec,
    Real.sq_sqrt (dotProduct_self_nonneg_real x₁), Real.sq_sqrt (dotProduct_self_nonneg_real x₂),
    Real.sq_sqrt (dotProduct_self_nonneg_real x₃)]
  have hb₁ : x₂ ⬝ᵥ (B₁ *ᵥ x₁) ≤ σ₁max * Real.sqrt (x₁ ⬝ᵥ x₁) * Real.sqrt (x₂ ⬝ᵥ x₂) := by
    rw [← dotProduct_transpose_mulVec_comm]
    exact (le_abs_self _).trans (abs_dotProduct_transpose_le hσ₁ hB₁ x₁ x₂)
  have hb₂ : x₃ ⬝ᵥ (B₂ *ᵥ x₁) ≤ σ₂max * Real.sqrt (x₁ ⬝ᵥ x₁) * Real.sqrt (x₃ ⬝ᵥ x₃) := by
    rw [← dotProduct_transpose_mulVec_comm]
    exact (le_abs_self _).trans (abs_dotProduct_transpose_le hσ₂ hB₂ x₁ x₃)
  linarith [hA₁ x₁, hA₂ x₂, hA₃ x₃, hb₁, hb₂]

theorem arrowReducedLower_le_arrowMatrix_rayleigh
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x : n₁ → ℝ, μ₁min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₁ *ᵥ x))
    (hA₂ : ∀ x : n₂ → ℝ, x ⬝ᵥ (A₂ *ᵥ x) ≤ μ₂max * (x ⬝ᵥ x))
    (hA₃ : ∀ x : n₃ → ℝ, x ⬝ᵥ (A₃ *ᵥ x) ≤ μ₃max * (x ⬝ᵥ x))
    (hσ₁ : 0 ≤ σ₁max) (hB₁ : ∀ y : n₂ → ℝ, (B₁ᵀ *ᵥ y) ⬝ᵥ (B₁ᵀ *ᵥ y) ≤ σ₁max ^ 2 * (y ⬝ᵥ y))
    (hσ₂ : 0 ≤ σ₂max) (hB₂ : ∀ y : n₃ → ℝ, (B₂ᵀ *ᵥ y) ⬝ᵥ (B₂ᵀ *ᵥ y) ≤ σ₂max ^ 2 * (y ⬝ᵥ y))
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (x₃ : n₃ → ℝ) :
    ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)] ⬝ᵥ
        (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max *ᵥ
          ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]) ≤
      Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) := by
  rw [dotProduct_arrowMatrix_vec3, dotProduct_arrowReducedLower_vec,
    Real.sq_sqrt (dotProduct_self_nonneg_real x₁), Real.sq_sqrt (dotProduct_self_nonneg_real x₂),
    Real.sq_sqrt (dotProduct_self_nonneg_real x₃)]
  have hb₁ : -(σ₁max * Real.sqrt (x₁ ⬝ᵥ x₁) * Real.sqrt (x₂ ⬝ᵥ x₂)) ≤ x₂ ⬝ᵥ (B₁ *ᵥ x₁) := by
    rw [← dotProduct_transpose_mulVec_comm]
    exact (neg_le_neg (abs_dotProduct_transpose_le hσ₁ hB₁ x₁ x₂)).trans (neg_abs_le _)
  have hb₂ : -(σ₂max * Real.sqrt (x₁ ⬝ᵥ x₁) * Real.sqrt (x₃ ⬝ᵥ x₃)) ≤ x₃ ⬝ᵥ (B₂ *ᵥ x₁) := by
    rw [← dotProduct_transpose_mulVec_comm]
    exact (neg_le_neg (abs_dotProduct_transpose_le hσ₂ hB₂ x₁ x₃)).trans (neg_abs_le _)
  linarith [hA₁ x₁, hA₂ x₂, hA₃ x₃, hb₁, hb₂]

private lemma arrow_eigenvector_norm_and_rayleigh [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian) (idx : (n₁ ⊕ n₂) ⊕ n₃) :
    let v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ := (hM.eigenvectorBasis idx).ofLp
    let x₁ : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
    let x₂ : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
    let x₃ : n₃ → ℝ := v ∘ Sum.inr
    let r : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
    r ⬝ᵥ r = 1 ∧
      Matrix.vec3 x₁ x₂ x₃ ⬝ᵥ (arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ Matrix.vec3 x₁ x₂ x₃) =
        hM.eigenvalues idx := by
  intro v x₁ x₂ x₃ r
  obtain ⟨hv_norm, hv_eig⟩ := eigenvector_norm_and_rayleigh hM idx
  have hv_eq : v = Matrix.vec3 x₁ x₂ x₃ := eq_vec3 v
  have hnorm_sum : x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ + x₃ ⬝ᵥ x₃ = 1 := by
    change v ⬝ᵥ v = 1 at hv_norm
    rwa [hv_eq, Matrix.dotProduct_vec3] at hv_norm
  have hr_norm : r ⬝ᵥ r = 1 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [Real.mul_self_sqrt (dotProduct_self_nonneg_real x₁),
      Real.mul_self_sqrt (dotProduct_self_nonneg_real x₂),
      Real.mul_self_sqrt (dotProduct_self_nonneg_real x₃)]
    exact hnorm_sum
  change v ⬝ᵥ (arrowMatrix A₁ A₂ A₃ B₁ B₂ *ᵥ v) = hM.eigenvalues idx at hv_eig
  exact ⟨hr_norm, by rwa [← hv_eq]⟩

theorem eigenvalues_arrowMatrix_le_maxEigenvalue_arrowReducedUpper
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x : n₁ → ℝ, x ⬝ᵥ (A₁ *ᵥ x) ≤ μ₁max * (x ⬝ᵥ x))
    (hA₂ : ∀ x : n₂ → ℝ, μ₂min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₂ *ᵥ x))
    (hA₃ : ∀ x : n₃ → ℝ, μ₃min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₃ *ᵥ x))
    (hσ₁ : 0 ≤ σ₁max) (hB₁ : ∀ y : n₂ → ℝ, (B₁ᵀ *ᵥ y) ⬝ᵥ (B₁ᵀ *ᵥ y) ≤ σ₁max ^ 2 * (y ⬝ᵥ y))
    (hσ₂ : 0 ≤ σ₂max) (hB₂ : ∀ y : n₃ → ℝ, (B₂ᵀ *ᵥ y) ⬝ᵥ (B₂ᵀ *ᵥ y) ≤ σ₂max ^ 2 * (y ⬝ᵥ y))
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian)
    (hRU : (arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max).IsHermitian :=
      isSymm_arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max)
    (idx : (n₁ ⊕ n₂) ⊕ n₃) :
    hM.eigenvalues idx ≤ hRU.maxEigenvalue := by
  set v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ := (hM.eigenvectorBasis idx).ofLp
  set x₁ : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set x₂ : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set x₃ : n₃ → ℝ := v ∘ Sum.inr
  set r : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  obtain ⟨hr_norm, hv_eig⟩ := arrow_eigenvector_norm_and_rayleigh hM idx
  have h1 := arrowMatrix_le_arrowReducedUpper_rayleigh hA₁ hA₂ hA₃ hσ₁ hB₁ hσ₂ hB₂ x₁ x₂ x₃
  rw [hv_eig] at h1
  have h2 := hRU.dotProduct_le_maxEigenvalue_mul r
  rw [hr_norm, mul_one] at h2
  exact h1.trans h2

theorem minEigenvalue_arrowReducedLower_le_eigenvalues_arrowMatrix
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₁ ℝ}
    {μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ}
    (hA₁ : ∀ x : n₁ → ℝ, μ₁min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₁ *ᵥ x))
    (hA₂ : ∀ x : n₂ → ℝ, x ⬝ᵥ (A₂ *ᵥ x) ≤ μ₂max * (x ⬝ᵥ x))
    (hA₃ : ∀ x : n₃ → ℝ, x ⬝ᵥ (A₃ *ᵥ x) ≤ μ₃max * (x ⬝ᵥ x))
    (hσ₁ : 0 ≤ σ₁max) (hB₁ : ∀ y : n₂ → ℝ, (B₁ᵀ *ᵥ y) ⬝ᵥ (B₁ᵀ *ᵥ y) ≤ σ₁max ^ 2 * (y ⬝ᵥ y))
    (hσ₂ : 0 ≤ σ₂max) (hB₂ : ∀ y : n₃ → ℝ, (B₂ᵀ *ᵥ y) ⬝ᵥ (B₂ᵀ *ᵥ y) ≤ σ₂max ^ 2 * (y ⬝ᵥ y))
    (hM : (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian)
    (hRL : (arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max).IsHermitian :=
      isSymm_arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max)
    (idx : (n₁ ⊕ n₂) ⊕ n₃) :
    hRL.minEigenvalue ≤ hM.eigenvalues idx := by
  set v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ := (hM.eigenvectorBasis idx).ofLp
  set x₁ : n₁ → ℝ := v ∘ Sum.inl ∘ Sum.inl
  set x₂ : n₂ → ℝ := v ∘ Sum.inl ∘ Sum.inr
  set x₃ : n₃ → ℝ := v ∘ Sum.inr
  set r : Fin 3 → ℝ := ![Real.sqrt (x₁ ⬝ᵥ x₁), Real.sqrt (x₂ ⬝ᵥ x₂), Real.sqrt (x₃ ⬝ᵥ x₃)]
  obtain ⟨hr_norm, hv_eig⟩ := arrow_eigenvector_norm_and_rayleigh hM idx
  have h1 := arrowReducedLower_le_arrowMatrix_rayleigh hA₁ hA₂ hA₃ hσ₁ hB₁ hσ₂ hB₂ x₁ x₂ x₃
  rw [hv_eig] at h1
  have h2 := hRL.minEigenvalue_mul_dotProduct_le r
  rw [hr_norm, mul_one] at h2
  exact h2.trans h1

end ArrowRMatrix

end RMatrix

/-! ### Lemma 3: Classical Saddle-Point Eigenvalue Bounds -/

section ClassicalSaddlePointBounds

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- **Lemma 3 (`\label{lem:sp-eig-bounds}`, Rayleigh form)** via Silvester–Wathen (1994,
Lemma 2.2). -/
theorem eigenvalues_classicalSaddlePoint_mem_Icc_union_rayleigh
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    {μAmin μAmax σBmin σBmax μCmax : ℝ} (hμAmin : 0 < μAmin)
    (hA_lo : ∀ x : n → ℝ, μAmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hA_hi : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μAmax * (x ⬝ᵥ x))
    (hσBmin : 0 < σBmin) (hσBmax : 0 ≤ σBmax)
    (hB_lo : ∀ y : m → ℝ, σBmin ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))
    (hB_hi : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ σBmax ^ 2 * (y ⬝ᵥ y))
    (hC_lo : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ (C *ᵥ y))
    (hC_hi : ∀ y : m → ℝ, y ⬝ᵥ (C *ᵥ y) ≤ μCmax * (y ⬝ᵥ y))
    (hA_symm : A.IsHermitian) (hM : (Matrix.fromBlocks A Bᵀ B (-C)).IsHermitian) (k : n ⊕ m) :
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) ∪
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) :=
  Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_union hμAmin hA_lo hA_hi hσBmin hσBmax hB_lo hB_hi
    hC_lo hC_hi hA_symm hM k

/-- **Lemma 3 (`\label{lem:sp-eig-bounds}`)**: Silvester–Wathen (1994, Lemma 2.2) inclusion
intervals for a regularized classical saddle-point matrix `fromBlocks A Bᵀ B (-C)` expressed in
terms of `minEig`, `maxEig`, `minRowSingularValue`, and `maxRowSingularValue`. -/
theorem eigenvalues_classicalSaddlePoint_mem_Icc_union [Nonempty n] [Nonempty m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) (hB : B.HasFullRowRank)
    (hM : (Matrix.fromBlocks A Bᵀ B (-C)).IsHermitian :=
      Matrix.isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian)
    (k : n ⊕ m) :
    let μAmin := minEig hA.isHermitian
    let μAmax := maxEig hA.isHermitian
    let μCmax := maxEig hC.isHermitian
    let σBmin := minRowSingularValue B
    let σBmax := maxRowSingularValue B
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) ∪
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) := by
  dsimp only
  have hBB : (B * Bᵀ).IsHermitian := hB.posDef_mul_transpose.isHermitian
  have hBB' : (Bᵀᵀ * Bᵀ).IsHermitian := (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian
  have heig_inc : hBB'.eigenvaluesInc = hBB.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr (by rw [transpose_transpose]) hBB' hBB
  have hmin_eq : minEig hBB' = hBB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    rw [minEig_def, heig_inc]
  have hmax_eq : maxEig hBB' = hBB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [maxEig_def, ← hBB'.eigenvaluesInc_rev_eq_eigenvalues₀, heig_inc,
      hBB.eigenvaluesInc_rev_eq_eigenvalues₀]
  rw [minEig_def, maxEig_def, maxEig_def, minRowSingularValue_def, maxRowSingularValue_def,
    hmin_eq, hmax_eq]
  exact Matrix.eigenvalues_fromBlocks_saddle_mem_of_posDef hA hC hB hA.isHermitian hC.isHermitian
    hBB hM k

end ClassicalSaddlePointBounds

end Papers.arxiv_2605_14157
