module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SymmVec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Normed

/-!
# Carriers, Matrix Norms, Support Structure, and Assumptions for Mglasso

Canonical matrix carriers, Schur–Hadamard identifiability conditions, entrywise/operator/sparsity
norms, common sparsity supports, Kronecker Hessian blocks, and standing theoretical assumptions
for the Multiplicative Graphical Lasso (Mglasso) of Bhowal, Paul, Basak, and Das
(`arXiv:2607.23577v1`).

## Main declarations

- **Schur–Hadamard identifiability (Section 2.1, Assumptions 1–2)**:
  `meanMat`, `supportIndicator`, `IdentifiableHadamard`, `hadamard_identifiability_iff`,
  `eq_of_identifiableHadamard`, `exists_hadamard_decomp_of_zero_mask`.
- **Decompositions and norms (Section 3.1)**:
  `diagPart`, `offDiagPart`, `offDiagL1Norm`, `offDiagZeroNorm`, `frobeniusNormSq`, `lInfOpNorm`,
  `abs_mulVec_le_lInfOpNorm_mul`.
- **Common sparsity support and Kronecker Hessians (Section 3.3)**:
  `HasCommonSupport`, `IsSymmSupport`, `maxRowCard`, `restrictMat`, `HasSupportIn`, `vecMat`,
  `edgeHessian`, `edgeHessianBlock`, `posDef_edgeHessian`, `posDef_edgeHessianBlock`,
  `edgeHessian_mulVec_vecMat`, `kappaSigma`, `kappaEta`, `constC1`,
  `lInfOpNorm_le_maxRowCard_mul_entryMaxNorm`.
- **Neighborhoods and standing assumptions (Sections 3.3–3.4, Assumptions 3, 5, 6)**:
  `ArePosDef`, `supNormBall`, `supNormPosDefBall`, `supNormSupportPosDefBall`,
  `HasEigenvalueBounds`, `IsIrrepresentable`, `HasMinSignalStrength`, `HasBoundedHeterogeneity`,
  `HasWellBehavedPrecision`.

## Source correspondence

Compiled source `main2.tex`:
- Section `\label{Section 2.1}`:
  `meanMat`, `supportIndicator`, `IdentifiableHadamard`, `hadamard_identifiability_iff`,
  `eq_of_identifiableHadamard`, `exists_hadamard_decomp_of_zero_mask`.
- Section `\label{Section 3.1}`: `diagPart`, `offDiagPart`, `offDiagL1Norm`, `offDiagZeroNorm`,
  `frobeniusNormSq`, `lInfOpNorm`.
- Section `\label{Section 3.3}`:
  `HasCommonSupport`, `maxRowCard`, `edgeHessian`, `edgeHessianBlock`, `kappaSigma`, `kappaEta`,
  `HasEigenvalueBounds`, `IsIrrepresentable`, `supNormBall`.
- Section `\label{Section 3.4}`:
  `constC1`, `HasMinSignalStrength`, `HasBoundedHeterogeneity`, `HasWellBehavedPrecision`.

## Formalization notes

The carrier definitions follow `main2.tex` directly; `lInfOpNorm`, `constC1`, and
`HasWellBehavedPrecision` guard nonempty index and support domains explicitly to avoid
division-by-zero totalizations. See `Papers/arxiv_2607_23577/README.md`
(`## Formalization Notes`) for package-wide formalization notes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Kronecker NNReal

namespace Papers.arxiv_2607_23577

/-! ### 1. Population Average, Support Indicator, and Schur–Hadamard Identifiability -/

section HadamardIdentifiability

variable {V ι : Type*}

/-- Population average $\overline{\Omega} = \frac{1}{|ι|} \sum_{l \in ι} \Omega_l$ of a family of
matrices. Guarded with `[Nonempty ι]` in downstream identifiability and inverse identities. -/
def meanMat [Fintype ι] (Ω : ι → Matrix V V ℝ) : Matrix V V ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ l : ι, Ω l

/-- Definitional expansion of `meanMat`. -/
lemma meanMat_def [Fintype ι] (Ω : ι → Matrix V V ℝ) :
    meanMat Ω = ((Fintype.card ι : ℝ)⁻¹) • ∑ l : ι, Ω l := rfl

/-- Entrywise formula for `meanMat`. -/
@[simp, grind =]
lemma meanMat_apply [Fintype ι] (Ω : ι → Matrix V V ℝ) (i j : V) :
    meanMat Ω i j = (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, Ω l i j := by
  simp [meanMat, Matrix.sum_apply, smul_eq_mul]

/-- The mean of a constant matrix family equals that matrix when `ι` is nonempty. -/
@[simp]
lemma meanMat_const [Fintype ι] [Nonempty ι] (A : Matrix V V ℝ) :
    meanMat (fun _ : ι ↦ A) = A := by
  ext i j
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [meanMat_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- `meanMat` commutes with entrywise addition. -/
lemma meanMat_add [Fintype ι] (Ω₁ Ω₂ : ι → Matrix V V ℝ) :
    meanMat (fun l ↦ Ω₁ l + Ω₂ l) = meanMat Ω₁ + meanMat Ω₂ := by
  ext i j
  simp only [meanMat_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

/-- `meanMat` commutes with entrywise subtraction. -/
lemma meanMat_sub [Fintype ι] (Ω₁ Ω₂ : ι → Matrix V V ℝ) :
    meanMat (fun l ↦ Ω₁ l - Ω₂ l) = meanMat Ω₁ - meanMat Ω₂ := by
  ext i j
  simp only [meanMat_apply, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- `meanMat` commutes with scalar multiplication. -/
lemma meanMat_smul [Fintype ι] (c : ℝ) (Ω : ι → Matrix V V ℝ) :
    meanMat (fun l ↦ c • Ω l) = c • meanMat Ω := by
  ext i j
  simp only [meanMat_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- `meanMat` preserves matrix transpose. -/
@[simp]
lemma meanMat_transpose [Fintype ι] (Ω : ι → Matrix V V ℝ) :
    (meanMat Ω)ᵀ = meanMat (fun l ↦ (Ω l)ᵀ) := by
  ext i j; simp [meanMat_apply]

/-- `meanMat` preserves Hermitian symmetry. -/
lemma isHermitian_meanMat [Fintype ι] {Ω : ι → Matrix V V ℝ}
    (hΩ : ∀ l, (Ω l).IsHermitian) : (meanMat Ω).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, meanMat_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ ((hΩ l).apply j i).symm

/-- `meanMat` preserves positive definiteness over a nonempty finite population index `ι`. -/
lemma posDef_meanMat [Fintype ι] [Nonempty ι] [Finite V] {Ω : ι → Matrix V V ℝ}
    (hΩ : ∀ l, (Ω l).PosDef) : (meanMat Ω).PosDef := by
  let _ := Fintype.ofFinite V
  have hsum : (∑ l : ι, Ω l).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦ ((hΩ l).isHermitian.apply j i).symm
    · have hdp : star x ⬝ᵥ (∑ l : ι, Ω l) *ᵥ x = ∑ l : ι, star x ⬝ᵥ (Ω l) *ᵥ x := by
        calc star x ⬝ᵥ (∑ l : ι, Ω l) *ᵥ x
            = ∑ i : V, star x i * ∑ j : V, (∑ l : ι, Ω l i j) * x j := by
                simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply]
          _ = ∑ i : V, ∑ j : V, ∑ l : ι, star x i * (Ω l i j * x j) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i : V, ∑ l : ι, ∑ j : V, star x i * (Ω l i j * x j) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : ι, ∑ i : V, ∑ j : V, star x i * (Ω l i j * x j) := Finset.sum_comm
          _ = ∑ l : ι, star x ⬝ᵥ (Ω l) *ᵥ x := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hdp]
      exact Finset.sum_pos (fun l _ ↦ (hΩ l).dotProduct_mulVec_pos hx) Finset.univ_nonempty
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact hsum.smul hpos

/-- Entrywise nonzero indicator matrix $\overline{\Gamma}(\Theta)_{ij} = \mathbb{I}(|\Theta_{ij}|
> 0)$. -/
def supportIndicator (Θ : Matrix V V ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦ if Θ i j ≠ 0 then 1 else 0

/-- Definitional expansion of `supportIndicator`. -/
lemma supportIndicator_def (Θ : Matrix V V ℝ) :
    supportIndicator Θ = by classical exact Matrix.of fun i j ↦ if Θ i j ≠ 0 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `supportIndicator`. -/
@[simp, grind =]
lemma supportIndicator_apply (Θ : Matrix V V ℝ) (i j : V) :
    supportIndicator Θ i j = by classical exact if Θ i j ≠ 0 then 1 else 0 := by
  classical rfl

lemma supportIndicator_apply_of_ne_zero {Θ : Matrix V V ℝ} {i j : V} (h : Θ i j ≠ 0) :
    supportIndicator Θ i j = 1 := by
  classical simp [supportIndicator_apply, h]

lemma supportIndicator_apply_of_eq_zero {Θ : Matrix V V ℝ} {i j : V} (h : Θ i j = 0) :
    supportIndicator Θ i j = 0 := by
  classical simp [supportIndicator_apply, h]

/-- Schur–Hadamard identifiability conditions (Assumptions 1 and 2 of Section 2.1):
1. If $\Theta_{ij} = 0$, then $\Gamma_{l,ij} = 0$ for all $l$;
2. If $\Theta_{ij} \neq 0$, then $\overline{\Gamma}_{ij} = 1$. -/
def IdentifiableHadamard [Fintype ι] (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) : Prop :=
  (∀ i j, Θ i j = 0 → ∀ l, Γ l i j = 0) ∧
    (∀ i j, Θ i j ≠ 0 → meanMat Γ i j = 1)

/-- Unfolding equivalence for `IdentifiableHadamard`. -/
@[simp, grind =]
lemma identifiableHadamard_iff [Fintype ι] (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ) :
    IdentifiableHadamard Θ Γ ↔
      (∀ i j, Θ i j = 0 → ∀ l, Γ l i j = 0) ∧
        (∀ i j, Θ i j ≠ 0 → meanMat Γ i j = 1) := Iff.rfl

/-- Under `IdentifiableHadamard Θ Γ` and $\Omega_l = \Theta \odot \Gamma_l$, we recover
$\overline{\Omega} = \Theta$, $\overline{\Gamma} = \overline{\Gamma}(\Theta)$, and the exact
ratio $\Gamma_{l,ij} = \Omega_{l,ij} / \Theta_{ij}$ wherever $\Theta_{ij} \neq 0$. -/
theorem hadamard_identifiability_iff [Fintype ι] (Ω : ι → Matrix V V ℝ) (Θ : Matrix V V ℝ)
    (Γ : ι → Matrix V V ℝ) (hprod : ∀ l, Ω l = Θ ⊙ Γ l) :
    IdentifiableHadamard Θ Γ ↔
      meanMat Ω = Θ ∧ meanMat Γ = supportIndicator Θ ∧
        (∀ i j, Θ i j = 0 → ∀ l, Γ l i j = 0) := by
  have hmean : meanMat Ω = Θ ⊙ meanMat Γ := by
    ext i j
    simp only [meanMat_apply, hprod, Matrix.hadamard_apply, ← Finset.mul_sum]
    ring
  constructor
  · rintro ⟨hz, ho⟩
    refine ⟨?_, ?_, hz⟩
    · rw [hmean]
      ext i j
      rw [Matrix.hadamard_apply]
      by_cases h0 : Θ i j = 0
      · simp [h0]
      · rw [ho i j h0, mul_one]
    · ext i j
      by_cases h0 : Θ i j = 0
      · rw [supportIndicator_apply_of_eq_zero h0, meanMat_apply]
        simp [hz i j h0]
      · rw [supportIndicator_apply_of_ne_zero h0, ho i j h0]
  · rintro ⟨_, hΓind, hz⟩
    refine ⟨hz, fun i j h0 ↦ ?_⟩
    have h1 := congrFun (congrFun hΓind i) j
    rw [supportIndicator_apply_of_ne_zero h0] at h1
    exact h1

/-- Full Schur–Hadamard identifiability (Assumptions 1 and 2 of Section 2.1, `main2.tex:121`):
if `(Θ₁, Γ₁)` and `(Θ₂, Γ₂)` both satisfy `IdentifiableHadamard` and produce identical
Schur–Hadamard products `Θ₁ ⊙ Γ₁ l = Θ₂ ⊙ Γ₂ l` for all `l`, then `Θ₁ = Θ₂` and `Γ₁ = Γ₂`. -/
theorem eq_of_identifiableHadamard [Fintype ι] {Θ₁ Θ₂ : Matrix V V ℝ}
    {Γ₁ Γ₂ : ι → Matrix V V ℝ}
    (h1 : IdentifiableHadamard Θ₁ Γ₁) (h2 : IdentifiableHadamard Θ₂ Γ₂)
    (hprod : ∀ l, Θ₁ ⊙ Γ₁ l = Θ₂ ⊙ Γ₂ l) :
    Θ₁ = Θ₂ ∧ Γ₁ = Γ₂ := by
  have hmean₁ : meanMat (fun l ↦ Θ₁ ⊙ Γ₁ l) = Θ₁ :=
    ((hadamard_identifiability_iff (fun l ↦ Θ₁ ⊙ Γ₁ l) Θ₁ Γ₁ (fun _ ↦ rfl)).mp h1).1
  have hmean₂ : meanMat (fun l ↦ Θ₂ ⊙ Γ₂ l) = Θ₂ :=
    ((hadamard_identifiability_iff (fun l ↦ Θ₂ ⊙ Γ₂ l) Θ₂ Γ₂ (fun _ ↦ rfl)).mp h2).1
  have hΘ : Θ₁ = Θ₂ := by rw [← hmean₁, ← hmean₂, funext hprod]
  refine ⟨hΘ, ?_⟩
  funext l
  ext i j
  by_cases h0 : Θ₁ i j = 0
  · rw [h1.1 i j h0 l, h2.1 i j (hΘ ▸ h0) l]
  · have hentry := congrFun (congrFun (hprod l) i) j
    rw [Matrix.hadamard_apply, Matrix.hadamard_apply, hΘ] at hentry
    exact mul_left_cancel₀ (hΘ ▸ h0) hentry

/-- Exact division-free reconstruction of a Schur–Hadamard factorization from any collection
$\{\Omega_l\}$ satisfying the zero-preservation condition $\overline{\Omega}_{ij} = 0 \implies
\Omega_{l,ij} = 0$ for all $l$. -/
theorem exists_hadamard_decomp_of_zero_mask [Fintype ι] (Ω : ι → Matrix V V ℝ)
    (hmask : ∀ i j, meanMat Ω i j = 0 → ∀ l, Ω l i j = 0) :
    ∃ (Θ : Matrix V V ℝ) (Γ : ι → Matrix V V ℝ),
      (∀ l, Ω l = Θ ⊙ Γ l) ∧ IdentifiableHadamard Θ Γ ∧ Θ = meanMat Ω := by
  classical
  let Θ : Matrix V V ℝ := meanMat Ω
  let Γ : ι → Matrix V V ℝ :=
    fun l ↦ Matrix.of fun i j ↦ if Θ i j = 0 then 0 else Ω l i j / Θ i j
  refine ⟨Θ, Γ, ?_, ?_, rfl⟩
  · intro l
    ext i j
    rw [Matrix.hadamard_apply]
    dsimp only [Γ, Matrix.of_apply]
    split_ifs with h0
    · rw [hmask i j h0 l, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  · refine ⟨fun i j h0 l ↦ by simp [Γ, h0], fun i j h0 ↦ ?_⟩
    rw [meanMat_apply]
    have hsum : (∑ l : ι, Γ l i j) = (∑ l : ι, Ω l i j) / Θ i j := by
      simp only [Γ, Matrix.of_apply, ite_eq_right h0, Finset.sum_div]
    rw [hsum, div_eq_mul_inv, mul_left_comm]
    have hΘ : (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, Ω l i j = Θ i j := (meanMat_apply Ω i j).symm
    rw [← mul_assoc, mul_comm (∑ l : ι, Ω l i j), hΘ, mul_inv_cancel₀ h0]

end HadamardIdentifiability

/-! ### 2. Diagonal Splitting and Sparsity / Operator Norms -/

section MatrixNorms

variable {m n V : Type*}

/-- Diagonal part $A^+ = \mathrm{diag}(A)$ of a square matrix. -/
def diagPart [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (Matrix.diag A)

/-- Definitional expansion of `diagPart`. -/
lemma diagPart_def [DecidableEq V] (A : Matrix V V ℝ) :
    diagPart A = Matrix.diagonal (Matrix.diag A) := rfl

@[simp, grind =]
lemma diagPart_apply [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    diagPart A i j = if i = j then A i i else 0 := by
  by_cases h : i = j <;> simp [diagPart, h]

/-- Off-diagonal part $A^- = A - A^+$ of a square matrix. -/
def offDiagPart [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  A - diagPart A

/-- Definitional expansion of `offDiagPart`. -/
lemma offDiagPart_def [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagPart A = A - diagPart A := rfl

@[simp, grind =]
lemma offDiagPart_apply [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    offDiagPart A i j = if i = j then 0 else A i j := by
  by_cases h : i = j <;> simp [offDiagPart, diagPart, h]

@[simp]
lemma diagPart_add_offDiagPart [DecidableEq V] (A : Matrix V V ℝ) :
    diagPart A + offDiagPart A = A := by
  simp [offDiagPart]

/-- Off-diagonal $\ell_1$ penalty $l_1(A) = \sum_{i \neq j} |A_{ij}|$. -/
def offDiagL1Norm [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℝ :=
  Matrix.entryL1Norm (offDiagPart A)

/-- Definitional expansion of `offDiagL1Norm`. -/
lemma offDiagL1Norm_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagL1Norm A = Matrix.entryL1Norm (offDiagPart A) := rfl

lemma offDiagL1Norm_eq_sum [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagL1Norm A = ∑ i : V, ∑ j : V, if i = j then 0 else |A i j| := by
  rw [offDiagL1Norm_def, Matrix.entryL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offDiagPart_apply]
  split_ifs <;> simp

lemma offDiagL1Norm_nonneg [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    0 ≤ offDiagL1Norm A :=
  Matrix.entryL1Norm_nonneg _

lemma offDiagL1Norm_le_entryL1Norm [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagL1Norm A ≤ Matrix.entryL1Norm A := by
  rw [offDiagL1Norm_eq_sum, Matrix.entryL1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- Off-diagonal $\ell_0$ support count $l_0(A) = |\{(i, j) : i \neq j \land A_{ij} \neq 0\}|$. -/
def offDiagZeroNorm [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : ℕ :=
  Matrix.entryZeroNorm (offDiagPart A)

/-- Definitional expansion of `offDiagZeroNorm`. -/
lemma offDiagZeroNorm_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    offDiagZeroNorm A = Matrix.entryZeroNorm (offDiagPart A) := rfl

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$. -/
def frobeniusNormSq [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j ^ 2

/-- Definitional expansion of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, A i j ^ 2 := rfl

lemma frobeniusNormSq_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
lemma frobeniusNormSq_zero [Fintype m] [Fintype n] :
    frobeniusNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNormSq_def]

@[simp]
lemma frobeniusNormSq_eq_zero_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def]
  constructor
  · intro h
    have hrow : ∀ i : m, (∑ j : n, A i j ^ 2) = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)).mp h
      exact fun i ↦ h0 i (Finset.mem_univ i)
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (A i k)).mp (hrow i) j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

lemma frobeniusNormSq_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobeniusNormSq (c • A) = c ^ 2 * frobeniusNormSq A := by
  simp only [frobeniusNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma frobeniusNormSq_eq_trace_mul_transpose [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = (A * Aᵀ).trace := by
  simp [frobeniusNormSq_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

lemma frobeniusNormSq_eq_trace_sq [Fintype V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    frobeniusNormSq A = (A * A).trace := by
  have hT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [frobeniusNormSq_eq_trace_mul_transpose, hT]

/-- Explicit $\ell_\infty$-operator norm $\||A\||_\infty = \max_i \sum_j |A_{ij}|$, defined on
`ℝ≥0` via `Finset.sup` so it coexists cleanly with `Matrix.Norms.L2Operator`. -/
def lInfOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Definitional expansion of `lInfOpNorm`. -/
lemma lInfOpNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    lInfOpNorm A = ((Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) := rfl

lemma lInfOpNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ lInfOpNorm A :=
  NNReal.coe_nonneg _

@[simp]
lemma lInfOpNorm_zero [Fintype m] [Fintype n] : lInfOpNorm (0 : Matrix m n ℝ) = 0 := by
  simp [lInfOpNorm_def]

@[simp]
lemma lInfOpNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    lInfOpNorm (-A) = lInfOpNorm A := by
  simp [lInfOpNorm_def]

section LinftyBridge

open scoped Matrix.Norms.Operator

lemma lInfOpNorm_eq_linfty_opNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    lInfOpNorm A = ‖A‖ := by
  rw [lInfOpNorm_def, Matrix.linfty_opNorm_def]

lemma lInfOpNorm_mul {l' : Type*} [Fintype l'] [Fintype m] [Fintype n]
    (A : Matrix l' m ℝ) (B : Matrix m n ℝ) :
    lInfOpNorm (A * B) ≤ lInfOpNorm A * lInfOpNorm B := by
  simpa only [lInfOpNorm_eq_linfty_opNorm] using Matrix.linfty_opNorm_mul A B

lemma lInfOpNorm_mulVec [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ lInfOpNorm A * ‖v‖ := by
  simpa only [lInfOpNorm_eq_linfty_opNorm] using Matrix.linfty_opNorm_mulVec A v

lemma abs_entry_le_lInfOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ lInfOpNorm A := by
  simpa only [lInfOpNorm_eq_linfty_opNorm, Real.norm_eq_abs] using
    Matrix.norm_apply_le_linfty_opNorm A i j

lemma lInfOpNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    lInfOpNorm (A + B) ≤ lInfOpNorm A + lInfOpNorm B := by
  simpa only [lInfOpNorm_eq_linfty_opNorm] using norm_add_le A B

lemma lInfOpNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    lInfOpNorm (c • A) = |c| * lInfOpNorm A := by
  simpa only [lInfOpNorm_eq_linfty_opNorm, Real.norm_eq_abs] using norm_smul c A

@[simp]
lemma lInfOpNorm_one [Fintype V] [DecidableEq V] [Nonempty V] :
    lInfOpNorm (1 : Matrix V V ℝ) = 1 := by
  simpa only [lInfOpNorm_eq_linfty_opNorm] using (norm_one : ‖(1 : Matrix V V ℝ)‖ = 1)

end LinftyBridge

/-- Row-sum characterization of `lInfOpNorm`: `lInfOpNorm A ≤ c` iff `0 ≤ c` and every row $\ell_1$
sum $\sum_j |A_{ij}| \le c$. -/
theorem lInfOpNorm_le_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) {c : ℝ} :
    lInfOpNorm A ≤ c ↔ 0 ≤ c ∧ ∀ i : m, ∑ j : n, |A i j| ≤ c := by
  constructor
  · intro h
    refine ⟨(lInfOpNorm_nonneg A).trans h, fun i ↦ ?_⟩
    have hrow : (∑ j : n, ‖A i j‖₊ : ℝ≥0) ≤
        Finset.univ.sup (fun r : m ↦ ∑ j : n, ‖A r j‖₊) :=
      Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i)
    have hrowR : ∑ j : n, |A i j| ≤ lInfOpNorm A := by
      simpa only [lInfOpNorm_def, ← NNReal.coe_le_coe, NNReal.coe_sum, coe_nnNorm,
        Real.norm_eq_abs] using hrow
    exact hrowR.trans h
  · rintro ⟨hc, hrows⟩
    have hsup : (Finset.univ.sup fun i : m ↦ ∑ j : n, ‖A i j‖₊) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal c hc]
      simpa only [coe_nnNorm, Real.norm_eq_abs] using hrows i
    simpa only [lInfOpNorm_def, ← NNReal.coe_le_coe, Real.coe_toNNReal c hc] using hsup

/-- Entrywise maximum norm is at most `lInfOpNorm`. -/
theorem entryMaxNorm_le_lInfOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.entryMaxNorm A ≤ lInfOpNorm A := by
  rw [Matrix.entryMaxNorm_le_iff]
  exact ⟨lInfOpNorm_nonneg A, fun i j ↦ abs_entry_le_lInfOpNorm A i j⟩

/-- `entryMaxNorm` control on a matrix-vector product `A *ᵥ v` in terms of `lInfOpNorm A` and an
entrywise bound `M ≥ 0` on `v`. -/
theorem abs_mulVec_le_lInfOpNorm_mul [Fintype m] [Fintype n] (A : Matrix m n ℝ) (v : n → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j, |v j| ≤ M) (i : m) :
    |(A *ᵥ v) i| ≤ lInfOpNorm A * M := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hrow : ∑ j : n, |A i j| ≤ lInfOpNorm A := ((lInfOpNorm_le_iff A).mp le_rfl).2 i
  calc |∑ j : n, A i j * v j|
      ≤ ∑ j : n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |A i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : n, |A i j| * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : n, |A i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ lInfOpNorm A * M := mul_le_mul_of_nonneg_right hrow hM

end MatrixNorms

/-! ### 3. Common Sparsity Support and Kronecker Hessian Operators -/

section SupportAndHessian

variable {V ι : Type*}

/-- Shared nonzero support predicate: $E = \{(i, j) : \Omega_{l,ij}^0 \neq 0\}$ simultaneously
for every population $l$. -/
def HasCommonSupport (Ω : ι → Matrix V V ℝ) (E : Finset (V × V)) : Prop :=
  ∀ l : ι, ∀ i j : V, (i, j) ∈ E ↔ Ω l i j ≠ 0

/-- Unfolding equivalence for `HasCommonSupport`. -/
@[simp, grind =]
lemma hasCommonSupport_iff (Ω : ι → Matrix V V ℝ) (E : Finset (V × V)) :
    HasCommonSupport Ω E ↔ ∀ l : ι, ∀ i j : V, (i, j) ∈ E ↔ Ω l i j ≠ 0 := Iff.rfl

/-- Support inclusion predicate: `A` vanishes outside `E`. -/
def HasSupportIn (A : Matrix V V ℝ) (E : Finset (V × V)) : Prop :=
  ∀ i j : V, (i, j) ∉ E → A i j = 0

/-- Unfolding equivalence for `HasSupportIn`. -/
@[simp, grind =]
lemma hasSupportIn_iff (A : Matrix V V ℝ) (E : Finset (V × V)) :
    HasSupportIn A E ↔ ∀ i j : V, (i, j) ∉ E → A i j = 0 := Iff.rfl

/-- Symmetry predicate on an index subset `E : Finset (V × V)`. -/
def IsSymmSupport (E : Finset (V × V)) : Prop :=
  ∀ i j : V, (i, j) ∈ E ↔ (j, i) ∈ E

/-- Unfolding equivalence for `IsSymmSupport`. -/
@[simp, grind =]
lemma isSymmSupport_iff (E : Finset (V × V)) :
    IsSymmSupport E ↔ ∀ i j : V, (i, j) ∈ E ↔ (j, i) ∈ E := Iff.rfl

/-- Joint positive-definiteness across a family of population matrices. -/
def ArePosDef (Ω : ι → Matrix V V ℝ) : Prop :=
  ∀ l : ι, (Ω l).PosDef

/-- Unfolding equivalence for `ArePosDef`. -/
@[simp, grind =]
lemma arePosDef_iff (Ω : ι → Matrix V V ℝ) : ArePosDef Ω ↔ ∀ l : ι, (Ω l).PosDef := Iff.rfl

/-- Restriction $A_{(E)}$ of a matrix `A` to entries in `E`, zeroing all coordinates outside `E`.
-/
def restrictMat [DecidableEq V] (E : Finset (V × V)) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ E then A i j else 0

/-- Definitional expansion of `restrictMat`. -/
lemma restrictMat_def [DecidableEq V] (E : Finset (V × V)) (A : Matrix V V ℝ) :
    restrictMat E A = Matrix.of fun i j ↦ if (i, j) ∈ E then A i j else 0 := rfl

/-- Entrywise evaluation of `restrictMat`. -/
@[simp, grind =]
lemma restrictMat_apply [DecidableEq V] (E : Finset (V × V)) (A : Matrix V V ℝ) (i j : V) :
    restrictMat E A i j = if (i, j) ∈ E then A i j else 0 := rfl

lemma restrictMat_apply_mem [DecidableEq V] {E : Finset (V × V)} (A : Matrix V V ℝ) {i j : V}
    (hij : (i, j) ∈ E) : restrictMat E A i j = A i j := by
  simp [restrictMat_apply, hij]

lemma restrictMat_apply_notMem [DecidableEq V] {E : Finset (V × V)} (A : Matrix V V ℝ) {i j : V}
    (hij : (i, j) ∉ E) : restrictMat E A i j = 0 := by
  simp [restrictMat_apply, hij]

lemma hasSupportIn_restrictMat [DecidableEq V] (E : Finset (V × V)) (A : Matrix V V ℝ) :
    HasSupportIn (restrictMat E A) E :=
  fun _ _ hij ↦ restrictMat_apply_notMem A hij

/-- Maximum row cardinality $d = \max_{i \in V} |\{j \in V : (i, j) ∈ E\}|$ of an edge set.
Zero if `V` is empty; strictly positive whenever `V` is nonempty and every diagonal pair `(i, i)`
belongs to `E` (in particular for positive-definite supports). -/
def maxRowCard [Fintype V] [DecidableEq V] (E : Finset (V × V)) : ℕ :=
  Finset.univ.sup fun i : V ↦ (Finset.univ.filter fun j : V ↦ (i, j) ∈ E).card

/-- Definitional expansion of `maxRowCard`. -/
lemma maxRowCard_def [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    maxRowCard E =
      Finset.univ.sup fun i : V ↦ (Finset.univ.filter fun j : V ↦ (i, j) ∈ E).card := rfl

lemma rowCard_le_maxRowCard [Fintype V] [DecidableEq V] (E : Finset (V × V)) (i : V) :
    (Finset.univ.filter fun j : V ↦ (i, j) ∈ E).card ≤ maxRowCard E :=
  Finset.le_sup (f := fun r : V ↦ (Finset.univ.filter fun j : V ↦ (r, j) ∈ E).card)
    (Finset.mem_univ i)

lemma maxRowCard_pos [Fintype V] [DecidableEq V] [Nonempty V] {E : Finset (V × V)}
    (hdiag : ∀ i : V, (i, i) ∈ E) : 0 < maxRowCard E := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hmem : i₀ ∈ Finset.univ.filter fun j : V ↦ (i₀, j) ∈ E := by
    simp [hdiag i₀]
  exact (Finset.card_pos.mpr ⟨i₀, hmem⟩).trans_le (rowCard_le_maxRowCard E i₀)

lemma maxRowCard_pos_of_commonSupport [Fintype V] [DecidableEq V] [Nonempty V] [Nonempty ι]
    {Ω : ι → Matrix V V ℝ} {E : Finset (V × V)}
    (hsupp : HasCommonSupport Ω E) (hpd : ArePosDef Ω) : 0 < maxRowCard E :=
  maxRowCard_pos fun i ↦ by
    obtain ⟨l₀⟩ := ‹Nonempty ι›
    exact (hsupp l₀ i i).mpr (hpd l₀).diag_pos.ne'

/-- Sparse support row-sum bound: if `A` vanishes outside `E`, then
$\||A\||_\infty \le d \|A\|_\infty$. -/
theorem lInfOpNorm_le_maxRowCard_mul_entryMaxNorm [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {E : Finset (V × V)} (hA : HasSupportIn A E) :
    lInfOpNorm A ≤ (maxRowCard E : ℝ) * Matrix.entryMaxNorm A := by
  rw [lInfOpNorm_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Matrix.entryMaxNorm_nonneg A), fun i ↦ ?_⟩
  let rowSupp : Finset V := Finset.univ.filter fun j : V ↦ (i, j) ∈ E
  have hsplit : (∑ j : V, |A i j|) = ∑ j ∈ rowSupp, |A i j| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hnot : (i, j) ∉ E := by
      simpa [rowSupp] using hj
    rw [hA i j hnot, abs_zero]
  rw [hsplit]
  calc ∑ j ∈ rowSupp, |A i j|
      ≤ ∑ _j ∈ rowSupp, Matrix.entryMaxNorm A :=
        Finset.sum_le_sum fun j _ ↦ Matrix.abs_entry_le_entryMaxNorm A i j
    _ = (rowSupp.card : ℝ) * Matrix.entryMaxNorm A := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (maxRowCard E : ℝ) * Matrix.entryMaxNorm A :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rowCard_le_maxRowCard E i))
          (Matrix.entryMaxNorm_nonneg A)

/-- Column vectorization $\mathrm{vec}(A) : V \times V \to \mathbb{R}$. -/
def vecMat (A : Matrix V V ℝ) : V × V → ℝ := fun p ↦ A p.1 p.2

/-- Definitional expansion of `vecMat`. -/
lemma vecMat_def (A : Matrix V V ℝ) : vecMat A = fun p ↦ A p.1 p.2 := rfl

@[simp, grind =]
lemma vecMat_apply (A : Matrix V V ℝ) (p : V × V) : vecMat A p = A p.1 p.2 := rfl

@[simp]
lemma vecMat_add (A B : Matrix V V ℝ) : vecMat (A + B) = vecMat A + vecMat B := rfl

@[simp]
lemma vecMat_sub (A B : Matrix V V ℝ) : vecMat (A - B) = vecMat A - vecMat B := rfl

@[simp]
lemma vecMat_smul (c : ℝ) (A : Matrix V V ℝ) : vecMat (c • A) = c • vecMat A := rfl

/-- Kronecker Hessian $\eta(\Omega) = S \otimes S$ of the negative log-determinant. -/
def edgeHessian (S : Matrix V V ℝ) : Matrix (V × V) (V × V) ℝ :=
  S ⊗ₖ S

/-- Definitional expansion of `edgeHessian`. -/
lemma edgeHessian_def (S : Matrix V V ℝ) : edgeHessian S = S ⊗ₖ S := rfl

@[simp, grind =]
lemma edgeHessian_apply (S : Matrix V V ℝ) (p q : V × V) :
    edgeHessian S p q = S p.1 q.1 * S p.2 q.2 := rfl

/-- Block submatrix $\eta_{S_1 S_2} = [S \otimes S]_{S_1 S_2}$ indexed by pairs of
coordinate subsets. -/
def edgeHessianBlock (S : Matrix V V ℝ) (S₁ S₂ : Finset (V × V)) : Matrix S₁ S₂ ℝ :=
  (edgeHessian S).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `edgeHessianBlock`. -/
lemma edgeHessianBlock_def (S : Matrix V V ℝ) (S₁ S₂ : Finset (V × V)) :
    edgeHessianBlock S S₁ S₂ = (edgeHessian S).submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
lemma edgeHessianBlock_apply (S : Matrix V V ℝ) (S₁ S₂ : Finset (V × V))
    (p : S₁) (q : S₂) :
    edgeHessianBlock S S₁ S₂ p q = S p.1.1 q.1.1 * S p.1.2 q.1.2 := rfl

/-- Positive definiteness of the Kronecker Hessian $S \otimes S$ when $S \succ 0$. -/
theorem posDef_edgeHessian [Finite V] {S : Matrix V V ℝ} (hS : S.PosDef) :
    (edgeHessian S).PosDef := by
  classical
  exact hS.kronecker hS

/-- Positive definiteness of the principal edge block $\eta_{EE} = [S \otimes S]_{EE}$. -/
theorem posDef_edgeHessianBlock [Finite V] {S : Matrix V V ℝ} (hS : S.PosDef)
    (E : Finset (V × V)) : (edgeHessianBlock S E E).PosDef :=
  (posDef_edgeHessian hS).submatrix Subtype.val_injective

/-- Invertibility of the principal edge Hessian block $\eta_{EE}$. -/
theorem isUnit_edgeHessianBlock [Finite V] [DecidableEq V] {S : Matrix V V ℝ} (hS : S.PosDef)
    (E : Finset (V × V)) : IsUnit (edgeHessianBlock S E E) :=
  (posDef_edgeHessianBlock hS E).isUnit

/-- Exact Kronecker action identity: for symmetric $S$,
$(S \otimes S)\mathrm{vec}(\Delta) = \mathrm{vec}(S \Delta S)$. -/
theorem edgeHessian_mulVec_vecMat [Fintype V] {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (Δ : Matrix V V ℝ) :
    edgeHessian S *ᵥ vecMat Δ = vecMat (S * Δ * S) := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [edgeHessian_apply, vecMat_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hlj : S j l = S l j := by simpa using hS.apply l j
  rw [hlj]
  ring

/-- Covariance $\ell_\infty$-operator norm $\kappa_{\Sigma^0} = \||\Sigma^0\||_\infty$. -/
def kappaSigma [Fintype V] (S : Matrix V V ℝ) : ℝ :=
  lInfOpNorm S

/-- Definitional expansion of `kappaSigma`. -/
lemma kappaSigma_def [Fintype V] (S : Matrix V V ℝ) : kappaSigma S = lInfOpNorm S := rfl

lemma kappaSigma_nonneg [Fintype V] (S : Matrix V V ℝ) : 0 ≤ kappaSigma S :=
  lInfOpNorm_nonneg S

lemma kappaSigma_pos [Fintype V] [Nonempty V] {S : Matrix V V ℝ} (hS : S.PosDef) :
    0 < kappaSigma S := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (hS.diag_pos (i := i₀)).trans_le
    ((le_abs_self _).trans (abs_entry_le_lInfOpNorm S i₀ i₀))

/-- Hessian inverse $\ell_\infty$-operator norm
$\kappa_{\eta^0} = \||(\eta_{EE}^0)^{-1}\||_\infty$. -/
def kappaEta [DecidableEq V] (S : Matrix V V ℝ) (E : Finset (V × V)) : ℝ :=
  lInfOpNorm ((edgeHessianBlock S E E)⁻¹)

/-- Definitional expansion of `kappaEta`. -/
lemma kappaEta_def [DecidableEq V] (S : Matrix V V ℝ) (E : Finset (V × V)) :
    kappaEta S E = lInfOpNorm ((edgeHessianBlock S E E)⁻¹) := rfl

lemma kappaEta_nonneg [DecidableEq V] (S : Matrix V V ℝ) (E : Finset (V × V)) :
    0 ≤ kappaEta S E :=
  lInfOpNorm_nonneg _

lemma kappaEta_pos [Finite V] [DecidableEq V] {S : Matrix V V ℝ} (hS : S.PosDef)
    {E : Finset (V × V)} (hE : E.Nonempty) : 0 < kappaEta S E := by
  have hpd : (edgeHessianBlock S E E)⁻¹.PosDef := (posDef_edgeHessianBlock hS E).inv
  obtain ⟨e, he⟩ := hE
  let idx : {x // x ∈ E} := ⟨e, he⟩
  have hdiag : 0 < (edgeHessianBlock S E E)⁻¹ idx idx := hpd.diag_pos
  exact hdiag.trans_le ((le_abs_self _).trans (abs_entry_le_lInfOpNorm _ idx idx))

/-- Constant $C_1 = \min_{l_1} \min\left\{\frac{1}{3\kappa_{\Sigma_{l_1}^0}},
\frac{1}{3\kappa_{\Sigma_{l_1}^0}^3 \kappa_{\eta_{l_1}^0}}\right\}$ from Assumption 6.
Uses `Finset.univ.inf'` on `[Nonempty ι]` to avoid totalized infimum junk values. -/
def constC1 [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun l₁ : ι ↦
    min (1 / (3 * kappaSigma (S₀ l₁)))
      (1 / (3 * (kappaSigma (S₀ l₁)) ^ 3 * kappaEta (S₀ l₁) E))

/-- Definitional expansion of `constC1`. -/
lemma constC1_def [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) :
    constC1 S₀ E = Finset.univ.inf' Finset.univ_nonempty fun l₁ : ι ↦
      min (1 / (3 * kappaSigma (S₀ l₁)))
        (1 / (3 * (kappaSigma (S₀ l₁)) ^ 3 * kappaEta (S₀ l₁) E)) := rfl

lemma constC1_le [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (S₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (l₁ : ι) :
    constC1 S₀ E ≤ min (1 / (3 * kappaSigma (S₀ l₁)))
      (1 / (3 * (kappaSigma (S₀ l₁)) ^ 3 * kappaEta (S₀ l₁) E)) :=
  Finset.inf'_le _ (Finset.mem_univ l₁)

lemma constC1_pos [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {S₀ : ι → Matrix V V ℝ} (hS : ArePosDef S₀) {E : Finset (V × V)} (hE : E.Nonempty) :
    0 < constC1 S₀ E := by
  rw [constC1_def, Finset.lt_inf'_iff]
  intro l₁ _
  have hs : 0 < kappaSigma (S₀ l₁) := kappaSigma_pos (hS l₁)
  have he : 0 < kappaEta (S₀ l₁) E := kappaEta_pos (hS l₁) hE
  exact lt_min (by positivity) (by positivity)

end SupportAndHessian

/-! ### 4. Neighborhoods and Standing Theoretical Assumptions -/

section NeighborhoodsAndAssumptions

variable {V ι : Type*}

/-- Elementwise supremum-norm neighborhood
$\mathcal{B}_\infty(\epsilon) = \{\{\Omega_l\} : \max_l \|\Omega_l - \Omega_l^0\|_\infty \le
\epsilon\}$ from `(32)`. -/
def supNormBall [Fintype V] (Ω₀ : ι → Matrix V V ℝ) (ε : ℝ) : Set (ι → Matrix V V ℝ) :=
  {Ω | ∀ l : ι, Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ ε}

/-- Definitional expansion of `supNormBall`. -/
lemma supNormBall_def [Fintype V] (Ω₀ : ι → Matrix V V ℝ) (ε : ℝ) :
    supNormBall Ω₀ ε = {Ω | ∀ l : ι, Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ ε} := rfl

@[simp, grind =]
lemma mem_supNormBall_iff [Fintype V] {Ω₀ Ω : ι → Matrix V V ℝ} {ε : ℝ} :
    Ω ∈ supNormBall Ω₀ ε ↔ ∀ l : ι, Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ ε := Iff.rfl

/-- Positive-definite subset of the $\epsilon$-sup-norm ball $\mathcal{B}_\infty(\epsilon) \cap
(\mathcal{S}_{++}^p)^L$. -/
def supNormPosDefBall [Fintype V] (Ω₀ : ι → Matrix V V ℝ) (ε : ℝ) : Set (ι → Matrix V V ℝ) :=
  {Ω | ArePosDef Ω ∧ Ω ∈ supNormBall Ω₀ ε}

@[simp, grind =]
lemma mem_supNormPosDefBall_iff [Fintype V] {Ω₀ Ω : ι → Matrix V V ℝ} {ε : ℝ} :
    Ω ∈ supNormPosDefBall Ω₀ ε ↔ ArePosDef Ω ∧ Ω ∈ supNormBall Ω₀ ε := Iff.rfl

/-- Support-restricted positive-definite $\epsilon$-sup-norm ball
$\mathcal{B}_{\infty, E}^+(\epsilon)$ over matrices supported in $E$. -/
def supNormSupportPosDefBall [Fintype V] (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (ε : ℝ) :
    Set (ι → Matrix V V ℝ) :=
  {Ω | ArePosDef Ω ∧ (∀ l : ι, HasSupportIn (Ω l) E) ∧ Ω ∈ supNormBall Ω₀ ε}

@[simp, grind =]
lemma mem_supNormSupportPosDefBall_iff [Fintype V] {Ω₀ Ω : ι → Matrix V V ℝ}
    {E : Finset (V × V)} {ε : ℝ} :
    Ω ∈ supNormSupportPosDefBall Ω₀ E ε ↔
      ArePosDef Ω ∧ (∀ l : ι, HasSupportIn (Ω l) E) ∧ Ω ∈ supNormBall Ω₀ ε := Iff.rfl

/-- Assumption 3 (Bounded eigenvalues): there exists $L_1 > 0$ such that
$0 < L_1 < \Lambda_{\min}(\Omega_l^0) \le \Lambda_{\max}(\Omega_l^0) < L_1^{-1}$ for every
population $l$. -/
def HasEigenvalueBounds [Fintype V] [DecidableEq V] [Nonempty V]
    (Ω₀ : ι → Matrix V V ℝ) (L₁ : ℝ) : Prop :=
  0 < L₁ ∧ ∀ l : ι, ∃ h : (Ω₀ l).IsHermitian,
    L₁ < h.minEigenvalue ∧ h.maxEigenvalue < L₁⁻¹

/-- Unfolding equivalence for `HasEigenvalueBounds`. -/
@[simp, grind =]
lemma hasEigenvalueBounds_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (Ω₀ : ι → Matrix V V ℝ) (L₁ : ℝ) :
    HasEigenvalueBounds Ω₀ L₁ ↔
      0 < L₁ ∧ ∀ l : ι, ∃ h : (Ω₀ l).IsHermitian,
        L₁ < h.minEigenvalue ∧ h.maxEigenvalue < L₁⁻¹ := Iff.rfl

lemma arePosDef_of_hasEigenvalueBounds [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω₀ : ι → Matrix V V ℝ} {L₁ : ℝ} (h : HasEigenvalueBounds Ω₀ L₁) : ArePosDef Ω₀ := by
  intro l
  obtain ⟨hH, hmin, _⟩ := h.2 l
  exact hH.posDef_iff_minEigenvalue_pos.mpr (h.1.trans hmin)

/-- Assumption 5 (Simultaneous irrepresentability condition `(29)`): for $\alpha \in (0, 1]$,
$\max_{e \in E^c} \|\eta_{l, e E}^0 (\eta_{l, E E}^0)^{-1}\|_1 \le 1 - \alpha$ across all
populations $l$. -/
def IsIrrepresentable [Fintype V] [DecidableEq V]
    (S₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∀ l : ι,
    lInfOpNorm (edgeHessianBlock (S₀ l) Eᶜ E * (edgeHessianBlock (S₀ l) E E)⁻¹) ≤ 1 - α

/-- Unfolding equivalence for `IsIrrepresentable`. -/
@[simp, grind =]
lemma isIrrepresentable_iff [Fintype V] [DecidableEq V]
    (S₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (α : ℝ) :
    IsIrrepresentable S₀ E α ↔
      0 < α ∧ α ≤ 1 ∧ ∀ l : ι,
        lInfOpNorm (edgeHessianBlock (S₀ l) Eᶜ E * (edgeHessianBlock (S₀ l) E E)⁻¹) ≤ 1 - α :=
  Iff.rfl

/-- Assumption 6.1 (Minimum average signal strength `(47)`):
for every $(i, j) \in E$, $|\overline{\Omega}_{ij}^0| > \frac{C_1}{d} +
\left(\frac{C_1}{d}\right)^{1/4}$, where $d = \mathrm{maxRowCard}(E) > 0$. -/
def HasMinSignalStrength [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) : Prop :=
  0 < maxRowCard E ∧ ∀ p ∈ E,
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    C₁ / d + (C₁ / d) ^ ((1 : ℝ) / 4) < |meanMat Ω₀ p.1 p.2|

/-- Assumption 6.2 (Heterogeneity bound `(48)`): for positive $c$ and $\delta \ge 0$,
$\max_{l, (i, j) \in E} |\Omega_{l,ij}^0 - \overline{\Omega}_{ij}^0| /
|\overline{\Omega}_{ij}^0| \le \frac{-1 + \sqrt{1 + 2 c \delta^{1/4}}}{2}$. -/
def HasBoundedHeterogeneity [Fintype ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (δ c : ℝ) : Prop :=
  0 < c ∧ 0 ≤ δ ∧ ∀ l : ι, ∀ p ∈ E,
    meanMat Ω₀ p.1 p.2 ≠ 0 ∧
      |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
        (-1 + Real.sqrt (1 + 2 * c * δ ^ ((1 : ℝ) / 4))) / 2

/-- Assumption 6 (Well-behaved precision matrices): conjunction of `HasMinSignalStrength` and
`HasBoundedHeterogeneity`. -/
def HasWellBehavedPrecision [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (δ c : ℝ) : Prop :=
  HasMinSignalStrength Ω₀ E ∧ HasBoundedHeterogeneity Ω₀ E δ c

@[simp, grind =]
lemma hasWellBehavedPrecision_iff [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (δ c : ℝ) :
    HasWellBehavedPrecision Ω₀ E δ c ↔
      HasMinSignalStrength Ω₀ E ∧ HasBoundedHeterogeneity Ω₀ E δ c := Iff.rfl

@[simp, grind =]
lemma hasMinSignalStrength_iff [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) :
    HasMinSignalStrength Ω₀ E ↔
      0 < maxRowCard E ∧ ∀ p ∈ E,
        constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ) +
          (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)) ^ ((1 : ℝ) / 4) <
          |meanMat Ω₀ p.1 p.2| := Iff.rfl

@[simp, grind =]
lemma hasBoundedHeterogeneity_iff [Fintype ι]
    (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V)) (δ c : ℝ) :
    HasBoundedHeterogeneity Ω₀ E δ c ↔
      0 < c ∧ 0 ≤ δ ∧ ∀ l : ι, ∀ p ∈ E,
        meanMat Ω₀ p.1 p.2 ≠ 0 ∧
          |Ω₀ l p.1 p.2 - meanMat Ω₀ p.1 p.2| / |meanMat Ω₀ p.1 p.2| ≤
            (-1 + Real.sqrt (1 + 2 * c * δ ^ ((1 : ℝ) / 4))) / 2 := Iff.rfl

lemma isSymmSupport_of_hasCommonSupport [Nonempty ι] {Ω : ι → Matrix V V ℝ}
    {E : Finset (V × V)} (hsupp : HasCommonSupport Ω E) (hH : ∀ l, (Ω l).IsHermitian) :
    IsSymmSupport E := by
  intro i j
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  have h1 := hsupp l₀ i j
  have h2 := hsupp l₀ j i
  have hsym : Ω l₀ i j = Ω l₀ j i := by simpa using (hH l₀).apply j i
  rw [hsym] at h1
  exact h1.trans h2.symm

lemma convex_supNormBall [Fintype V] (Ω₀ : ι → Matrix V V ℝ) (ε : ℝ) :
    Convex ℝ (supNormBall Ω₀ ε) := by
  intro x hx y hy a b ha hb hab l
  have hdiff : (a • x + b • y) l - Ω₀ l = a • (x l - Ω₀ l) + b • (y l - Ω₀ l) := by
    ext i j
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [show a * x l i j + b * y l i j - Ω₀ l i j =
      a * (x l i j - Ω₀ l i j) + b * (y l i j - Ω₀ l i j) by
      calc a * x l i j + b * y l i j - Ω₀ l i j
          = a * x l i j + b * y l i j - (a + b) * Ω₀ l i j := by rw [hab, one_mul]
        _ = a * (x l i j - Ω₀ l i j) + b * (y l i j - Ω₀ l i j) := by ring]
  rw [hdiff]
  refine (Matrix.entryMaxNorm_add_le _ _).trans ?_
  rw [Matrix.entryMaxNorm_smul, Matrix.entryMaxNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * Matrix.entryMaxNorm (x l - Ω₀ l) + b * Matrix.entryMaxNorm (y l - Ω₀ l)
      ≤ a * ε + b * ε :=
        add_le_add (mul_le_mul_of_nonneg_left (hx l) ha) (mul_le_mul_of_nonneg_left (hy l) hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

lemma convex_supNormSupportPosDefBall [Fintype V] (Ω₀ : ι → Matrix V V ℝ)
    (E : Finset (V × V)) (ε : ℝ) :
    Convex ℝ (supNormSupportPosDefBall Ω₀ E ε) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun l ↦ ?_, fun l i j hij ↦ ?_, convex_supNormBall Ω₀ ε hx.2.2 hy.2.2 ha hb hab⟩
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy.1 l
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hx.1 l
      · exact ((hx.1 l).smul ha').add ((hy.1 l).smul hb')
  · simp [hx.2.1 l i j hij, hy.2.1 l i j hij]

end NeighborhoodsAndAssumptions

end Papers.arxiv_2607_23577
