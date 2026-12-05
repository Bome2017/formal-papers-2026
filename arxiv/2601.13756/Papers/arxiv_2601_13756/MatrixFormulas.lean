module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Kaminer, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "A turnpike property in an
eigenvalue optimization problem", arXiv:2601.13756 (v1), https://arxiv.org/abs/2601.13756.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

import Mathlib.Combinatorics.Quiver.Path.Vertices
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix Formulas, Irreducibility, Norm Identities, and Explicit Spectra for the RFM Matrix

Formalizes the symmetric tridiagonal matrix `B(λ)` (`rfmMatrix`), its `ω`-reparametrization
`A(ω)` (`omegaMatrix`), its cyclic extension `C(λ)` (`cyclicRfmMatrix`), irreducibility criteria
for symmetric and periodic tridiagonal matrices, spectral/operator-norm identities and blow-up
bounds, scaling, continuity, strict monotonicity of the Perron root, and explicit spectral formulas
for the all-ones and boundary-halved test vectors.

## Main declarations

- **Matrix constructors and basic properties**: `rfmMatrix`, `rfmMatrix_def`,
  `rfmMatrix_apply_self`, `rfmMatrix_diag`, `rfmMatrix_succ`, `rfmMatrix_succ_rpow`,
  `rfmMatrix_pred`, `rfmMatrix_nonneg`, `isSymm_rfmMatrix`, `isHermitian_rfmMatrix`,
  `rfmMatrix_smul`, `continuousOn_rfmMatrix`, `omegaMatrix`, `elementarySymTridiag`,
  `omegaMatrix_eq_sum_smul`, `rfmMatrix_eq_omegaMatrix`, `cyclicRfmMatrix`,
  `isSymm_cyclicRfmMatrix`, `isHermitian_cyclicRfmMatrix`, `cyclicRfmMatrix_nonneg`,
  `cyclicRfmMatrix_apply_succ_mod`, `cyclicRfmMatrix_apply_pred_mod`.
- **Irreducibility, norm identities, blow-up, continuity, and monotonicity**:
  `isIrreducible_symTridiag_of_pos`, `isIrreducible_periodicSymTridiag_of_pos`,
  `isIrreducible_rfmMatrix`, `perronRoot_rfmMatrix_pos`, `isIrreducible_cyclicRfmMatrix`,
  `isSymm_nonneg_maxEigenvalue_eq_perronRoot`, `isSymm_nonneg_l2_opNorm_eq_maxEigenvalue`,
  `isSymm_nonneg_l2_opNorm_eq_perronRoot`, `l2_opNorm_ne_maxEigenvalue_symm_counterexample`,
  `l2_opNorm_rfmMatrix_eq_perronRoot`, `transpose_mul_rfmMatrix_apply_zero`,
  `transpose_mul_rfmMatrix_apply_interior`, `transpose_mul_rfmMatrix_apply_last`,
  `inv_le_sq_perronRoot_rfmMatrix`, `perronRoot_rfmMatrix_zpow_neg_two_le`,
  `perronRoot_rfmMatrix_smul`, `continuousOn_perronRoot_rfmMatrix`, `perronRoot_le_of_le`,
  `perronRoot_lt_of_lt_ne`, `perronRoot_rfmMatrix_antitone`,
  `perronRoot_rfmMatrix_strictAnti_of_le_ne`.
- **Explicit spectra and test vectors**: `allOnesVec`, `allOnesEigenvector`,
  `mulVec_rfmMatrix_allOnesEigenvector`, `allOnesEigenvector_ne_zero`,
  `mem_spectrum_rfmMatrix_allOnes`, `spectrum_rfmMatrix_allOnes`,
  `perronRoot_rfmMatrix_allOnes`, `sum_sq_sin_allOnes`, `perronVec_rfmMatrix_allOnes`,
  `tildeLambda`, `tildePerronVec`, `sum_tildeLambda_eq`, `tildeLambda_pos`, `tildePerronVec_pos`,
  `tildePerronVec_dotProduct_self`, `mulVec_rfmMatrix_tildeLambda`,
  `perronRoot_rfmMatrix_tildeLambda`, `perronVec_rfmMatrix_tildeLambda`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.13756v1`):
- `\label{eq:B_spec}`: `rfmMatrix` and its symmetry, nonnegativity, irreducibility, and
  regularity properties.
- `\label{rem:uniq}`: `isSymm_nonneg_l2_opNorm_eq_maxEigenvalue`,
  `l2_opNorm_rfmMatrix_eq_perronRoot`, `transpose_mul_rfmMatrix_apply_*`,
  `inv_le_sq_perronRoot_rfmMatrix`, and `continuousOn_perronRoot_rfmMatrix`.
- `\label{remT:scaling}`: `rfmMatrix_smul` and `perronRoot_rfmMatrix_smul`.
- `\label{remark:sol_all_ones}` and `\label{eq:lam_mx_mat-ones}`:
  `allOnesVec`, `allOnesEigenvector`, `mem_spectrum_rfmMatrix_allOnes`,
  `perronRoot_rfmMatrix_allOnes`, and `perronVec_rfmMatrix_allOnes`.
- `A(\omega)` and `E_i` (Section 2): `omegaMatrix`, `elementarySymTridiag`,
  `omegaMatrix_eq_sum_smul`, and `rfmMatrix_eq_omegaMatrix`.
- `\label{rem:anot_not_opt}`, `\label{eq:tilde_sigma}`:
  `tildeLambda`, `tildePerronVec`, `sum_tildeLambda_eq`, `perronRoot_rfmMatrix_tildeLambda`,
  and `perronVec_rfmMatrix_tildeLambda`.
- `\label{eq:C_spec}`: `cyclicRfmMatrix` and `isIrreducible_cyclicRfmMatrix`.

## Formalization Notes

- In `\label{rem:uniq}` (`arXiv:2601.13756v1`), it is stated that if `A` is symmetric then its
  induced Euclidean norm `‖A‖₂` equals `σ(A)` (its largest eigenvalue). Without an additional
  nonnegativity or positive-semidefiniteness assumption, `‖A‖₂ = max |λ_min(A)| |λ_max(A)|` can
  exceed `λ_max(A)` (witnessed by `l2_opNorm_ne_maxEigenvalue_symm_counterexample` on
  `diag(1, -2)`). For `B(λ)` and any entrywise nonnegative symmetric matrix, the identity holds
  (`isSymm_nonneg_l2_opNorm_eq_maxEigenvalue`).
-/

@[expose] public section

namespace Papers.arxiv_2601_13756

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
open Matrix

/-! ### 1. RFM, Omega, and Cyclic Tridiagonal Matrices -/

section MatrixDefinitions

/-- The `(n + 2) × (n + 2)` symmetric tridiagonal matrix `B(λ)` associated with transition rates
`λ : Fin (n + 1) → ℝ`, having `0` on the diagonal and `(Real.sqrt (λ i))⁻¹` on the
sub- and super-diagonals. -/
noncomputable def rfmMatrix (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.symTridiag (n + 2) 0 (fun i ↦ (Real.sqrt (lam i))⁻¹)

/-- Definitional expansion of `rfmMatrix`. -/
theorem rfmMatrix_def (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    rfmMatrix n lam = Matrix.symTridiag (n + 2) 0 (fun i ↦ (Real.sqrt (lam i))⁻¹) := rfl

@[simp, grind =] theorem rfmMatrix_apply_self (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 2)) : rfmMatrix n lam i i = 0 := by
  simp [rfmMatrix_def]

/-- The main diagonal of `rfmMatrix n lam` is identically zero. -/
theorem rfmMatrix_diag (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    Matrix.diag (rfmMatrix n lam) = 0 :=
  funext (rfmMatrix_apply_self n lam)

@[simp, grind =] theorem rfmMatrix_succ (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    rfmMatrix n lam ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = (Real.sqrt (lam i))⁻¹ := by
  rw [rfmMatrix_def]
  exact Matrix.symTridiag_succ (N := n + 2) 0 (fun k ↦ (Real.sqrt (lam k))⁻¹) i

@[simp, grind =] theorem rfmMatrix_pred (n : ℕ) (lam : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    rfmMatrix n lam ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = (Real.sqrt (lam i))⁻¹ := by
  rw [rfmMatrix_def]
  exact Matrix.symTridiag_pred (N := n + 2) 0 (fun k ↦ (Real.sqrt (lam k))⁻¹) i

/-- Real-power expression `(lam i) ^ (-(1 / 2 : ℝ))` for the superdiagonal entries of
`rfmMatrix n lam` when `0 < lam i`. -/
theorem rfmMatrix_succ_rpow {n : ℕ} {lam : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hi : 0 < lam i) :
    rfmMatrix n lam ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = (lam i) ^ (-(1 / 2 : ℝ)) := by
  rw [rfmMatrix_succ, Real.sqrt_eq_rpow, ← Real.rpow_neg hi.le]

/-- Real-power expression `(lam i) ^ (-(1 / 2 : ℝ))` for the subdiagonal entries of
`rfmMatrix n lam` when `0 < lam i`. -/
theorem rfmMatrix_pred_rpow {n : ℕ} {lam : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hi : 0 < lam i) :
    rfmMatrix n lam ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = (lam i) ^ (-(1 / 2 : ℝ)) := by
  rw [rfmMatrix_pred, Real.sqrt_eq_rpow, ← Real.rpow_neg hi.le]

/-- Entries of `rfmMatrix n lam` off the diagonal and adjacent off-diagonals vanish. -/
theorem rfmMatrix_eq_zero_of_dist_gt_one (n : ℕ) (lam : Fin (n + 1) → ℝ) {i j : Fin (n + 2)}
    (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) : rfmMatrix n lam i j = 0 := by
  rw [rfmMatrix_def]
  exact Matrix.symTridiag_eq_zero_of_dist_gt_one 0 _ hij h1 h2

/-- Every entry of `rfmMatrix n lam` is nonnegative. -/
theorem rfmMatrix_nonneg (n : ℕ) (lam : Fin (n + 1) → ℝ) (i j : Fin (n + 2)) :
    0 ≤ rfmMatrix n lam i j := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.1 + 1 = j.1
    · have h := rfmMatrix_succ n lam ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin (n + 2)) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) = j from Fin.ext h1] at h
      rw [h]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · by_cases h2 : j.1 + 1 = i.1
      · have h := rfmMatrix_pred n lam ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin (n + 2)) = j from rfl] at h
        rw [h]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · rw [rfmMatrix_eq_zero_of_dist_gt_one n lam hij h1 h2]

@[simp, grind =] theorem rfmMatrix_transpose (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (rfmMatrix n lam)ᵀ = rfmMatrix n lam := by
  rw [rfmMatrix_def]; exact Matrix.symTridiag_transpose _ _

/-- `rfmMatrix n lam` is symmetric for every `lam`. -/
theorem isSymm_rfmMatrix (n : ℕ) (lam : Fin (n + 1) → ℝ) : (rfmMatrix n lam).IsSymm :=
  rfmMatrix_transpose n lam

/-- `rfmMatrix n lam` is Hermitian over `ℝ` for every `lam`. -/
theorem isHermitian_rfmMatrix (n : ℕ) (lam : Fin (n + 1) → ℝ) : (rfmMatrix n lam).IsHermitian :=
  rfmMatrix_transpose n lam

/-- Positive scaling law `B(c • λ) = (√c)⁻¹ • B(λ)` for `0 < c`. -/
theorem rfmMatrix_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin (n + 1) → ℝ) :
    rfmMatrix n (c • lam) = (Real.sqrt c)⁻¹ • rfmMatrix n lam := by
  rw [rfmMatrix_def, rfmMatrix_def, Matrix.symTridiag_smul, smul_zero]
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hc.le, mul_inv]

/-- `rfmMatrix n` is continuous on the positive orthant `{lam | ∀ i, 0 < lam i}`. -/
theorem continuousOn_rfmMatrix (n : ℕ) :
    ContinuousOn (rfmMatrix n) {lam : Fin (n + 1) → ℝ | ∀ i, 0 < lam i} := by
  have hcomp : rfmMatrix n = (fun p : (Fin (n + 2) → ℝ) × (Fin (n + 1) → ℝ) ↦
      Matrix.symTridiag (n + 2) p.1 p.2) ∘
      (fun lam ↦ ((0 : Fin (n + 2) → ℝ), fun i ↦ (Real.sqrt (lam i))⁻¹)) := by
    ext lam i j; rfl
  rw [hcomp]
  refine (Matrix.continuous_symTridiag (n + 2)).comp_continuousOn ?_
  refine ContinuousOn.prodMk continuousOn_const (continuousOn_pi.2 fun i ↦ ?_)
  exact ContinuousOn.inv₀
    ((Real.continuous_sqrt.comp (continuous_apply i)).continuousOn)
    fun lam hlam ↦ (Real.sqrt_pos.mpr (hlam i)).ne'

/-- The `(n + 2) × (n + 2)` symmetric tridiagonal matrix `A(ω)` with `0` on the diagonal and
`ω : Fin (n + 1) → ℝ` on the sub- and super-diagonals. -/
def omegaMatrix (n : ℕ) (ω : Fin (n + 1) → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.symTridiag (n + 2) 0 ω

/-- Definitional expansion of `omegaMatrix`. -/
theorem omegaMatrix_def (n : ℕ) (ω : Fin (n + 1) → ℝ) :
    omegaMatrix n ω = Matrix.symTridiag (n + 2) 0 ω := rfl

@[simp, grind =] theorem omegaMatrix_apply_self (n : ℕ) (ω : Fin (n + 1) → ℝ)
    (i : Fin (n + 2)) : omegaMatrix n ω i i = 0 := by
  simp [omegaMatrix_def]

/-- The main diagonal of `omegaMatrix n ω` is identically zero. -/
theorem omegaMatrix_diag (n : ℕ) (ω : Fin (n + 1) → ℝ) :
    Matrix.diag (omegaMatrix n ω) = 0 :=
  funext (omegaMatrix_apply_self n ω)

@[simp, grind =] theorem omegaMatrix_succ (n : ℕ) (ω : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    omegaMatrix n ω ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = ω i := by
  rw [omegaMatrix_def]; exact Matrix.symTridiag_succ (N := n + 2) 0 ω i

@[simp, grind =] theorem omegaMatrix_pred (n : ℕ) (ω : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    omegaMatrix n ω ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = ω i := by
  rw [omegaMatrix_def]; exact Matrix.symTridiag_pred (N := n + 2) 0 ω i

/-- `omegaMatrix n ω` is symmetric. -/
theorem isSymm_omegaMatrix (n : ℕ) (ω : Fin (n + 1) → ℝ) : (omegaMatrix n ω).IsSymm := by
  rw [omegaMatrix_def]; exact Matrix.isSymm_symTridiag _ _ _

/-- `omegaMatrix n ω` is Hermitian over `ℝ`. -/
theorem isHermitian_omegaMatrix (n : ℕ) (ω : Fin (n + 1) → ℝ) :
    (omegaMatrix n ω).IsHermitian :=
  isSymm_omegaMatrix n ω

/-- The `(n + 2) × (n + 2)` elementary symmetric off-diagonal basis matrix `E_i` having `1` at
positions `(i, i + 1)` and `(i + 1, i)` and `0` elsewhere. -/
def elementarySymTridiag (n : ℕ) (i : Fin (n + 1)) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.symTridiag (n + 2) 0 (Pi.single i 1)

/-- Definitional expansion of `elementarySymTridiag`. -/
theorem elementarySymTridiag_def (n : ℕ) (i : Fin (n + 1)) :
    elementarySymTridiag n i = Matrix.symTridiag (n + 2) 0 (Pi.single i 1) := rfl

@[simp, grind =] theorem elementarySymTridiag_apply_self (n : ℕ) (i : Fin (n + 1))
    (j : Fin (n + 2)) : elementarySymTridiag n i j j = 0 := by
  simp [elementarySymTridiag_def]

@[simp, grind =] theorem elementarySymTridiag_succ (n : ℕ) (i k : Fin (n + 1)) :
    elementarySymTridiag n i ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = if k = i then 1 else 0 := by
  rw [elementarySymTridiag_def, Matrix.symTridiag_succ (N := n + 2) 0 (Pi.single i 1) k,
    Pi.single_apply]

@[simp, grind =] theorem elementarySymTridiag_pred (n : ℕ) (i k : Fin (n + 1)) :
    elementarySymTridiag n i ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ = if k = i then 1 else 0 := by
  rw [elementarySymTridiag_def, Matrix.symTridiag_pred (N := n + 2) 0 (Pi.single i 1) k,
    Pi.single_apply]

/-- `elementarySymTridiag n i` is symmetric. -/
theorem isSymm_elementarySymTridiag (n : ℕ) (i : Fin (n + 1)) :
    (elementarySymTridiag n i).IsSymm := by
  rw [elementarySymTridiag_def]; exact Matrix.isSymm_symTridiag _ _ _

private lemma sum_symTridiag_zero_diag {N : ℕ} (s : Finset (Fin (N + 1)))
    (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    ∑ i ∈ s, Matrix.symTridiag (N + 2) 0 (f i) = Matrix.symTridiag (N + 2) 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih, Matrix.symTridiag_add, add_zero, Finset.sum_insert has]

/-- Linear expansion `A(ω) = ∑ i, ω i • E_i` for `omegaMatrix`. -/
theorem omegaMatrix_eq_sum_smul (n : ℕ) (ω : Fin (n + 1) → ℝ) :
    omegaMatrix n ω = ∑ i : Fin (n + 1), ω i • elementarySymTridiag n i := by
  classical
  have hterm (i : Fin (n + 1)) :
      ω i • elementarySymTridiag n i = Matrix.symTridiag (n + 2) 0 (ω i • Pi.single i 1) := by
    rw [elementarySymTridiag_def, Matrix.symTridiag_smul, smul_zero]
  simp_rw [hterm, sum_symTridiag_zero_diag]
  rw [omegaMatrix_def]
  congr 1; ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Identification `B(λ) = A(λ^{-1/2})` between `rfmMatrix` and `omegaMatrix`. -/
theorem rfmMatrix_eq_omegaMatrix (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    rfmMatrix n lam = omegaMatrix n (fun i ↦ (Real.sqrt (lam i))⁻¹) := rfl

/-- The `(n + 2) × (n + 2)` periodic symmetric tridiagonal matrix `C(λ)` obtained by wrapping
the corner weights `λ_{n+1}^{-1/2}` between indices `0` and `n + 1`. -/
noncomputable def cyclicRfmMatrix (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.periodicSymTridiag (n + 2) 0 (fun i ↦ (Real.sqrt (lam i))⁻¹)

/-- Definitional expansion of `cyclicRfmMatrix`. -/
theorem cyclicRfmMatrix_def (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    cyclicRfmMatrix n lam =
      Matrix.periodicSymTridiag (n + 2) 0 (fun i ↦ (Real.sqrt (lam i))⁻¹) := rfl

@[simp, grind =] theorem cyclicRfmMatrix_apply_self (n : ℕ) (lam : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) : cyclicRfmMatrix n lam i i = 0 := by
  simp [cyclicRfmMatrix_def]

/-- The main diagonal of `cyclicRfmMatrix n lam` is identically zero. -/
theorem cyclicRfmMatrix_diag (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    Matrix.diag (cyclicRfmMatrix n lam) = 0 :=
  funext (cyclicRfmMatrix_apply_self n lam)

@[simp, grind =] theorem cyclicRfmMatrix_transpose (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    (cyclicRfmMatrix n lam)ᵀ = cyclicRfmMatrix n lam := by
  rw [cyclicRfmMatrix_def]; exact Matrix.periodicSymTridiag_transpose _ _

/-- `cyclicRfmMatrix n lam` is symmetric for every `lam`. -/
theorem isSymm_cyclicRfmMatrix (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    (cyclicRfmMatrix n lam).IsSymm :=
  cyclicRfmMatrix_transpose n lam

/-- `cyclicRfmMatrix n lam` is Hermitian over `ℝ` for every `lam`. -/
theorem isHermitian_cyclicRfmMatrix (n : ℕ) (lam : Fin (n + 2) → ℝ) :
    (cyclicRfmMatrix n lam).IsHermitian :=
  cyclicRfmMatrix_transpose n lam

@[simp, grind =] theorem cyclicRfmMatrix_apply_succ_mod {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    cyclicRfmMatrix n lam i ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ =
      (Real.sqrt (lam i))⁻¹ := by
  rw [cyclicRfmMatrix_def]
  exact Matrix.periodicSymTridiag_apply_succ_mod (by omega) 0 _ i

@[simp, grind =] theorem cyclicRfmMatrix_apply_pred_mod {n : ℕ} (hn : 1 ≤ n)
    (lam : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    cyclicRfmMatrix n lam ⟨(i.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ i =
      (Real.sqrt (lam i))⁻¹ := by
  rw [cyclicRfmMatrix_def]
  exact Matrix.periodicSymTridiag_apply_pred_mod (by omega) 0 _ i

/-- Every entry of `cyclicRfmMatrix n lam` is nonnegative. -/
theorem cyclicRfmMatrix_nonneg (n : ℕ) (lam : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    0 ≤ cyclicRfmMatrix n lam i j := by
  rw [cyclicRfmMatrix_def, Matrix.periodicSymTridiag_def, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    refine add_nonneg ?_ ?_
    · split_ifs <;> [exact inv_nonneg.mpr (Real.sqrt_nonneg _); exact le_rfl]
    · split_ifs <;> [exact inv_nonneg.mpr (Real.sqrt_nonneg _); exact le_rfl]

end MatrixDefinitions

/-! ### 2. Irreducibility, Norm Identities, Blow-Up, Continuity, and Monotonicity -/

section IrreducibilityAndNorms

private lemma symTridiag_nonneg_of_nonneg {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : Fin (N - 1) → ℝ} (hb : ∀ i, 0 ≤ b i) (i j : Fin N) :
    0 ≤ Matrix.symTridiag N a b i j := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.symTridiag_apply_self]; exact ha i
  · by_cases h1 : i.1 + 1 = j.1
    · have h := Matrix.symTridiag_succ a b ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin N) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin N) = j from Fin.ext h1] at h
      rw [h]; exact hb _
    · by_cases h2 : j.1 + 1 = i.1
      · have h := Matrix.symTridiag_pred a b ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin N) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin N) = j from rfl] at h
        rw [h]; exact hb _
      · rw [Matrix.symTridiag_eq_zero_of_dist_gt_one a b hij h1 h2]

/-- A real symmetric tridiagonal matrix of size `N ≥ 2` with nonnegative diagonal entries and
strictly positive off-diagonal entries is irreducible. -/
theorem isIrreducible_symTridiag_of_pos {N : ℕ} (hN : 2 ≤ N) {a : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) {b : Fin (N - 1) → ℝ} (hb : ∀ i, 0 < b i) :
    (Matrix.symTridiag N a b).IsIrreducible := by
  refine ⟨symTridiag_nonneg_of_nonneg ha (fun i ↦ (hb i).le), ?_⟩
  let _ : Quiver (Fin N) := (Matrix.symTridiag N a b).toQuiver
  have hr : ∀ x y : Fin N, x.1 + 1 = y.1 → (x ⟶ y) := fun x y hxy ↦
    PLift.up (by
      have h := Matrix.symTridiag_succ a b ⟨x.1, by omega⟩
      rw [show (⟨x.1, by omega⟩ : Fin N) = x from rfl,
        show (⟨x.1 + 1, by omega⟩ : Fin N) = y from Fin.ext hxy] at h
      rw [h]; exact hb _)
  have hl : ∀ x y : Fin N, y.1 + 1 = x.1 → (x ⟶ y) := fun x y hxy ↦
    PLift.up (by
      have h := Matrix.symTridiag_pred a b ⟨y.1, by omega⟩
      rw [show (⟨y.1 + 1, by omega⟩ : Fin N) = x from Fin.ext hxy,
        show (⟨y.1, by omega⟩ : Fin N) = y from rfl] at h
      rw [h]; exact hb _)
  have hwalkR : ∀ (d : ℕ) (i j : Fin N), i.1 + d = j.1 →
      ∃ p : Quiver.Path i j, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have : i = j := Fin.ext (by omega)
      subst this; exact ⟨Quiver.Path.nil, rfl⟩
    | succ d ih =>
      intro i j h
      let k : Fin N := ⟨i.1 + d, by omega⟩
      obtain ⟨p, hp⟩ := ih i k rfl
      exact ⟨p.cons (hr k j (by dsimp [k]; omega)), by simp [hp]⟩
  have hwalkL : ∀ (d : ℕ) (i j : Fin N), j.1 + d = i.1 →
      ∃ p : Quiver.Path i j, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro i j h
      have : i = j := Fin.ext (by omega)
      subst this; exact ⟨Quiver.Path.nil, rfl⟩
    | succ d ih =>
      intro i j h
      let k : Fin N := ⟨j.1 + 1, by omega⟩
      obtain ⟨p, hp⟩ := ih i k (by dsimp [k]; omega)
      exact ⟨p.cons (hl k j (by dsimp [k])), by simp [hp]⟩
  intro i j
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
  · obtain ⟨p, hp⟩ := hwalkR (j.1 - i.1) i j (by omega)
    exact ⟨p, by rw [hp]; omega⟩
  · have heq : i = j := Fin.ext hij
    subst heq
    by_cases hi1 : i.1 + 1 < N
    · let k : Fin N := ⟨i.1 + 1, hi1⟩
      exact ⟨(hr i k rfl).toPath.cons (hl k i rfl), by simp⟩
    · let k : Fin N := ⟨i.1 - 1, by omega⟩
      exact ⟨(hl i k (by dsimp [k]; omega)).toPath.cons (hr k i (by dsimp [k]; omega)), by simp⟩
  · obtain ⟨p, hp⟩ := hwalkL (i.1 - j.1) i j (by omega)
    exact ⟨p, by rw [hp]; omega⟩

/-- A real periodic symmetric tridiagonal matrix of size `N ≥ 3` with nonnegative diagonal
entries and strictly positive off-diagonal entries is irreducible. -/
theorem isIrreducible_periodicSymTridiag_of_pos {N : ℕ} (hN : 3 ≤ N) {a b : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    (Matrix.periodicSymTridiag N a b).IsIrreducible := by
  have hnn : ∀ i j : Fin N, 0 ≤ Matrix.periodicSymTridiag N a b i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rw [Matrix.periodicSymTridiag_apply_self]; exact ha i
    · by_cases h1 : (i.1 + 1) % N = j.1
      · have h := Matrix.periodicSymTridiag_apply_succ_mod hN a b i
        rw [show (⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = j from
          Fin.ext h1] at h
        rw [h]; exact (hb i).le
      · by_cases h2 : (j.1 + 1) % N = i.1
        · have h := Matrix.periodicSymTridiag_apply_pred_mod hN a b j
          rw [show (⟨(j.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i from
            Fin.ext h2] at h
          rw [h]; exact (hb j).le
        · rw [Matrix.periodicSymTridiag_eq_zero_of_not_adj a b hij h1 h2]
  refine ⟨hnn, ?_⟩
  let _ : Quiver (Fin N) := (Matrix.periodicSymTridiag N a b).toQuiver
  have hstep : ∀ x y : Fin N, (x.1 + 1) % N = y.1 → (x ⟶ y) := fun x y hxy ↦
    PLift.up (by
      have h := Matrix.periodicSymTridiag_apply_succ_mod hN a b x
      rw [show (⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = y from
        Fin.ext hxy] at h
      rw [h]; exact hb x)
  have hwalk : ∀ (d : ℕ) (x y : Fin N), (x.1 + d) % N = y.1 →
      ∃ p : Quiver.Path x y, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro x y h
      have : x = y := Fin.ext (by simpa [Nat.mod_eq_of_lt x.2] using h)
      subst this; exact ⟨Quiver.Path.nil, rfl⟩
    | succ d ih =>
      intro x y h
      let z : Fin N := ⟨(x.1 + d) % N, Nat.mod_lt _ (by omega)⟩
      obtain ⟨p, hp⟩ := ih x z rfl
      refine ⟨p.cons (hstep z y ?_), by simp [hp]⟩
      dsimp [z]; rw [Nat.mod_add_mod, add_assoc]; exact h
  intro i j
  let d : ℕ := if i.1 < j.1 then j.1 - i.1 else N - i.1 + j.1
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
  have hd_mod : (i.1 + d) % N = j.1 := by
    dsimp [d]; split_ifs with hij
    · rw [show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
    · rw [show i.1 + (N - i.1 + j.1) = N + j.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt j.2]
  obtain ⟨p, hp⟩ := hwalk d i j hd_mod
  exact ⟨p, hp.symm ▸ hd_pos⟩

/-- For strictly positive rates `λ`, `rfmMatrix n lam` is irreducible. -/
theorem isIrreducible_rfmMatrix {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i) :
    (rfmMatrix n lam).IsIrreducible := by
  rw [rfmMatrix_def]
  exact isIrreducible_symTridiag_of_pos (by omega) (fun _ ↦ le_rfl)
    fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hlam i))

/-- For strictly positive rates `λ`, the Perron root of `rfmMatrix n lam` is strictly positive. -/
theorem perronRoot_rfmMatrix_pos {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < Matrix.perronRoot (rfmMatrix n lam) :=
  Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_rfmMatrix hlam)

/-- For `1 ≤ n` and strictly positive weights `λ`, `cyclicRfmMatrix n lam` is irreducible. -/
theorem isIrreducible_cyclicRfmMatrix {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 2) → ℝ}
    (hlam : ∀ i, 0 < lam i) : (cyclicRfmMatrix n lam).IsIrreducible := by
  rw [cyclicRfmMatrix_def]
  exact isIrreducible_periodicSymTridiag_of_pos (by omega) (fun _ ↦ le_rfl)
    fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hlam i))

/-- For `1 ≤ n` and strictly positive weights `λ`, the Perron root of `cyclicRfmMatrix n lam` is
strictly positive. -/
theorem perronRoot_cyclicRfmMatrix_pos {n : ℕ} (hn : 1 ≤ n) {lam : Fin (n + 2) → ℝ}
    (hlam : ∀ i, 0 < lam i) : 0 < Matrix.perronRoot (cyclicRfmMatrix n lam) :=
  Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_cyclicRfmMatrix hn hlam)

/-- For a real symmetric entrywise nonnegative matrix on a nonempty finite index type,
`maxEigenvalue` equals `perronRoot A`. -/
theorem isSymm_nonneg_maxEigenvalue_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue = Matrix.perronRoot A := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Matrix.IsHermitian.maxEigenvalue_def]
  exact hH.eigenvalues₀_zero_eq_perronRoot hnn

/-- For a real symmetric entrywise nonnegative matrix on a nonempty finite index type, the
induced `L²` operator norm equals the largest eigenvalue. -/
theorem isSymm_nonneg_l2_opNorm_eq_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    ‖A‖ = (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hmax : hH.maxEigenvalue = Matrix.perronRoot A :=
    isSymm_nonneg_maxEigenvalue_eq_perronRoot hA hnn
  have hmin_le : |hH.minEigenvalue| ≤ Matrix.perronRoot A := by
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    simpa [hi] using hH.abs_eigenvalues_le_perronRoot i
  have hmax_nonneg : 0 ≤ hH.maxEigenvalue := hmax ▸ Matrix.perronRoot_nonneg A
  rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, abs_of_nonneg hmax_nonneg]
  exact max_eq_right (hmin_le.trans hmax.symm.le)

/-- For a real symmetric entrywise nonnegative matrix on a nonempty finite index type, the
induced `L²` operator norm equals `perronRoot A`. -/
theorem isSymm_nonneg_l2_opNorm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) :
    ‖A‖ = Matrix.perronRoot A :=
  (isSymm_nonneg_l2_opNorm_eq_maxEigenvalue hA hnn).trans
    (isSymm_nonneg_maxEigenvalue_eq_perronRoot hA hnn)

/-- Counterexample showing that for a general symmetric matrix (without nonnegativity or positive
semidefiniteness), `‖A‖` need not equal `maxEigenvalue`: `diag(1, -2)` is symmetric with
`‖A‖ = 2` and `maxEigenvalue = 1`. -/
theorem l2_opNorm_ne_maxEigenvalue_symm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else -2) else 0
    ∃ hA : A.IsSymm, ‖A‖ = 2 ∧
      (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue = 1 ∧
      ‖A‖ ≠ (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue := by
  dsimp only
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else -2
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) else -2) else 0
  have hAdiag : A = Matrix.diagonal d := by
    ext i j; simp [A, d, Matrix.diagonal_apply]
  have hA : A.IsSymm := hAdiag ▸ Matrix.isSymm_diagonal d
  have hnorm : ‖A‖ = 2 := by
    rw [hAdiag, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      fin_cases i <;> norm_num [d]
    · have h1 := norm_le_pi_norm d 1
      simpa [d] using h1
  have htr : A.trace = -1 := by
    simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hdet : A.det = -2 := by
    rw [Matrix.det_fin_two]; simp [A]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : (Matrix.isHermitian_iff_isSymm.mpr hA).maxEigenvalue = 1 := by
    rw [Matrix.maxEigenvalue_fin_two_of_isSymm hA, htr, hdet]
    norm_num [hsqrt9]
  exact ⟨hA, hnorm, hmax, by rw [hnorm, hmax]; norm_num⟩

/-- For any `lam`, the induced `L²` operator norm of `rfmMatrix n lam` equals its Perron root. -/
theorem l2_opNorm_rfmMatrix_eq_perronRoot (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    ‖rfmMatrix n lam‖ = Matrix.perronRoot (rfmMatrix n lam) :=
  isSymm_nonneg_l2_opNorm_eq_perronRoot (isSymm_rfmMatrix n lam) (rfmMatrix_nonneg n lam)

/-- For any `lam`, `maxEigenvalue` of `rfmMatrix n lam` equals its Perron root. -/
theorem maxEigenvalue_rfmMatrix_eq_perronRoot (n : ℕ) (lam : Fin (n + 1) → ℝ) :
    (isHermitian_rfmMatrix n lam).maxEigenvalue = Matrix.perronRoot (rfmMatrix n lam) :=
  isSymm_nonneg_maxEigenvalue_eq_perronRoot (isSymm_rfmMatrix n lam) (rfmMatrix_nonneg n lam)

private lemma rfmMatrix_transpose_mul_self_diag_eq_sum_sq (n : ℕ) (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 2)) :
    ((rfmMatrix n lam)ᵀ * rfmMatrix n lam) i i = ∑ j : Fin (n + 2), (rfmMatrix n lam i j) ^ 2 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : rfmMatrix n lam j i = rfmMatrix n lam i j := (isSymm_rfmMatrix n lam).apply i j
  rw [Matrix.transpose_apply, hsym, sq]

private lemma inv_sqrt_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ((Real.sqrt x)⁻¹) ^ 2 = x⁻¹ := by
  rw [inv_pow, Real.sq_sqrt hx]

/-- Entry `(0, 0)` of `B(λ)ᵀ * B(λ)` equals `(λ 0)⁻¹` when `0 ≤ λ k`. -/
theorem transpose_mul_rfmMatrix_apply_zero {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    ((rfmMatrix n lam)ᵀ * rfmMatrix n lam) 0 0 = (lam 0)⁻¹ := by
  rw [rfmMatrix_transpose_mul_self_diag_eq_sum_sq]
  have h1 : (⟨1, by omega⟩ : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · have hs := rfmMatrix_succ n lam 0
    have h0 : (⟨(0 : Fin (n + 1)).1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext rfl
    have h1' : (⟨(0 : Fin (n + 1)).1 + 1, by omega⟩ : Fin (n + 2)) = ⟨1, by omega⟩ := Fin.ext rfl
    rw [h0, h1'] at hs
    rw [hs, inv_sqrt_sq_of_nonneg (hlam 0)]
  · intro j _ hj
    by_cases hij : (0 : Fin (n + 2)) = j
    · subst hij; rw [rfmMatrix_apply_self, sq, zero_mul]
    · have h01 : (0 : Fin (n + 2)).1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      have h10 : j.1 + 1 ≠ (0 : Fin (n + 2)).1 := by simp
      rw [rfmMatrix_eq_zero_of_dist_gt_one n lam hij h01 h10, sq, zero_mul]
  · intro hmem; exact absurd h1 hmem

/-- Interior diagonal entry `(i, i)` (`0 < i < n + 1`) of `B(λ)ᵀ * B(λ)` equals
`(λ i)⁻¹ + (λ (i - 1))⁻¹` when `0 ≤ λ k`. -/
theorem transpose_mul_rfmMatrix_apply_interior {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {i : Fin (n + 2)} (hi0 : 0 < i.1) (hi1 : i.1 < n + 1) :
    ((rfmMatrix n lam)ᵀ * rfmMatrix n lam) i i =
      (lam ⟨i.1, by omega⟩)⁻¹ + (lam ⟨i.1 - 1, by omega⟩)⁻¹ := by
  rw [rfmMatrix_transpose_mul_self_diag_eq_sum_sq]
  let jl : Fin (n + 2) := ⟨i.1 - 1, by omega⟩
  let jr : Fin (n + 2) := ⟨i.1 + 1, by omega⟩
  have hne_lr : jl ≠ jr := fun h ↦ by
    have := congrArg Fin.val h; dsimp [jl, jr] at this; omega
  have hsplit : ∑ j : Fin (n + 2), (rfmMatrix n lam i j) ^ 2 =
      ∑ j ∈ ({jr, jl} : Finset (Fin (n + 2))), (rfmMatrix n lam i j) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hjr : j ≠ jr := fun h ↦ hj (by simp [h])
    have hjl : j ≠ jl := fun h ↦ hj (by simp [h])
    by_cases hij : i = j
    · subst hij; rw [rfmMatrix_apply_self, sq, zero_mul]
    · have h1 : i.1 + 1 ≠ j.1 := fun h ↦ hjr (Fin.ext h.symm)
      have h2 : j.1 + 1 ≠ i.1 := fun h ↦ hjl (Fin.ext (by dsimp [jl]; omega))
      rw [rfmMatrix_eq_zero_of_dist_gt_one n lam hij h1 h2, sq, zero_mul]
  rw [hsplit, Finset.sum_pair hne_lr.symm]
  have hr : rfmMatrix n lam i jr = (Real.sqrt (lam ⟨i.1, by omega⟩))⁻¹ := by
    have h := rfmMatrix_succ n lam ⟨i.1, by omega⟩
    simpa [jr] using h
  have hl : rfmMatrix n lam i jl = (Real.sqrt (lam ⟨i.1 - 1, by omega⟩))⁻¹ := by
    have h := rfmMatrix_pred n lam ⟨i.1 - 1, by omega⟩
    have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = i := Fin.ext (by dsimp; omega)
    have hjl_eq : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)) = jl := rfl
    rwa [hi_eq, hjl_eq] at h
  rw [hr, hl, inv_sqrt_sq_of_nonneg (hlam _), inv_sqrt_sq_of_nonneg (hlam _)]

/-- Last diagonal entry `(n + 1, n + 1)` of `B(λ)ᵀ * B(λ)` equals `(λ n)⁻¹` when `0 ≤ λ k`. -/
theorem transpose_mul_rfmMatrix_apply_last {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) :
    ((rfmMatrix n lam)ᵀ * rfmMatrix n lam) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
        ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = (lam ⟨n, Nat.lt_succ_self n⟩)⁻¹ := by
  rw [rfmMatrix_transpose_mul_self_diag_eq_sum_sq]
  let jl : Fin (n + 2) := ⟨n, by omega⟩
  have hmem : jl ∈ (Finset.univ : Finset (Fin (n + 2))) := Finset.mem_univ _
  rw [Finset.sum_eq_single jl]
  · have h := rfmMatrix_pred n lam ⟨n, Nat.lt_succ_self n⟩
    rw [h, inv_sqrt_sq_of_nonneg (hlam _)]
  · intro j _ hj
    by_cases hij : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = j
    · rw [← hij, rfmMatrix_apply_self, sq, zero_mul]
    · have h1 : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 + 1 ≠ j.1 := by
        change n + 1 + 1 ≠ j.1; omega
      have h2 : j.1 + 1 ≠ (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 := by
        change j.1 + 1 ≠ n + 1
        intro h; apply hj; exact Fin.ext (by dsimp [jl]; omega)
      rw [rfmMatrix_eq_zero_of_dist_gt_one n lam hij h1 h2, sq, zero_mul]
  · intro hnm; exact absurd hmem hnm

/-- Unified piecewise formula for the diagonal entries of `B(λ)ᵀ * B(λ)` when `0 ≤ λ k`. -/
theorem transpose_mul_rfmMatrix_apply_self {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (i : Fin (n + 2)) :
    ((rfmMatrix n lam)ᵀ * rfmMatrix n lam) i i =
      if i.1 = 0 then (lam 0)⁻¹
      else if h1 : i.1 < n + 1 then (lam ⟨i.1, by omega⟩)⁻¹ + (lam ⟨i.1 - 1, by omega⟩)⁻¹
      else (lam ⟨n, Nat.lt_succ_self n⟩)⁻¹ := by
  split_ifs with h0 h1
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0; exact transpose_mul_rfmMatrix_apply_zero hlam
  · exact transpose_mul_rfmMatrix_apply_interior hlam (by omega) h1
  · have hil : i = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext (by change i.1 = n + 1; omega)
    rw [hil]; exact transpose_mul_rfmMatrix_apply_last hlam

/-- Blow-up bound: `(λ i)⁻¹ ≤ perronRoot (rfmMatrix n λ) ^ 2` whenever `0 < λ i`. -/
theorem inv_le_sq_perronRoot_rfmMatrix {n : ℕ} {lam : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hi : 0 < lam i) : (lam i)⁻¹ ≤ Matrix.perronRoot (rfmMatrix n lam) ^ 2 := by
  let B := rfmMatrix n lam
  have hG : (Bᵀ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hnorm_sq : ‖B‖ ^ 2 = hG.maxEigenvalue := by
    rw [Matrix.IsHermitian.maxEigenvalue_def]
    exact Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self B
  have hdiag : (Bᵀ * B) ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ ≤ hG.maxEigenvalue :=
    hG.apply_self_le_maxEigenvalue ⟨i.1, by omega⟩
  have hterm : (lam i)⁻¹ ≤ (Bᵀ * B) ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ := by
    rw [rfmMatrix_transpose_mul_self_diag_eq_sum_sq]
    have hsq : (B ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) ^ 2 = (lam i)⁻¹ := by
      change (rfmMatrix n lam ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) ^ 2 = (lam i)⁻¹
      rw [rfmMatrix_succ, inv_sqrt_sq_of_nonneg hi.le]
    rw [← hsq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (B ⟨i.1, by omega⟩ j))
      (Finset.mem_univ ⟨i.1 + 1, by omega⟩)
  rw [← l2_opNorm_rfmMatrix_eq_perronRoot, hnorm_sq]
  exact hterm.trans hdiag

/-- Lower bound `perronRoot (rfmMatrix n λ) ^ (-2 : ℤ) ≤ λ i` whenever `0 < λ i`. -/
theorem perronRoot_rfmMatrix_zpow_neg_two_le {n : ℕ} {lam : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    (hi : 0 < lam i) : Matrix.perronRoot (rfmMatrix n lam) ^ (-2 : ℤ) ≤ lam i := by
  have hinv := inv_le_sq_perronRoot_rfmMatrix hi
  have hpos_inv : 0 < (lam i)⁻¹ := inv_pos.mpr hi
  rw [show Matrix.perronRoot (rfmMatrix n lam) ^ (-2 : ℤ) =
      (Matrix.perronRoot (rfmMatrix n lam) ^ 2)⁻¹ by norm_num [_root_.zpow_neg]]
  have hle := inv_anti₀ hpos_inv hinv
  rwa [inv_inv] at hle

/-- Positive scaling law `perronRoot (B(c • λ)) = (√c)⁻¹ * perronRoot (B(λ))` for `0 < c`. -/
theorem perronRoot_rfmMatrix_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (lam : Fin (n + 1) → ℝ) :
    Matrix.perronRoot (rfmMatrix n (c • lam)) =
      (Real.sqrt c)⁻¹ * Matrix.perronRoot (rfmMatrix n lam) := by
  rw [← l2_opNorm_rfmMatrix_eq_perronRoot, ← l2_opNorm_rfmMatrix_eq_perronRoot,
    rfmMatrix_smul hc lam, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c))]

/-- The Perron root `λ ↦ perronRoot (rfmMatrix n λ)` is continuous on `{λ | ∀ i, 0 < λ i}`. -/
theorem continuousOn_perronRoot_rfmMatrix (n : ℕ) :
    ContinuousOn (fun lam ↦ Matrix.perronRoot (rfmMatrix n lam))
      {lam : Fin (n + 1) → ℝ | ∀ i, 0 < lam i} := by
  rw [Metric.continuousOn_iff]
  intro lam₀ hlam₀ ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (continuousOn_rfmMatrix n) lam₀ hlam₀ ε hε
  refine ⟨δ, hδ, fun lam hlam hdist ↦ ?_⟩
  have hweyl := (isHermitian_rfmMatrix n lam).abs_maxEigenvalue_sub_le_l2_opNorm
    (isHermitian_rfmMatrix n lam₀)
  rw [maxEigenvalue_rfmMatrix_eq_perronRoot, maxEigenvalue_rfmMatrix_eq_perronRoot,
    ← dist_eq_norm, ← Real.dist_eq] at hweyl
  exact hweyl.trans_lt (hball lam hlam hdist)

/-- Entrywise monotonicity of `perronRoot` when the larger matrix is symmetric. -/
theorem perronRoot_le_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hBs : B.IsSymm) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    have hB0 : B = 0 := Matrix.ext fun i _ ↦ isEmptyElim i
    rw [hA0, hB0]
  obtain ⟨r, hr, hspec, v, hv_nn, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : Matrix.perronRoot A = r := by
    have heq : ENNReal.ofReal (Matrix.perronRoot A) = ENNReal.ofReal r :=
      (Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A).trans hspec
    exact (ENNReal.ofReal_eq_ofReal_iff (Matrix.perronRoot_nonneg A) hr).mp heq
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  have hv_dot : 0 < v ⬝ᵥ v :=
    lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i₀))
  have hmono : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hv_nn i)
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv_nn j)
  have hleft : v ⬝ᵥ (A *ᵥ v) = r * (v ⬝ᵥ v) := by
    rw [hAv, dotProduct_smul, smul_eq_mul]
  have hright : v ⬝ᵥ (B *ᵥ v) ≤ Matrix.perronRoot B * (v ⬝ᵥ v) :=
    (Matrix.isHermitian_iff_isSymm.mpr hBs).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
  exact hr_eq ▸ le_of_mul_le_mul_right (hleft ▸ hmono.trans hright) hv_dot

/-- Strict monotonicity of `perronRoot` for an irreducible matrix `A ≤ B` with `A ≠ B` and `B`
symmetric. -/
theorem perronRoot_lt_of_lt_ne {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hBs : B.IsSymm) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) :
    Matrix.perronRoot A < Matrix.perronRoot B := by
  classical
  have hdiff : ∃ i j, A i j ≠ B i j := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  obtain ⟨i₀, j₀, hij₀⟩ := hdiff
  have hlt₀ : A i₀ j₀ < B i₀ j₀ := (hAB i₀ j₀).lt_of_ne hij₀
  have hne_ι : Nonempty ι := ⟨i₀⟩
  let v : ι → ℝ := Matrix.perronVec A
  have hv_pos : ∀ i, 0 < v i := Matrix.perronVec_pos hA
  have hv_dot : v ⬝ᵥ v = 1 := Matrix.perronVec_dotProduct_self hA
  have hAv : A *ᵥ v = Matrix.perronRoot A • v := Matrix.mulVec_perronVec hA
  have hstrict : v ⬝ᵥ (A *ᵥ v) < v ⬝ᵥ (B *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv_pos j).le)
      (hv_pos i).le) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (hv_pos i₀)
    exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i₀ j) (hv_pos j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hlt₀ (hv_pos j₀)⟩
  have hleft : v ⬝ᵥ (A *ᵥ v) = Matrix.perronRoot A := by
    rw [hAv, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hright : v ⬝ᵥ (B *ᵥ v) ≤ Matrix.perronRoot B := by
    simpa [hv_dot] using
      (Matrix.isHermitian_iff_isSymm.mpr hBs).dotProduct_mulVec_le_perronRoot_mul_dotProduct v
  linarith

private lemma rfmMatrix_le_of_le {n : ℕ} {lam μ : Fin (n + 1) → ℝ} (hlam : ∀ i, 0 < lam i)
    (hle : lam ≤ μ) (i j : Fin (n + 2)) : rfmMatrix n μ i j ≤ rfmMatrix n lam i j := by
  have hcomp : ∀ k : Fin (n + 1), (Real.sqrt (μ k))⁻¹ ≤ (Real.sqrt (lam k))⁻¹ := fun k ↦
    inv_anti₀ (Real.sqrt_pos.mpr (hlam k)) (Real.sqrt_le_sqrt (hle k))
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.1 + 1 = j.1
    · have ha := rfmMatrix_succ n μ ⟨i.1, by omega⟩
      have hb := rfmMatrix_succ n lam ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin (n + 2)) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) = j from Fin.ext h1] at ha hb
      rw [ha, hb]; exact hcomp _
    · by_cases h2 : j.1 + 1 = i.1
      · have ha := rfmMatrix_pred n μ ⟨j.1, by omega⟩
        have hb := rfmMatrix_pred n lam ⟨j.1, by omega⟩
        rw [show (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) = i from Fin.ext h2,
          show (⟨j.1, by omega⟩ : Fin (n + 2)) = j from rfl] at ha hb
        rw [ha, hb]; exact hcomp _
      · rw [rfmMatrix_eq_zero_of_dist_gt_one n μ hij h1 h2,
          rfmMatrix_eq_zero_of_dist_gt_one n lam hij h1 h2]

/-- Entrywise antitone property of `λ ↦ perronRoot (rfmMatrix n λ)` on `{λ | ∀ i, 0 < λ i}`. -/
theorem antitoneOn_perronRoot_rfmMatrix (n : ℕ) :
    AntitoneOn (fun lam ↦ Matrix.perronRoot (rfmMatrix n lam))
      {lam : Fin (n + 1) → ℝ | ∀ i, 0 < lam i} :=
  fun _ hlam _ _ hle ↦ perronRoot_le_of_le (rfmMatrix_nonneg n _) (isSymm_rfmMatrix n _)
    (rfmMatrix_le_of_le hlam hle)

/-- Antitone inequality `perronRoot (B(μ)) ≤ perronRoot (B(λ))` for `0 < λ ≤ μ`. -/
theorem perronRoot_rfmMatrix_antitone {n : ℕ} {lam μ : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hle : lam ≤ μ) :
    Matrix.perronRoot (rfmMatrix n μ) ≤ Matrix.perronRoot (rfmMatrix n lam) :=
  perronRoot_le_of_le (rfmMatrix_nonneg n μ) (isSymm_rfmMatrix n lam)
    (rfmMatrix_le_of_le hlam hle)

/-- Strict antitone inequality `perronRoot (B(μ)) < perronRoot (B(λ))` for `0 < λ ≤ μ` with
`λ ≠ μ`. -/
theorem perronRoot_rfmMatrix_strictAnti_of_le_ne {n : ℕ} {lam μ : Fin (n + 1) → ℝ}
    (hlam : ∀ i, 0 < lam i) (hle : lam ≤ μ) (hne : lam ≠ μ) :
    Matrix.perronRoot (rfmMatrix n μ) < Matrix.perronRoot (rfmMatrix n lam) := by
  have hμ : ∀ i, 0 < μ i := fun i ↦ (hlam i).trans_le (hle i)
  have hex : ∃ k, lam k ≠ μ k := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hex
  have hlt : lam k < μ k := (hle k).lt_of_ne hk
  have hsqrt : Real.sqrt (lam k) < Real.sqrt (μ k) := Real.sqrt_lt_sqrt (hlam k).le hlt
  have hinv : (Real.sqrt (μ k))⁻¹ < (Real.sqrt (lam k))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (hlam k)) hsqrt
  have hmat_ne : rfmMatrix n μ ≠ rfmMatrix n lam := by
    intro heq
    have hentry := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ ↦
      M ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) heq
    rw [rfmMatrix_succ, rfmMatrix_succ] at hentry
    exact hinv.ne hentry
  exact perronRoot_lt_of_lt_ne (isIrreducible_rfmMatrix hμ) (isSymm_rfmMatrix n lam)
    (rfmMatrix_le_of_le hlam hle) hmat_ne

/-- `λ ↦ perronRoot (rfmMatrix n λ)` is strictly antitone on `{λ | ∀ i, 0 < λ i}`. -/
theorem strictAntiOn_perronRoot_rfmMatrix (n : ℕ) :
    StrictAntiOn (fun lam ↦ Matrix.perronRoot (rfmMatrix n lam))
      {lam : Fin (n + 1) → ℝ | ∀ i, 0 < lam i} :=
  fun _ hlam _ _ hlt ↦ perronRoot_rfmMatrix_strictAnti_of_le_ne hlam hlt.le hlt.ne

end IrreducibilityAndNorms

/-! ### 3. Explicit Toeplitz All-Ones Spectrum and Boundary-Halved Test Vector -/

section ExplicitSpectra

/-- The all-ones vector `1_m : Fin m → ℝ`. -/
def allOnesVec (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

/-- Definitional expansion of `allOnesVec`. -/
theorem allOnesVec_def (m : ℕ) : allOnesVec m = fun _ ↦ 1 := rfl

@[simp, grind =] theorem allOnesVec_apply (m : ℕ) (i : Fin m) : allOnesVec m i = 1 := rfl

/-- Sum identity `∑ i, allOnesVec m i = m`. -/
theorem sum_allOnesVec_eq (m : ℕ) : ∑ i : Fin m, allOnesVec m i = (m : ℝ) := by
  simp [allOnesVec_apply]

/-- The `k`-th discrete sine eigenvector `w_k j = sin ((j + 1) * k * π / (n + 3))` of the
all-ones RFM matrix `rfmMatrix n (allOnesVec (n + 1))`. -/
noncomputable def allOnesEigenvector (n k : ℕ) (j : Fin (n + 2)) : ℝ :=
  Real.sin ((j.1 + 1 : ℝ) * k * Real.pi / (n + 3))

/-- Definitional expansion of `allOnesEigenvector`. -/
theorem allOnesEigenvector_def (n k : ℕ) :
    allOnesEigenvector n k = fun j : Fin (n + 2) ↦
      Real.sin ((j.1 + 1 : ℝ) * k * Real.pi / (n + 3)) := rfl

@[simp, grind =] theorem allOnesEigenvector_apply (n k : ℕ) (j : Fin (n + 2)) :
    allOnesEigenvector n k j = Real.sin ((j.1 + 1 : ℝ) * k * Real.pi / (n + 3)) := rfl

private lemma rfmMatrix_mulVec_apply (n : ℕ) (lam : Fin (n + 1) → ℝ) (v : Fin (n + 2) → ℝ)
    (i : Fin (n + 2)) :
    (rfmMatrix n lam *ᵥ v) i =
      (if h : 0 < i.1 then (Real.sqrt (lam ⟨i.1 - 1, by omega⟩))⁻¹ * v ⟨i.1 - 1, by omega⟩
        else 0) +
      (if h : i.1 + 1 < n + 2 then (Real.sqrt (lam ⟨i.1, by omega⟩))⁻¹ * v ⟨i.1 + 1, h⟩
        else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hL : (if h : 0 < i.1 then
        (Real.sqrt (lam ⟨i.1 - 1, by omega⟩))⁻¹ * v ⟨i.1 - 1, by omega⟩ else 0) =
      if h : 0 < i.1 then rfmMatrix n lam i ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩
        else 0 := by
    split_ifs with hi0
    · have hp := rfmMatrix_pred n lam ⟨i.1 - 1, by omega⟩
      have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at hp; rw [hp]
    · rfl
  have hR : (if h : i.1 + 1 < n + 2 then
        (Real.sqrt (lam ⟨i.1, by omega⟩))⁻¹ * v ⟨i.1 + 1, h⟩ else 0) =
      if h : i.1 + 1 < n + 2 then rfmMatrix n lam i ⟨i.1 + 1, h⟩ * v ⟨i.1 + 1, h⟩
        else 0 := by
    split_ifs with hi1
    · have hs := rfmMatrix_succ n lam ⟨i.1, by omega⟩
      have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 2)) = i := rfl
      rw [hi_eq] at hs; rw [hs]
    · rfl
  rw [hL, hR]
  have hsplit : ∑ j : Fin (n + 2), rfmMatrix n lam i j * v j =
      (∑ j : Fin (n + 2), if j.1 + 1 = i.1 then rfmMatrix n lam i j * v j else 0) +
      (∑ j : Fin (n + 2), if i.1 + 1 = j.1 then rfmMatrix n lam i j * v j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : j.1 + 1 = i.1
    · simp [h1, show i.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : i.1 + 1 = j.1
      · simp [h1, h2]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [h1, h2, rfmMatrix_eq_zero_of_dist_gt_one n lam hij h2 h1]
  rw [hsplit]
  congr 1
  · split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [show (i.1 - 1) + 1 = i.1 by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · split_ifs with hi1
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hi1⟩]
      · simp
      · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hnm; exact absurd (Finset.mem_univ _) hnm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Eigenvalue equation `B(1_{n+1}) *ᵥ w_k = (2 * cos (k π / (n + 3))) • w_k`. -/
theorem mulVec_rfmMatrix_allOnesEigenvector (n k : ℕ) :
    rfmMatrix n (allOnesVec (n + 1)) *ᵥ allOnesEigenvector n k =
      (2 * Real.cos ((k : ℝ) * Real.pi / (n + 3))) • allOnesEigenvector n k := by
  ext j
  rw [rfmMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, allOnesEigenvector_apply]
  let θ : ℝ := (k : ℝ) * Real.pi / (n + 3)
  have h1 : ∀ m : Fin (n + 1), (Real.sqrt (allOnesVec (n + 1) m))⁻¹ = 1 := fun m ↦ by
    simp [allOnesVec_apply]
  have hL : (if h : 0 < j.1 then
        (Real.sqrt (allOnesVec (n + 1) ⟨j.1 - 1, by omega⟩))⁻¹ *
          allOnesEigenvector n k ⟨j.1 - 1, by omega⟩ else 0) =
      Real.sin (((j.1 : ℝ) + 1 - 1) * θ) := by
    split_ifs with hj0
    · rw [h1, one_mul, allOnesEigenvector_apply]
      dsimp
      rw [Nat.cast_sub hj0, Nat.cast_one]
      congr 1; ring
    · have hj0' : j.1 = 0 := by omega
      simp [hj0']
  have hR : (if h : j.1 + 1 < n + 2 then
        (Real.sqrt (allOnesVec (n + 1) ⟨j.1, by omega⟩))⁻¹ *
          allOnesEigenvector n k ⟨j.1 + 1, h⟩ else 0) =
      Real.sin (((j.1 : ℝ) + 1 + 1) * θ) := by
    split_ifs with hj1
    · rw [h1, one_mul, allOnesEigenvector_apply]
      dsimp; push_cast; congr 1; ring
    · have hj1' : j.1 = n + 1 := by omega
      have harg : (((j.1 : ℝ) + 1 + 1) * θ) = (k : ℝ) * Real.pi := by
        have hden : (n : ℝ) + 3 ≠ 0 := by positivity
        rw [hj1']; push_cast; dsimp [θ]; field_simp; ring
      rw [harg, Real.sin_nat_mul_pi]
  rw [hL, hR]
  have hsub : ((j.1 : ℝ) + 1 - 1) * θ = (j.1 + 1 : ℝ) * θ - θ := by ring
  have hadd : ((j.1 : ℝ) + 1 + 1) * θ = (j.1 + 1 : ℝ) * θ + θ := by ring
  have hmain : ((j.1 : ℝ) + 1) * k * Real.pi / (n + 3) = (j.1 + 1 : ℝ) * θ := by
    dsimp [θ]; ring
  rw [hsub, hadd, hmain, Real.sin_sub, Real.sin_add]
  ring

/-- For `1 ≤ k ≤ n + 2`, the eigenvector `allOnesEigenvector n k` is nonzero (in fact strictly
positive at coordinate `0`). -/
theorem allOnesEigenvector_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 2) :
    allOnesEigenvector n k ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  rw [allOnesEigenvector_apply, Pi.zero_apply] at hval
  have hpos : 0 < ((0 : Fin (n + 2)).1 + 1 : ℝ) * k * Real.pi / (n + 3) := by
    simp only [Fin.val_zero]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hden_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    positivity
  have hlt : ((0 : Fin (n + 2)).1 + 1 : ℝ) * k * Real.pi / (n + 3) < Real.pi := by
    simp only [Fin.val_zero]
    have hk_lt : (k : ℝ) < (n : ℝ) + 3 := by exact_mod_cast (by omega : k < n + 3)
    have hden_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [div_lt_iff₀ hden_pos, Nat.cast_zero, zero_add, one_mul, mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right hk_lt Real.pi_pos
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hval

/-- For every `1 ≤ k ≤ n + 2`, `2 * cos (k π / (n + 3))` belongs to the real spectrum of
`rfmMatrix n (allOnesVec (n + 1))`. -/
theorem mem_spectrum_rfmMatrix_allOnes {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 2) :
    2 * Real.cos ((k : ℝ) * Real.pi / (n + 3)) ∈
      spectrum ℝ (rfmMatrix n (allOnesVec (n + 1))) :=
  Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨allOnesEigenvector n k, allOnesEigenvector_ne_zero hk1 hk2,
      mulVec_rfmMatrix_allOnesEigenvector n k⟩

/-- Complete spectrum of `rfmMatrix n (allOnesVec (n + 1))`:
`{ 2 * cos (k π / (n + 3)) | k ∈ 1..n+2 }`. -/
theorem spectrum_rfmMatrix_allOnes (n : ℕ) :
    spectrum ℝ (rfmMatrix n (allOnesVec (n + 1))) =
      Set.range (fun k : Fin (n + 2) ↦ 2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3))) := by
  classical
  let f : Fin (n + 2) → ℝ := fun k ↦ 2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3))
  let S : Finset ℝ := Finset.univ.image f
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hcos : Real.cos (((a.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3)) =
        Real.cos (((b.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3)) := by
      dsimp [f] at hab; linarith
    have ha_mem : ((a.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3) ∈ Set.Icc 0 Real.pi := by
      have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hden, mul_comm Real.pi]
      have ha_le : ((a.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 3 := by
        exact_mod_cast (by omega : a.1 + 1 ≤ n + 3)
      exact mul_le_mul_of_nonneg_right ha_le Real.pi_pos.le
    have hb_mem : ((b.1 + 1 : ℕ) : ℝ) * Real.pi / (n + 3) ∈ Set.Icc 0 Real.pi := by
      have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hden, mul_comm Real.pi]
      have hb_le : ((b.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 3 := by
        exact_mod_cast (by omega : b.1 + 1 ≤ n + 3)
      exact mul_le_mul_of_nonneg_right hb_le Real.pi_pos.le
    have harg := Real.strictAntiOn_cos.injOn ha_mem hb_mem hcos
    have hden_ne : (n : ℝ) + 3 ≠ 0 := by positivity
    have hnum : ((a.1 + 1 : ℕ) : ℝ) = ((b.1 + 1 : ℕ) : ℝ) := by
      field_simp [hden_ne] at harg; exact harg
    exact Fin.ext (Nat.succ.inj (by exact_mod_cast hnum))
  have hS_card : S.card = n + 2 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let hH := isHermitian_rfmMatrix n (allOnesVec (n + 1))
  let T : Finset ℝ := Finset.univ.image hH.eigenvalues
  have hT_card : T.card ≤ n + 2 := by
    calc T.card ≤ (Finset.univ : Finset (Fin (n + 2))).card := Finset.card_image_le
      _ = n + 2 := Fintype.card_fin _
  have hsub : S ⊆ T := by
    intro μ hμ
    rw [Finset.mem_image] at hμ
    obtain ⟨k, _, rfl⟩ := hμ
    have hmem : f k ∈ spectrum ℝ (rfmMatrix n (allOnesVec (n + 1))) := by
      simpa [f] using mem_spectrum_rfmMatrix_allOnes (n := n) (k := k.1 + 1)
        (by omega) (by omega)
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    simpa [T] using hmem
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (hT_card.trans hS_card.symm.le)
  rw [hH.spectrum_real_eq_range_eigenvalues]
  simpa [S, T, f] using congrArg (fun (s : Finset ℝ) ↦ (s : Set ℝ)) hST.symm

/-- Exact Perron root of the all-ones RFM matrix:
`perronRoot (rfmMatrix n (allOnesVec (n + 1))) = 2 * cos (π / (n + 3))`. -/
theorem perronRoot_rfmMatrix_allOnes (n : ℕ) :
    Matrix.perronRoot (rfmMatrix n (allOnesVec (n + 1))) = 2 * Real.cos (Real.pi / (n + 3)) := by
  have hirr : (rfmMatrix n (allOnesVec (n + 1))).IsIrreducible :=
    isIrreducible_rfmMatrix fun _ ↦ zero_lt_one
  have hw_pos : ∀ j : Fin (n + 2), 0 < allOnesEigenvector n 1 j := fun j ↦ by
    rw [allOnesEigenvector_apply, Nat.cast_one, mul_one]
    have hpos : 0 < (j.1 + 1 : ℝ) * Real.pi / (n + 3) := by positivity
    have hlt : (j.1 + 1 : ℝ) * Real.pi / (n + 3) < Real.pi := by
      have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [div_lt_iff₀ hden, mul_comm Real.pi]
      have hj_lt : (j.1 + 1 : ℝ) < (n : ℝ) + 3 := by exact_mod_cast (by omega : j.1 + 1 < n + 3)
      exact mul_lt_mul_of_pos_right hj_lt Real.pi_pos
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have heig : rfmMatrix n (allOnesVec (n + 1)) *ᵥ allOnesEigenvector n 1 =
      (2 * Real.cos (Real.pi / (n + 3))) • allOnesEigenvector n 1 := by
    simpa using mulVec_rfmMatrix_allOnesEigenvector n 1
  have hr_nonneg : 0 ≤ 2 * Real.cos (Real.pi / (n + 3)) := by
    have hpos : 0 < Real.pi / (n + 3 : ℝ) := by positivity
    have hlt : Real.pi / (n + 3 : ℝ) < Real.pi / 2 := by
      refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
      linarith
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    linarith
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr_nonneg hw_pos heig

/-- Exact squared-norm sine sum `∑ j, sin ((j + 1) π / (n + 3)) ^ 2 = (n + 3) / 2`. -/
theorem sum_sq_sin_allOnes (n : ℕ) :
    ∑ j : Fin (n + 2), Real.sin ((j.1 + 1 : ℝ) * Real.pi / (n + 3)) ^ 2 = (n + 3 : ℝ) / 2 := by
  let θ : ℝ := Real.pi / (n + 3)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [div_lt_iff₀ hden]
    exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have htele_term : ∀ m : ℕ, 2 * Real.sin θ * Real.cos (2 * (m + 1 : ℝ) * θ) =
      Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) - Real.sin ((2 * (m : ℝ) + 1) * θ) := by
    intro m
    have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = (2 * (m + 1 : ℝ) * θ) + θ := by
      push_cast; ring
    have h2 : (2 * (m : ℝ) + 1) * θ = (2 * (m + 1 : ℝ) * θ) - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  let g : ℕ → ℝ := fun m ↦ Real.sin ((2 * (m : ℝ) + 1) * θ)
  have hcos_sum : ∑ j : Fin (n + 2), Real.cos (2 * (j.1 + 1 : ℝ) * θ) = -1 := by
    have hmul : (2 * Real.sin θ) * ∑ j : Fin (n + 2), Real.cos (2 * (j.1 + 1 : ℝ) * θ) =
        -2 * Real.sin θ := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m ↦
        2 * Real.sin θ * Real.cos (2 * (m + 1 : ℝ) * θ))]
      have hcongr : ∑ m ∈ Finset.range (n + 2), 2 * Real.sin θ * Real.cos (2 * (m + 1 : ℝ) * θ) =
          ∑ m ∈ Finset.range (n + 2), (g (m + 1) - g m) :=
        Finset.sum_congr rfl fun m _ ↦ htele_term m
      rw [hcongr, Finset.sum_range_sub g (n + 2)]
      have htop : g (n + 2) = -Real.sin θ := by
        dsimp [g]
        have harg : (2 * ((n + 2 : ℕ) : ℝ) + 1) * θ = 2 * Real.pi - θ := by
          have hden : (n : ℝ) + 3 ≠ 0 := by positivity
          push_cast; dsimp [θ]; field_simp; ring
        rw [harg, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
        ring
      have hbot : g 0 = Real.sin θ := by simp [g]
      rw [htop, hbot]; ring
    exact mul_left_cancel₀ (by linarith : 2 * Real.sin θ ≠ 0) (by linarith)
  have hsq_eq : ∀ j : Fin (n + 2),
      Real.sin ((j.1 + 1 : ℝ) * Real.pi / (n + 3)) ^ 2 =
        1 / 2 - Real.cos (2 * (j.1 + 1 : ℝ) * θ) / 2 := fun j ↦ by
    have harg : (j.1 + 1 : ℝ) * Real.pi / (n + 3) = (j.1 + 1 : ℝ) * θ := by dsimp [θ]; ring
    rw [harg]
    have h2 : Real.cos (2 * (j.1 + 1 : ℝ) * θ) =
        1 - 2 * Real.sin ((j.1 + 1 : ℝ) * θ) ^ 2 := by
      rw [show 2 * (j.1 + 1 : ℝ) * θ = 2 * ((j.1 + 1 : ℝ) * θ) by ring, Real.cos_two_mul',
        Real.sin_sq]
      ring
    linarith
  simp_rw [hsq_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, hcos_sum]
  push_cast; ring

/-- Exact normalized Perron eigenvector of `rfmMatrix n (allOnesVec (n + 1))`:
`perronVec (rfmMatrix n (allOnesVec (n + 1))) j = √(2 / (n + 3)) * sin ((j + 1) π / (n + 3))`. -/
theorem perronVec_rfmMatrix_allOnes (n : ℕ) (j : Fin (n + 2)) :
    Matrix.perronVec (rfmMatrix n (allOnesVec (n + 1))) j =
      Real.sqrt (2 / (n + 3)) * Real.sin ((j.1 + 1 : ℝ) * Real.pi / (n + 3)) := by
  let v : Fin (n + 2) → ℝ := fun k ↦ Real.sqrt (2 / (n + 3)) * allOnesEigenvector n 1 k
  have hirr : (rfmMatrix n (allOnesVec (n + 1))).IsIrreducible :=
    isIrreducible_rfmMatrix fun _ ↦ zero_lt_one
  have hv_nn : 0 ≤ v := fun k ↦ by
    simp only [v, allOnesEigenvector_apply, Nat.cast_one, mul_one]
    have hpos : 0 < (k.1 + 1 : ℝ) * Real.pi / (n + 3) := by positivity
    have hlt : (k.1 + 1 : ℝ) * Real.pi / (n + 3) < Real.pi := by
      have hden : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [div_lt_iff₀ hden, mul_comm Real.pi]
      have hk_lt : (k.1 + 1 : ℝ) < (n : ℝ) + 3 := by exact_mod_cast (by omega : k.1 + 1 < n + 3)
      exact mul_lt_mul_of_pos_right hk_lt Real.pi_pos
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_pos_of_pos_of_lt_pi hpos hlt).le
  have hv_norm : v ⬝ᵥ v = 1 := by
    simp only [dotProduct, v, allOnesEigenvector_apply, Nat.cast_one, mul_one]
    have hsq : ∀ k : Fin (n + 2),
        (Real.sqrt (2 / (n + 3)) * Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3))) *
          (Real.sqrt (2 / (n + 3)) * Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3))) =
        (2 / (n + 3 : ℝ)) * Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3)) ^ 2 := fun k ↦ by
      rw [show (Real.sqrt (2 / (n + 3)) * Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3))) *
            (Real.sqrt (2 / (n + 3)) * Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3))) =
          (Real.sqrt (2 / (n + 3)) ^ 2) *
            Real.sin ((k.1 + 1 : ℝ) * Real.pi / (n + 3)) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
    simp_rw [hsq, ← Finset.mul_sum, sum_sq_sin_allOnes]
    have hden : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  have hv_eig : rfmMatrix n (allOnesVec (n + 1)) *ᵥ v =
      (2 * Real.cos (Real.pi / (n + 3))) • v := by
    have hv_smul : v = Real.sqrt (2 / (n + 3)) • allOnesEigenvector n 1 := rfl
    rw [hv_smul, Matrix.mulVec_smul, mulVec_rfmMatrix_allOnesEigenvector, Nat.cast_one, one_mul,
      smul_comm]
  have heq := Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm hirr hv_nn hv_norm hv_eig
  have hj := congrFun heq j
  dsimp [v] at hj
  rw [Nat.cast_one, mul_one] at hj
  exact hj.symm

/-- The boundary-halved comparison vector
`tildeLambda n = ((n + 1) / n) * [1/2, 1, ..., 1, 1/2]`. -/
noncomputable def tildeLambda (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ ((n + 1 : ℝ) / n) * (if i.1 = 0 ∨ i.1 = n then (1 / 2 : ℝ) else 1)

/-- Definitional expansion of `tildeLambda`. -/
theorem tildeLambda_def (n : ℕ) :
    tildeLambda n =
      fun i : Fin (n + 1) ↦ ((n + 1 : ℝ) / n) * (if i.1 = 0 ∨ i.1 = n then (1 / 2 : ℝ) else 1) :=
  rfl

@[simp, grind =] theorem tildeLambda_apply (n : ℕ) (i : Fin (n + 1)) :
    tildeLambda n i = ((n + 1 : ℝ) / n) * (if i.1 = 0 ∨ i.1 = n then (1 / 2 : ℝ) else 1) := rfl

/-- The normalized Perron eigenvector of `rfmMatrix n (tildeLambda n)`:
`(2 * (n + 1))⁻¹/² * [1, √2, ..., √2, 1]`. -/
noncomputable def tildePerronVec (n : ℕ) : Fin (n + 2) → ℝ :=
  fun i ↦ (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then 1 else Real.sqrt 2)

/-- Definitional expansion of `tildePerronVec`. -/
theorem tildePerronVec_def (n : ℕ) :
    tildePerronVec n =
      fun i : Fin (n + 2) ↦
        (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then 1 else Real.sqrt 2) :=
  rfl

@[simp, grind =] theorem tildePerronVec_apply (n : ℕ) (i : Fin (n + 2)) :
    tildePerronVec n i =
      (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then 1 else Real.sqrt 2) :=
  rfl

/-- Constraint sum identity `∑ i, tildeLambda n i = n + 1` for `1 ≤ n`. -/
theorem sum_tildeLambda_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin (n + 1), tildeLambda n i = (n : ℝ) + 1 := by
  simp_rw [tildeLambda_apply, ← Finset.mul_sum]
  have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hinner : ∑ i : Fin (n + 1), (if i.1 = 0 ∨ i.1 = n then (1 / 2 : ℝ) else 1) = n := by
    rw [Fin.sum_univ_succ]
    have h0 : (if (0 : Fin (n + 1)).1 = 0 ∨ (0 : Fin (n + 1)).1 = n then (1 / 2 : ℝ) else 1) =
        1 / 2 := by simp
    rw [h0]
    let f : Fin n → ℝ := fun j ↦
      if (j.succ : Fin (n + 1)).1 = 0 ∨ (j.succ : Fin (n + 1)).1 = n then (1 / 2 : ℝ) else 1
    change 1 / 2 + ∑ j : Fin n, f j = n
    have hsplit : ∑ j : Fin n, f j =
        ∑ k : Fin (n - 1), f ⟨k.1, by omega⟩ + f ⟨n - 1, by omega⟩ := by
      have hcard : n = (n - 1) + 1 := by omega
      let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hcard.symm
      have hk (k : Fin (n - 1)) : e k.castSucc = ⟨k.1, by omega⟩ := Fin.ext rfl
      have hl : e (Fin.last (n - 1)) = ⟨n - 1, by omega⟩ := Fin.ext rfl
      rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc, hl]
      simp_rw [hk]
    have hmid : ∑ k : Fin (n - 1), f ⟨k.1, by omega⟩ = ((n - 1 : ℕ) : ℝ) := by
      have hterm : ∀ k : Fin (n - 1), f ⟨k.1, by omega⟩ = 1 := fun k ↦ by
        dsimp [f]
        have hnen : (k.1 : ℕ) + 1 ≠ n := by omega
        simp [hnen]
      simp [hterm]
    have hlast : f ⟨n - 1, by omega⟩ = 1 / 2 := by
      dsimp [f]
      have heq : (n - 1 : ℕ) + 1 = n := by omega
      simp [heq]
    rw [hsplit, hmid, hlast, Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hinner]
  field_simp

/-- Every coordinate of `tildeLambda n` is strictly positive for `1 ≤ n`. -/
theorem tildeLambda_pos {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) : 0 < tildeLambda n i := by
  rw [tildeLambda_apply]
  have hc : 0 < ((n + 1 : ℝ) / n) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  refine mul_pos hc ?_
  split_ifs <;> norm_num

/-- Every coordinate of `tildePerronVec n` is strictly positive. -/
theorem tildePerronVec_pos (n : ℕ) (i : Fin (n + 2)) : 0 < tildePerronVec n i := by
  rw [tildePerronVec_apply]
  have hs : 0 < (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ := by positivity
  refine mul_pos hs ?_
  split_ifs <;> positivity

/-- Unit Euclidean norm `tildePerronVec n ⬝ᵥ tildePerronVec n = 1`. -/
@[simp] theorem tildePerronVec_dotProduct_self (n : ℕ) :
    tildePerronVec n ⬝ᵥ tildePerronVec n = 1 := by
  simp only [dotProduct, tildePerronVec_apply]
  have hterm : ∀ i : Fin (n + 2),
      ((Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then 1 else Real.sqrt 2)) *
        ((Real.sqrt (2 * (n + 1 : ℝ)))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then 1 else Real.sqrt 2)) =
      (2 * (n + 1 : ℝ))⁻¹ * (if i.1 = 0 ∨ i.1 = n + 1 then (1 : ℝ) else 2) := fun i ↦ by
    have hsq : ((Real.sqrt (2 * (n + 1 : ℝ)))⁻¹) ^ 2 = (2 * (n + 1 : ℝ))⁻¹ :=
      inv_sqrt_sq_of_nonneg (by positivity)
    split_ifs
    · calc _ = ((Real.sqrt (2 * (n + 1 : ℝ)))⁻¹) ^ 2 * 1 := by ring
        _ = (2 * (n + 1 : ℝ))⁻¹ * 1 := by rw [hsq]
    · calc _ = ((Real.sqrt (2 * (n + 1 : ℝ)))⁻¹) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
        _ = (2 * (n + 1 : ℝ))⁻¹ * 2 := by rw [hsq, Real.sq_sqrt (by norm_num)]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_succ]
  have h0 : (if (0 : Fin (n + 2)).1 = 0 ∨ (0 : Fin (n + 2)).1 = n + 1 then (1 : ℝ) else 2) = 1 :=
    by simp
  rw [h0, Fin.sum_univ_castSucc]
  have hlast : (if (Fin.last n).succ.1 = 0 ∨ (Fin.last n).succ.1 = n + 1 then (1 : ℝ) else 2) =
      1 := by simp
  have hmid : ∑ j : Fin n,
      (if j.castSucc.succ.1 = 0 ∨ j.castSucc.succ.1 = n + 1 then (1 : ℝ) else 2) =
      (n : ℝ) * 2 := by
    have h2 : ∀ j : Fin n,
        (if j.castSucc.succ.1 = 0 ∨ j.castSucc.succ.1 = n + 1 then (1 : ℝ) else 2) = 2 := by
      intro j
      have hj := j.2
      have hne0 : j.castSucc.succ.1 ≠ 0 := by simp
      have hnel : j.castSucc.succ.1 ≠ n + 1 := by simp; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hne0, hnel⟩)
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j]
    simp
  rw [hmid, hlast]
  have hden : (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Eigenvector identity for `tildeLambda`:
`rfmMatrix n (tildeLambda n) *ᵥ tildePerronVec n = (2 * √(n / (n + 1))) • tildePerronVec n`. -/
theorem mulVec_rfmMatrix_tildeLambda {n : ℕ} (hn : 1 ≤ n) :
    rfmMatrix n (tildeLambda n) *ᵥ tildePerronVec n =
      (2 * Real.sqrt ((n : ℝ) / (n + 1))) • tildePerronVec n := by
  let S : ℝ := (Real.sqrt (2 * (n + 1 : ℝ)))⁻¹
  let R : ℝ := Real.sqrt ((n : ℝ) / (n + 1))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_bdry : ∀ k : Fin (n + 1), k.1 = 0 ∨ k.1 = n →
      (Real.sqrt (tildeLambda n k))⁻¹ = Real.sqrt 2 * R := fun k hk ↦ by
    rw [tildeLambda_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hval : ((n + 1 : ℝ) / n) * (1 / 2) = (2 * ((n : ℝ) / (n + 1)))⁻¹ := by
      field_simp
    rw [hval, Real.sqrt_inv, inv_inv, Real.sqrt_mul (by norm_num)]
  have hinv_int : ∀ k : Fin (n + 1), k.1 ≠ 0 → k.1 ≠ n →
      (Real.sqrt (tildeLambda n k))⁻¹ = R := fun k hk0 hkn ↦ by
    rw [tildeLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hk0, hkn⟩), mul_one,
      show (n + 1 : ℝ) / n = ((n : ℝ) / (n + 1))⁻¹ by field_simp, Real.sqrt_inv, inv_inv]
  have hleft_int : ∀ (i : Fin (n + 2)) (_ : 0 < i.1) (_ : i.1 < n + 1),
      (Real.sqrt (tildeLambda n ⟨i.1 - 1, by omega⟩))⁻¹ * tildePerronVec n ⟨i.1 - 1, by omega⟩ =
        S * Real.sqrt 2 * R := fun i hi0 hi1 ↦ by
    rw [tildePerronVec_apply]
    by_cases hi_one : i.1 = 1
    · have h0 : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 = 0 := by dsimp; omega
      have h0' : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).1 = 0 := by dsimp; omega
      rw [hinv_bdry _ (Or.inl h0), ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0') h, mul_one]
      change (Real.sqrt 2 * R) * S = S * Real.sqrt 2 * R; ring
    · have hne0 : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp; omega
      have hnen : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 ≠ n := by dsimp; omega
      have hne0' : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp; omega
      have hnel' : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).1 ≠ n + 1 := by dsimp; omega
      rw [hinv_int _ hne0 hnen,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hne0', hnel'⟩)]
      change R * (S * Real.sqrt 2) = S * Real.sqrt 2 * R; ring
  have hright_int : ∀ (i : Fin (n + 2)) (_ : 0 < i.1) (hi1 : i.1 < n + 1),
      (Real.sqrt (tildeLambda n ⟨i.1, by omega⟩))⁻¹ * tildePerronVec n ⟨i.1 + 1, by omega⟩ =
        S * Real.sqrt 2 * R := fun i hi0 hi1 ↦ by
    rw [tildePerronVec_apply]
    by_cases hin : i.1 = n
    · have hnr : (⟨i.1, by omega⟩ : Fin (n + 1)).1 = n := hin
      have hnl : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).1 = n + 1 := by dsimp; omega
      rw [hinv_bdry _ (Or.inr hnr), ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hnl) h, mul_one]
      change (Real.sqrt 2 * R) * S = S * Real.sqrt 2 * R; ring
    · have hne0 : (⟨i.1, by omega⟩ : Fin (n + 1)).1 ≠ 0 := by dsimp; omega
      have hnen : (⟨i.1, by omega⟩ : Fin (n + 1)).1 ≠ n := by dsimp; omega
      have hne0' : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp; omega
      have hnel' : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)).1 ≠ n + 1 := by dsimp; omega
      rw [hinv_int _ hne0 hnen,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hne0', hnel'⟩)]
      change R * (S * Real.sqrt 2) = S * Real.sqrt 2 * R; ring
  ext i
  rw [rfmMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : i.1 = 0
  · have hi_not_pos : ¬ (0 < i.1) := by omega
    have hi_lt : i.1 + 1 < n + 2 := by omega
    simp only [hi_not_pos, hi_lt, ↓reduceDIte, zero_add]
    have h0 : (⟨i.1, by omega⟩ : Fin (n + 1)).1 = 0 := hi0
    have hne0' : (⟨i.1 + 1, hi_lt⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp; omega
    have hnel' : (⟨i.1 + 1, hi_lt⟩ : Fin (n + 2)).1 ≠ n + 1 := by dsimp; omega
    rw [tildePerronVec_apply, tildePerronVec_apply, hinv_bdry _ (Or.inl h0),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hne0', hnel'⟩),
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hi0) h, mul_one]
    change (Real.sqrt 2 * R) * (S * Real.sqrt 2) = (2 * R) * S
    rw [show (Real.sqrt 2 * R) * (S * Real.sqrt 2) = (Real.sqrt 2) ^ 2 * R * S by ring,
      Real.sq_sqrt (by norm_num)]
  · by_cases hi1 : i.1 < n + 1
    · have hi_pos : 0 < i.1 := by omega
      have hi_lt : i.1 + 1 < n + 2 := by omega
      simp only [hi_pos, hi_lt, ↓reduceDIte]
      rw [hleft_int i hi_pos hi1, hright_int i hi_pos hi1, tildePerronVec_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hi0, hi1.ne⟩)]
      change S * Real.sqrt 2 * R + S * Real.sqrt 2 * R = (2 * R) * (S * Real.sqrt 2)
      ring
    · have hil : i.1 = n + 1 := by omega
      have hi_pos : 0 < i.1 := by omega
      have hi_not_lt : ¬ (i.1 + 1 < n + 2) := by omega
      simp only [hi_pos, hi_not_lt, ↓reduceDIte, add_zero]
      have hnr : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 = n := by dsimp; omega
      have hne0' : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).1 ≠ 0 := by dsimp; omega
      have hnel' : (⟨i.1 - 1, by omega⟩ : Fin (n + 2)).1 ≠ n + 1 := by dsimp; omega
      rw [tildePerronVec_apply, tildePerronVec_apply, hinv_bdry _ (Or.inr hnr),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hne0', hnel'⟩),
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hil) h, mul_one]
      change (Real.sqrt 2 * R) * (S * Real.sqrt 2) = (2 * R) * S
      rw [show (Real.sqrt 2 * R) * (S * Real.sqrt 2) = (Real.sqrt 2) ^ 2 * R * S by ring,
        Real.sq_sqrt (by norm_num)]

/-- Exact Perron root of `rfmMatrix n (tildeLambda n)` for `1 ≤ n`:
`perronRoot (rfmMatrix n (tildeLambda n)) = 2 * √(n / (n + 1))`. -/
theorem perronRoot_rfmMatrix_tildeLambda {n : ℕ} (hn : 1 ≤ n) :
    Matrix.perronRoot (rfmMatrix n (tildeLambda n)) = 2 * Real.sqrt ((n : ℝ) / (n + 1)) :=
  Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_rfmMatrix (tildeLambda_pos hn))
    (by positivity) (tildePerronVec_pos n) (mulVec_rfmMatrix_tildeLambda hn)

/-- Exact normalized Perron eigenvector of `rfmMatrix n (tildeLambda n)` for `1 ≤ n`. -/
theorem perronVec_rfmMatrix_tildeLambda {n : ℕ} (hn : 1 ≤ n) :
    Matrix.perronVec (rfmMatrix n (tildeLambda n)) = tildePerronVec n :=
  (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm (isIrreducible_rfmMatrix (tildeLambda_pos hn))
    (fun i ↦ (tildePerronVec_pos n i).le) (tildePerronVec_dotProduct_self n)
    (mulVec_rfmMatrix_tildeLambda hn)).symm

end ExplicitSpectra

end Papers.arxiv_2601_13756
