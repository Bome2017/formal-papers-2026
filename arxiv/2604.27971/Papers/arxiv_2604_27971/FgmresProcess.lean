module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Güttel, Lauri Nyman, "Flexible
   GMRES converges in two phases", arXiv:2604.27971, https://arxiv.org/abs/2604.27971.
   Original paper copyright (c) 2026 Stefan Güttel, Lauri Nyman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi

/-!
# Constructive Modified Gram–Schmidt FGMRES and FFOM Processes

Constructive Modified Gram–Schmidt (MGS) realization of Saad's Flexible GMRES (FGMRES) and
Flexible FOM (FFOM) algorithms on $\mathbb{C}^N$ with arbitrary step-dependent preconditioner
maps $P_j : \mathbb{C}^N \to \mathbb{C}^N$, together with their unconditional algebraic and
Euclidean properties and foundational residual identities.

## Main declarations

- **Constructive FGMRES and FFOM objects**: `matrixPrecondSolver`, `fgmresVVec`, `fgmresZVec`,
  `fgmresColCoeff`, `fgmresRes`, `fgmresSubdiag`, `fgmresV`, `fgmresZ`, `fgmresRectH`, `fgmresH`,
  `fgmresIter`, `fgmresResidual`, `ffomCoeff`, `ffomIter`, `ffomResidual`, `precondResidual`.
- **Unconditional structural identities and optimality**: `fgmresRectH_isRectUpperHessenberg`,
  `mul_fgmresZ_eq`, `fgmresVVec_pairwise_orthogonal`, `norm_fgmresVVec_eq_zero_or_one`,
  `isFlexibleArnoldi_fgmres`, `norm_sub_fgmresZ_eq`, `isLeast_norm_sub_fgmresZ`,
  `norm_fgmresResidual_le_sub`, `norm_fgmresResidual_antitone`, `fgmresResidual_eq_zero_of_le`,
  `fgmresVVec_eq_of_step`.
- **Orthogonality and FGMRES–FFOM residual relations**:
  `inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero`, `fgmresResidual_orthogonal_to_span_AZ`,
  `inner_fgmresResidual_succ_eq_norm_sq`,
  `norm_fgmresResidual_le_norm_ffomResidual_mul_precondResidual`,
  `isUnit_fgmresH_iff_norm_fgmresResidual_lt`, `norm_ffomResidual_eq`.

## Source correspondence

- `main.tex` (`arXiv:2604.27971`):
  - Section 1 (`Figure 1` and preconditioner residual): `fgmresVVec`, `fgmresZVec`, `fgmresV`,
    `fgmresZ`, `fgmresRectH`, `fgmresH`, `fgmresIter`, `fgmresResidual`, `ffomCoeff`, `ffomIter`,
    `ffomResidual`, `precondResidual`.
  - Section 2 (`\eqref{eq:FGMRESFFOMbound}`):
    `norm_fgmresResidual_le_norm_ffomResidual_mul_precondResidual`.
  - Section 3.1 (`lemma:AZ_orth`, `lemma:successive_res`, `prop:ffom_fgmres`):
    `inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero`, `fgmresResidual_orthogonal_to_span_AZ`,
    `inner_fgmresResidual_succ_eq_norm_sq`, `isUnit_fgmresH_iff_norm_fgmresResidual_lt`,
    `norm_ffomResidual_eq`.
-/

public section

namespace Papers.arxiv_2604_27971

open scoped Matrix InnerProductSpace

/-! ### 1. Constructive MGS FGMRES and FFOM Objects -/

section ProcessDefs

variable {N : ℕ}

/-- Matrix preconditioner action `j ↦ v ↦ (M j)⁻¹ v` embedding a sequence of preconditioner
matrices into general step-dependent preconditioner maps `ℕ → ℂ^N → ℂ^N`. -/
noncomputable def matrixPrecondSolver (M : ℕ → Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (M j)⁻¹.toEuclideanLin v

/-- Definitional expansion of `matrixPrecondSolver`. -/
theorem matrixPrecondSolver_def (M : ℕ → Matrix (Fin N) (Fin N) ℂ) :
    matrixPrecondSolver M = fun j v ↦ (M j)⁻¹.toEuclideanLin v := by rfl

/-- Evaluation formula for `matrixPrecondSolver`. -/
@[simp, grind =] theorem matrixPrecondSolver_apply (M : ℕ → Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (v : EuclideanSpace ℂ (Fin N)) :
    matrixPrecondSolver M j v = (M j)⁻¹.toEuclideanLin v := by rfl

variable (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
  (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))

/-- Constructive MGS FGMRES basis vectors $(v_j)_{j \in \mathbb{N}}$ on $\mathbb{C}^N$, starting
from $v_0 = \|r_0\|^{-1} r_0$ ($r_0 = b - A x_0$) and normalizing the MGS residual of
$A P_j(v_j)$ against $(v_0, \dots, v_j)$. -/
noncomputable def fgmresVVec : ℕ → EuclideanSpace ℂ (Fin N)
  | 0 =>
    let r₀ := b - A.toEuclideanLin x₀
    (‖r₀‖ : ℂ)⁻¹ • r₀
  | j + 1 =>
    let res := InnerProductSpace.mgsFinalRes ℂ
      (fun s : Fin (j + 1) ↦ fgmresVVec s)
      (A.toEuclideanLin (P j (fgmresVVec j)))
    (‖res‖ : ℂ)⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

/-- Preconditioned search direction $z_j = P_j(v_j)$ at step $j$ of FGMRES. -/
noncomputable def fgmresZVec (j : ℕ) : EuclideanSpace ℂ (Fin N) := P j (fgmresVVec A b x₀ P j)

/-- Definitional expansion of `fgmresZVec`. -/
theorem fgmresZVec_def (j : ℕ) : fgmresZVec A b x₀ P j = P j (fgmresVVec A b x₀ P j) := by rfl

/-- With the zero preconditioner map, `fgmresZVec` vanishes. -/
@[simp, grind =] theorem fgmresZVec_zero_precond (j : ℕ) :
    fgmresZVec A b x₀ (0 : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)) j = 0 := by rfl

/-- Modified Gram–Schmidt column coefficients $h_{\bullet, j} \in \mathbb{C}^{j+1}$ obtained by
orthogonalizing $A z_j$ against $(v_0, \dots, v_j)$. -/
noncomputable def fgmresColCoeff (j : ℕ) : Fin (j + 1) → ℂ :=
  InnerProductSpace.mgsCoeff ℂ (fun s : Fin (j + 1) ↦ fgmresVVec A b x₀ P s)
    (A.toEuclideanLin (fgmresZVec A b x₀ P j))

/-- Definitional expansion of `fgmresColCoeff`. -/
theorem fgmresColCoeff_def (j : ℕ) :
    fgmresColCoeff A b x₀ P j =
      InnerProductSpace.mgsCoeff ℂ (fun s : Fin (j + 1) ↦ fgmresVVec A b x₀ P s)
        (A.toEuclideanLin (fgmresZVec A b x₀ P j)) := by rfl

/-- Entry evaluation for `fgmresColCoeff`. -/
@[simp, grind =] theorem fgmresColCoeff_apply (j : ℕ) (s : Fin (j + 1)) :
    fgmresColCoeff A b x₀ P j s =
      InnerProductSpace.mgsCoeff ℂ (fun t : Fin (j + 1) ↦ fgmresVVec A b x₀ P t)
        (A.toEuclideanLin (fgmresZVec A b x₀ P j)) s := by rfl

/-- Unnormalized Modified Gram–Schmidt residual of $A z_j$ against $(v_0, \dots, v_j)$. -/
noncomputable def fgmresRes (j : ℕ) : EuclideanSpace ℂ (Fin N) :=
  InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ fgmresVVec A b x₀ P s)
    (A.toEuclideanLin (fgmresZVec A b x₀ P j))

/-- Definitional expansion of `fgmresRes`. -/
theorem fgmresRes_def (j : ℕ) :
    fgmresRes A b x₀ P j =
      InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ fgmresVVec A b x₀ P s)
        (A.toEuclideanLin (fgmresZVec A b x₀ P j)) := by rfl

/-- Subdiagonal norm $h_{j+1, j} = \|\mathrm{fgmresRes}_j\| \in \mathbb{R}$ at FGMRES step $j$. -/
noncomputable def fgmresSubdiag (j : ℕ) : ℝ := ‖fgmresRes A b x₀ P j‖

/-- Definitional expansion of `fgmresSubdiag`. -/
theorem fgmresSubdiag_def (j : ℕ) : fgmresSubdiag A b x₀ P j = ‖fgmresRes A b x₀ P j‖ := by rfl

/-- Every FGMRES subdiagonal norm is nonnegative. -/
theorem fgmresSubdiag_nonneg (j : ℕ) : 0 ≤ fgmresSubdiag A b x₀ P j := norm_nonneg _

/-- `fgmresSubdiag` vanishes if and only if `fgmresRes` vanishes. -/
theorem fgmresSubdiag_eq_zero_iff {j : ℕ} :
    fgmresSubdiag A b x₀ P j = 0 ↔ fgmresRes A b x₀ P j = 0 := norm_eq_zero

/-- Initial FGMRES basis vector $v_0 = \|b - A x_0\|^{-1} (b - A x_0)$. -/
@[simp, grind =] theorem fgmresVVec_zero :
    fgmresVVec A b x₀ P 0 =
      (‖b - A.toEuclideanLin x₀‖ : ℂ)⁻¹ • (b - A.toEuclideanLin x₀) := by rw [fgmresVVec]

/-- Stepwise FGMRES basis recurrence $v_{j+1} = h_{j+1, j}^{-1} \mathrm{fgmresRes}_j$. -/
@[simp, grind =] theorem fgmresVVec_succ (j : ℕ) :
    fgmresVVec A b x₀ P (j + 1) =
      (fgmresSubdiag A b x₀ P j : ℂ)⁻¹ • fgmresRes A b x₀ P j := by rw [fgmresVVec]; rfl

/-- Matrix $V_{m+1} \in M_{N \times (m+1)}(\mathbb{C})$ with columns $v_0, \dots, v_m$. -/
noncomputable def fgmresV (m : ℕ) : Matrix (Fin N) (Fin (m + 1)) ℂ :=
  Matrix.of fun i r ↦ (fgmresVVec A b x₀ P r).ofLp i

/-- Definitional expansion of `fgmresV`. -/
theorem fgmresV_def (m : ℕ) :
    fgmresV A b x₀ P m = Matrix.of fun i (r : Fin (m + 1)) ↦ (fgmresVVec A b x₀ P r).ofLp i := by
  rfl

/-- Entry evaluation for `fgmresV`. -/
@[simp, grind =] theorem fgmresV_apply (m : ℕ) (i : Fin N) (r : Fin (m + 1)) :
    fgmresV A b x₀ P m i r = (fgmresVVec A b x₀ P r).ofLp i := by rfl

/-- Leading-column restriction of `fgmresV` at step `m + 1`. -/
@[simp, grind =] theorem fgmresV_firstCols (m : ℕ) :
    (fgmresV A b x₀ P (m + 1)).firstCols = fgmresV A b x₀ P m := by
  ext i r; simp [Matrix.firstCols_apply]

/-- Prefix column restriction of `fgmresV` to `k ≤ m`. -/
theorem submatrix_fgmresV {k m : ℕ} (hkm : k ≤ m) :
    (fgmresV A b x₀ P m).submatrix id (Fin.castLE (Nat.succ_le_succ hkm)) =
      fgmresV A b x₀ P k := by ext i r; simp [Matrix.submatrix_apply]

/-- Matrix $Z_m \in M_{N \times m}(\mathbb{C})$ with columns $z_0, \dots, z_{m-1}$. -/
noncomputable def fgmresZ (m : ℕ) : Matrix (Fin N) (Fin m) ℂ :=
  Matrix.of fun i j ↦ (fgmresZVec A b x₀ P j).ofLp i

/-- Definitional expansion of `fgmresZ`. -/
theorem fgmresZ_def (m : ℕ) :
    fgmresZ A b x₀ P m = Matrix.of fun i (j : Fin m) ↦ (fgmresZVec A b x₀ P j).ofLp i := by rfl

/-- Entry evaluation for `fgmresZ`. -/
@[simp, grind =] theorem fgmresZ_apply (m : ℕ) (i : Fin N) (j : Fin m) :
    fgmresZ A b x₀ P m i j = (fgmresZVec A b x₀ P j).ofLp i := by rfl

/-- At `m = 0`, `fgmresZ` is the empty `N × 0` matrix `0`. -/
@[simp, grind =] theorem fgmresZ_zero : fgmresZ A b x₀ P 0 = 0 := by ext i j; exact j.elim0

/-- Leading-column restriction of `fgmresZ` at step `m + 1`. -/
@[simp, grind =] theorem fgmresZ_firstCols (m : ℕ) :
    (fgmresZ A b x₀ P (m + 1)).firstCols = fgmresZ A b x₀ P m := by
  ext i j; simp [Matrix.firstCols_apply]

/-- Prefix column restriction of `fgmresZ` to `k ≤ m`. -/
theorem submatrix_fgmresZ {k m : ℕ} (hkm : k ≤ m) :
    (fgmresZ A b x₀ P m).submatrix id (Fin.castLE hkm) = fgmresZ A b x₀ P k := by
  ext i j; simp [Matrix.submatrix_apply]

/-- Rectangular upper-Hessenberg matrix $\underline{H_m} \in M_{(m+1) \times m}(\mathbb{C})$
generated by `m` steps of MGS FGMRES. -/
noncomputable def fgmresRectH (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) ℂ :=
  Matrix.of fun s c ↦
    if h : (s : ℕ) ≤ (c : ℕ) then fgmresColCoeff A b x₀ P c ⟨s, Nat.lt_succ_of_le h⟩
    else if (s : ℕ) = (c : ℕ) + 1 then (fgmresSubdiag A b x₀ P c : ℂ)
    else 0

/-- Definitional expansion of `fgmresRectH`. -/
theorem fgmresRectH_def (m : ℕ) :
    fgmresRectH A b x₀ P m = Matrix.of fun (s : Fin (m + 1)) (c : Fin m) ↦
      if h : (s : ℕ) ≤ (c : ℕ) then fgmresColCoeff A b x₀ P c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (fgmresSubdiag A b x₀ P c : ℂ) else 0 := by rfl

/-- Entrywise formula for `fgmresRectH`. -/
theorem fgmresRectH_apply (m : ℕ) (s : Fin (m + 1)) (c : Fin m) :
    fgmresRectH A b x₀ P m s c =
      if h : (s : ℕ) ≤ (c : ℕ) then fgmresColCoeff A b x₀ P c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (fgmresSubdiag A b x₀ P c : ℂ) else 0 := by rfl

/-- Upper-triangular entries `(s ≤ c)` of `fgmresRectH` equal `fgmresColCoeff`. -/
theorem fgmresRectH_apply_of_le {m : ℕ} {s : Fin (m + 1)} {c : Fin m} (h : (s : ℕ) ≤ (c : ℕ)) :
    fgmresRectH A b x₀ P m s c = fgmresColCoeff A b x₀ P c ⟨s, Nat.lt_succ_of_le h⟩ := by
  simp [fgmresRectH_apply, h]

/-- First subdiagonal entries `(s = c + 1)` of `fgmresRectH` equal `fgmresSubdiag`. -/
theorem fgmresRectH_apply_subdiag {m : ℕ} {s : Fin (m + 1)} {c : Fin m}
    (h : (s : ℕ) = (c : ℕ) + 1) :
    fgmresRectH A b x₀ P m s c = (fgmresSubdiag A b x₀ P c : ℂ) := by
  have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
  simp [fgmresRectH_apply, h]

/-- Entries strictly below the first subdiagonal `(c + 1 < s)` of `fgmresRectH` vanish. -/
theorem fgmresRectH_apply_of_gt_succ {m : ℕ} {s : Fin (m + 1)} {c : Fin m}
    (h : (c : ℕ) + 1 < (s : ℕ)) : fgmresRectH A b x₀ P m s c = 0 := by
  have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
  have hne : (s : ℕ) ≠ (c : ℕ) + 1 := by omega
  simp [fgmresRectH_apply, hnot, hne]

/-- Diagonal entries of `fgmresRectH` equal the last MGS projection coefficient. -/
@[simp, grind =] theorem fgmresRectH_apply_diag (m : ℕ) (c : Fin m) :
    fgmresRectH A b x₀ P m c.castSucc c = fgmresColCoeff A b x₀ P c (Fin.last c) := by
  rw [fgmresRectH_apply_of_le A b x₀ P (by simp)]; rfl

/-- Subdiagonal entries `fgmresRectH ... c.succ c` equal `fgmresSubdiag ... c`. -/
@[simp, grind =] theorem fgmresRectH_apply_succ (m : ℕ) (c : Fin m) :
    fgmresRectH A b x₀ P m c.succ c = (fgmresSubdiag A b x₀ P c : ℂ) :=
  fgmresRectH_apply_subdiag A b x₀ P rfl

/-- At `m = 0`, `fgmresRectH` is the empty `1 × 0` matrix `0`. -/
@[simp, grind =] theorem fgmresRectH_zero : fgmresRectH A b x₀ P 0 = 0 := by ext s c; exact c.elim0

/-- Prefix invariance of `fgmresRectH` on the leading `(m + 1) × m` block. -/
@[simp, grind =] theorem fgmresRectH_castSucc_castSucc (m : ℕ) (s : Fin (m + 1)) (c : Fin m) :
    fgmresRectH A b x₀ P (m + 1) s.castSucc c.castSucc = fgmresRectH A b x₀ P m s c := by
  simp [fgmresRectH_apply]

/-- Bottom-left entries of `fgmresRectH ... (m + 1)` vanish. -/
@[simp, grind =] theorem fgmresRectH_last_castSucc (m : ℕ) (c : Fin m) :
    fgmresRectH A b x₀ P (m + 1) (Fin.last (m + 1)) c.castSucc = 0 :=
  fgmresRectH_apply_of_gt_succ A b x₀ P (by simp)

/-- Leading `(m + 1) × 1` entries in the final column of `fgmresRectH ... (m + 1)`. -/
@[simp, grind =] theorem fgmresRectH_castSucc_last (m : ℕ) (s : Fin (m + 1)) :
    fgmresRectH A b x₀ P (m + 1) s.castSucc (Fin.last m) = fgmresColCoeff A b x₀ P m s := by
  have hle : (s.castSucc : ℕ) ≤ (Fin.last m : ℕ) := by
    simp only [Fin.val_castSucc, Fin.val_last]; exact Nat.le_of_lt_succ s.isLt
  rw [fgmresRectH_apply_of_le A b x₀ P hle]; rfl

/-- Trailing subdiagonal entry `(Fin.last (m + 1), Fin.last m)` of `fgmresRectH ... (m + 1)`. -/
@[simp, grind =] theorem fgmresRectH_last_last (m : ℕ) :
    fgmresRectH A b x₀ P (m + 1) (Fin.last (m + 1)) (Fin.last m) =
      (fgmresSubdiag A b x₀ P m : ℂ) := fgmresRectH_apply_subdiag A b x₀ P (by simp)

/-- Prefix restriction of `fgmresRectH` to `k ≤ m`. -/
theorem submatrix_fgmresRectH {k m : ℕ} (hkm : k ≤ m) :
    (fgmresRectH A b x₀ P m).submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm) =
      fgmresRectH A b x₀ P k := by ext s c; simp [Matrix.submatrix_apply, fgmresRectH_apply]

/-- Square upper-Hessenberg block $H_m \in M_{m \times m}(\mathbb{C})$, the top $m \times m$
submatrix of $\underline{H_m}$. -/
noncomputable def fgmresH (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := (fgmresRectH A b x₀ P m).topSquare

/-- Definitional expansion of `fgmresH`. -/
theorem fgmresH_def (m : ℕ) : fgmresH A b x₀ P m = (fgmresRectH A b x₀ P m).topSquare := by rfl

/-- Entrywise expansion of `fgmresH` via `fgmresRectH`. -/
@[simp, grind =] theorem fgmresH_apply (m : ℕ) (s c : Fin m) :
    fgmresH A b x₀ P m s c = fgmresRectH A b x₀ P m s.castSucc c := Matrix.topSquare_apply _ s c

/-- Upper-triangular entries `(s ≤ c)` of `fgmresH` equal `fgmresColCoeff`. -/
theorem fgmresH_apply_of_le {m : ℕ} {s c : Fin m} (h : (s : ℕ) ≤ (c : ℕ)) :
    fgmresH A b x₀ P m s c = fgmresColCoeff A b x₀ P c ⟨s, Nat.lt_succ_of_le h⟩ := by
  rw [fgmresH_apply, fgmresRectH_apply_of_le A b x₀ P h]; rfl

/-- Subdiagonal entries `(s = c + 1)` of `fgmresH` equal `fgmresSubdiag`. -/
theorem fgmresH_apply_subdiag {m : ℕ} {s c : Fin m} (h : (s : ℕ) = (c : ℕ) + 1) :
    fgmresH A b x₀ P m s c = (fgmresSubdiag A b x₀ P c : ℂ) := by
  rw [fgmresH_apply, fgmresRectH_apply_subdiag A b x₀ P h]

/-- Strictly subdiagonal entries `(c + 1 < s)` of `fgmresH` vanish. -/
theorem fgmresH_apply_of_gt_succ {m : ℕ} {s c : Fin m} (h : (c : ℕ) + 1 < (s : ℕ)) :
    fgmresH A b x₀ P m s c = 0 := by
  rw [fgmresH_apply, fgmresRectH_apply_of_gt_succ A b x₀ P h]

/-- At `m = 0`, `fgmresH` is the empty `0 × 0` matrix `0`. -/
@[simp, grind =] theorem fgmresH_zero : fgmresH A b x₀ P 0 = 0 := by ext s c; exact s.elim0

/-- Leading `m × m` block invariance of `fgmresH`. -/
theorem fgmresH_castSucc_castSucc (m : ℕ) (s c : Fin m) :
    fgmresH A b x₀ P (m + 1) s.castSucc c.castSucc = fgmresH A b x₀ P m s c := by simp

/-- Bottom-left row entries of `fgmresH ... (m + 1)`. -/
theorem fgmresH_last_castSucc (m : ℕ) (c : Fin m) :
    fgmresH A b x₀ P (m + 1) (Fin.last m) c.castSucc =
      if (c : ℕ) + 1 = m then (fgmresSubdiag A b x₀ P (m - 1) : ℂ) else 0 := by
  rw [fgmresH_apply]
  split_ifs with h
  · rw [fgmresRectH_apply_subdiag A b x₀ P (by simp [h]), Fin.val_castSucc,
      show (c : ℕ) = m - 1 by omega]
  · exact fgmresRectH_apply_of_gt_succ A b x₀ P (by simp; omega)

/-- Final column of `fgmresH ... (m + 1)`. -/
theorem fgmresH_castSucc_last (m : ℕ) (s : Fin (m + 1)) :
    fgmresH A b x₀ P (m + 1) s (Fin.last m) = fgmresColCoeff A b x₀ P m s := by
  rw [fgmresH_apply, fgmresRectH_castSucc_last]

/-- Prefix restriction of `fgmresH` to `k ≤ m`. -/
theorem submatrix_fgmresH {k m : ℕ} (hkm : k ≤ m) :
    (fgmresH A b x₀ P m).submatrix (Fin.castLE hkm) (Fin.castLE hkm) = fgmresH A b x₀ P k := by
  ext s c; simp only [Matrix.submatrix_apply, fgmresH_apply]
  have hrect := congr_fun (congr_fun (submatrix_fgmresRectH A b x₀ P hkm) s.castSucc) c
  simpa [Matrix.submatrix_apply] using hrect

/-- The `m`-th constructive FGMRES iterate $x_m^{\mathrm{FG}} = x_0 + Z_m y_{\star}$. -/
noncomputable def fgmresIter (m : ℕ) : EuclideanSpace ℂ (Fin N) :=
  Matrix.fgmresUpdate x₀ (fgmresZ A b x₀ P m) (fgmresRectH A b x₀ P m)
    (‖b - A.toEuclideanLin x₀‖ : ℂ)

/-- Definitional expansion of `fgmresIter`. -/
theorem fgmresIter_def (m : ℕ) :
    fgmresIter A b x₀ P m = Matrix.fgmresUpdate x₀ (fgmresZ A b x₀ P m)
      (fgmresRectH A b x₀ P m) (‖b - A.toEuclideanLin x₀‖ : ℂ) := by rfl

/-- At `m = 0`, `fgmresIter` equals the initial guess `x₀`. -/
@[simp, grind =] theorem fgmresIter_zero : fgmresIter A b x₀ P 0 = x₀ := by
  rw [fgmresIter_def, fgmresZ_zero, Matrix.fgmresUpdate_zero_basis]

/-- The `m`-th constructive FGMRES residual $r_m^{\mathrm{FG}} = b - A x_m^{\mathrm{FG}}$. -/
noncomputable def fgmresResidual (m : ℕ) : EuclideanSpace ℂ (Fin N) :=
  b - A.toEuclideanLin (fgmresIter A b x₀ P m)

/-- Definitional expansion of `fgmresResidual`. -/
theorem fgmresResidual_def (m : ℕ) :
    fgmresResidual A b x₀ P m = b - A.toEuclideanLin (fgmresIter A b x₀ P m) := by rfl

/-- At `m = 0`, `fgmresResidual` equals the initial residual `b - A x₀`. -/
@[simp, grind =] theorem fgmresResidual_zero :
    fgmresResidual A b x₀ P 0 = b - A.toEuclideanLin x₀ := by
  rw [fgmresResidual_def, fgmresIter_zero]

/-- Bridge between `fgmresResidual` and `Matrix.linearResidual`. -/
theorem linearResidual_fgmresIter (m : ℕ) :
    A.linearResidual b (fgmresIter A b x₀ P m) = fgmresResidual A b x₀ P m := by
  rw [Matrix.linearResidual_def, fgmresResidual_def]

/-- The `m`-th FFOM coefficient vector $y_m^{\mathrm{FF}} = H_m^{-1} (\|r_0\| e_0)$. -/
noncomputable def ffomCoeff (m : ℕ) : EuclideanSpace ℂ (Fin m) :=
  (fgmresH A b x₀ P m)⁻¹.toEuclideanLin
    (WithLp.toLp 2 fun i : Fin m ↦ if (i : ℕ) = 0 then (‖b - A.toEuclideanLin x₀‖ : ℂ) else 0)

/-- Definitional expansion of `ffomCoeff`. -/
theorem ffomCoeff_def (m : ℕ) :
    ffomCoeff A b x₀ P m = (fgmresH A b x₀ P m)⁻¹.toEuclideanLin (WithLp.toLp 2 fun i : Fin m ↦
      if (i : ℕ) = 0 then (‖b - A.toEuclideanLin x₀‖ : ℂ) else 0) := by rfl

/-- At `m = 0`, `ffomCoeff` is `0`. -/
@[simp, grind =] theorem ffomCoeff_zero : ffomCoeff A b x₀ P 0 = 0 := Subsingleton.elim _ _

/-- The `m`-th constructive FFOM iterate $x_m^{\mathrm{FF}} = x_0 + Z_m y_m^{\mathrm{FF}}$. -/
noncomputable def ffomIter (m : ℕ) : EuclideanSpace ℂ (Fin N) :=
  x₀ + (fgmresZ A b x₀ P m).toEuclideanLin (ffomCoeff A b x₀ P m)

/-- Definitional expansion of `ffomIter`. -/
theorem ffomIter_def (m : ℕ) :
    ffomIter A b x₀ P m = x₀ + (fgmresZ A b x₀ P m).toEuclideanLin (ffomCoeff A b x₀ P m) := by rfl

/-- At `m = 0`, `ffomIter` equals the initial guess `x₀`. -/
@[simp, grind =] theorem ffomIter_zero : ffomIter A b x₀ P 0 = x₀ := by
  rw [ffomIter_def, ffomCoeff_zero, map_zero, add_zero]

/-- The `m`-th constructive FFOM residual $r_m^{\mathrm{FF}} = b - A x_m^{\mathrm{FF}}$. -/
noncomputable def ffomResidual (m : ℕ) : EuclideanSpace ℂ (Fin N) :=
  b - A.toEuclideanLin (ffomIter A b x₀ P m)

/-- Definitional expansion of `ffomResidual`. -/
theorem ffomResidual_def (m : ℕ) :
    ffomResidual A b x₀ P m = b - A.toEuclideanLin (ffomIter A b x₀ P m) := by rfl

/-- At `m = 0`, `ffomResidual` equals the initial residual `b - A x₀`. -/
@[simp, grind =] theorem ffomResidual_zero :
    ffomResidual A b x₀ P 0 = b - A.toEuclideanLin x₀ := by rw [ffomResidual_def, ffomIter_zero]

/-- Bridge between `ffomResidual` and `Matrix.linearResidual`. -/
theorem linearResidual_ffomIter (m : ℕ) :
    A.linearResidual b (ffomIter A b x₀ P m) = ffomResidual A b x₀ P m := by
  rw [Matrix.linearResidual_def, ffomResidual_def]

/-- Inner preconditioner residual $r_{j+1}^{\mathrm{P}} = v_j - A z_j$ at 0-based step $j$. -/
noncomputable def precondResidual (j : ℕ) : EuclideanSpace ℂ (Fin N) :=
  fgmresVVec A b x₀ P j - A.toEuclideanLin (fgmresZVec A b x₀ P j)

/-- Definitional expansion of `precondResidual`. -/
theorem precondResidual_def (j : ℕ) :
    precondResidual A b x₀ P j =
      fgmresVVec A b x₀ P j - A.toEuclideanLin (fgmresZVec A b x₀ P j) := by rfl

/-- For the zero matrix, `precondResidual` reduces to `fgmresVVec`. -/
@[simp, grind =] theorem precondResidual_zero_matrix (j : ℕ) :
    precondResidual (0 : Matrix (Fin N) (Fin N) ℂ) b x₀ P j =
      fgmresVVec (0 : Matrix (Fin N) (Fin N) ℂ) b x₀ P j := by
  rw [precondResidual_def, map_zero, LinearMap.zero_apply, sub_zero]

end ProcessDefs

/-! ### 2. Unconditional Properties and Flexible Arnoldi Realization -/

section Unconditional

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
  (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (M₁ : Matrix (Fin p) (Fin q) ℂ) (M₂ : Matrix (Fin q) (Fin r) ℂ)
    (x : EuclideanSpace ℂ (Fin r)) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M₁ M₂).symm

private lemma toEuclideanLin_one_apply {p : ℕ} (x : EuclideanSpace ℂ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℂ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)

private lemma fgmresV_toEuclideanLin_single (m : ℕ) (r : Fin (m + 1)) :
    (fgmresV A b x₀ P m).toEuclideanLin (EuclideanSpace.single r 1) = fgmresVVec A b x₀ P r := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma fgmresZ_toEuclideanLin_single (m : ℕ) (j : Fin m) :
    (fgmresZ A b x₀ P m).toEuclideanLin (EuclideanSpace.single j 1) = fgmresZVec A b x₀ P j := by
  apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma fgmresZ_toEuclideanLin_eq_sum (m : ℕ) (y : EuclideanSpace ℂ (Fin m)) :
    (fgmresZ A b x₀ P m).toEuclideanLin y =
      ∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j := by
  apply WithLp.ofLp_injective 2; ext i
  have hsum : (∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j).ofLp i =
      ∑ j : Fin m, y.ofLp j * (fgmresZVec A b x₀ P j).ofLp i := by
    change (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
      (∑ j : Fin m, y.ofLp j • fgmresZVec A b x₀ P j)) i = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, fgmresZ_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma fgmresV_toEuclideanLin_eq_sum (m : ℕ) (u : EuclideanSpace ℂ (Fin (m + 1))) :
    (fgmresV A b x₀ P m).toEuclideanLin u =
      ∑ r : Fin (m + 1), u.ofLp r • fgmresVVec A b x₀ P r := by
  apply WithLp.ofLp_injective 2; ext i
  have hsum : (∑ r : Fin (m + 1), u.ofLp r • fgmresVVec A b x₀ P r).ofLp i =
      ∑ r : Fin (m + 1), u.ofLp r * (fgmresVVec A b x₀ P r).ofLp i := by
    change (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
      (∑ r : Fin (m + 1), u.ofLp r • fgmresVVec A b x₀ P r)) i = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, fgmresV_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma fgmresZ_toEuclideanLin_pad {k m : ℕ} (hkm : k ≤ m)
    (yk : EuclideanSpace ℂ (Fin k)) :
    let y_pad : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 fun j : Fin m ↦ if hj : (j : ℕ) < k then yk.ofLp ⟨j.1, hj⟩ else 0
    (fgmresZ A b x₀ P m).toEuclideanLin y_pad = (fgmresZ A b x₀ P k).toEuclideanLin yk := by
  intro y_pad
  apply WithLp.ofLp_injective 2; ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, fgmresZ_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hkm)
    (fun a _ b' _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
    (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
  · have hnot : ¬ (j : ℕ) < k := fun hlt ↦ hj ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [y_pad, hnot]
  · simp [y_pad, j.isLt]

/-- For every `m : ℕ`, `fgmresRectH A b x₀ P m` is rectangular upper Hessenberg. -/
theorem fgmresRectH_isRectUpperHessenberg (m : ℕ) :
    (fgmresRectH A b x₀ P m).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro s c hsc; exact fgmresRectH_apply_of_gt_succ A b x₀ P hsc

/-- For every `m : ℕ`, `fgmresH A b x₀ P m` is upper Hessenberg. -/
theorem fgmresH_isUpperHessenberg (m : ℕ) :
    (fgmresH A b x₀ P m).IsUpperHessenberg :=
  (fgmresRectH_isRectUpperHessenberg A b x₀ P m).topSquare_isUpperHessenberg

private lemma subdiag_smul_fgmresVVec_succ (j : ℕ) :
    (fgmresSubdiag A b x₀ P j : ℂ) • fgmresVVec A b x₀ P (j + 1) = fgmresRes A b x₀ P j := by
  rw [fgmresVVec_succ]
  rcases eq_or_ne (fgmresRes A b x₀ P j) 0 with h0 | hne
  · simp [h0, fgmresSubdiag_def]
  · exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)) _

/-- Unconditional vector-form FGMRES step relation:
$A z_j = \sum_{s=0}^j h_{s, j} v_s + h_{j+1, j} v_{j+1}$. -/
theorem toEuclideanLin_fgmresZVec_eq (j : ℕ) :
    A.toEuclideanLin (fgmresZVec A b x₀ P j) =
      (∑ s : Fin (j + 1), fgmresColCoeff A b x₀ P j s • fgmresVVec A b x₀ P s) +
        (fgmresSubdiag A b x₀ P j : ℂ) • fgmresVVec A b x₀ P (j + 1) := by
  rw [subdiag_smul_fgmresVVec_succ, fgmresColCoeff_def, fgmresRes_def,
    ← InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes]

/-- Unconditional matrix-form flexible Arnoldi equation:
$A Z_m = V_{m+1} \underline{H_m}$ for every $m \in \mathbb{N}$. -/
theorem mul_fgmresZ_eq (m : ℕ) :
    A * fgmresZ A b x₀ P m = fgmresV A b x₀ P m * fgmresRectH A b x₀ P m := by
  ext i c
  have hcol : (A * fgmresZ A b x₀ P m) i c = (A.toEuclideanLin (fgmresZVec A b x₀ P c)).ofLp i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply]
  have hsum_ofLp : (∑ s : Fin ((c : ℕ) + 1),
      fgmresColCoeff A b x₀ P c s • fgmresVVec A b x₀ P s).ofLp i =
      ∑ s : Fin ((c : ℕ) + 1), fgmresColCoeff A b x₀ P c s * (fgmresVVec A b x₀ P s).ofLp i := by
    change (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)
      (∑ s : Fin ((c : ℕ) + 1), fgmresColCoeff A b x₀ P c s • fgmresVVec A b x₀ P s)) i = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hcol, toEuclideanLin_fgmresZVec_eq]
  simp only [PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  let f : Fin (m + 1) → ℂ := fun s ↦ fgmresV A b x₀ P m i s * fgmresRectH A b x₀ P m s c
  have hsplit : ∑ s : Fin (m + 1), f s =
      (∑ s : Fin ((c : ℕ) + 1), f ⟨s.1, by omega⟩) + f ⟨(c : ℕ) + 1, by omega⟩ := by
    have hinj : (∑ s : Fin ((c : ℕ) + 2), f ⟨s.1, by omega⟩) = ∑ s : Fin (m + 1), f s := by
      refine Finset.sum_of_injOn (fun s : Fin ((c : ℕ) + 2) ↦ (⟨s.1, by omega⟩ : Fin (m + 1)))
        (fun a _ b' _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
        (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
      have hgt : (c : ℕ) + 1 < (l : ℕ) := by
        by_contra hnot; push Not at hnot; exact hl ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [f, fgmresRectH_apply_of_gt_succ A b x₀ P hgt]
    rw [← hinj, Fin.sum_univ_castSucc]; rfl
  rw [hsplit]; congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hle : (⟨s.1, by omega⟩ : Fin (m + 1)).val ≤ (c : ℕ) := Nat.lt_succ_iff.mp s.isLt
    simp only [f, fgmresV_apply, fgmresRectH_apply_of_le A b x₀ P hle]; rw [mul_comm]
  · have hsub := fgmresRectH_apply_subdiag A b x₀ P (s := ⟨(c : ℕ) + 1, by omega⟩) (c := c) rfl
    change _ = fgmresV A b x₀ P m i ⟨(c : ℕ) + 1, by omega⟩ * fgmresRectH A b x₀ P m ⟨_, _⟩ c
    rw [hsub, fgmresV_apply, mul_comm]

private lemma inner_mgsFinalRes_eq_zero_of_pairwise_orthogonal_of_norm_eq_zero_or_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : ℕ} {q : Fin j → E}
    (hpair : Pairwise fun a b' ↦ inner ℂ (q a) (q b') = 0)
    (hnorm : ∀ a : Fin j, ‖q a‖ = 0 ∨ ‖q a‖ = 1) (w : E) (a : Fin j) :
    inner ℂ (q a) (InnerProductSpace.mgsFinalRes ℂ q w) = 0 := by
  rw [InnerProductSpace.mgsFinalRes_eq_sub_sum, inner_sub_right, inner_sum]
  rcases hnorm a with ha0 | ha1
  · simp [norm_eq_zero.mp ha0]
  · have hsum : ∑ i : Fin j, inner ℂ (q a) (InnerProductSpace.mgsCoeff ℂ q w i • q i) =
        inner ℂ (q a) w := by
      rw [Finset.sum_eq_single a]
      · rw [inner_smul_right, InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair w a,
          inner_self_eq_norm_sq_to_K, ha1]; simp
      · intro i _ hia; rw [inner_smul_right, hpair hia.symm, mul_zero]
      · intro ha_mem; exact absurd (Finset.mem_univ a) ha_mem
    rw [hsum, sub_self]

/-- Unconditionally, every constructive MGS FGMRES basis vector has norm `0` or `1`. -/
theorem norm_fgmresVVec_eq_zero_or_one :
    ∀ j : ℕ, ‖fgmresVVec A b x₀ P j‖ = 0 ∨ ‖fgmresVVec A b x₀ P j‖ = 1
  | 0 => by
    rw [fgmresVVec_zero]
    rcases eq_or_ne (b - A.toEuclideanLin x₀) 0 with h0 | hne
    · left; simp [h0]
    · right; exact norm_smul_inv_norm hne
  | j + 1 => by
    rw [fgmresVVec_succ, fgmresSubdiag_def]
    rcases eq_or_ne (fgmresRes A b x₀ P j) 0 with h0 | hne
    · left; simp [h0]
    · right; exact norm_smul_inv_norm hne

/-- Unconditionally, the constructive MGS FGMRES basis sequence `(fgmresVVec A b x₀ P j)` is
pairwise orthogonal. -/
theorem fgmresVVec_pairwise_orthogonal :
    Pairwise fun i j : ℕ ↦ inner ℂ (fgmresVVec A b x₀ P i) (fgmresVVec A b x₀ P j) = 0 := by
  suffices hlt : ∀ j i : ℕ, i < j → inner ℂ (fgmresVVec A b x₀ P i) (fgmresVVec A b x₀ P j) = 0 by
    intro i j hij; rcases lt_trichotomy i j with h | rfl | h
    · exact hlt j i h
    · exact absurd rfl hij
    · rw [← inner_conj_symm, hlt i j h, map_zero]
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => intro i hi; omega
    | succ k =>
      intro i hi
      have hpair : Pairwise fun a b' : Fin (k + 1) ↦
          inner ℂ (fgmresVVec A b x₀ P a) (fgmresVVec A b x₀ P b') = 0 := by
        intro a b' hab; rcases lt_trichotomy (a : ℕ) (b' : ℕ) with h | h | h
        · exact ih b'.1 b'.isLt a.1 h
        · exact absurd (Fin.ext h) hab
        · rw [← inner_conj_symm, ih a.1 a.isLt b'.1 h, map_zero]
      rw [fgmresVVec_succ, inner_smul_right, fgmresRes_def]
      have horth := inner_mgsFinalRes_eq_zero_of_pairwise_orthogonal_of_norm_eq_zero_or_one
        hpair (fun s ↦ norm_fgmresVVec_eq_zero_or_one A b x₀ P s)
        (A.toEuclideanLin (fgmresZVec A b x₀ P k)) ⟨i, hi⟩
      rw [horth, mul_zero]

private lemma fgmresColCoeff_eq_inner (c : ℕ) (s : Fin (c + 1)) :
    fgmresColCoeff A b x₀ P c s =
      inner ℂ (fgmresVVec A b x₀ P s) (A.toEuclideanLin (fgmresZVec A b x₀ P c)) := by
  have hpair : Pairwise fun a b' : Fin (c + 1) ↦
      inner ℂ (fgmresVVec A b x₀ P a) (fgmresVVec A b x₀ P b') = 0 := fun a b' hab ↦
    fgmresVVec_pairwise_orthogonal A b x₀ P (Fin.val_ne_of_ne hab)
  rw [fgmresColCoeff_apply, InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair]

/-- Under non-breakdown ($r_0 \ne 0$ and $h_{r+1, r} \ne 0$ for all $r < j$), $\|v_j\| = 1$. -/
theorem norm_fgmresVVec_eq_one_of (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) {j : ℕ}
    (hsub : ∀ r < j, fgmresSubdiag A b x₀ P r ≠ 0) :
    ‖fgmresVVec A b x₀ P j‖ = 1 := by
  cases j with
  | zero => rw [fgmresVVec_zero]; exact norm_smul_inv_norm hr₀
  | succ r =>
    rw [fgmresVVec_succ, fgmresSubdiag_def]
    exact norm_smul_inv_norm
      (mt (fgmresSubdiag_eq_zero_iff A b x₀ P).mpr (hsub r (Nat.lt_succ_self r)))

private lemma isUnitaryCols_fgmresV_of (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) {m : ℕ}
    (hsub : ∀ r < m, fgmresSubdiag A b x₀ P r ≠ 0) :
    (fgmresV A b x₀ P m).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]; ext r s
  have hcol : ((fgmresV A b x₀ P m)ᴴ * fgmresV A b x₀ P m) r s =
      inner ℂ (fgmresVVec A b x₀ P r) (fgmresVVec A b x₀ P s) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.conjTranspose_apply, fgmresV_apply, RCLike.inner_apply, mul_comm]
  rw [hcol]; rcases eq_or_ne r s with rfl | hrs
  · rw [inner_self_eq_norm_sq_to_K, norm_fgmresVVec_eq_one_of A b x₀ P hr₀
      (fun k hk ↦ hsub k (lt_of_lt_of_le hk (Nat.lt_succ_iff.mp r.isLt)))]; simp
  · rw [fgmresVVec_pairwise_orthogonal A b x₀ P (Fin.val_ne_of_ne hrs), Matrix.one_apply_ne hrs]

/-- Under non-breakdown ($r_0 \ne 0$ and $h_{r+1, r} \ne 0$ for all $r < m$), the constructive MGS
matrices $(Z_m, V_{m+1}, \underline{H_m})$ form a `Matrix.IsFlexibleArnoldi` decomposition. -/
theorem isFlexibleArnoldi_fgmres (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) {m : ℕ}
    (hsub : ∀ r < m, fgmresSubdiag A b x₀ P r ≠ 0) :
    A.IsFlexibleArnoldi (fgmresZ A b x₀ P m) (fgmresV A b x₀ P m) (fgmresRectH A b x₀ P m) :=
  Matrix.isFlexibleArnoldi_iff.mpr ⟨isUnitaryCols_fgmresV_of A b x₀ P hr₀ hsub,
    fgmresRectH_isRectUpperHessenberg A b x₀ P m, mul_fgmresZ_eq A b x₀ P m⟩

private lemma sub_toEuclideanLin_eq_norm_smul_fgmresVVec_zero :
    b - A.toEuclideanLin x₀ = (‖b - A.toEuclideanLin x₀‖ : ℂ) • fgmresVVec A b x₀ P 0 := by
  rcases eq_or_ne (b - A.toEuclideanLin x₀) 0 with h0 | hne
  · simp [h0]
  · rw [fgmresVVec_zero, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))]

private lemma sub_toEuclideanLin_add_fgmresZ_eq (m : ℕ) (y : EuclideanSpace ℂ (Fin m)) :
    b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y) =
      (fgmresV A b x₀ P m).toEuclideanLin
        ((‖b - A.toEuclideanLin x₀‖ : ℂ) • EuclideanSpace.single 0 1 -
          (fgmresRectH A b x₀ P m).toEuclideanLin y) := by
  have hr₀ : b - A.toEuclideanLin x₀ = (fgmresV A b x₀ P m).toEuclideanLin
      ((‖b - A.toEuclideanLin x₀‖ : ℂ) • EuclideanSpace.single 0 1) := by
    rw [map_smul, fgmresV_toEuclideanLin_single]
    exact sub_toEuclideanLin_eq_norm_smul_fgmresVVec_zero A b x₀ P
  have hAZ : A.toEuclideanLin ((fgmresZ A b x₀ P m).toEuclideanLin y) =
      (fgmresV A b x₀ P m).toEuclideanLin ((fgmresRectH A b x₀ P m).toEuclideanLin y) := by
    rw [← toEuclideanLin_mul_apply, mul_fgmresZ_eq, toEuclideanLin_mul_apply]
  rw [map_add, sub_add_eq_sub_sub, hAZ]
  conv_lhs => enter [1]; rw [hr₀]
  rw [map_sub]

private lemma norm_sum_sq_eq_sum_norm_sq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → inner ℂ (f a) (f b) = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : inner ℂ (f a) (∑ i ∈ s, f i) = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hf a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) horth
    have ih' := ih fun x hx y hy hxy ↦
      hf x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    simp only [sq] at ih' ⊢; rw [hpyth, ih']

/-- Unconditional residual norm identity: for every `m` and `y` (even across breakdown),
$\|b - A (x_0 + Z_m y)\| = \|\beta e_0 - \underline{H_m} y\|$. -/
theorem norm_sub_fgmresZ_eq (m : ℕ) (y : EuclideanSpace ℂ (Fin m)) :
    ‖b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y)‖ =
      ‖(‖b - A.toEuclideanLin x₀‖ : ℂ) • EuclideanSpace.single 0 1 -
        (fgmresRectH A b x₀ P m).toEuclideanLin y‖ := by
  rw [sub_toEuclideanLin_add_fgmresZ_eq]
  set u : EuclideanSpace ℂ (Fin (m + 1)) := (‖b - A.toEuclideanLin x₀‖ : ℂ) •
    EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P m).toEuclideanLin y
  rw [fgmresV_toEuclideanLin_eq_sum]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have horth : ∀ a ∈ (Finset.univ : Finset (Fin (m + 1))),
      ∀ c ∈ (Finset.univ : Finset (Fin (m + 1))), a ≠ c →
        inner ℂ (u.ofLp a • fgmresVVec A b x₀ P a) (u.ofLp c • fgmresVVec A b x₀ P c) = 0 := by
    intro a _ c _ hac; rw [inner_smul_left, inner_smul_right,
      fgmresVVec_pairwise_orthogonal A b x₀ P (Fin.val_ne_of_ne hac), mul_zero, mul_zero]
  rw [norm_sum_sq_eq_sum_norm_sq Finset.univ _ horth, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [norm_smul, mul_pow]
  rcases norm_fgmresVVec_eq_zero_or_one A b x₀ P s with hs0 | hs1
  · have hvs0 : fgmresVVec A b x₀ P s = 0 := norm_eq_zero.mp hs0
    have hus0 : u.ofLp s = 0 := by
      have hcol : ∀ c : Fin m, fgmresRectH A b x₀ P m s c = 0 := by
        intro c; cases s using Fin.cases with
        | zero =>
          rw [fgmresRectH_apply_of_le A b x₀ P (Nat.zero_le _), fgmresColCoeff_eq_inner]
          simpa using congrArg (fun v ↦ inner ℂ v _) hvs0 |>.trans (inner_zero_left _)
        | succ r =>
          rcases lt_trichotomy (c : ℕ) (r : ℕ) with hlt | heq | hgt
          · exact fgmresRectH_apply_of_gt_succ A b x₀ P (by simp; omega)
          · have hsub0 : fgmresSubdiag A b x₀ P c = 0 := by
              rw [fgmresSubdiag_eq_zero_iff]; by_contra hne
              have hnorm1 : ‖fgmresVVec A b x₀ P ((c : ℕ) + 1)‖ = 1 := by
                rw [fgmresVVec_succ, fgmresSubdiag_def]; exact norm_smul_inv_norm hne
              have heq_s : (c : ℕ) + 1 = (r.succ : ℕ) := by simp [heq]
              rw [heq_s, hvs0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
            rw [fgmresRectH_apply_subdiag A b x₀ P (by simp [heq]), hsub0, Complex.ofReal_zero]
          · have hle : (r.succ : ℕ) ≤ (c : ℕ) := by simp; omega
            rw [fgmresRectH_apply_of_le A b x₀ P hle, fgmresColCoeff_eq_inner]
            simpa [Fin.val_succ] using
              (congrArg (fun v ↦ inner ℂ v _) hvs0).trans (inner_zero_left _)
      have hsingle0 : ((‖b - A.toEuclideanLin x₀‖ : ℂ) •
          EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp s = 0 := by
        cases s using Fin.cases with
        | zero =>
          have hr₀ : b - A.toEuclideanLin x₀ = 0 := by
            by_contra hne
            have hnorm1 := norm_fgmresVVec_eq_one_of A b x₀ P hne (j := 0) (fun _ h ↦ by omega)
            rw [show (0 : ℕ) = ((0 : Fin (m + 1)) : ℕ) from rfl, hvs0, norm_zero] at hnorm1
            exact zero_ne_one hnorm1
          simp [hr₀]
        | succ r => simp [EuclideanSpace.single]
      rw [show u.ofLp s = ((‖b - A.toEuclideanLin x₀‖ : ℂ) •
          EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp s -
          ((fgmresRectH A b x₀ P m).toEuclideanLin y).ofLp s from rfl, hsingle0, zero_sub,
        neg_eq_zero]
      change ∑ c : Fin m, fgmresRectH A b x₀ P m s c * y.ofLp c = 0
      exact Finset.sum_eq_zero fun c _ ↦ by rw [hcol c, zero_mul]
    simp [hus0, hs0]
  · rw [hs1, one_pow, mul_one]

/-- Unconditional `IsLeast` optimality of `fgmresResidual`: `‖fgmresResidual A b x₀ P m‖`
attains the global minimum of `‖b - A (x₀ + Z_m y)‖` over all `y : EuclideanSpace ℂ (Fin m)`. -/
theorem isLeast_norm_sub_fgmresZ (m : ℕ) :
    IsLeast (Set.range fun y : EuclideanSpace ℂ (Fin m) ↦
        ‖b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y)‖)
      ‖fgmresResidual A b x₀ P m‖ := by
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  refine ⟨⟨Matrix.fgmresCoeff (fgmresRectH A b x₀ P m) β, ?_⟩, ?_⟩
  · rw [fgmresResidual_def, fgmresIter_def, Matrix.fgmresUpdate_def]
  · rintro _ ⟨y, rfl⟩; dsimp only
    rw [fgmresResidual_def, fgmresIter_def, Matrix.fgmresUpdate_def,
      norm_sub_fgmresZ_eq, norm_sub_fgmresZ_eq]
    have hls := Matrix.isLeastSquaresSol_fgmresCoeff (fgmresRectH A b x₀ P m) β
    rw [Matrix.isLeastSquaresSol_iff] at hls; simpa only [norm_sub_rev] using hls y

/-- Unconditional minimal-residual inequality: `‖fgmresResidual A b x₀ P m‖ ≤
‖b - A (x₀ + Z_m y)‖` for every `y : EuclideanSpace ℂ (Fin m)`. -/
theorem norm_fgmresResidual_le_sub (m : ℕ) (y : EuclideanSpace ℂ (Fin m)) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y)‖ :=
  (isLeast_norm_sub_fgmresZ A b x₀ P m).2 ⟨y, rfl⟩

/-- Unconditional monotonicity of FGMRES residual norms: if `k ≤ m`, then
`‖fgmresResidual A b x₀ P m‖ ≤ ‖fgmresResidual A b x₀ P k‖`. -/
theorem norm_fgmresResidual_antitone {k m : ℕ} (hkm : k ≤ m) :
    ‖fgmresResidual A b x₀ P m‖ ≤ ‖fgmresResidual A b x₀ P k‖ := by
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  let yk := Matrix.fgmresCoeff (fgmresRectH A b x₀ P k) β
  let y_pad : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 fun j : Fin m ↦ if hj : (j : ℕ) < k then yk.ofLp ⟨j.1, hj⟩ else 0
  have hle := norm_fgmresResidual_le_sub A b x₀ P m y_pad
  rwa [fgmresZ_toEuclideanLin_pad A b x₀ P hkm yk, ← Matrix.fgmresUpdate_def, ← fgmresIter_def,
    ← fgmresResidual_def] at hle

/-- If the FGMRES residual vanishes at step `k ≤ m`, then it vanishes at step `m`. -/
theorem fgmresResidual_eq_zero_of_le {k m : ℕ} (hkm : k ≤ m)
    (hk : fgmresResidual A b x₀ P k = 0) : fgmresResidual A b x₀ P m = 0 := by
  have hle := norm_fgmresResidual_antitone A b x₀ P hkm
  rw [hk, norm_zero] at hle; exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Step-matching lemma: if sequences `v`, `z`, `c` match the initialization and MGS recurrence on
steps `j < m`, then `fgmresVVec`, `fgmresZVec`, and `fgmresSubdiag` agree with `v`, `z`, and `c`
up to step `m`. -/
theorem fgmresVVec_eq_of_step {m : ℕ} (v z : ℕ → EuclideanSpace ℂ (Fin N)) (c : ℕ → ℝ)
    (hv0 : v 0 = (‖b - A.toEuclideanLin x₀‖ : ℂ)⁻¹ • (b - A.toEuclideanLin x₀))
    (hz : ∀ j < m, P j (v j) = z j) (hc : ∀ j < m, 0 < c j) (hv_norm : ∀ j < m, ‖v (j + 1)‖ = 1)
    (hres : ∀ j < m, InnerProductSpace.mgsFinalRes ℂ
      (fun s : Fin (j + 1) ↦ v s) (A.toEuclideanLin (z j)) = (c j : ℂ) • v (j + 1)) :
    (∀ j ≤ m, fgmresVVec A b x₀ P j = v j) ∧
      ∀ j < m, fgmresZVec A b x₀ P j = z j ∧ fgmresSubdiag A b x₀ P j = c j := by
  have hV : ∀ j ≤ m, fgmresVVec A b x₀ P j = v j := by
    intro j hj; induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => rw [fgmresVVec_zero, hv0]
      | succ k =>
        have hk_lt : k < m := hj
        have ih_all : (fun s : Fin (k + 1) ↦ fgmresVVec A b x₀ P s) = fun s : Fin (k + 1) ↦ v s :=
          funext fun s ↦ ih s.1 s.isLt ((Nat.lt_succ_iff.mp s.isLt).trans hk_lt.le)
        have hz_k : fgmresZVec A b x₀ P k = z k := by
          rw [fgmresZVec_def, ih k (Nat.lt_succ_self k) hk_lt.le, hz k hk_lt]
        have hres_k : fgmresRes A b x₀ P k = (c k : ℂ) • v (k + 1) := by
          rw [fgmresRes_def, ih_all, hz_k, hres k hk_lt]
        have hsub_k : fgmresSubdiag A b x₀ P k = c k := by
          rw [fgmresSubdiag_def, hres_k, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (hc k hk_lt).le, hv_norm k hk_lt, mul_one]
        rw [fgmresVVec_succ, hsub_k, hres_k,
          inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hc k hk_lt).ne')]
  refine ⟨hV, fun j hj ↦ ?_⟩
  have hz_j : fgmresZVec A b x₀ P j = z j := by rw [fgmresZVec_def, hV j hj.le, hz j hj]
  have ih_all : (fun s : Fin (j + 1) ↦ fgmresVVec A b x₀ P s) = fun s : Fin (j + 1) ↦ v s :=
    funext fun s ↦ hV s ((Nat.lt_succ_iff.mp s.isLt).trans hj.le)
  have hres_j : fgmresRes A b x₀ P j = (c j : ℂ) • v (j + 1) := by
    rw [fgmresRes_def, ih_all, hz_j, hres j hj]
  have hsub_j : fgmresSubdiag A b x₀ P j = c j := by
    rw [fgmresSubdiag_def, hres_j, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hc j hj).le, hv_norm j hj, mul_one]
  exact ⟨hz_j, hsub_j⟩

end Unconditional

/-! ### 3. Orthogonality, FGMRES–FFOM Bounds, and Brown-Type Equality -/

section ConvergenceIdentities

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
  (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))

/-- Unconditional orthogonality of the `m`-th FGMRES residual to every column of $A Z_m$:
$\langle A z_j, r_m^{\mathrm{FG}} \rangle = 0$ for all $j < m$. -/
theorem inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero (m : ℕ) (j : Fin m) :
    inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P j)) (fgmresResidual A b x₀ P m) = 0 := by
  let r := fgmresResidual A b x₀ P m
  let w := A.toEuclideanLin (fgmresZVec A b x₀ P j)
  rcases eq_or_ne w 0 with hw0 | hwne
  · change inner ℂ w r = 0; rw [hw0, inner_zero_left]
  · let ω₀ : ℂ := inner ℂ w r / ((‖w‖ ^ 2 : ℝ) : ℂ)
    let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
    let y_opt := Matrix.fgmresCoeff (fgmresRectH A b x₀ P m) β
    let y_pert := y_opt + ω₀ • EuclideanSpace.single j 1
    have hr_pert : b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y_pert) =
        r - ω₀ • w := by
      have h1 : fgmresIter A b x₀ P m = x₀ + (fgmresZ A b x₀ P m).toEuclideanLin y_opt := by
        rw [fgmresIter_def, Matrix.fgmresUpdate_def]
      dsimp only [y_pert]
      rw [map_add (fgmresZ A b x₀ P m).toEuclideanLin, map_smul (fgmresZ A b x₀ P m).toEuclideanLin,
        fgmresZ_toEuclideanLin_single, ← add_assoc, ← h1, map_add, map_smul, ← sub_sub]
      rfl
    have hle : ‖r‖ ≤ ‖r - ω₀ • w‖ := hr_pert ▸ norm_fgmresResidual_le_sub A b x₀ P m y_pert
    have hpyth := Matrix.norm_sub_smul_sq_eq_bicgstab r hwne (0 : ℂ)
    dsimp only at hpyth
    rw [zero_smul, sub_zero, zero_sub, norm_neg] at hpyth
    change ‖r‖ ^ 2 = ‖r - ω₀ • w‖ ^ 2 + ‖ω₀‖ ^ 2 * ‖w‖ ^ 2 at hpyth
    have hsq_le : ‖r‖ ^ 2 ≤ ‖r - ω₀ • w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hω_sq_zero : ‖ω₀‖ ^ 2 * ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ω₀‖, sq_nonneg ‖w‖]
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwne)
    have hω0 : ω₀ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hω_sq_zero).resolve_right hw_sq_ne))
    exact (div_eq_zero_iff.mp hω0).resolve_right (Complex.ofReal_ne_zero.mpr hw_sq_ne)

/-- Unconditional orthogonality of the `m`-th FGMRES residual to $\mathrm{span}(A Z_m)$. -/
theorem fgmresResidual_orthogonal_to_span_AZ (m : ℕ) :
    ∀ w ∈ Submodule.span ℂ
        (Set.range fun j : Fin m ↦ A.toEuclideanLin (fgmresZVec A b x₀ P j)),
      inner ℂ w (fgmresResidual A b x₀ P m) = 0 := by
  intro w hw
  refine Submodule.span_induction (fun _ hmem ↦ ?_) (inner_zero_left _)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rcases hmem with ⟨j, rfl⟩
  exact inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero A b x₀ P m j

private lemma fgmresResidual_eq_sub_toEuclideanLin (m : ℕ) :
    fgmresResidual A b x₀ P m = b - A.toEuclideanLin x₀ - A.toEuclideanLin
      ((fgmresZ A b x₀ P m).toEuclideanLin
        (Matrix.fgmresCoeff (fgmresRectH A b x₀ P m) (‖b - A.toEuclideanLin x₀‖ : ℂ))) := by
  rw [fgmresResidual_def, fgmresIter_def, Matrix.fgmresUpdate_def, map_add, sub_add_eq_sub_sub]

private lemma fgmresResidual_sub_mem_span_AZ {k m : ℕ} (hkm : k ≤ m) :
    fgmresResidual A b x₀ P k - fgmresResidual A b x₀ P m ∈
      Submodule.span ℂ (Set.range fun j : Fin m ↦ A.toEuclideanLin (fgmresZVec A b x₀ P j)) := by
  rw [fgmresResidual_eq_sub_toEuclideanLin A b x₀ P k,
    fgmresResidual_eq_sub_toEuclideanLin A b x₀ P m, sub_sub_sub_cancel_left,
    fgmresZ_toEuclideanLin_eq_sum, fgmresZ_toEuclideanLin_eq_sum, map_sum, map_sum]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    (Submodule.sum_mem _ fun j _ ↦ ?_)
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castLE hkm, rfl⟩)

/-- Successive FGMRES residual inner-product identity: for every $1 \le m$,
$\langle r_m^{\mathrm{FG}}, r_{m-1}^{\mathrm{FG}} \rangle = \|r_m^{\mathrm{FG}}\|^2$. -/
theorem inner_fgmresResidual_succ_eq_norm_sq {m : ℕ} (hm : 1 ≤ m) :
    inner ℂ (fgmresResidual A b x₀ P m) (fgmresResidual A b x₀ P (m - 1)) =
      (‖fgmresResidual A b x₀ P m‖ ^ 2 : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  have horth := fgmresResidual_orthogonal_to_span_AZ A b x₀ P (k + 1) _
    (fgmresResidual_sub_mem_span_AZ A b x₀ P (Nat.le_succ k))
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [← inner_conj_symm, horth, inner_self_eq_norm_sq_to_K]
  simp

/-- The `0 × 0` Hessenberg matrix `fgmresH A b x₀ P 0` is automatically a unit. -/
theorem isUnit_fgmresH_zero : IsUnit (fgmresH A b x₀ P 0) := isUnit_of_subsingleton _

/-- If $1 \le m$ and $H_m$ is invertible, then $b - A x_0 \ne 0$ and all prior subdiagonal norms
$h_{j+1, j}$ ($j < m - 1$) are nonzero. -/
theorem ne_zero_and_fgmresSubdiag_ne_zero_of_isUnit_fgmresH {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (fgmresH A b x₀ P m)) :
    b - A.toEuclideanLin x₀ ≠ 0 ∧ ∀ j < m - 1, fgmresSubdiag A b x₀ P j ≠ 0 := by
  have hrow_ne_zero : ∀ i : Fin m, ∃ c : Fin m, fgmresH A b x₀ P m i c ≠ 0 := by
    intro i; by_contra hzero; push Not at hzero
    have hdet : IsUnit (fgmresH A b x₀ P m).det :=
      (fgmresH A b x₀ P m).isUnit_iff_isUnit_det.mp hunit
    have hmul := congr_fun (congr_fun ((fgmresH A b x₀ P m).mul_nonsing_inv hdet) i) i
    simp only [Matrix.mul_apply, hzero, zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq]
      at hmul
    exact zero_ne_one hmul
  refine ⟨?_, ?_⟩
  · intro hr₀
    have hv0 : fgmresVVec A b x₀ P 0 = 0 := by rw [fgmresVVec_zero, hr₀, smul_zero]
    obtain ⟨c, hc⟩ := hrow_ne_zero ⟨0, hm⟩
    apply hc
    rw [fgmresH_apply_of_le A b x₀ P (Nat.zero_le _), fgmresColCoeff_eq_inner]
    simpa using congrArg (fun v ↦ inner ℂ v _) hv0 |>.trans (inner_zero_left _)
  · intro j hj hsub0
    have hvj : fgmresVVec A b x₀ P (j + 1) = 0 := by
      rw [fgmresVVec_succ, hsub0, Complex.ofReal_zero, inv_zero, zero_smul]
    let i₀ : Fin m := ⟨j + 1, by omega⟩
    obtain ⟨c, hc⟩ := hrow_ne_zero i₀
    apply hc
    rcases lt_trichotomy (c : ℕ) j with hlt | heq | hgt
    · exact fgmresH_apply_of_gt_succ A b x₀ P (by simp [i₀]; omega)
    · rw [fgmresH_apply_subdiag A b x₀ P (by simp [i₀, heq]), show (c : ℕ) = j from heq, hsub0,
        Complex.ofReal_zero]
    · have hle : (i₀ : ℕ) ≤ (c : ℕ) := by simp [i₀]; omega
      rw [fgmresH_apply_of_le A b x₀ P hle, fgmresColCoeff_eq_inner]
      simpa [i₀] using congrArg (fun v ↦ inner ℂ v _) hvj |>.trans (inner_zero_left _)

/-- Whenever $1 \le m$ and $H_m$ is invertible, the FFOM residual is a scalar multiple
$r_m^{\mathrm{FF}} = c \, v_m$ with $\|c\| = \|r_m^{\mathrm{FF}}\|$. -/
theorem ffomResidual_eq_smul_fgmresVVec {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (fgmresH A b x₀ P m)) :
    ∃ c : ℂ, ffomResidual A b x₀ P m = c • fgmresVVec A b x₀ P m ∧
      ‖c‖ = ‖ffomResidual A b x₀ P m‖ := by
  obtain ⟨hr₀, hsub⟩ := ne_zero_and_fgmresSubdiag_ne_zero_of_isUnit_fgmresH A b x₀ P hm hunit
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  let rhs : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if (i : ℕ) = 0 then β else 0
  have hdet : IsUnit (fgmresH A b x₀ P m).det :=
    (fgmresH A b x₀ P m).isUnit_iff_isUnit_det.mp hunit
  have hy_top : (fgmresH A b x₀ P m).toEuclideanLin (ffomCoeff A b x₀ P m) = rhs := by
    rw [ffomCoeff_def, ← toEuclideanLin_mul_apply, (fgmresH A b x₀ P m).mul_nonsing_inv hdet,
      toEuclideanLin_one_apply]
  let u : EuclideanSpace ℂ (Fin (m + 1)) :=
    β • EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P m).toEuclideanLin (ffomCoeff A b x₀ P m)
  have hu_cast : ∀ s : Fin m, u.ofLp s.castSucc = 0 := by
    intro s
    have hs := congr_fun (congr_arg WithLp.ofLp hy_top) s
    change ∑ c : Fin m, fgmresH A b x₀ P m s c * (ffomCoeff A b x₀ P m).ofLp c =
        if (s : ℕ) = 0 then β else 0 at hs
    have hsingle : (β • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp s.castSucc =
        if (s : ℕ) = 0 then β else 0 := by
      have hs0 : s.castSucc = (0 : Fin (m + 1)) ↔ (s : ℕ) = 0 := by simp [Fin.ext_iff]
      simp [EuclideanSpace.single, hs0]
    change (β • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp s.castSucc -
        ∑ c : Fin m, fgmresRectH A b x₀ P m s.castSucc c * (ffomCoeff A b x₀ P m).ofLp c = 0
    simp only [← fgmresH_apply, hsingle, hs, sub_self]
  have hu_eq : u = u.ofLp (Fin.last m) • EuclideanSpace.single (Fin.last m) 1 := by
    apply WithLp.ofLp_injective 2; ext i
    cases i using Fin.lastCases with
    | last => simp [EuclideanSpace.single]
    | cast s =>
      have hne : s.castSucc ≠ Fin.last m := Fin.ne_of_lt s.castSucc_lt_last
      simp [hu_cast s, EuclideanSpace.single, hne]
  have hres_eq : ffomResidual A b x₀ P m = u.ofLp (Fin.last m) • fgmresVVec A b x₀ P m := by
    rw [ffomResidual_def, ffomIter_def, sub_toEuclideanLin_add_fgmresZ_eq]
    change (fgmresV A b x₀ P m).toEuclideanLin u = _
    rw [hu_eq, map_smul, fgmresV_toEuclideanLin_single, Fin.val_last]
    simp [EuclideanSpace.single]
  have hu_last : u.ofLp (Fin.last m) =
      -((fgmresSubdiag A b x₀ P (m - 1) : ℂ) *
        (ffomCoeff A b x₀ P m).ofLp ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) := by
    have hne : Fin.last m ≠ (0 : Fin (m + 1)) := Fin.ne_of_gt (by simp [Fin.lt_def]; omega)
    have hsingle : (β • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp (Fin.last m) = 0 := by
      simp [EuclideanSpace.single, hne]
    change (β • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ)).ofLp (Fin.last m) -
        ∑ c : Fin m, fgmresRectH A b x₀ P m (Fin.last m) c * (ffomCoeff A b x₀ P m).ofLp c = _
    rw [hsingle, zero_sub]; congr 1
    let idx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    rw [Finset.sum_eq_single idx]
    · rw [fgmresRectH_apply_subdiag A b x₀ P (by simp [idx]; omega)]
    · intro c _ hc
      have hgt : (c : ℕ) + 1 < (Fin.last m : ℕ) := by
        have hne_val : (c : ℕ) ≠ m - 1 := fun h ↦ hc (Fin.ext h)
        simp only [Fin.val_last]; omega
      rw [fgmresRectH_apply_of_gt_succ A b x₀ P hgt, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨u.ofLp (Fin.last m), hres_eq, ?_⟩
  rcases eq_or_ne (fgmresSubdiag A b x₀ P (m - 1)) 0 with hsub_last | hsub_ne
  · have hu0 : u.ofLp (Fin.last m) = 0 := by
      rw [hu_last, hsub_last, Complex.ofReal_zero, zero_mul, neg_zero]
    simp [hres_eq, hu0]
  · have hsub_all : ∀ r < m, fgmresSubdiag A b x₀ P r ≠ 0 := fun r hr ↦ by
      rcases eq_or_ne r (m - 1) with rfl | hne
      · exact hsub_ne
      · exact hsub r (by omega)
    rw [hres_eq, norm_smul, norm_fgmresVVec_eq_one_of A b x₀ P hr₀ hsub_all, mul_one]

/-- Whenever $H_m$ is invertible (including $m = 0$), the FFOM residual is a scalar multiple
$r_m^{\mathrm{FF}} = c \, v_m$ with $\|c\| = \|r_m^{\mathrm{FF}}\|$. -/
theorem ffomResidual_eq_smul_fgmresVVec_of_isUnit {m : ℕ} (hunit : IsUnit (fgmresH A b x₀ P m)) :
    ∃ c : ℂ, ffomResidual A b x₀ P m = c • fgmresVVec A b x₀ P m ∧
      ‖c‖ = ‖ffomResidual A b x₀ P m‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨(‖b - A.toEuclideanLin x₀‖ : ℂ), ?_, ?_⟩
    · rw [ffomResidual_zero]; exact sub_toEuclideanLin_eq_norm_smul_fgmresVVec_zero A b x₀ P
    · rw [ffomResidual_zero, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · exact ffomResidual_eq_smul_fgmresVVec A b x₀ P (Nat.one_le_iff_ne_zero.mpr hm) hunit

/-- The difference between the FFOM and FGMRES residuals lies in $\mathrm{span}(A Z_m)$:
$r_m^{\mathrm{FF}} - r_m^{\mathrm{FG}} \in \mathrm{span}(A Z_m)$. -/
theorem ffomResidual_sub_fgmresResidual_mem_span_AZ (m : ℕ) :
    ffomResidual A b x₀ P m - fgmresResidual A b x₀ P m ∈
      Submodule.span ℂ (Set.range fun j : Fin m ↦ A.toEuclideanLin (fgmresZVec A b x₀ P j)) := by
  rw [ffomResidual_def, ffomIter_def, map_add, sub_add_eq_sub_sub,
    fgmresResidual_eq_sub_toEuclideanLin, sub_sub_sub_cancel_left,
    fgmresZ_toEuclideanLin_eq_sum, fgmresZ_toEuclideanLin_eq_sum, map_sum, map_sum]
  refine Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    (Submodule.sum_mem _ fun j _ ↦ ?_)
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- A posteriori FGMRES–FFOM bound: for every $1 \le m$ with invertible $H_{m-1}$,
$\|r_m^{\mathrm{FG}}\| \le \|r_{m-1}^{\mathrm{FF}}\| \cdot \|r_m^{\mathrm{P}}\|$. -/
theorem norm_fgmresResidual_le_norm_ffomResidual_mul_precondResidual {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (fgmresH A b x₀ P (m - 1))) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖ffomResidual A b x₀ P (m - 1)‖ * ‖precondResidual A b x₀ P (m - 1)‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hunit ⊢
  rcases ffomResidual_eq_smul_fgmresVVec_of_isUnit A b x₀ P hunit with ⟨c, hc_eq, hc_norm⟩
  let y_tilde : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 fun j : Fin (k + 1) ↦
      Fin.lastCases c (fun s : Fin k ↦ (ffomCoeff A b x₀ P k).ofLp s) j
  have hZ_tilde : (fgmresZ A b x₀ P (k + 1)).toEuclideanLin y_tilde =
      (fgmresZ A b x₀ P k).toEuclideanLin (ffomCoeff A b x₀ P k) + c • fgmresZVec A b x₀ P k := by
    rw [fgmresZ_toEuclideanLin_eq_sum, fgmresZ_toEuclideanLin_eq_sum, Fin.sum_univ_castSucc]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by simp [y_tilde]
    · simp [y_tilde]
  have hres_tilde : b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P (k + 1)).toEuclideanLin y_tilde) =
      c • precondResidual A b x₀ P k := by
    rw [hZ_tilde, ← add_assoc, ← ffomIter_def, map_add, map_smul, ← sub_sub, ← ffomResidual_def,
      hc_eq, precondResidual_def, smul_sub]
  calc ‖fgmresResidual A b x₀ P (k + 1)‖
      ≤ ‖b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P (k + 1)).toEuclideanLin y_tilde)‖ :=
          norm_fgmresResidual_le_sub A b x₀ P (k + 1) y_tilde
    _ = ‖c • precondResidual A b x₀ P k‖ := by rw [hres_tilde]
    _ = ‖ffomResidual A b x₀ P k‖ * ‖precondResidual A b x₀ P k‖ := by rw [norm_smul, hc_norm]

private lemma eq_zero_of_fgmresRectH_toEuclideanLin_eq_smul_single_zero {k : ℕ}
    (hsub : ∀ j < k, fgmresSubdiag A b x₀ P j ≠ 0) (w : EuclideanSpace ℂ (Fin k)) {γ : ℂ}
    (hw : (fgmresRectH A b x₀ P k).toEuclideanLin w = γ • EuclideanSpace.single 0 1) :
    w = 0 ∧ γ = 0 := by
  have hall : ∀ t : ℕ, ∀ s : Fin k, k - t ≤ (s : ℕ) → w.ofLp s = 0 := by
    intro t; induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs; by_cases hprev : k - t ≤ (s : ℕ)
      · exact ih s hprev
      · have hs_eq : (s : ℕ) = k - (t + 1) := by omega
        have hrow := congr_fun (congr_arg WithLp.ofLp hw) s.succ
        have hne0 : s.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero s
        change ∑ c : Fin k, fgmresRectH A b x₀ P k s.succ c * w.ofLp c =
            (γ • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℂ)).ofLp s.succ at hrow
        simp only [WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
          Pi.single_apply, hne0, ↓reduceIte, smul_zero] at hrow
        rw [Finset.sum_eq_single s] at hrow
        · have hsub_ne : fgmresRectH A b x₀ P k s.succ s ≠ 0 := by
            rw [fgmresRectH_apply_succ, Complex.ofReal_ne_zero]; exact hsub s.1 s.isLt
          exact (mul_eq_zero.mp hrow).resolve_left hsub_ne
        · intro c _ hcs; rcases lt_trichotomy (c : ℕ) (s : ℕ) with hlt | heq | hgt
          · rw [fgmresRectH_apply_of_gt_succ A b x₀ P (by simp; omega), zero_mul]
          · exact absurd (Fin.ext heq) hcs
          · rw [ih c (by omega), mul_zero]
        · intro hs_mem; exact absurd (Finset.mem_univ s) hs_mem
  have hw0 : w = 0 := WithLp.ofLp_injective 2 (funext fun s ↦ hall k s (by omega))
  have hγ0 : γ = 0 := by
    rw [hw0, map_zero] at hw
    have h0 := congr_fun (congr_arg WithLp.ofLp hw) 0
    simp [EuclideanSpace.single] at h0; exact h0.symm
  exact ⟨hw0, hγ0⟩

private lemma fgmresH_succ_eq_conjTranspose_fgmresV_mul {k : ℕ}
    (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) (hsub : ∀ j < k, fgmresSubdiag A b x₀ P j ≠ 0) :
    fgmresH A b x₀ P (k + 1) = (fgmresV A b x₀ P k)ᴴ * (A * fgmresZ A b x₀ P (k + 1)) := by
  have hV := Matrix.isUnitaryCols_iff.mp (isUnitaryCols_fgmresV_of A b x₀ P hr₀ hsub)
  have hVV : (fgmresV A b x₀ P k)ᴴ * fgmresV A b x₀ P (k + 1) =
      Matrix.of fun (r : Fin (k + 1)) (l : Fin (k + 2)) ↦ if (r : ℕ) = (l : ℕ) then 1 else 0 := by
    ext r l; cases l using Fin.lastCases with
    | last =>
      have hl0 : ((fgmresV A b x₀ P k)ᴴ * fgmresV A b x₀ P (k + 1)) r (Fin.last (k + 1)) = 0 := by
        rw [Matrix.mul_apply]
        have hinner : ∑ i : Fin N, (fgmresV A b x₀ P k)ᴴ r i *
            fgmresV A b x₀ P (k + 1) i (Fin.last (k + 1)) =
            inner ℂ (fgmresVVec A b x₀ P r) (fgmresVVec A b x₀ P (k + 1)) := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp [Matrix.conjTranspose_apply, fgmresV_apply, RCLike.inner_apply, mul_comm]
        rw [hinner, fgmresVVec_pairwise_orthogonal A b x₀ P (by simp; omega)]
      have hne : (r : ℕ) ≠ k + 1 := by omega
      simpa [hl0] using hne
    | cast s =>
      have hcast : ((fgmresV A b x₀ P k)ᴴ * fgmresV A b x₀ P (k + 1)) r s.castSucc =
          ((fgmresV A b x₀ P k)ᴴ * fgmresV A b x₀ P k) r s := by simp [Matrix.mul_apply]
      rw [hcast, hV]; simp [Matrix.one_apply, Fin.ext_iff]
  rw [mul_fgmresZ_eq, ← Matrix.mul_assoc, hVV]; ext r c
  rw [Matrix.mul_apply, fgmresH_apply, Finset.sum_eq_single r.castSucc]
  · simp
  · intro l _ hlr; have hne : (r : ℕ) ≠ (l : ℕ) := fun h ↦ hlr (Fin.ext (by simp [h])); simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isUnit_augMat_of_fgmres {k : ℕ} (hr₀ : b - A.toEuclideanLin x₀ ≠ 0)
    (hsub : ∀ j < k, fgmresSubdiag A b x₀ P j ≠ 0) :
    let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
    let yk := Matrix.fgmresCoeff (fgmresRectH A b x₀ P k) β
    let d : EuclideanSpace ℂ (Fin (k + 1)) :=
      β • EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P k).toEuclideanLin yk
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.lastCases (d.ofLp i) (fun c ↦ fgmresRectH A b x₀ P k i c) j
    d ≠ 0 ∧ (fgmresRectH A b x₀ P k)ᴴ.toEuclideanLin d = 0 ∧ IsUnit Mᴴ := by
  intro β yk d M
  have hd_orth : (fgmresRectH A b x₀ P k)ᴴ.toEuclideanLin d = 0 := by
    have hnorm := Matrix.isLeastSquaresSol_iff_normal_eq.mp
      (Matrix.isLeastSquaresSol_fgmresCoeff (fgmresRectH A b x₀ P k) β)
    dsimp only [d]; rw [map_sub, ← toEuclideanLin_mul_apply, hnorm, sub_self]
  have hd_ne : d ≠ 0 := by
    intro hd0
    have heq : (fgmresRectH A b x₀ P k).toEuclideanLin yk = β • EuclideanSpace.single 0 1 :=
      (sub_eq_zero.mp hd0).symm
    have hβ0 := (eq_zero_of_fgmresRectH_toEuclideanLin_eq_smul_single_zero
      A b x₀ P hsub yk heq).2
    exact hr₀ (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hβ0))
  have hM : IsUnit M := by
    refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
    have hdiff : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    set u := x - y
    let w : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 fun c : Fin k ↦ u c.castSucc
    have hlin : (fgmresRectH A b x₀ P k).toEuclideanLin w + u (Fin.last k) • d = 0 := by
      apply WithLp.ofLp_injective 2; ext i; have hi := congr_fun hdiff i
      change ∑ j : Fin (k + 1), M i j * u j = 0 at hi; rw [Fin.sum_univ_castSucc] at hi
      simpa [M, w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hu_last : u (Fin.last k) = 0 := by
      have hinner : inner ℂ d ((fgmresRectH A b x₀ P k).toEuclideanLin w + u (Fin.last k) • d) =
          0 := by rw [hlin, inner_zero_right]
      have hHw : inner ℂ d ((fgmresRectH A b x₀ P k).toEuclideanLin w) = 0 := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hd_orth, inner_zero_left]
      rw [inner_add_right, hHw, zero_add, inner_smul_right, mul_eq_zero] at hinner
      exact hinner.resolve_right (inner_self_ne_zero.mpr hd_ne)
    rw [hu_last, zero_smul, add_zero] at hlin
    have hw0 : w = 0 := (eq_zero_of_fgmresRectH_toEuclideanLin_eq_smul_single_zero
      A b x₀ P hsub w (show _ = (0 : ℂ) • EuclideanSpace.single 0 1 by rw [hlin, zero_smul])).1
    exact sub_eq_zero.mp (funext fun j ↦ by
      cases j using Fin.lastCases with
      | last => exact hu_last
      | cast c => exact congr_fun (congr_arg WithLp.ofLp hw0) c)
  refine ⟨hd_ne, hd_orth, ?_⟩; rw [← Matrix.star_eq_conjTranspose]; exact isUnit_star.mpr hM

/-- Invertibility criterion for $H_m$: under non-breakdown up to step $m - 1$, $H_m$ is
invertible if and only if the FGMRES residual strictly decreases at step $m$,
$\|r_m^{\mathrm{FG}}\| < \|r_{m-1}^{\mathrm{FG}}\|$. -/
theorem isUnit_fgmresH_iff_norm_fgmresResidual_lt {m : ℕ} (hm : 1 ≤ m)
    (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) (hsub : ∀ j < m - 1, fgmresSubdiag A b x₀ P j ≠ 0) :
    IsUnit (fgmresH A b x₀ P m) ↔
      ‖fgmresResidual A b x₀ P m‖ < ‖fgmresResidual A b x₀ P (m - 1)‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hsub ⊢
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  let yk := Matrix.fgmresCoeff (fgmresRectH A b x₀ P k) β
  let d : EuclideanSpace ℂ (Fin (k + 1)) :=
    β • EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P k).toEuclideanLin yk
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun i j ↦ Fin.lastCases (d.ofLp i) (fun c ↦ fgmresRectH A b x₀ P k i c) j
  obtain ⟨hd_ne, hd_orth, hM_conj⟩ := isUnit_augMat_of_fgmres A b x₀ P hr₀ hsub
  have hrk_eq : fgmresResidual A b x₀ P k = (fgmresV A b x₀ P k).toEuclideanLin d := by
    rw [fgmresResidual_def, fgmresIter_def, Matrix.fgmresUpdate_def]
    exact sub_toEuclideanLin_add_fgmresZ_eq A b x₀ P k yk
  have hH_eq := fgmresH_succ_eq_conjTranspose_fgmresV_mul A b x₀ P hr₀ hsub
  have hHd_last : ((fgmresH A b x₀ P (k + 1))ᴴ.toEuclideanLin d).ofLp (Fin.last k) =
      inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P k)) (fgmresResidual A b x₀ P k) := by
    have hcol : ∀ i : Fin N, (A * fgmresZ A b x₀ P (k + 1)) i (Fin.last k) =
        (A.toEuclideanLin (fgmresZVec A b x₀ P k)).ofLp i := fun i ↦ by
      simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hH_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      toEuclideanLin_mul_apply, ← hrk_eq, PiLp.inner_apply]
    change ∑ i : Fin N, (A * fgmresZ A b x₀ P (k + 1))ᴴ (Fin.last k) i *
        (fgmresResidual A b x₀ P k).ofLp i = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, hcol i, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hH_cast : ∀ (v : EuclideanSpace ℂ (Fin (k + 1))) (c : Fin k),
      ((fgmresH A b x₀ P (k + 1))ᴴ.toEuclideanLin v).ofLp c.castSucc =
        ((fgmresRectH A b x₀ P k)ᴴ.toEuclideanLin v).ofLp c := fun v c ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      fgmresH_apply, fgmresRectH_castSucc_castSucc]
  have hpyth : ‖fgmresResidual A b x₀ P k‖ ^ 2 =
      ‖fgmresResidual A b x₀ P k - fgmresResidual A b x₀ P (k + 1)‖ ^ 2 +
        ‖fgmresResidual A b x₀ P (k + 1)‖ ^ 2 := by
    have horth : inner ℂ (fgmresResidual A b x₀ P k - fgmresResidual A b x₀ P (k + 1))
        (fgmresResidual A b x₀ P (k + 1)) = 0 := by
      have hsucc := inner_fgmresResidual_succ_eq_norm_sq A b x₀ P (Nat.le_add_left 1 k)
      rw [Nat.add_sub_cancel] at hsucc
      rw [inner_sub_left, ← inner_conj_symm (fgmresResidual A b x₀ P k)
        (fgmresResidual A b x₀ P (k + 1)), hsucc, inner_self_eq_norm_sq_to_K]
      simp
    have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sub_add_cancel] at hsum; simpa only [sq] using hsum
  have hle : ‖fgmresResidual A b x₀ P (k + 1)‖ ≤ ‖fgmresResidual A b x₀ P k‖ :=
    norm_fgmresResidual_antitone A b x₀ P (Nat.le_succ k)
  constructor
  · intro hunit; by_contra hnot_lt
    have heq_norm : ‖fgmresResidual A b x₀ P (k + 1)‖ = ‖fgmresResidual A b x₀ P k‖ :=
      le_antisymm hle (not_lt.mp hnot_lt)
    have hres_eq : fgmresResidual A b x₀ P k = fgmresResidual A b x₀ P (k + 1) := by
      rw [heq_norm] at hpyth
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hinner0 : inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P k))
        (fgmresResidual A b x₀ P k) = 0 := by
      rw [hres_eq]
      exact inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero A b x₀ P (k + 1) (Fin.last k)
    have hHd0 : (fgmresH A b x₀ P (k + 1))ᴴ.toEuclideanLin d = 0 := by
      apply WithLp.ofLp_injective 2; ext j
      cases j using Fin.lastCases with
      | last => exact hHd_last.trans hinner0
      | cast c => rw [hH_cast d c, hd_orth, PiLp.zero_apply, PiLp.zero_apply]
    have hH_conj : IsUnit (fgmresH A b x₀ P (k + 1))ᴴ := by
      rw [← Matrix.star_eq_conjTranspose]; exact isUnit_star.mpr hunit
    exact hd_ne (WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr hH_conj)
      ((congr_arg WithLp.ofLp hHd0).trans (Matrix.mulVec_zero _).symm)))
  · intro hlt; by_contra hnot_unit
    have hnot_inj : ¬ Function.Injective (fgmresH A b x₀ P (k + 1))ᴴ.mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, ← Matrix.star_eq_conjTranspose, isUnit_star]
      exact hnot_unit
    have hex_ker : ∃ u : EuclideanSpace ℂ (Fin (k + 1)),
        u ≠ 0 ∧ (fgmresH A b x₀ P (k + 1))ᴴ.toEuclideanLin u = 0 := by
      rw [Function.Injective] at hnot_inj; push Not at hnot_inj
      rcases hnot_inj with ⟨x, y, hxy, hne⟩
      refine ⟨WithLp.toLp 2 (x - y), fun h0 ↦ hne (sub_eq_zero.mp (congr_arg WithLp.ofLp h0)), ?_⟩
      apply WithLp.ofLp_injective 2
      change (fgmresH A b x₀ P (k + 1))ᴴ *ᵥ (x - y) = 0
      rw [Matrix.mulVec_sub, hxy, sub_self]
    rcases hex_ker with ⟨u, hu_ne, hu_ker⟩
    have hHu_orth : (fgmresRectH A b x₀ P k)ᴴ.toEuclideanLin u = 0 := by
      apply WithLp.ofLp_injective 2; ext c
      rw [← hH_cast u c, hu_ker, PiLp.zero_apply, PiLp.zero_apply]
    let α : ℂ := inner ℂ d u / inner ℂ d d
    let w : EuclideanSpace ℂ (Fin (k + 1)) := u - α • d
    have hMw : Mᴴ.toEuclideanLin w = 0 := by
      apply WithLp.ofLp_injective 2; ext j
      cases j using Fin.lastCases with
      | last =>
        have hdw : inner ℂ d w = 0 := by
          rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hd_ne),
            sub_self]
        rw [PiLp.inner_apply] at hdw
        simpa [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm] using hdw
      | cast c =>
        have hHw : (fgmresRectH A b x₀ P k)ᴴ.toEuclideanLin w = 0 := by
          rw [map_sub, map_smul, hHu_orth, hd_orth, smul_zero, sub_zero]
        have hc := congr_fun (congr_arg WithLp.ofLp hHw) c
        simpa [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
          using hc
    have hw0 : w = 0 := WithLp.ofLp_injective 2
      ((Matrix.mulVec_injective_iff_isUnit.mpr hM_conj)
        ((congr_arg WithLp.ofLp hMw).trans (Matrix.mulVec_zero _).symm))
    have hu_eq : u = α • d := sub_eq_zero.mp hw0
    have hα_ne : α ≠ 0 := fun h0 ↦ hu_ne (by rw [hu_eq, h0, zero_smul])
    have hHd_last0 : ((fgmresH A b x₀ P (k + 1))ᴴ.toEuclideanLin d).ofLp (Fin.last k) = 0 := by
      have hu_last := congr_fun (congr_arg WithLp.ofLp hu_ker) (Fin.last k)
      rw [hu_eq, map_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_eq_zero] at hu_last
      exact hu_last.resolve_left hα_ne
    have hinner_last : inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P k))
        (fgmresResidual A b x₀ P k) = 0 := hHd_last.symm.trans hHd_last0
    have hdiff_orth : inner ℂ (fgmresResidual A b x₀ P k - fgmresResidual A b x₀ P (k + 1))
        (fgmresResidual A b x₀ P k) = 0 := by
      refine Submodule.span_induction (fun _ hmem ↦ ?_) (inner_zero_left _)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero])
        (fgmresResidual_sub_mem_span_AZ A b x₀ P (Nat.le_succ k))
      rcases hmem with ⟨j, rfl⟩
      cases j using Fin.lastCases with
      | last => exact hinner_last
      | cast c => exact inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero A b x₀ P k c
    have hnorm_ge : ‖fgmresResidual A b x₀ P k‖ ^ 2 ≤ ‖fgmresResidual A b x₀ P (k + 1)‖ ^ 2 := by
      have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (fgmresResidual A b x₀ P k) (fgmresResidual A b x₀ P (k + 1) - fgmresResidual A b x₀ P k)
        (by rw [← inner_conj_symm (𝕜 := ℂ), ← neg_sub, inner_neg_left, hdiff_orth]; simp)
      rw [add_sub_cancel] at hpyth2; simp only [sq]
      linarith [mul_self_nonneg ‖fgmresResidual A b x₀ P (k + 1) - fgmresResidual A b x₀ P k‖]
    have hsq_lt : ‖fgmresResidual A b x₀ P (k + 1)‖ ^ 2 < ‖fgmresResidual A b x₀ P k‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    linarith

/-- Whenever $1 \le m$ and $H_m$ is invertible, the FGMRES residual strictly decreases:
$\|r_m^{\mathrm{FG}}\| < \|r_{m-1}^{\mathrm{FG}}\|$. -/
theorem norm_fgmresResidual_lt_of_isUnit_fgmresH {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (fgmresH A b x₀ P m)) :
    ‖fgmresResidual A b x₀ P m‖ < ‖fgmresResidual A b x₀ P (m - 1)‖ := by
  obtain ⟨hr₀, hsub⟩ := ne_zero_and_fgmresSubdiag_ne_zero_of_isUnit_fgmresH A b x₀ P hm hunit
  exact (isUnit_fgmresH_iff_norm_fgmresResidual_lt A b x₀ P hm hr₀ hsub).mp hunit

/-- Exact FGMRES–FFOM residual norm relation: whenever $1 \le m$ and $H_m$ is invertible,
$\|r_m^{\mathrm{FF}}\| = \|r_m^{\mathrm{FG}}\| /
\sqrt{1 - (\|r_m^{\mathrm{FG}}\| / \|r_{m-1}^{\mathrm{FG}}\|)^2}$. -/
theorem norm_ffomResidual_eq {m : ℕ} (hm : 1 ≤ m) (hunit : IsUnit (fgmresH A b x₀ P m)) :
    ‖ffomResidual A b x₀ P m‖ =
      ‖fgmresResidual A b x₀ P m‖ /
        Real.sqrt (1 - (‖fgmresResidual A b x₀ P m‖ / ‖fgmresResidual A b x₀ P (m - 1)‖) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hr₀, hsub⟩ := ne_zero_and_fgmresSubdiag_ne_zero_of_isUnit_fgmresH A b x₀ P hm hunit
  rw [Nat.add_sub_cancel] at hsub
  have hlt : ‖fgmresResidual A b x₀ P (k + 1)‖ < ‖fgmresResidual A b x₀ P k‖ := by
    simpa only [Nat.add_sub_cancel] using
      norm_fgmresResidual_lt_of_isUnit_fgmresH A b x₀ P hm hunit
  set rₘ := fgmresResidual A b x₀ P (k + 1); set rₖ := fgmresResidual A b x₀ P k
  have hrk_pos : 0 < ‖rₖ‖ := lt_of_le_of_lt (norm_nonneg rₘ) hlt
  have hden_pos : 0 < ‖rₖ‖ ^ 2 - ‖rₘ‖ ^ 2 := by
    have hsq : ‖rₘ‖ ^ 2 < ‖rₖ‖ ^ 2 := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero; linarith
  let α₀ : ℝ := ‖rₖ‖ ^ 2 / (‖rₖ‖ ^ 2 - ‖rₘ‖ ^ 2)
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  let ym := Matrix.fgmresCoeff (fgmresRectH A b x₀ P (k + 1)) β
  let yk := Matrix.fgmresCoeff (fgmresRectH A b x₀ P k) β
  let y_pad : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 fun j : Fin (k + 1) ↦ if hj : (j : ℕ) < k then yk.ofLp ⟨j.1, hj⟩ else 0
  let y_star : EuclideanSpace ℂ (Fin (k + 1)) := (α₀ : ℂ) • ym + (1 - (α₀ : ℂ)) • y_pad
  let r_star : EuclideanSpace ℂ (Fin N) :=
    b - A.toEuclideanLin (x₀ + (fgmresZ A b x₀ P (k + 1)).toEuclideanLin y_star)
  have hZpad := fgmresZ_toEuclideanLin_pad A b x₀ P (Nat.le_succ k) yk
  have hr_star_eq : r_star = (α₀ : ℂ) • rₘ + (1 - (α₀ : ℂ)) • rₖ := by
    have hZ_star : (fgmresZ A b x₀ P (k + 1)).toEuclideanLin y_star =
        (α₀ : ℂ) • (fgmresZ A b x₀ P (k + 1)).toEuclideanLin ym +
          (1 - (α₀ : ℂ)) • (fgmresZ A b x₀ P k).toEuclideanLin yk := by
      dsimp only [y_star]; rw [map_add, map_smul, map_smul, hZpad]
    have hrm_eq : rₘ = b - A.toEuclideanLin x₀ -
        A.toEuclideanLin ((fgmresZ A b x₀ P (k + 1)).toEuclideanLin ym) :=
      fgmresResidual_eq_sub_toEuclideanLin A b x₀ P (k + 1)
    have hrk_eq : rₖ = b - A.toEuclideanLin x₀ -
        A.toEuclideanLin ((fgmresZ A b x₀ P k).toEuclideanLin yk) :=
      fgmresResidual_eq_sub_toEuclideanLin A b x₀ P k
    dsimp only [r_star]; rw [hZ_star, map_add, map_add, map_smul, map_smul, hrm_eq, hrk_eq]; module
  have hsucc : inner ℂ rₘ rₖ = (‖rₘ‖ ^ 2 : ℂ) := by
    simpa only [Nat.add_sub_cancel] using inner_fgmresResidual_succ_eq_norm_sq A b x₀ P hm
  have hrk_inner_rstar : inner ℂ rₖ r_star = 0 := by
    rw [hr_star_eq, inner_add_right, inner_smul_right, inner_smul_right,
      ← inner_conj_symm rₖ rₘ, hsucc, inner_self_eq_norm_sq_to_K]
    simp only [map_pow, Complex.conj_ofReal]
    have hreal : α₀ * ‖rₘ‖ ^ 2 + (1 - α₀) * ‖rₖ‖ ^ 2 = 0 := by
      simp only [α₀]; have hden_ne := hden_pos.ne'; field_simp; ring
    have hc := congr_arg Complex.ofReal hreal; push_cast at hc; exact hc
  let d : EuclideanSpace ℂ (Fin (k + 1)) :=
    β • EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P k).toEuclideanLin yk
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    Matrix.of fun i j ↦ Fin.lastCases (d.ofLp i) (fun c ↦ fgmresRectH A b x₀ P k i c) j
  obtain ⟨-, -, hM_conj⟩ := isUnit_augMat_of_fgmres A b x₀ P hr₀ hsub
  have hVr_star : (fgmresV A b x₀ P k)ᴴ.toEuclideanLin r_star = 0 := by
    have hMV : Mᴴ.toEuclideanLin ((fgmresV A b x₀ P k)ᴴ.toEuclideanLin r_star) = 0 := by
      apply WithLp.ofLp_injective 2; ext j
      have hid : (Mᴴ.toEuclideanLin ((fgmresV A b x₀ P k)ᴴ.toEuclideanLin r_star)).ofLp j =
          inner ℂ ((fgmresV A b x₀ P k).toEuclideanLin (WithLp.toLp 2 fun i ↦ M i j)) r_star := by
        rw [← toEuclideanLin_mul_apply, ← Matrix.conjTranspose_mul]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, WithLp.ofLp_toLp]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      rw [hid, PiLp.zero_apply]
      cases j using Fin.lastCases with
      | last =>
        have hMd : (WithLp.toLp 2 fun i ↦ M i (Fin.last k)) = d :=
          WithLp.ofLp_injective 2 (funext fun i ↦ by simp [M])
        have hrk_V : (fgmresV A b x₀ P k).toEuclideanLin d = rₖ := by
          rw [← sub_toEuclideanLin_add_fgmresZ_eq A b x₀ P k yk, ← Matrix.fgmresUpdate_def,
            ← fgmresIter_def, ← fgmresResidual_def]
        rw [hMd, hrk_V, hrk_inner_rstar]
      | cast c =>
        have hMc : (WithLp.toLp 2 fun i ↦ M i c.castSucc) =
            (fgmresRectH A b x₀ P k).toEuclideanLin (EuclideanSpace.single c 1) := by
          apply WithLp.ofLp_injective 2; ext i
          simp [M, Matrix.toLpLin_apply, EuclideanSpace.single]
        have hAZc : (fgmresV A b x₀ P k).toEuclideanLin
            ((fgmresRectH A b x₀ P k).toEuclideanLin (EuclideanSpace.single c 1)) =
            A.toEuclideanLin (fgmresZVec A b x₀ P c) := by
          rw [← toEuclideanLin_mul_apply, ← mul_fgmresZ_eq, toEuclideanLin_mul_apply,
            fgmresZ_toEuclideanLin_single]
        have h1 : inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P c)) rₘ = 0 :=
          inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero A b x₀ P (k + 1) c.castSucc
        have h2 : inner ℂ (A.toEuclideanLin (fgmresZVec A b x₀ P c)) rₖ = 0 :=
          inner_toEuclideanLin_fgmresZ_fgmresResidual_eq_zero A b x₀ P k c
        rw [hMc, hAZc, hr_star_eq, inner_add_right, inner_smul_right, inner_smul_right,
          h1, h2, mul_zero, mul_zero, add_zero]
    exact WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr hM_conj)
      ((congr_arg WithLp.ofLp hMV).trans (Matrix.mulVec_zero _).symm))
  have hy_star : y_star = ffomCoeff A b x₀ P (k + 1) := by
    have hr_decomp := sub_toEuclideanLin_add_fgmresZ_eq A b x₀ P (k + 1) y_star
    change r_star = _ at hr_decomp
    have hV_rhs : (fgmresV A b x₀ P k)ᴴ.toEuclideanLin ((fgmresV A b x₀ P (k + 1)).toEuclideanLin
        (β • EuclideanSpace.single 0 1 - (fgmresRectH A b x₀ P (k + 1)).toEuclideanLin y_star)) =
        (WithLp.toLp 2 fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then β else 0) -
          (fgmresH A b x₀ P (k + 1)).toEuclideanLin y_star := by
      have hH_eq := fgmresH_succ_eq_conjTranspose_fgmresV_mul A b x₀ P hr₀ hsub
      have hH_comp : (fgmresV A b x₀ P k)ᴴ.toEuclideanLin ((fgmresV A b x₀ P (k + 1)).toEuclideanLin
          ((fgmresRectH A b x₀ P (k + 1)).toEuclideanLin y_star)) =
          (fgmresH A b x₀ P (k + 1)).toEuclideanLin y_star := by
        rw [← toEuclideanLin_mul_apply (fgmresV A b x₀ P (k + 1)), ← mul_fgmresZ_eq,
          ← toEuclideanLin_mul_apply, ← hH_eq]
      have hV_e0 : (fgmresV A b x₀ P k)ᴴ.toEuclideanLin
          ((fgmresV A b x₀ P (k + 1)).toEuclideanLin (β • EuclideanSpace.single 0 1)) =
          WithLp.toLp 2 fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then β else 0 := by
        rw [map_smul, map_smul, fgmresV_toEuclideanLin_single, Fin.val_zero]
        have hV1 := Matrix.isUnitaryCols_iff.mp (isUnitaryCols_fgmresV_of A b x₀ P hr₀ hsub)
        apply WithLp.ofLp_injective 2; ext i
        have hcol : ((fgmresV A b x₀ P k)ᴴ.toEuclideanLin (fgmresVVec A b x₀ P 0)).ofLp i =
            ((fgmresV A b x₀ P k)ᴴ * fgmresV A b x₀ P k) i 0 := rfl
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcol, hV1, Matrix.one_apply,
          WithLp.ofLp_toLp]
        rcases eq_or_ne i 0 with rfl | hne <;> [simp; simp [hne]]
      rw [map_sub, map_sub, hV_e0, hH_comp]
    rw [hr_decomp, hV_rhs] at hVr_star
    have hHy : (fgmresH A b x₀ P (k + 1)).toEuclideanLin y_star =
        WithLp.toLp 2 fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then β else 0 :=
      (sub_eq_zero.mp hVr_star).symm
    have hdet := (fgmresH A b x₀ P (k + 1)).isUnit_iff_isUnit_det.mp hunit
    calc y_star = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).toEuclideanLin y_star :=
          (toEuclideanLin_one_apply y_star).symm
      _ = ((fgmresH A b x₀ P (k + 1))⁻¹ * fgmresH A b x₀ P (k + 1)).toEuclideanLin y_star := by
          rw [(fgmresH A b x₀ P (k + 1)).nonsing_inv_mul hdet]
      _ = (fgmresH A b x₀ P (k + 1))⁻¹.toEuclideanLin
            ((fgmresH A b x₀ P (k + 1)).toEuclideanLin y_star) := toEuclideanLin_mul_apply _ _ _
      _ = ffomCoeff A b x₀ P (k + 1) := by rw [hHy, ffomCoeff_def]
  have hffom_eq : ffomResidual A b x₀ P (k + 1) = r_star := by
    rw [ffomResidual_def, ffomIter_def, ← hy_star]
  have hsq_eq : ‖r_star‖ ^ 2 = α₀ * ‖rₘ‖ ^ 2 := by
    have h_inner_m : inner ℂ rₘ ((α₀ : ℂ) • rₘ + (1 - (α₀ : ℂ)) • rₖ) =
        (α₀ : ℂ) * inner ℂ rₘ rₘ + (1 - (α₀ : ℂ)) * (‖rₘ‖ ^ 2 : ℂ) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hsucc]
    have h_inner : inner ℂ r_star r_star =
        (α₀ : ℂ) * ((α₀ : ℂ) * inner ℂ rₘ rₘ + (1 - (α₀ : ℂ)) * (‖rₘ‖ ^ 2 : ℂ)) := by
      have h0 : inner ℂ ((α₀ : ℂ) • rₘ + (1 - (α₀ : ℂ)) • rₖ) r_star =
          (α₀ : ℂ) * ((α₀ : ℂ) * inner ℂ rₘ rₘ + (1 - (α₀ : ℂ)) * (‖rₘ‖ ^ 2 : ℂ)) := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hrk_inner_rstar, mul_zero,
          add_zero, Complex.conj_ofReal, hr_star_eq, h_inner_m]
      rwa [← hr_star_eq] at h0
    have h_re : ‖r_star‖ * ‖r_star‖ =
        α₀ * (α₀ * (‖rₘ‖ * ‖rₘ‖) + (1 - α₀) * (‖rₘ‖ * ‖rₘ‖)) := by
      simpa [sq] using congr_arg Complex.re h_inner
    simp only [sq]; rw [h_re]; ring
  have hsq_div : ‖r_star‖ ^ 2 = ‖rₘ‖ ^ 2 / (1 - (‖rₘ‖ / ‖rₖ‖) ^ 2) := by
    rw [hsq_eq]; simp only [α₀]
    have hrk_ne := hrk_pos.ne'; have hden_ne := hden_pos.ne'; field_simp
  rw [hffom_eq, ← Real.sqrt_sq (norm_nonneg r_star), hsq_div,
    Real.sqrt_div (sq_nonneg ‖rₘ‖), Real.sqrt_sq (norm_nonneg rₘ)]

end ConvergenceIdentities

end Papers.arxiv_2604_27971
