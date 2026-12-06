module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Papers.arxiv_2602_14786.Defs
public import Papers.arxiv_2602_14786.KrylovHelpers

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# Randomized Global Arnoldi (RGl-Arnoldi) and Sketched Global GMRES Optimality

Formalization of Section 3.2 of `arXiv:2602.14786v3` (`main.tex`):
1. **Constructive RGl-Arnoldi Modified Gram--Schmidt iteration (Algorithms 1 and 2)**:
   simultaneous generation of unsketched Arnoldi blocks $Q_r \in \mathbb{R}^{n \times s}$
   (`rglArnoldiVec`) and sketched blocks $S_r = \Theta Q_r \in \mathbb{R}^{\ell \times s}$
   (`rglSketchVec`) via sequential Modified Gram--Schmidt in the Frobenius inner product on
   $\mathbb{R}^{\ell \times s}$, Hessenberg matrices `rglArnoldiE` ($E_k$) and `rglArnoldiEBar`
   ($\bar{E}_k$), and unconditional sketching invariants `rglSketchVec_eq_mul` and
   `rglArnoldiSketchRes_eq_mul`.
2. **RGl-Arnoldi algebraic relations and basis properties**:
   upper-Hessenberg structure `isUpperHessenberg_rglArnoldiE`, step identity
   `rglArnoldi_step_eq`, extended block relation `rglArnoldi_blockHoriz_eq`
   ($A \mathcal{Q}_k = \mathcal{Q}_{k+1} \diamond \bar{E}_k$), split block decomposition
   `rglArnoldi_blockHoriz_split_eq`, and under `IsRGlArnoldiNonBreakdown`, $F$-orthonormality of
   $(S_0, \dots, S_k)$ (`isFOrthonormal_rglSketchBasis`), $\Theta$-orthonormality of
   $(Q_0, \dots, Q_k)$ (`isThetaOrthonormal_rglArnoldiBasis`), and global Krylov span identities
   (`span_rglArnoldiBasis_eq`, `span_rglArnoldiBasis_succ_eq`).
3. **RGl-GMRES sketched residual minimization and Petrov--Galerkin orthogonality**:
   reduction of $\|\Theta (B - A (X_0 + \sum_{i=0}^{k-1} z_i Q_i))\|_F$ to
   $\|\beta e_1 - \bar{E}_k z\|_2$ (`sketched_norm_residual_rglArnoldi_eq`), equivalence between
   sketched residual minimization
   `IsRGlGMRESSol` and Definition 3.4 sketched
   Petrov--Galerkin orthogonality (`isRGlGMRESSol_iff_isSketchedOrthogonal` and
   `isRGlGMRESSol_iff_forall_pow_isSketchedOrthogonal`), and Moore--Penrose pseudoinverse
   existence `exists_isRGlGMRESSol`.

## Main declarations

- `Papers.arxiv_2602_14786.rglArnoldiStep`, `Papers.arxiv_2602_14786.rglArnoldiVec`,
  `Papers.arxiv_2602_14786.rglSketchVec`, `Papers.arxiv_2602_14786.rglArnoldiColCoeff`,
  `Papers.arxiv_2602_14786.rglArnoldiRes`, `Papers.arxiv_2602_14786.rglArnoldiSketchRes`,
  `Papers.arxiv_2602_14786.rglArnoldiSubdiag`, `Papers.arxiv_2602_14786.rglArnoldiBasis`,
  `Papers.arxiv_2602_14786.rglSketchBasis`, `Papers.arxiv_2602_14786.rglArnoldiE`,
  `Papers.arxiv_2602_14786.rglArnoldiEBar`.
- `Papers.arxiv_2602_14786.rglSketchVec_eq_mul`,
  `Papers.arxiv_2602_14786.rglArnoldiSketchRes_eq_mul`.
- `Papers.arxiv_2602_14786.isUpperHessenberg_rglArnoldiE`,
  `Papers.arxiv_2602_14786.rglArnoldi_step_eq`,
  `Papers.arxiv_2602_14786.rglArnoldi_blockHoriz_eq`,
  `Papers.arxiv_2602_14786.rglArnoldi_blockHoriz_split_eq`.
- `Papers.arxiv_2602_14786.IsRGlArnoldiNonBreakdown`,
  `Papers.arxiv_2602_14786.isFOrthonormal_rglSketchBasis`,
  `Papers.arxiv_2602_14786.isThetaOrthonormal_rglArnoldiBasis`,
  `Papers.arxiv_2602_14786.span_rglArnoldiBasis_eq`,
  `Papers.arxiv_2602_14786.span_rglArnoldiBasis_succ_eq`.
- `Papers.arxiv_2602_14786.sketched_norm_residual_rglArnoldi_eq`,
  `Papers.arxiv_2602_14786.IsRGlGMRESSol`,
  `Papers.arxiv_2602_14786.isRGlGMRESSol_iff_isSketchedOrthogonal`,
  `Papers.arxiv_2602_14786.isRGlGMRESSol_iff_forall_pow_isSketchedOrthogonal`,
  `Papers.arxiv_2602_14786.rglGMRESLeastSquaresCoeff`,
  `Papers.arxiv_2602_14786.rglGMRESIterate`,
  `Papers.arxiv_2602_14786.exists_isRGlGMRESSol`.

## Source correspondence

- `main.tex` (`arXiv:2602.14786v3`), Section 3.2:
  - Algorithm 1 and Algorithm 2 (RGl-Arnoldi loop):
    `rglArnoldiStep`, `rglArnoldiVec`, `rglSketchVec`, `rglArnoldiColCoeff`, `rglArnoldiRes`,
    `rglArnoldiSketchRes`, `rglArnoldiSubdiag`, `rglArnoldiE`, `rglArnoldiEBar`.
  - Equation: `isUpperHessenberg_rglArnoldiE`, `rglArnoldi_step_eq`,
    `rglArnoldi_blockHoriz_eq`, `rglArnoldi_blockHoriz_split_eq`,
    `isFOrthonormal_rglSketchBasis`, `isThetaOrthonormal_rglArnoldiBasis`,
    `span_rglArnoldiBasis_eq`.
  - Equation: `sketched_norm_residual_rglArnoldi_eq`.
  - Definition 3.4 and Equation: `IsRGlGMRESSol`,
    `isRGlGMRESSol_iff_isSketchedOrthogonal`, `isRGlGMRESSol_iff_forall_pow_isSketchedOrthogonal`.
  - Algorithm 2 (steps 17–18):
    `rglGMRESLeastSquaresCoeff`, `rglGMRESIterate`, `exists_isRGlGMRESSol`.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Constructive RGl-Arnoldi Modified Gram--Schmidt Iteration -/

section RGlArnoldiDef

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]

/-- Simultaneous constructive Modified Gram--Schmidt RGl-Arnoldi step sequence
$(Q_r, S_r)_{r \in \mathbb{N}} \in \mathbb{R}^{n \times s} \times \mathbb{R}^{\ell \times s}$
(Algorithms 1 and 2, Section 3.2). -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiStep (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) :
    ℕ → Matrix n s ℝ × Matrix ℓ s ℝ
  | 0 => (‖Θ * R₀‖⁻¹ • R₀, ‖Θ * R₀‖⁻¹ • (Θ * R₀))
  | r + 1 =>
    let S : Fin (r + 1) → Matrix ℓ s ℝ := fun t ↦ (rglArnoldiStep A Θ R₀ t).2
    let W : Matrix n s ℝ := A * (rglArnoldiStep A Θ R₀ r).1
    let Z : Matrix ℓ s ℝ := Θ * W
    let c : Fin (r + 1) → ℝ := mgsCoeff ℝ S Z
    let Wres : Matrix n s ℝ := W - ∑ t : Fin (r + 1), c t • (rglArnoldiStep A Θ R₀ t).1
    let Zres : Matrix ℓ s ℝ := mgsFinalRes ℝ S Z
    (‖Zres‖⁻¹ • Wres, ‖Zres‖⁻¹ • Zres)
termination_by k => k
decreasing_by all_goals omega

/-- The $r$-th unsketched RGl-Arnoldi basis block $Q_r \in \mathbb{R}^{n \times s}$. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiVec (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : Matrix n s ℝ :=
  (rglArnoldiStep A Θ R₀ r).1

/-- The $r$-th sketched RGl-Arnoldi basis block $S_r \in \mathbb{R}^{\ell \times s}$. -/
@[nolint defsWithUnderscore]
noncomputable def rglSketchVec (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : Matrix ℓ s ℝ :=
  (rglArnoldiStep A Θ R₀ r).2

/-- Modified Gram--Schmidt projection column $E_{\bullet, r} \in \mathbb{R}^{r + 1}$ at step $r$,
orthogonalizing $\Theta A Q_r$ against $(S_0, \dots, S_r)$. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiColCoeff (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : Fin (r + 1) → ℝ :=
  mgsCoeff ℝ (fun t : Fin (r + 1) ↦ rglSketchVec A Θ R₀ t)
    (Θ * (A * rglArnoldiVec A Θ R₀ r))

/-- Definitional expansion of `rglArnoldiColCoeff`. -/
theorem rglArnoldiColCoeff_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) :
    rglArnoldiColCoeff A Θ R₀ r =
      mgsCoeff ℝ (fun t : Fin (r + 1) ↦ rglSketchVec A Θ R₀ t)
        (Θ * (A * rglArnoldiVec A Θ R₀ r)) := by rfl

/-- Unnormalized unsketched RGl-Arnoldi residual
$W_{\mathrm{res}, r} = A Q_r - \sum_{t=0}^r E_{t, r} Q_t \in \mathbb{R}^{n \times s}$. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiRes (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : Matrix n s ℝ :=
  A * rglArnoldiVec A Θ R₀ r -
    ∑ t : Fin (r + 1), rglArnoldiColCoeff A Θ R₀ r t • rglArnoldiVec A Θ R₀ t

/-- Definitional expansion of `rglArnoldiRes`. -/
theorem rglArnoldiRes_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    rglArnoldiRes A Θ R₀ r =
      A * rglArnoldiVec A Θ R₀ r -
        ∑ t : Fin (r + 1), rglArnoldiColCoeff A Θ R₀ r t • rglArnoldiVec A Θ R₀ t := by rfl

/-- Unnormalized sketched RGl-Arnoldi residual $Z_{\mathrm{res}, r} \in \mathbb{R}^{\ell \times s}$
from the MGS sweep of $\Theta A Q_r$ against $(S_0, \dots, S_r)$. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiSketchRes (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : Matrix ℓ s ℝ :=
  mgsFinalRes ℝ (fun t : Fin (r + 1) ↦ rglSketchVec A Θ R₀ t)
    (Θ * (A * rglArnoldiVec A Θ R₀ r))

/-- Definitional expansion of `rglArnoldiSketchRes`. -/
theorem rglArnoldiSketchRes_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) :
    rglArnoldiSketchRes A Θ R₀ r =
      mgsFinalRes ℝ (fun t : Fin (r + 1) ↦ rglSketchVec A Θ R₀ t)
        (Θ * (A * rglArnoldiVec A Θ R₀ r)) := by rfl

/-- Subdiagonal entry $E_{r+1, r} = \|Z_{\mathrm{res}, r}\|_F \in \mathbb{R}$ at step $r$. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiSubdiag (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) : ℝ :=
  ‖rglArnoldiSketchRes A Θ R₀ r‖

/-- Definitional expansion of `rglArnoldiSubdiag`. -/
theorem rglArnoldiSubdiag_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) :
    rglArnoldiSubdiag A Θ R₀ r = ‖rglArnoldiSketchRes A Θ R₀ r‖ := by rfl

/-- Initial unsketched RGl-Arnoldi block $Q_0 = \|\Theta R_0\|_F^{-1} R_0$. -/
@[simp, grind =]
theorem rglArnoldiVec_zero (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) :
    rglArnoldiVec A Θ R₀ 0 = ‖Θ * R₀‖⁻¹ • R₀ := by
  rw [rglArnoldiVec, rglArnoldiStep]

/-- Initial sketched RGl-Arnoldi block $S_0 = \|\Theta R_0\|_F^{-1} (\Theta R_0)$. -/
@[simp, grind =]
theorem rglSketchVec_zero (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) :
    rglSketchVec A Θ R₀ 0 = ‖Θ * R₀‖⁻¹ • (Θ * R₀) := by
  rw [rglSketchVec, rglArnoldiStep]

/-- Stepwise unsketched RGl-Arnoldi recurrence $Q_{r+1} = E_{r+1, r}^{-1} W_{\mathrm{res}, r}$. -/
@[simp, grind =]
theorem rglArnoldiVec_succ (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    rglArnoldiVec A Θ R₀ (r + 1) =
      (rglArnoldiSubdiag A Θ R₀ r)⁻¹ • rglArnoldiRes A Θ R₀ r := by
  rw [rglArnoldiVec, rglArnoldiStep]
  rfl

/-- Stepwise sketched RGl-Arnoldi recurrence $S_{r+1} = E_{r+1, r}^{-1} Z_{\mathrm{res}, r}$. -/
@[simp, grind =]
theorem rglSketchVec_succ (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    rglSketchVec A Θ R₀ (r + 1) =
      (rglArnoldiSubdiag A Θ R₀ r)⁻¹ • rglArnoldiSketchRes A Θ R₀ r := by
  rw [rglSketchVec, rglArnoldiStep]
  rfl

/-- Tuple $(Q_0, \dots, Q_{k-1})$ of the first $k$ unsketched RGl-Arnoldi basis blocks. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiBasis (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) : Fin k → Matrix n s ℝ :=
  fun i ↦ rglArnoldiVec A Θ R₀ i

/-- Evaluation of `rglArnoldiBasis` at index `i`. -/
theorem rglArnoldiBasis_apply (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) (i : Fin k) :
    rglArnoldiBasis A Θ R₀ k i = rglArnoldiVec A Θ R₀ i := by rfl

/-- Tuple $(S_0, \dots, S_{k-1})$ of the first $k$ sketched RGl-Arnoldi basis blocks. -/
@[nolint defsWithUnderscore]
noncomputable def rglSketchBasis (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) : Fin k → Matrix ℓ s ℝ :=
  fun i ↦ rglSketchVec A Θ R₀ i

/-- Evaluation of `rglSketchBasis` at index `i`. -/
theorem rglSketchBasis_apply (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) (i : Fin k) :
    rglSketchBasis A Θ R₀ k i = rglSketchVec A Θ R₀ i := by rfl

/-- Square $k \times k$ upper-Hessenberg matrix $E_k \in \mathbb{R}^{k \times k}$ generated by $k$
steps of RGl-Arnoldi. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiE (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) then rglArnoldiColCoeff A Θ R₀ j ⟨i, Nat.lt_succ_of_le h⟩
    else if (i : ℕ) = (j : ℕ) + 1 then rglArnoldiSubdiag A Θ R₀ j
    else 0

/-- Definitional expansion of `rglArnoldiE`. -/
theorem rglArnoldiE_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    rglArnoldiE A Θ R₀ k = Matrix.of fun (i j : Fin k) ↦
      if h : (i : ℕ) ≤ (j : ℕ) then rglArnoldiColCoeff A Θ R₀ j ⟨i, Nat.lt_succ_of_le h⟩
      else if (i : ℕ) = (j : ℕ) + 1 then rglArnoldiSubdiag A Θ R₀ j
      else 0 := by rfl

/-- Extended $(k + 1) \times k$ upper-Hessenberg matrix $\bar{E}_k \in \mathbb{R}^{(k+1) \times k}$
generated by $k$ steps of RGl-Arnoldi. -/
@[nolint defsWithUnderscore]
noncomputable def rglArnoldiEBar (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) ≤ (j : ℕ) then rglArnoldiColCoeff A Θ R₀ j ⟨i, Nat.lt_succ_of_le h⟩
    else if (i : ℕ) = (j : ℕ) + 1 then rglArnoldiSubdiag A Θ R₀ j
    else 0

/-- Definitional expansion of `rglArnoldiEBar`. -/
theorem rglArnoldiEBar_def (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (k : ℕ) :
    rglArnoldiEBar A Θ R₀ k = Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if h : (i : ℕ) ≤ (j : ℕ) then rglArnoldiColCoeff A Θ R₀ j ⟨i, Nat.lt_succ_of_le h⟩
      else if (i : ℕ) = (j : ℕ) + 1 then rglArnoldiSubdiag A Θ R₀ j
      else 0 := by rfl

@[simp, grind =]
theorem rglArnoldiEBar_castSucc (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) (i j : Fin k) :
    rglArnoldiEBar A Θ R₀ k i.castSucc j = rglArnoldiE A Θ R₀ k i j := by rfl

@[simp, grind =]
theorem rglArnoldiEBar_last (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) (j : Fin k) :
    rglArnoldiEBar A Θ R₀ k (Fin.last k) j =
      if (j : ℕ) + 1 = k then rglArnoldiSubdiag A Θ R₀ (k - 1) else 0 := by
  have hnot : ¬ k ≤ (j : ℕ) := Nat.not_le_of_gt j.2
  simp only [rglArnoldiEBar_def, Matrix.of_apply, Fin.val_last, hnot, ↓reduceDIte]
  split_ifs with h1 h2
  · congr 2; omega
  · omega
  · omega
  · rfl

private lemma rglArnoldiSketchRes_eq_mul_of_lt {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {R₀ : Matrix n s ℝ} {r : ℕ}
    (ih : ∀ t < r + 1, rglSketchVec A Θ R₀ t = Θ * rglArnoldiVec A Θ R₀ t) :
    rglArnoldiSketchRes A Θ R₀ r = Θ * rglArnoldiRes A Θ R₀ r := by
  rw [rglArnoldiSketchRes_def, mgsFinalRes_eq_sub_sum, rglArnoldiRes_def,
    Matrix.mul_sub, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ih t t.2, Matrix.mul_smul]
  set c := mgsCoeff ℝ (fun t ↦ rglSketchVec A Θ R₀ ↑t)
    (Θ * (A * rglArnoldiVec A Θ R₀ r)) t
  set M := Θ * rglArnoldiVec A Θ R₀ ↑t
  have hdiff : ∀ B : Matrix ℓ s ℝ,
      ⟪@HSMul.hSMul ℝ (Matrix ℓ s ℝ) (Matrix ℓ s ℝ)
        (@instHSMul ℝ (Matrix ℓ s ℝ) Matrix.frobeniusInnerProductSpace.toDistribMulAction.toSMul)
        c M - c • M, B⟫_ℝ = 0 := by
    intro B
    rw [inner_sub_left,
      @inner_smul_left ℝ (Matrix ℓ s ℝ) _ _ Matrix.frobeniusInnerProductSpace M B c,
      Matrix.frobenius_inner_smul_left, conj_trivial, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))

/-- Unconditional sketching invariant $S_r = \Theta Q_r$ for every step $r \in \mathbb{N}$. -/
theorem rglSketchVec_eq_mul (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ) (r : ℕ) :
    rglSketchVec A Θ R₀ r = Θ * rglArnoldiVec A Θ R₀ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · rw [rglSketchVec_zero, rglArnoldiVec_zero, Matrix.mul_smul]
    · rw [rglSketchVec_succ, rglArnoldiVec_succ,
        rglArnoldiSketchRes_eq_mul_of_lt fun t ht ↦ ih t ht, Matrix.mul_smul]

/-- Unconditional sketching invariant $Z_{\mathrm{res}, r} = \Theta W_{\mathrm{res}, r}$ for
every step $r \in \mathbb{N}$. -/
theorem rglArnoldiSketchRes_eq_mul (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (r : ℕ) :
    rglArnoldiSketchRes A Θ R₀ r = Θ * rglArnoldiRes A Θ R₀ r :=
  rglArnoldiSketchRes_eq_mul_of_lt fun t _ ↦ rglSketchVec_eq_mul A Θ R₀ t

end RGlArnoldiDef

/-! ### 2. RGl-Arnoldi Relations and Basis Properties -/

section RGlArnoldiRelations

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]

/-- Non-breakdown predicate for $k$ steps of RGl-Arnoldi: $\Theta R_0 \ne 0$ and every subdiagonal
norm $E_{i+1, i} = \|Z_{\mathrm{res}, i}\|_F$ ($i < k$) is nonzero. -/
@[expose, nolint defsWithUnderscore]
def IsRGlArnoldiNonBreakdown (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) : Prop :=
  Θ * R₀ ≠ 0 ∧ ∀ i : Fin k, rglArnoldiSubdiag A Θ R₀ i ≠ 0

/-- Prefix restriction of `IsRGlArnoldiNonBreakdown` from `k + 1` to `k`. -/
theorem IsRGlArnoldiNonBreakdown.of_succ {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ (k + 1)) :
    IsRGlArnoldiNonBreakdown A Θ R₀ k :=
  ⟨hnb.1, fun i ↦ hnb.2 i.castSucc⟩

/-- For every $k \in \mathbb{N}$, `rglArnoldiE A Θ R₀ k` is upper Hessenberg unconditionally. -/
theorem isUpperHessenberg_rglArnoldiE (A : Matrix n n ℝ) (Θ : Matrix ℓ n ℝ) (R₀ : Matrix n s ℝ)
    (k : ℕ) :
    (rglArnoldiE A Θ R₀ k).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  have hnot : ¬ i ≤ j := by omega
  have hne : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [rglArnoldiE_def, hnot, hne]

/-- Step-by-step RGl-Arnoldi recurrence when $E_{r+1, r} \ne 0$:
$A Q_r = \sum_{t=0}^r E_{t, r} Q_t + E_{r+1, r} Q_{r+1}$. -/
theorem rglArnoldi_step_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ} {r : ℕ}
    (hsub : rglArnoldiSubdiag A Θ R₀ r ≠ 0) :
    A * rglArnoldiVec A Θ R₀ r =
      (∑ t : Fin (r + 1), rglArnoldiColCoeff A Θ R₀ r t • rglArnoldiVec A Θ R₀ t) +
        rglArnoldiSubdiag A Θ R₀ r • rglArnoldiVec A Θ R₀ (r + 1) := by
  rw [rglArnoldiVec_succ, smul_inv_smul₀ hsub, rglArnoldiRes_def, add_sub_cancel]

/-- Block-wise RGl-Arnoldi identity: under `IsRGlArnoldiNonBreakdown A Θ R₀ k`, for every
$j \in \mathrm{Fin}\,k$, $(\mathcal{Q}_{k+1} \diamond \bar{E}_k)_j = A Q_j$. -/
theorem rglArnoldi_diamondMul_eBar_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) (j : Fin k) :
    diamondMul (rglArnoldiBasis A Θ R₀ (k + 1)) (rglArnoldiEBar A Θ R₀ k) j =
      A * rglArnoldiVec A Θ R₀ j := by
  have hj1 : (j : ℕ) + 1 < k + 1 := Nat.succ_lt_succ j.2
  let lastIdx : Fin (k + 1) := ⟨(j : ℕ) + 1, hj1⟩
  let s₁ : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ (i : ℕ) ≤ (j : ℕ)
  have hnot_mem : lastIdx ∉ s₁ := by simp [lastIdx, s₁]
  have hsub :
      (∑ i : Fin (k + 1), rglArnoldiEBar A Θ R₀ k i j • rglArnoldiVec A Θ R₀ i) =
        ∑ i ∈ insert lastIdx s₁,
          rglArnoldiEBar A Θ R₀ k i j • rglArnoldiVec A Θ R₀ i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [Finset.mem_insert, Finset.mem_filter, not_or] at hi
    have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi.1 (Fin.ext h)
    have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := fun h ↦ hi.2 ⟨Finset.mem_univ _, h⟩
    simp [rglArnoldiEBar_def, hnot, hne]
  have hcast :
      (∑ i ∈ s₁, rglArnoldiEBar A Θ R₀ k i j • rglArnoldiVec A Θ R₀ i) =
        ∑ t : Fin ((j : ℕ) + 1),
          rglArnoldiColCoeff A Θ R₀ j t • rglArnoldiVec A Θ R₀ t := by
    refine (Finset.sum_bij
      (fun (t : Fin ((j : ℕ) + 1)) _ ↦ (⟨t.1, Nat.lt_trans t.2 hj1⟩ : Fin (k + 1)))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp t.2⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun i hi ↦ ⟨⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun t _ ↦ by
        have hle : (t : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp t.2
        simp [rglArnoldiEBar_def, hle])).symm
  simp only [diamondMul_apply, rglArnoldiBasis_apply, rglArnoldi_step_eq (hnb.2 j), hsub,
    Finset.sum_insert hnot_mem, hcast, add_comm]
  congr 1
  have hnot : ¬ ((j : ℕ) + 1 ≤ (j : ℕ)) := Nat.not_succ_le_self _
  simp [lastIdx, rglArnoldiEBar_def, hnot]

/-- Extended block RGl-Arnoldi relation $A \mathcal{Q}_k = \mathcal{Q}_{k+1} \diamond \bar{E}_k$
under `IsRGlArnoldiNonBreakdown A Θ R₀ k`. -/
theorem rglArnoldi_blockHoriz_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    A * Matrix.blockHorizontal (rglArnoldiBasis A Θ R₀ k) =
      Matrix.blockHorizontal
        (diamondMul (rglArnoldiBasis A Θ R₀ (k + 1)) (rglArnoldiEBar A Θ R₀ k)) := by
  ext row ⟨j, col⟩
  simp only [Matrix.mul_blockHorizontal_left, Matrix.blockHorizontal_apply, rglArnoldiBasis_apply,
    rglArnoldi_diamondMul_eBar_eq hnb j]

/-- Split block RGl-Arnoldi relation
$A \mathcal{Q}_k = \mathcal{Q}_k \diamond E_k + [0, \dots, 0, E_{k, k-1} Q_k]$
under `IsRGlArnoldiNonBreakdown A Θ R₀ k`. -/
theorem rglArnoldi_blockHoriz_split_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    A * Matrix.blockHorizontal (rglArnoldiBasis A Θ R₀ k) =
      Matrix.blockHorizontal (diamondMul (rglArnoldiBasis A Θ R₀ k) (rglArnoldiE A Θ R₀ k)) +
        Matrix.blockHorizontal fun j : Fin k ↦
          if (j : ℕ) + 1 = k then rglArnoldiSubdiag A Θ R₀ (k - 1) • rglArnoldiVec A Θ R₀ k
          else 0 := by
  rw [rglArnoldi_blockHoriz_eq hnb]
  ext row ⟨j, col⟩
  simp only [Matrix.blockHorizontal_apply, diamondMul_apply, Fin.sum_univ_castSucc,
    rglArnoldiBasis_apply, Fin.val_castSucc, rglArnoldiEBar_castSucc, Fin.val_last,
    rglArnoldiEBar_last, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  split_ifs with hj
  · rfl
  · simp

private lemma orthonormal_rglSketchBasis_of_le {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {R₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    ∀ m ≤ k, Orthonormal ℝ (rglSketchBasis A Θ R₀ (m + 1))
  | 0, _ => by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · fin_cases i
      simp only [rglSketchBasis_apply, rglSketchVec_zero]
      exact norm_smul_inv_norm hnb.1
    · fin_cases i; fin_cases j; exact absurd rfl hij
  | m + 1, hm => by
    have ih : Orthonormal ℝ (rglSketchBasis A Θ R₀ (m + 1)) :=
      orthonormal_rglSketchBasis_of_le hnb m (Nat.le_of_succ_le hm)
    have hres_ne : rglArnoldiSketchRes A Θ R₀ m ≠ 0 := norm_ne_zero_iff.mp (hnb.2 ⟨m, hm⟩)
    have hnorm_last : ‖rglSketchVec A Θ R₀ (m + 1)‖ = 1 := by
      rw [rglSketchVec_succ, rglArnoldiSubdiag_def]
      exact norm_smul_inv_norm hres_ne
    have horth_last : ∀ i : Fin (m + 1),
        ⟪rglSketchVec A Θ R₀ i, rglSketchVec A Θ R₀ (m + 1)⟫_ℝ = 0 := by
      intro i
      rw [rglSketchVec_succ, ← frobeniusInner_eq_inner, frobeniusInner_smul_right,
        frobeniusInner_eq_inner, rglArnoldiSketchRes_def]
      have h0 := inner_mgsFinalRes_eq_zero ℝ ih
        (Θ * (A * rglArnoldiVec A Θ R₀ m)) i
      simp only [rglSketchBasis_apply] at h0
      change (rglArnoldiSubdiag A Θ R₀ m)⁻¹ *
        ⟪rglSketchVec A Θ R₀ i, mgsFinalRes ℝ (rglSketchBasis A Θ R₀ (m + 1))
          (Θ * (A * rglArnoldiVec A Θ R₀ m))⟫_ℝ = 0
      rw [h0, mul_zero]
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa [rglSketchBasis_apply] using hnorm_last
      | cast i' => simpa [rglSketchBasis_apply] using ih.1 i'
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j' =>
          simp only [rglSketchBasis_apply, Fin.val_last, Fin.val_castSucc]
          rw [real_inner_comm]
          exact horth_last j'
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          simp only [rglSketchBasis_apply, Fin.val_last, Fin.val_castSucc]
          exact horth_last i'
        | cast j' =>
          simpa [rglSketchBasis_apply] using ih.2 (fun h ↦ hij (congr_arg Fin.castSucc h))

/-- Under `IsRGlArnoldiNonBreakdown A Θ R₀ k`, $(S_0, \dots, S_k)$ is $F$-orthonormal. -/
theorem isFOrthonormal_rglSketchBasis {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    Matrix.IsFrobeniusOrthonormal (rglSketchBasis A Θ R₀ (k + 1)) :=
  (isFrobeniusOrthonormal_iff_orthonormal _).mpr (orthonormal_rglSketchBasis_of_le hnb k le_rfl)

/-- Under `IsRGlArnoldiNonBreakdown A Θ R₀ k`, $(Q_0, \dots, Q_k)$ is $\Theta$-orthonormal. -/
theorem isThetaOrthonormal_rglArnoldiBasis {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {R₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    IsThetaOrthonormal Θ (rglArnoldiBasis A Θ R₀ (k + 1)) := by
  rw [isThetaOrthonormal_iff, Matrix.isFrobeniusOrthonormal_iff]
  have hF := Matrix.isFrobeniusOrthonormal_iff.mp (isFOrthonormal_rglSketchBasis hnb)
  intro i j
  simpa only [rglSketchBasis_apply, rglArnoldiBasis_apply, rglSketchVec_eq_mul] using hF i j

private lemma span_rglArnoldiBasis_le_globalKrylov {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {R₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    ∀ m ≤ k, Submodule.span ℝ (Set.range (rglArnoldiBasis A Θ R₀ (m + 1))) ≤
      globalKrylovSubspace A R₀ (m + 1)
  | 0, _ => by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    simp only [rglArnoldiBasis_apply, rglArnoldiVec_zero]
    rw [globalKrylovSubspace_def]
    exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self (Nat.succ_pos 0))
  | m + 1, hm => by
    have ih := span_rglArnoldiBasis_le_globalKrylov hnb m (Nat.le_of_succ_le hm)
    have hmono : globalKrylovSubspace A R₀ (m + 1) ≤ globalKrylovSubspace A R₀ (m + 2) := by
      rw [globalKrylovSubspace_def, globalKrylovSubspace_def]
      exact Module.End.krylovSubspace_mono (Matrix.mulLeftLinearMap ℝ s A) R₀ (Nat.le_succ (m + 1))
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | cast i' => exact hmono (ih (Submodule.subset_span ⟨i', rfl⟩))
    | last =>
      simp only [rglArnoldiBasis_apply, Fin.val_last, rglArnoldiVec_succ, rglArnoldiRes_def]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun t _ ↦ ?_))
      · exact mul_mem_globalKrylovSubspace_succ (ih (Submodule.subset_span ⟨Fin.last m, rfl⟩))
      · exact Submodule.smul_mem _ _ (hmono (ih (Submodule.subset_span ⟨t, rfl⟩)))

private lemma pow_mulLeftLinearMap_mem_span_rglArnoldiBasis {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {R₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    ∀ r ≤ k, (Matrix.mulLeftLinearMap ℝ s A ^ r) R₀ ∈
      Submodule.span ℝ (Set.range (rglArnoldiBasis A Θ R₀ (r + 1)))
  | 0, _ => by
    have h0 : ‖Θ * R₀‖ ≠ 0 := norm_ne_zero_iff.mpr hnb.1
    rw [pow_zero, one_apply_eq_self]
    have hmem0 : rglArnoldiBasis A Θ R₀ (0 + 1) 0 ∈
        Submodule.span ℝ (Set.range (rglArnoldiBasis A Θ R₀ (0 + 1))) :=
      Submodule.subset_span ⟨0, rfl⟩
    simpa [rglArnoldiBasis_apply, rglArnoldiVec_zero, smul_smul, mul_inv_cancel₀ h0] using
      Submodule.smul_mem _ ‖Θ * R₀‖ hmem0
  | r + 1, hr => by
    have ih := pow_mulLeftLinearMap_mem_span_rglArnoldiBasis hnb r (Nat.le_of_succ_le hr)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ih
    have hpow :
        (Matrix.mulLeftLinearMap ℝ s A ^ (r + 1)) R₀ =
          A * (Matrix.mulLeftLinearMap ℝ s A ^ r) R₀ := by
      rw [pow_succ', mul_apply_eq_comp, Matrix.mulLeftLinearMap_apply]
    rw [hpow, ← hc, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    let tk : Fin k := ⟨t, Nat.lt_of_lt_of_le t.2 hr⟩
    have ht_lt : (tk : ℕ) < r + 1 := t.2
    rw [Matrix.mul_smul, rglArnoldiBasis_apply, rglArnoldi_step_eq (hnb.2 tk)]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨u, Nat.lt_of_lt_of_le u.2 (Nat.succ_le_succ ht_lt.le)⟩, rfl⟩))
      (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨(tk : ℕ) + 1, Nat.succ_lt_succ ht_lt⟩, rfl⟩)))

/-- Under `IsRGlArnoldiNonBreakdown A Θ R₀ k`, $(Q_0, \dots, Q_k)$ spans
$\mathcal{K}_{k+1}(A, R_0)$. -/
theorem span_rglArnoldiBasis_succ_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    Submodule.span ℝ (Set.range (rglArnoldiBasis A Θ R₀ (k + 1))) =
      globalKrylovSubspace A R₀ (k + 1) := by
  refine le_antisymm (span_rglArnoldiBasis_le_globalKrylov hnb k le_rfl) ?_
  rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨r, hr, rfl⟩
  have hlt : r ≤ k := Nat.lt_succ_iff.mp (Set.mem_Iio.mp hr)
  refine Submodule.span_mono ?_ (pow_mulLeftLinearMap_mem_span_rglArnoldiBasis hnb r hlt)
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hlt)⟩, rfl⟩

/-- Under `IsRGlArnoldiNonBreakdown A Θ R₀ k`, $(Q_0, \dots, Q_{k-1})$ spans
$\mathcal{K}_k(A, R_0)$. -/
theorem span_rglArnoldiBasis_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ} {R₀ : Matrix n s ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ R₀ k) :
    Submodule.span ℝ (Set.range (rglArnoldiBasis A Θ R₀ k)) = globalKrylovSubspace A R₀ k := by
  cases k with
  | zero =>
    rw [globalKrylovSubspace_zero, Submodule.span_eq_bot]
    rintro _ ⟨i, _⟩
    exact i.elim0
  | succ m =>
    exact span_rglArnoldiBasis_succ_eq hnb.of_succ

end RGlArnoldiRelations

/-! ### 3. RGl-GMRES Sketched Residual Minimization and Definition 3.4 Orthogonality -/

section RGlGMRES

variable {ℓ n s : Type*} [Fintype ℓ] [Fintype n] [Fintype s]

/-- Sketched residual expansion in the $F$-orthonormal basis $(S_0, \dots, S_k)$:
$\Theta (B - A (X_0 + \sum_{i=0}^{k-1} z_i Q_i)) = \sum_{j=0}^k (\beta e_1 - \bar{E}_k z)_j S_j$.
-/
theorem sketched_residual_rglArnoldi_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {B X₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k)
    (z : Fin k → ℝ) :
    let R₀ := B - A * X₀
    let rhs : Fin (k + 1) → ℝ := ‖Θ * R₀‖ • Pi.single (0 : Fin (k + 1)) (1 : ℝ)
    Θ * (B - A * (X₀ + ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i)) =
      ∑ j : Fin (k + 1), (rhs - rglArnoldiEBar A Θ R₀ k *ᵥ z) j • rglSketchVec A Θ R₀ j := by
  intro R₀ rhs
  have hβ : ‖Θ * R₀‖ ≠ 0 := norm_ne_zero_iff.mpr hnb.1
  have hΘR₀ : Θ * R₀ = ∑ j : Fin (k + 1), rhs j • rglSketchVec A Θ R₀ j := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [rhs, rglSketchVec_zero, smul_smul, mul_inv_cancel₀ hβ]
    · intro j _ hj0
      simp [rhs, Pi.single_eq_of_ne hj0]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hsum :
      Θ * (A * ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i) =
        ∑ j : Fin (k + 1), (rglArnoldiEBar A Θ R₀ k *ᵥ z) j • rglSketchVec A Θ R₀ j := by
    rw [Matrix.mul_sum, Matrix.mul_sum]
    have hterm : ∀ i : Fin k,
        Θ * (A * (z i • rglArnoldiVec A Θ R₀ i)) =
          ∑ j : Fin (k + 1),
            (z i * rglArnoldiEBar A Θ R₀ k j i) • rglSketchVec A Θ R₀ j := by
      intro i
      rw [Matrix.mul_smul, Matrix.mul_smul, ← rglArnoldi_diamondMul_eBar_eq hnb i,
        diamondMul_apply, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [rglArnoldiBasis_apply, Matrix.mul_smul, rglSketchVec_eq_mul, smul_smul]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hres : B - A * (X₀ + ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i) =
      R₀ - A * ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i := by
    rw [Matrix.mul_add, ← sub_sub]
  rw [hres, Matrix.mul_sub, hΘR₀, hsum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.sub_apply, sub_smul]

/-- **Sketched residual norm reduction**: under
`IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k`, for every $z \in \mathbb{R}^k$,
$\|\Theta (B - A (X_0 + \sum_{i=0}^{k-1} z_i Q_i))\|_F = \|\beta e_1 - \bar{E}_k z\|_2$. -/
theorem sketched_norm_residual_rglArnoldi_eq {A : Matrix n n ℝ} {Θ : Matrix ℓ n ℝ}
    {B X₀ : Matrix n s ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k)
    (z : Fin k → ℝ) :
    let R₀ := B - A * X₀
    let rhs : Fin (k + 1) → ℝ := ‖Θ * R₀‖ • Pi.single (0 : Fin (k + 1)) (1 : ℝ)
    ‖Θ * (B - A * (X₀ + ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i))‖ =
      ‖WithLp.toLp 2 (rhs - rglArnoldiEBar A Θ R₀ k *ᵥ z)‖ := by
  intro R₀ rhs
  rw [sketched_residual_rglArnoldi_eq hnb z]
  simp_rw [← rglSketchBasis_apply]
  exact Matrix.IsFrobeniusOrthonormal.norm_sum_smul (isFOrthonormal_rglSketchBasis hnb)
    (rhs - rglArnoldiEBar A Θ R₀ k *ᵥ z)

/-- Predicate characterizing an RGl-GMRES solution $X_k^r \in X_0 + \mathcal{K}_k(A, B - A X_0)$
minimizing the sketched residual Frobenius norm $\|\Theta (B - A X)\|_F$ over
$X \in X_0 + \mathcal{K}_k(A, B - A X_0)$. -/
@[expose, nolint defsWithUnderscore]
def IsRGlGMRESSol (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (Θ : Matrix ℓ n ℝ) (k : ℕ)
    (Xkr : Matrix n s ℝ) : Prop :=
  Xkr - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
    ∀ Z ∈ globalKrylovSubspace A (B - A * X₀) k,
      ‖Θ * (B - A * Xkr)‖ ≤ ‖Θ * ((B - A * X₀) - A * Z)‖

/-- **Definition 3.4 (Sketched Petrov--Galerkin orthogonality)**: $X_k^r$ is an
RGl-GMRES solution iff $X_k^r - X_0 \in \mathcal{K}_k(A, B - A X_0)$ and
$B - A X_k^r \perp_\Theta A \mathcal{K}_k(A, B - A X_0)$. -/
theorem isRGlGMRESSol_iff_isSketchedOrthogonal (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ)
    (Θ : Matrix ℓ n ℝ) (k : ℕ) (Xkr : Matrix n s ℝ) :
    IsRGlGMRESSol A B X₀ Θ k Xkr ↔
      Xkr - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
        ∀ Z ∈ globalKrylovSubspace A (B - A * X₀) k,
          IsSketchedOrthogonal Θ (A * Z) (B - A * Xkr) := by
  let R₀ := B - A * X₀
  let Rk := B - A * Xkr
  refine and_congr_right fun hmem ↦ ⟨fun hmin W hW ↦ ?_, fun horth Z hZ ↦ ?_⟩
  · set c : ℝ := ⟪Θ * (A * W), Θ * Rk⟫_ℝ
    set d : ℝ := ‖Θ * (A * W)‖ ^ 2
    set t : ℝ := c / (d + 1)
    have hres_eq : R₀ - A * ((Xkr - X₀) + t • W) = Rk - t • (A * W) := by
      simp only [R₀, Rk, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
      abel
    have hTheta : Θ * (Rk - t • (A * W)) = Θ * Rk - t • (Θ * (A * W)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hle := hmin ((Xkr - X₀) + t • W) (Submodule.add_mem _ hmem (Submodule.smul_mem _ t hW))
    rw [hres_eq, hTheta] at hle
    have hsq : ‖Θ * Rk‖ ^ 2 ≤ ‖Θ * Rk - t • (Θ * (A * W))‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ← frobeniusInner_eq_inner,
      frobeniusInner_smul_right, frobeniusInner_eq_inner, real_inner_comm] at hsq
    have habs : (|t| * ‖Θ * (A * W)‖) ^ 2 = t ^ 2 * d := by rw [mul_pow, sq_abs]
    rw [habs] at hsq
    have hd_nonneg : 0 ≤ d := sq_nonneg _
    have hquad : 2 * t * c ≤ t ^ 2 * d := by linarith
    have hmul : 2 * c ^ 2 * (d + 1) ≤ c ^ 2 * d := by
      have hpos : (0 : ℝ) < (d + 1) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hquad hpos.le
      have h2 : 2 * t * c * (d + 1) ^ 2 = 2 * c ^ 2 * (d + 1) := by
        dsimp [t]; field_simp [show d + 1 ≠ 0 by linarith]
      have h3 : t ^ 2 * d * (d + 1) ^ 2 = c ^ 2 * d := by
        dsimp [t]; field_simp [show d + 1 ≠ 0 by linarith]
      linarith
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    rw [isSketchedOrthogonal_iff, frobeniusInner_eq_inner]
    exact hc0
  · let W := Z - (Xkr - X₀)
    have hW : W ∈ globalKrylovSubspace A R₀ k := Submodule.sub_mem _ hZ hmem
    have hres_eq : Θ * (R₀ - A * Z) = Θ * Rk + -(Θ * (A * W)) := by
      simp only [R₀, Rk, W, Matrix.mul_sub]
      abel
    have hinner0 : ⟪Θ * Rk, -(Θ * (A * W))⟫_ℝ = 0 := by
      rw [inner_neg_right, real_inner_comm, ← frobeniusInner_eq_inner]
      have h0 : frobeniusInner (Θ * (A * W)) (Θ * Rk) = 0 :=
        (isSketchedOrthogonal_iff _ _ _).mp (horth W hW)
      rw [h0, neg_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (Θ * Rk) (-(Θ * (A * W))) hinner0
    rw [← hres_eq, norm_neg] at hpyth
    have hsq : ‖Θ * Rk‖ ^ 2 ≤ ‖Θ * (R₀ - A * Z)‖ ^ 2 := by
      rw [sq, sq, hpyth]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Power-basis form of Definition 3.4: $X_k^r$ is an RGl-GMRES solution iff
$X_k^r - X_0 \in \mathcal{K}_k(A, B - A X_0)$ and
$\langle A^{j+1}(B - A X_0), B - A X_k^r \rangle_\Theta = 0$ for all $j < k$. -/
theorem isRGlGMRESSol_iff_forall_pow_isSketchedOrthogonal [DecidableEq n]
    (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (Θ : Matrix ℓ n ℝ) (k : ℕ) (Xkr : Matrix n s ℝ) :
    IsRGlGMRESSol A B X₀ Θ k Xkr ↔
      Xkr - X₀ ∈ globalKrylovSubspace A (B - A * X₀) k ∧
        ∀ j : ℕ, j < k →
          IsSketchedOrthogonal Θ (A ^ (j + 1) * (B - A * X₀)) (B - A * Xkr) := by
  rw [isRGlGMRESSol_iff_isSketchedOrthogonal]
  refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h Z hZ ↦ ?_⟩
  · rw [pow_succ', Matrix.mul_assoc]
    exact h _ (pow_mul_mem_globalKrylovSubspace A (B - A * X₀) hj)
  · rw [globalKrylovSubspace_def, Module.End.krylovSubspace_def] at hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨j, hj, rfl⟩
      dsimp only
      rw [Matrix.mulLeftLinearMap_pow, Matrix.mulLeftLinearMap_apply, ← Matrix.mul_assoc,
        ← pow_succ']
      exact h j hj
    · rw [isSketchedOrthogonal_iff]
      simp
    · intro U V _ _ hU hV
      rw [isSketchedOrthogonal_iff] at hU hV ⊢
      rw [Matrix.mul_add, Matrix.mul_add, frobeniusInner_eq_inner, inner_add_left,
        ← frobeniusInner_eq_inner, ← frobeniusInner_eq_inner, hU, hV, add_zero]
    · intro c U _ hU
      rw [isSketchedOrthogonal_iff] at hU ⊢
      rw [Matrix.mul_smul, Matrix.mul_smul, frobeniusInner_smul_left, hU, mul_zero]

/-- Least-squares coordinate vector
$z_k^r = \bar{E}_k^+ (\|\Theta (B - A X_0)\|_F e_1) \in \mathbb{R}^k$
(Eq. (3.8), Algorithm 2). -/
@[nolint defsWithUnderscore]
noncomputable def rglGMRESLeastSquaresCoeff (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ)
    (Θ : Matrix ℓ n ℝ) (k : ℕ) : Fin k → ℝ :=
  let R₀ := B - A * X₀
  (rglArnoldiEBar A Θ R₀ k).pinv *ᵥ (‖Θ * R₀‖ • Pi.single (0 : Fin (k + 1)) (1 : ℝ))

/-- The $k$-th RGl-GMRES approximation
$X_k^r = X_0 + \sum_{i=0}^{k-1} (z_k^r)_i Q_i \in X_0 + \mathcal{K}_k(A, B - A X_0)$
(Eq. (3.8), Algorithm 2). -/
@[nolint defsWithUnderscore]
noncomputable def rglGMRESIterate (A : Matrix n n ℝ) (B X₀ : Matrix n s ℝ) (Θ : Matrix ℓ n ℝ)
    (k : ℕ) : Matrix n s ℝ :=
  let R₀ := B - A * X₀
  X₀ + ∑ i : Fin k, rglGMRESLeastSquaresCoeff A B X₀ Θ k i • rglArnoldiVec A Θ R₀ i

private lemma pinv_mulVec_leastSquares {m k : ℕ} (E : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) (z : Fin k → ℝ) :
    ‖WithLp.toLp 2 (b - E *ᵥ (E.pinv *ᵥ b))‖ ≤ ‖WithLp.toLp 2 (b - E *ᵥ z)‖ := by
  let zStar := E.pinv *ᵥ b
  have hnorm : Eᵀ *ᵥ (b - E *ᵥ zStar) = 0 := by
    dsimp only [zStar]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hmp : Eᵀ * E * E.pinv = Eᵀ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_mul_self_mul_pinv E
    rw [hmp, sub_self]
  have horth :
      ⟪WithLp.toLp 2 (b - E *ᵥ zStar), WithLp.toLp 2 (E *ᵥ (zStar - z))⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hdot : ∑ i : Fin m, (E *ᵥ (zStar - z)) i * (b - E *ᵥ zStar) i =
        (Eᵀ *ᵥ (b - E *ᵥ zStar)) ⬝ᵥ (zStar - z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, hnorm, zero_dotProduct]
  have hsplit : WithLp.toLp 2 (b - E *ᵥ z) =
      WithLp.toLp 2 (b - E *ᵥ zStar) + WithLp.toLp 2 (E *ᵥ (zStar - z)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.mulVec_sub]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (WithLp.toLp 2 (b - E *ᵥ zStar)) (WithLp.toLp 2 (E *ᵥ (zStar - z))) horth
  rw [← hsplit] at hpyth
  have hsq : ‖WithLp.toLp 2 (b - E *ᵥ zStar)‖ ^ 2 ≤ ‖WithLp.toLp 2 (b - E *ᵥ z)‖ ^ 2 := by
    rw [sq, sq, hpyth]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Under `IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k`, the pseudoinverse-defined iterate
`rglGMRESIterate A B X₀ Θ k` satisfies `IsRGlGMRESSol`. -/
theorem isRGlGMRESSol_rglGMRESIterate {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ}
    {Θ : Matrix ℓ n ℝ} {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k) :
    IsRGlGMRESSol A B X₀ Θ k (rglGMRESIterate A B X₀ Θ k) := by
  let R₀ := B - A * X₀
  have hspan := span_rglArnoldiBasis_eq hnb
  refine ⟨?_, fun Z hZ ↦ ?_⟩
  · rw [rglGMRESIterate, add_sub_cancel_left, ← hspan]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← hspan] at hZ
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hZ
    have hZ_eq : (B - A * X₀) - A * Z =
        B - A * (X₀ + ∑ i : Fin k, z i • rglArnoldiVec A Θ R₀ i) := by
      rw [← hz, Matrix.mul_add, ← sub_sub]
      rfl
    rw [rglGMRESIterate, hZ_eq, sketched_norm_residual_rglArnoldi_eq hnb,
      sketched_norm_residual_rglArnoldi_eq hnb]
    exact pinv_mulVec_leastSquares (rglArnoldiEBar A Θ R₀ k) _ z

/-- **Existence of an RGl-GMRES solution**: under `IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k`,
there exists $X_k^r \in X_0 + \mathcal{K}_k(A, B - A X_0)$ minimizing
$\|\Theta (B - A X)\|_F$ over $X_0 + \mathcal{K}_k(A, B - A X_0)$. -/
theorem exists_isRGlGMRESSol {A : Matrix n n ℝ} {B X₀ : Matrix n s ℝ} {Θ : Matrix ℓ n ℝ}
    {k : ℕ} (hnb : IsRGlArnoldiNonBreakdown A Θ (B - A * X₀) k) :
    ∃ Xkr : Matrix n s ℝ, IsRGlGMRESSol A B X₀ Θ k Xkr :=
  ⟨rglGMRESIterate A B X₀ Θ k, isRGlGMRESSol_rglGMRESIterate hnb⟩

end RGlGMRES

end Papers.arxiv_2602_14786
