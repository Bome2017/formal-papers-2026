module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07152.SymplecticStructure

/-!
# Formalization Notes Counterexamples and Repaired Statements (`arXiv:2605.07152v1`)

This module formalizes executable Lean counterexamples and sharp repaired statements for two
mathematical discrepancies in the compiled text of Borzì and Zhang,
*Symplectic $\mathcal{H}_2$ Model Reduction for High-Dimensional Linear Quantum Systems*
(`arXiv:2605.07152v1`, `QIRKAv11.tex`):

1. **Sign error in Eq. (15) (`\label{eq:useful_identity}`, line 518)**:
   With $U := J_r^{-1} V^\top J_n$, the paper states $V J_r = J_n^\top U^\top$. Because
   $J_n^\top = -J_n$ and $J_r^\top = -J_r$, one actually has
   $$J_n^\top U^\top = (-J_n)(J_n V J_r^{-1}) = V J_r^{-1} = -V J_r,$$
   so the true identity is $V J_r = J_n U^\top = -J_n^\top U^\top$. At $n = r = 1, V = I_2$,
   $V J_1 = J_1 \ne -J_1 = J_1^\top U^\top$.

2. **False equivalence between full column rank of $W \in \mathbb{R}^{2n \times 2r}$ and
   nonsingularity of $W^\top J_n W$ (Section 3.1, lines 611 and 621)**:
   For $1 \le r < n$, an isotropic subspace of dimension $2r$ has a basis matrix $W$ of full
   column rank ($\mathrm{rank}(W) = 2r$) satisfying $W^\top J_n W = 0$. Nonsingularity of
   $W^\top J_n W$ strictly implies full column rank of $W$, and the converse holds iff $r = n$
   (or $r = 0$).

## Main declarations

- `erratum1WitnessV`, `erratum1WitnessV_isSymplecticBasis`, `erratum1_counterexample`,
  `erratum1_repaired`
- `erratum2IsotropicW`, `erratum2IsotropicW_transpose_mul_self`, `erratum2IsotropicW_injective`,
  `erratum2IsotropicW_pairing_eq_zero`, `erratum2_counterexample`, `erratum2_converse`,
  `erratum2_square_iff`

## Source correspondence

- `QIRKAv11.tex` (`arXiv:2605.07152v1`):
  - Section 3.1, Eq. (15) (`\label{eq:useful_identity}`, line 518).
  - Section 3.1, lines 611 and 621.

## Formalization Notes

- Two compiled source discrepancies formalized with executable counterexamples and sharp repairs.
-/

@[expose] public section

namespace Papers.arxiv_2605_07152

open scoped Matrix

/-! ### Erratum 1: Sign Error in Eq. (15) ($V J_r = J_n^\top U^\top$) -/

section Erratum1

/-- Counterexample matrix $V = I_2 \in \mathbb{R}^{2 \times 2}$ ($n = r = 1$) for Eq. (15). -/
def erratum1WitnessV : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1

/-- The counterexample matrix $V = I_2$ is a valid symplectic basis ($V^\top J_1 V = J_1$). -/
theorem erratum1WitnessV_isSymplecticBasis : IsSymplecticBasis erratum1WitnessV := by
  rw [isSymplecticBasis_iff, erratum1WitnessV]
  simp

/-- **Counterexample to Eq. (15) (`arXiv:2605.07152v1`, line 518)**: for $n = r = 1$ and $V = I_2$
(which satisfies $V^\top J_1 V = J_1$ and $U = J_1^{-1} V^\top J_1 = I_2$),
$V J_1 \ne J_1^\top U^\top$. -/
theorem erratum1_counterexample :
    erratum1WitnessV * sympJ 1 ≠ (sympJ 1)ᵀ * (sympTestBasis erratum1WitnessV)ᵀ := by
  intro h
  have hU : sympTestBasis erratum1WitnessV = 1 := by
    rw [sympTestBasis_def, erratum1WitnessV]
    simp [sympJ_inv, sympJ_mul_sympJ]
  rw [hU, Matrix.transpose_one, Matrix.mul_one, erratum1WitnessV, Matrix.one_mul,
    sympJ_transpose] at h
  have hentry := congrFun (congrFun h (0, 0)) (0, 1)
  simp [sympJ_apply, jTwo_apply] at hentry
  norm_num at hentry

/-- **Repaired Eq. (15)**: with $U = J_r^{-1} V^\top J_n$, the true identity is
$V J_r = J_n U^\top = -J_n^\top U^\top$. -/
theorem erratum1_repaired {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    V * sympJ r = sympJ n * (sympTestBasis V)ᵀ ∧
      V * sympJ r = -((sympJ n)ᵀ * (sympTestBasis V)ᵀ) := by
  refine ⟨self_mul_sympJ_eq V, ?_⟩
  rw [← Matrix.neg_mul]
  exact self_mul_sympJ_eq_neg_transpose V

end Erratum1

/-! ### Erratum 2: Full Column Rank of $W$ vs. Nonsingularity of $W^\top J_n W$ -/

section Erratum2

/-- Isotropic $4 \times 2$ matrix
$W_{\mathrm{iso}} \in \mathbb{R}^{(2 \times 2) \times (1 \times 2)}$ mapping the two columns
$(0, 0)$ and $(0, 1)$ to the first-quadrature canonical basis vectors $e_{(0,0)}$ and $e_{(1,0)}$
of $\mathbb{R}^{2 \times 2}$. -/
def erratum2IsotropicW : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨_, b⟩ ↦
    if a = 0 ∧ ((b = 0 ∧ i = 0) ∨ (b = 1 ∧ i = 1)) then 1 else 0

/-- $W_{\mathrm{iso}}^\top W_{\mathrm{iso}} = I_2$, so $W_{\mathrm{iso}}$ has orthonormal
columns. -/
theorem erratum2IsotropicW_transpose_mul_self :
    erratum2IsotropicWᵀ * erratum2IsotropicW = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, erratum2IsotropicW, Fintype.sum_prod_type]

/-- $W_{\mathrm{iso}}$ has full column rank (`Function.Injective W_iso.mulVec`). -/
theorem erratum2IsotropicW_injective : Function.Injective erratum2IsotropicW.mulVec := by
  intro v w hvw
  have h1 : (erratum2IsotropicWᵀ * erratum2IsotropicW) *ᵥ v =
      (erratum2IsotropicWᵀ * erratum2IsotropicW) *ᵥ w := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvw]
  simpa only [erratum2IsotropicW_transpose_mul_self, Matrix.one_mulVec] using h1

/-- The restricted symplectic pairing $S = W_{\mathrm{iso}}^\top J_2 W_{\mathrm{iso}}$ vanishes
identically because the columns of $W_{\mathrm{iso}}$ span an isotropic subspace. -/
theorem erratum2IsotropicW_pairing_eq_zero :
    erratum2IsotropicWᵀ * sympJ 2 * erratum2IsotropicW = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, erratum2IsotropicW, sympJ_apply, jTwo_apply, Fintype.sum_prod_type]

/-- **Counterexample to Section 3.1 (`arXiv:2605.07152v1`, lines 611 and 621)**: for $n = 2, r = 1$,
$W_{\mathrm{iso}} \in \mathbb{R}^{4 \times 2}$ has full column rank, yet
$S = W_{\mathrm{iso}}^\top J_2 W_{\mathrm{iso}} = 0$ is singular. -/
theorem erratum2_counterexample :
    Function.Injective erratum2IsotropicW.mulVec ∧
      ¬ IsUnit (erratum2IsotropicWᵀ * sympJ 2 * erratum2IsotropicW) := by
  refine ⟨erratum2IsotropicW_injective, ?_⟩
  rw [erratum2IsotropicW_pairing_eq_zero]
  exact not_isUnit_zero

/-- **Repaired Section 3.1 (one-way implication)**: for all $n, r \in \mathbb{N}$, nonsingularity of
$W^\top J_n W$ implies full column rank of $W$. -/
theorem erratum2_converse {n r : ℕ} (W : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ)
    (hS : IsUnit (Wᵀ * sympJ n * W)) :
    Function.Injective W.mulVec := by
  intro v w hvw
  have h1 : (Wᵀ * sympJ n * W) *ᵥ v = (Wᵀ * sympJ n * W) *ᵥ w := by
    calc (Wᵀ * sympJ n * W) *ᵥ v
        = (Wᵀ * sympJ n) *ᵥ (W *ᵥ v) := (Matrix.mulVec_mulVec v (Wᵀ * sympJ n) W).symm
      _ = (Wᵀ * sympJ n) *ᵥ (W *ᵥ w) := by rw [hvw]
      _ = (Wᵀ * sympJ n * W) *ᵥ w := Matrix.mulVec_mulVec w (Wᵀ * sympJ n) W
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hS) h1

/-- **Repaired Section 3.1 (square equivalence)**: when $r = n$, $W^\top J_n W$ is nonsingular if
and only if $W$ has full column rank. -/
theorem erratum2_square_iff {n : ℕ} (W : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) :
    IsUnit (Wᵀ * sympJ n * W) ↔ Function.Injective W.mulVec := by
  constructor
  · exact erratum2_converse W
  · intro hinj
    have hW : IsUnit W := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hWt : IsUnit Wᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact hW
    exact (hWt.mul (isUnit_sympJ n)).mul hW

end Erratum2

end Papers.arxiv_2605_07152
