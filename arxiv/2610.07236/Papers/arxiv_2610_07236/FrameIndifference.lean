module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frame-Indifferent Constitutive Laws, Invariants, and Dissipativity in 2D

Formalization of Section 2.1 (`subsec:constutitive-law`) and Appendix A
(`subapp:frame_indifference`) of arXiv:2610.07236v1:
- Principal invariants $\iota_{\mathbf{A}} = (\mathrm{tr}\,\mathbf{A}, \det\mathbf{A})$ and
  strain-rate invariants $(\alpha, \beta) = (\mathrm{tr}\,\mathbf{A}, |\mathrm{dev}\,\mathbf{A}|)$
  with $|\mathbf{A}|^2 = \frac{1}{2} \mathbf{A} : \mathbf{A}$ built on
  `Matrix.Norms.Frobenius`, `Matrix.infinitesimalStrain`, `Elasticity.deviatoric`, and
  `Elasticity.deviatoricInvariant2`.
- Exact identity $|\mathrm{dev}\,\mathbf{A}|^2 = \frac{1}{4}(\mathrm{tr}\,\mathbf{A})^2 -
  \det\mathbf{A}$ for $\mathbf{A} \in \mathbb{S}_2$, establishing the bijection between
  realizable principal invariants $\{(\alpha, \delta) \in \mathbb{R}^2 : \delta \le \alpha^2 / 4\}$
  and $\mathbb{R} \times \mathbb{R}_{\ge 0}$ (plus a counterexample showing non-surjectivity on
  all of $\mathbb{R}^2$).
- Complete proof of the 2D Rivlin–Ericksen characterization (`thm:isotropy`): a map
  $\mathcal{C} : \mathbb{S}_2 \to \mathbb{S}_2$ is rotationally invariant iff
  $\mathcal{C}(\mathbf{A}) = \psi_1(\iota_{\mathbf{A}})\mathbf{I} +
  \psi_2(\iota_{\mathbf{A}})\mathbf{A}$.
- Representation in terms of bulk and shear viscosities $\zeta, \eta$ (`eq:representation_of_C`)
  and pointwise equivalence of dissipativity $\mathcal{C}(\mathbf{D}\mathbf{u}) : \nabla\mathbf{u}
  \ge 0$ with $\zeta(\alpha,\beta)\alpha^2 + 4\eta(\alpha,\beta)\beta^2 \ge 0$
  (`eq:dissipative_visc`).

## Main declarations

- `Papers.arxiv_2610_07236.SymmMat2`: subtype of $2 \times 2$ real symmetric matrices.
- `Papers.arxiv_2610_07236.matHalfFrobNormSq`, `matHalfFrobNorm`: rescaled matrix norm
  $|\mathbf{A}|^2 = \frac{1}{2} \mathbf{A} : \mathbf{A}$.
- `Papers.arxiv_2610_07236.alphaInv`, `betaInv`, `principalInvariants`: strain-rate and
  principal matrix invariants.
- `Papers.arxiv_2610_07236.betaInv_sq_eq_trace_det`, `principalInvariantsEquiv`: bijection
  between realizable principal invariants and $\mathbb{R} \times \mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2610_07236.IsRotationallyInvariant`,
  `isRotationallyInvariant_iff_exists_scalar_repr`: 2D Rivlin–Ericksen theorem (`thm:isotropy`).
- `Papers.arxiv_2610_07236.viscosityStress`, `exists_viscosity_repr_of_isRotationallyInvariant`,
  `dissipative_viscosityStress_iff`: viscosity representation and dissipativity characterization.

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`):
  `subsec:constutitive-law` (`eq:representation_of_C`, `eq:invariants`, `eq:dissipative_visc`),
  `subapp:frame_indifference` (`eq:isotropy`, `thm:isotropy`, `eq:representation_of_C_psi`).

## Formalization notes

- Appendix A (`L787-798`) states that $(\mathrm{tr}\,\mathbf{A}, \det\mathbf{A}) \mapsto
  (\mathrm{tr}\,\mathbf{A}, |\mathrm{dev}\,\mathbf{A}|)$ is bijective from $\mathbb{R}^2$ onto
  $\mathbb{R} \times \mathbb{R}_{\ge 0}$; for $\mathbf{A} \in \mathbb{S}_2$,
  $|\mathrm{dev}\,\mathbf{A}|^2 = \frac{1}{4}(\mathrm{tr}\,\mathbf{A})^2 - \det\mathbf{A} \ge 0$
  restricts the realizable principal invariant domain to
  $\{(\alpha, \delta) \in \mathbb{R}^2 : \delta \le \alpha^2 / 4\}$ (`principalInvariantsEquiv`).
- Appendix A (`L805`) states that existence of $\lim_{\alpha \to 0} \psi_1(\alpha, \beta) / \alpha$
  is sufficient for $\zeta$ to represent $\mathcal{C}$; one also needs $\psi_1(0, \beta) = 0$ (which
  holds when $\psi_1$ is continuous at $\alpha = 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Symmetric 2×2 Matrices, Rescaled Matrix Norm, and Invariants -/

/-- The space $\mathbb{S}_2$ of real $2 \times 2$ symmetric matrices. -/
abbrev SymmMat2 := {A : Matrix (Fin 2) (Fin 2) ℝ // A.IsSymm}

/-- Squared continuum matrix norm $|\mathbf{A}|^2 := \frac{1}{2} \mathbf{A} : \mathbf{A}$. -/
def matHalfFrobNormSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A‖ ^ 2

theorem matHalfFrobNormSq_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNormSq A = (1 / 2 : ℝ) * ‖A‖ ^ 2 := by rfl

@[simp, grind =]
theorem matHalfFrobNormSq_zero : matHalfFrobNormSq 0 = 0 := by
  simp [matHalfFrobNormSq_def]

@[simp, grind =]
theorem matHalfFrobNormSq_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNormSq (-A) = matHalfFrobNormSq A := by
  simp [matHalfFrobNormSq_def]

@[simp, grind =]
theorem matHalfFrobNormSq_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNormSq (c • A) = c ^ 2 * matHalfFrobNormSq A := by
  rw [matHalfFrobNormSq_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, matHalfFrobNormSq_def]
  ring

theorem matHalfFrobNormSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ matHalfFrobNormSq A := by
  rw [matHalfFrobNormSq_def]; positivity

/-- Continuum matrix norm $|\mathbf{A}| := \sqrt{\frac{1}{2} \mathbf{A} : \mathbf{A}}$. -/
def matHalfFrobNorm (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (matHalfFrobNormSq A)

theorem matHalfFrobNorm_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm A = Real.sqrt (matHalfFrobNormSq A) := by rfl

@[simp, grind =]
theorem matHalfFrobNorm_zero : matHalfFrobNorm 0 = 0 := by
  simp [matHalfFrobNorm_def]

@[simp, grind =]
theorem matHalfFrobNorm_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm (-A) = matHalfFrobNorm A := by
  simp [matHalfFrobNorm_def]

theorem matHalfFrobNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ matHalfFrobNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem matHalfFrobNorm_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm A ^ 2 = matHalfFrobNormSq A :=
  Real.sq_sqrt (matHalfFrobNormSq_nonneg A)

theorem matHalfFrobNorm_eq_inv_sqrt_two_mul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm A = Real.sqrt (1 / 2) * ‖A‖ := by
  rw [matHalfFrobNorm_def, matHalfFrobNormSq_def, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg A)]

@[simp, grind =]
theorem matHalfFrobNorm_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm (c • A) = |c| * matHalfFrobNorm A := by
  rw [matHalfFrobNorm_eq_inv_sqrt_two_mul, norm_smul, Real.norm_eq_abs,
    matHalfFrobNorm_eq_inv_sqrt_two_mul]
  ring

theorem matHalfFrobNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    matHalfFrobNorm (A + B) ≤ matHalfFrobNorm A + matHalfFrobNorm B := by
  rw [matHalfFrobNorm_eq_inv_sqrt_two_mul, matHalfFrobNorm_eq_inv_sqrt_two_mul,
    matHalfFrobNorm_eq_inv_sqrt_two_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le A B) (Real.sqrt_nonneg _)

theorem matHalfFrobNorm_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    matHalfFrobNorm A = 0 ↔ A = 0 := by
  rw [matHalfFrobNorm_eq_inv_sqrt_two_mul, mul_eq_zero,
    or_iff_right (Real.sqrt_ne_zero'.mpr (by norm_num)), norm_eq_zero]

/-- First strain-rate invariant $\alpha(\mathbf{A}) := \mathrm{tr}(\mathbf{A})$. -/
def alphaInv (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := tensorInvariant1 A

theorem alphaInv_def (A : Matrix (Fin 2) (Fin 2) ℝ) : alphaInv A = A.trace := by rfl

@[simp, grind =]
theorem alphaInv_zero : alphaInv 0 = 0 := by simp [alphaInv_def]

@[simp, grind =]
theorem alphaInv_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    alphaInv (A + B) = alphaInv A + alphaInv B := by
  simp [alphaInv_def]

@[simp, grind =]
theorem alphaInv_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    alphaInv (c • A) = c * alphaInv A := by
  simp [alphaInv_def]

@[simp, grind =]
theorem alphaInv_one : alphaInv 1 = 2 := by
  simp [alphaInv_def]

/-- Second strain-rate invariant $\beta(\mathbf{A}) := |\mathrm{dev}\,\mathbf{A}|$. -/
def betaInv (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  matHalfFrobNorm (deviatoric A)

theorem betaInv_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv A = matHalfFrobNorm (deviatoric A) := by rfl

@[simp, grind =]
theorem betaInv_zero : betaInv 0 = 0 := by simp [betaInv_def]

@[simp, grind =]
theorem betaInv_one : betaInv 1 = 0 := by simp [betaInv_def]

theorem betaInv_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ betaInv A :=
  matHalfFrobNorm_nonneg _

@[simp, grind =]
theorem betaInv_neg (A : Matrix (Fin 2) (Fin 2) ℝ) : betaInv (-A) = betaInv A := by
  rw [betaInv_def, show -A = (-1 : ℝ) • A by simp, deviatoric_smul, neg_one_smul,
    matHalfFrobNorm_neg, betaInv_def]

@[simp, grind =]
theorem betaInv_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv (c • A) = |c| * betaInv A := by
  rw [betaInv_def, deviatoric_smul, matHalfFrobNorm_smul, betaInv_def]

theorem betaInv_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv (A + B) ≤ betaInv A + betaInv B := by
  rw [betaInv_def, deviatoric_add]
  exact matHalfFrobNorm_add_le _ _

theorem betaInv_eq_zero_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    betaInv A = 0 ↔ deviatoric A = 0 :=
  matHalfFrobNorm_eq_zero_iff

theorem betaInv_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv A ^ 2 = (1 / 2 : ℝ) * ‖deviatoric A‖ ^ 2 := by
  rw [betaInv_def, matHalfFrobNorm_sq, matHalfFrobNormSq_def]

theorem betaInv_sq_eq_deviatoricInvariant2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    betaInv A ^ 2 = deviatoricInvariant2 A := by
  rw [betaInv_sq, deviatoricInvariant2_eq_half_frobenius_norm_sq hA]

/-- Convexity of the second strain-rate invariant $\mathbf{A} \mapsto \beta(\mathbf{A})$ on
$2 \times 2$ matrices. -/
theorem convexOn_betaInv : ConvexOn ℝ Set.univ betaInv := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  calc betaInv (a • A + b • B)
      ≤ betaInv (a • A) + betaInv (b • B) := betaInv_add_le _ _
    _ = a * betaInv A + b * betaInv B := by
        rw [betaInv_smul, betaInv_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Principal invariants $\iota_{\mathbf{A}} := (\mathrm{tr}\,\mathbf{A}, \det\mathbf{A})$ of
a $2 \times 2$ matrix. -/
def principalInvariants (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ := (A.trace, A.det)

theorem principalInvariants_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    principalInvariants A = (A.trace, A.det) := by rfl

@[simp, grind =]
theorem alphaInv_conj_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    alphaInv (Q * A * Qᵀ) = alphaInv A :=
  tensorInvariant1_conj_orthogonal hQ A

@[simp, grind =]
theorem betaInv_conj_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    betaInv (Q * A * Qᵀ) = betaInv A := by
  rw [betaInv_def, deviatoric_conj_orthogonal hQ, betaInv_def,
    matHalfFrobNorm_eq_inv_sqrt_two_mul, matHalfFrobNorm_eq_inv_sqrt_two_mul,
    frobenius_norm_conj_orthogonal hQ]

@[simp, grind =]
theorem principalInvariants_conj_orthogonal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    principalInvariants (Q * A * Qᵀ) = principalInvariants A := by
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ
  have hdetQ : Q.det * Qᵀ.det = 1 := by
    rw [← det_mul, hQQt, det_one]
  rw [principalInvariants_def, principalInvariants_def]
  refine Prod.ext (tensorInvariant1_conj_orthogonal hQ A) ?_
  dsimp only
  rw [det_mul, det_mul, mul_right_comm, hdetQ, one_mul]

/-- Exact 2D symmetric matrix identity
$|\mathrm{dev}\,\mathbf{A}|^2 = \frac{1}{4}(\mathrm{tr}\,\mathbf{A})^2 - \det\mathbf{A}$. -/
theorem betaInv_sq_eq_trace_det {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    betaInv A ^ 2 = (1 / 4 : ℝ) * A.trace ^ 2 - A.det := by
  rw [betaInv_sq_eq_deviatoricInvariant2 hA, deviatoricInvariant2_eq_invariants,
    tensorInvariant1_def, tensorInvariant2_def]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hdet : A.det = (1 / 2 : ℝ) * (A.trace ^ 2 - (A * A).trace) := by
    rw [det_fin_two, trace_fin_two, trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hcard, hdet]
  ring

/-- Every symmetric $2 \times 2$ real matrix satisfies
$\det\mathbf{A} \le \frac{1}{4}(\mathrm{tr}\,\mathbf{A})^2$. -/
theorem det_le_quarter_trace_sq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    A.det ≤ (1 / 4 : ℝ) * A.trace ^ 2 := by
  have h := betaInv_sq_eq_trace_det hA
  linarith [sq_nonneg (betaInv A)]

theorem principalInvariants_mem_realizable {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    (principalInvariants A).2 ≤ (1 / 4 : ℝ) * (principalInvariants A).1 ^ 2 := by
  rw [principalInvariants_def]
  exact det_le_quarter_trace_sq hA

/-- Realizable principal invariants $\{(\alpha, \delta) \in \mathbb{R}^2 : \delta \le \alpha^2/4\}$
biject onto $\mathbb{R} \times \mathbb{R}_{\ge 0}$ via
$(\alpha, \delta) \mapsto (\alpha, \sqrt{\alpha^2 / 4 - \delta})$. -/
def principalInvariantsEquiv :
    {p : ℝ × ℝ // p.2 ≤ (1 / 4 : ℝ) * p.1 ^ 2} ≃ ℝ × {b : ℝ // 0 ≤ b} where
  toFun p := (p.1.1, ⟨Real.sqrt ((1 / 4 : ℝ) * p.1.1 ^ 2 - p.1.2), Real.sqrt_nonneg _⟩)
  invFun q :=
    ⟨(q.1, (1 / 4 : ℝ) * q.1 ^ 2 - q.2.1 ^ 2), by linarith [sq_nonneg q.2.1]⟩
  left_inv p := by
    ext
    · rfl
    · dsimp only
      rw [Real.sq_sqrt (sub_nonneg.mpr p.2)]
      ring
  right_inv q := by
    ext
    · rfl
    · dsimp only
      rw [show (1 / 4 : ℝ) * q.1 ^ 2 - ((1 / 4 : ℝ) * q.1 ^ 2 - q.2.1 ^ 2) = q.2.1 ^ 2 by ring,
        Real.sqrt_sq q.2.2]

@[simp]
theorem principalInvariantsEquiv_apply_symm (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (principalInvariantsEquiv
        ⟨principalInvariants A, principalInvariants_mem_realizable hA⟩).1 = alphaInv A ∧
      (principalInvariantsEquiv
        ⟨principalInvariants A, principalInvariants_mem_realizable hA⟩).2.1 = betaInv A := by
  refine ⟨?_, ?_⟩
  · simp only [principalInvariantsEquiv, Equiv.coe_fn_mk, principalInvariants_def,
      alphaInv_def]
  · simp only [principalInvariantsEquiv, Equiv.coe_fn_mk, principalInvariants_def]
    rw [← betaInv_sq_eq_trace_det hA, Real.sqrt_sq (betaInv_nonneg A)]

/-- Every pair $(\alpha, \beta) \in \mathbb{R} \times \mathbb{R}_{\ge 0}$ is realized by an
explicit symmetric $2 \times 2$ matrix. -/
theorem exists_symm_with_invariants (α β : ℝ) (hβ : 0 ≤ β) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ alphaInv A = α ∧ betaInv A = β := by
  refine ⟨Matrix.diagonal ![α / 2 + β, α / 2 - β], isSymm_diagonal _, ?_, ?_⟩
  · simp only [alphaInv_def, trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · rw [betaInv_def, matHalfFrobNorm_def, matHalfFrobNormSq_def]
    have hdev : deviatoric (Matrix.diagonal ![α / 2 + β, α / 2 - β]) =
        Matrix.diagonal ![β, -β] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [deviatoric_apply] <;> ring
    rw [hdev, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      ne_eq, Fin.reduceEq, not_false_eq_true, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 : ℝ) * (β * β + (-β) * (-β)) = β ^ 2 by ring, Real.sqrt_sq hβ]

/-- Counterexample showing `principalInvariants` on $\mathbb{S}_2$ does not surject onto all of
$\mathbb{R}^2$: $(0, 1) \in \mathbb{R}^2$ is never attained by $(\mathrm{tr}\,\mathbf{A},
\det\mathbf{A})$ for $\mathbf{A} \in \mathbb{S}_2$. -/
theorem not_mem_range_principalInvariants :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ principalInvariants A = (0, 1) := by
  rintro ⟨A, hA, hEq⟩
  rw [principalInvariants_def] at hEq
  have hle := det_le_quarter_trace_sq hA
  have htr : A.trace = 0 := congrArg Prod.fst hEq
  have hdet : A.det = 1 := congrArg Prod.snd hEq
  rw [htr, hdet] at hle
  norm_num at hle

/-! ### 2D Rivlin–Ericksen Characterization of Frame-Indifferent Constitutive Laws -/

/-- A constitutive map $\mathcal{C} : \mathbb{R}^{2\times 2} \to \mathbb{R}^{2\times 2}$ is
rotationally invariant on $\mathbb{S}_2$ if it preserves $\mathbb{S}_2$ and satisfies
$\mathcal{C}(\mathbf{O}\mathbf{A}\mathbf{O}^\top) =
\mathbf{O}\mathcal{C}(\mathbf{A})\mathbf{O}^\top$
for all $\mathbf{O} \in \mathbb{O}_2$ and $\mathbf{A} \in \mathbb{S}_2$. -/
def IsRotationallyInvariant (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → (C A).IsSymm) ∧
    ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      C (Q * A * Qᵀ) = Q * C A * Qᵀ

theorem isRotationallyInvariant_def (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsRotationallyInvariant C =
      ((∀ A, A.IsSymm → (C A).IsSymm) ∧
        ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ A, A.IsSymm →
          C (Q * A * Qᵀ) = Q * C A * Qᵀ) := by rfl

@[simp, grind =]
theorem isRotationallyInvariant_iff {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ} :
    IsRotationallyInvariant C ↔
      (∀ A, A.IsSymm → (C A).IsSymm) ∧
        ∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ A, A.IsSymm →
          C (Q * A * Qᵀ) = Q * C A * Qᵀ := Iff.rfl

private def eigMax2 (ι : ℝ × ℝ) : ℝ :=
  (ι.1 + Real.sqrt (max 0 (ι.1 ^ 2 - 4 * ι.2))) / 2

private def eigMin2 (ι : ℝ × ℝ) : ℝ :=
  (ι.1 - Real.sqrt (max 0 (ι.1 ^ 2 - 4 * ι.2))) / 2

private def canonicalDiag2 (ι : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![eigMax2 ι, eigMin2 ι]

private def diagSign2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

private def swapMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1

private lemma diagSign2_mem_orthogonalGroup :
    diagSign2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSign2]

private lemma swapMat2_mem_orthogonalGroup :
    swapMat2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapMat2_transpose : swapMat2ᵀ = swapMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat2]

private lemma swapMat2_conj_diagonal (a b : ℝ) :
    swapMat2 * Matrix.diagonal ![a, b] * swapMat2ᵀ = Matrix.diagonal ![b, a] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagSign2_conj_diagonal (a b : ℝ) :
    diagSign2 * Matrix.diagonal ![a, b] * diagSign2ᵀ = Matrix.diagonal ![a, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagSign2]

private lemma exists_orthogonal_canonicalDiag2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      A = Q * canonicalDiag2 (principalInvariants A) * Qᵀ := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin 2) (Fin 2) ℝ := hH.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hH.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hs
  have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = A.trace := by
    have ht := hH.trace_eq_sum_eigenvalues
    simpa only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] using ht.symm
  have hdet : hH.eigenvalues 0 * hH.eigenvalues 1 = A.det := by
    have hd := hH.det_eq_prod_eigenvalues
    simpa only [Fin.prod_univ_two, RCLike.ofReal_real_eq_id, id_eq] using hd.symm
  have hdisc : A.trace ^ 2 - 4 * A.det = (hH.eigenvalues 0 - hH.eigenvalues 1) ^ 2 := by
    rw [← htr, ← hdet]; ring
  have hsqrt : Real.sqrt (max 0 (A.trace ^ 2 - 4 * A.det)) =
      |hH.eigenvalues 0 - hH.eigenvalues 1| := by
    rw [hdisc, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rcases le_total (hH.eigenvalues 1) (hH.eigenvalues 0) with hle | hle
  · refine ⟨U, hU_mem, ?_⟩
    have h0 : eigMax2 (principalInvariants A) = hH.eigenvalues 0 := by
      dsimp only [eigMax2]
      rw [principalInvariants_def]
      dsimp only
      rw [hsqrt, abs_of_nonneg (sub_nonneg.mpr hle), ← htr]; ring
    have h1 : eigMin2 (principalInvariants A) = hH.eigenvalues 1 := by
      dsimp only [eigMin2]
      rw [principalInvariants_def]
      dsimp only
      rw [hsqrt, abs_of_nonneg (sub_nonneg.mpr hle), ← htr]; ring
    have hdiag : Matrix.diagonal hH.eigenvalues = canonicalDiag2 (principalInvariants A) := by
      rw [canonicalDiag2, h0, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rwa [← hdiag]
  · refine ⟨U * swapMat2, Submonoid.mul_mem _ hU_mem swapMat2_mem_orthogonalGroup, ?_⟩
    have h0 : eigMax2 (principalInvariants A) = hH.eigenvalues 1 := by
      dsimp only [eigMax2]
      rw [principalInvariants_def]
      dsimp only
      rw [hsqrt, abs_of_nonpos (sub_nonpos.mpr hle), ← htr]; ring
    have h1 : eigMin2 (principalInvariants A) = hH.eigenvalues 0 := by
      dsimp only [eigMin2]
      rw [principalInvariants_def]
      dsimp only
      rw [hsqrt, abs_of_nonpos (sub_nonpos.mpr hle), ← htr]; ring
    have hdiag : canonicalDiag2 (principalInvariants A) =
        Matrix.diagonal ![hH.eigenvalues 1, hH.eigenvalues 0] := by
      rw [canonicalDiag2, h0, h1]
    have hdiag0 : Matrix.diagonal hH.eigenvalues =
        Matrix.diagonal ![hH.eigenvalues 0, hH.eigenvalues 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag, Matrix.transpose_mul]
    calc A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := hspec
      _ = U * (swapMat2 * Matrix.diagonal ![hH.eigenvalues 1, hH.eigenvalues 0] * swapMat2ᵀ) *
            Uᵀ := by rw [swapMat2_conj_diagonal, hdiag0]
      _ = (U * swapMat2) * Matrix.diagonal ![hH.eigenvalues 1, hH.eigenvalues 0] *
            (swapMat2ᵀ * Uᵀ) := by simp only [Matrix.mul_assoc]

/-- **2D Rivlin–Ericksen Representation Theorem** (`thm:isotropy`): a map
$\mathcal{C} : \mathbb{R}^{2\times 2} \to \mathbb{R}^{2\times 2}$ is rotationally invariant on
$\mathbb{S}_2$ if and only if there exist scalar functions $\psi_1, \psi_2 : \mathbb{R}^2 \to
\mathbb{R}$ such that
$$\mathcal{C}(\mathbf{A}) = \psi_1(\iota_{\mathbf{A}})\mathbf{I} +
\psi_2(\iota_{\mathbf{A}})\mathbf{A} \quad \forall \mathbf{A} \in \mathbb{S}_2.$$ -/
theorem isRotationallyInvariant_iff_exists_scalar_repr
    (C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    IsRotationallyInvariant C ↔
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → (C A).IsSymm) ∧
      ∃ ψ₁ ψ₂ : ℝ × ℝ → ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
        C A = ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ₂ (principalInvariants A) • A := by
  constructor
  · rintro ⟨hC_symm, hC_rot⟩
    refine ⟨hC_symm, ?_⟩
    let ψ₂ : ℝ × ℝ → ℝ := fun ι ↦
      if eigMax2 ι = eigMin2 ι then 0
      else ((C (canonicalDiag2 ι) 0 0) - (C (canonicalDiag2 ι) 1 1)) / (eigMax2 ι - eigMin2 ι)
    let ψ₁ : ℝ × ℝ → ℝ := fun ι ↦
      C (canonicalDiag2 ι) 0 0 - eigMax2 ι * ψ₂ ι
    refine ⟨ψ₁, ψ₂, fun A hA ↦ ?_⟩
    set ι := principalInvariants A
    set D := canonicalDiag2 ι
    have hD_eq : D = Matrix.diagonal ![eigMax2 ι, eigMin2 ι] := rfl
    have hD_symm : D.IsSymm := isSymm_diagonal _
    have hCD_diagSign : C D = diagSign2 * C D * diagSign2ᵀ := by
      have heq := hC_rot diagSign2 diagSign2_mem_orthogonalGroup D hD_symm
      conv_lhs at heq => rw [hD_eq, diagSign2_conj_diagonal, ← hD_eq]
      exact heq
    have hCD_01 : C D 0 1 = 0 := by
      have h := congrFun (congrFun hCD_diagSign 0) 1
      simp only [diagSign2, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hCD_10 : C D 1 0 = 0 := by
      have h := congrFun (congrFun hCD_diagSign 1) 0
      simp only [diagSign2, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have hCD_eq : C D = ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D := by
      ext i j
      fin_cases i <;> fin_cases j
      · change C D 0 0 = (ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D) 0 0
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
        conv_rhs => rw [hD_eq]
        simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          smul_eq_mul, mul_one, ψ₁, D]
        ring
      · change C D 0 1 = (ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D) 0 1
        rw [hCD_01, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hD_eq]
        simp
      · change C D 1 0 = (ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D) 1 0
        rw [hCD_10, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hD_eq]
        simp
      · change C D 1 1 = (ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D) 1 1
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
        conv_rhs => rw [hD_eq]
        simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, mul_one]
        by_cases hlam : eigMax2 ι = eigMin2 ι
        · have hCD_swap : C D = swapMat2 * C D * swapMat2ᵀ := by
            have hD_swap : swapMat2 * D * swapMat2ᵀ = D := by
              rw [hD_eq, ← hlam, swapMat2_conj_diagonal]
            have heq := hC_rot swapMat2 swapMat2_mem_orthogonalGroup D hD_symm
            rwa [hD_swap] at heq
          have h00_11 : C D 1 1 = C D 0 0 := by
            have h := congrFun (congrFun hCD_swap 1) 1
            simp only [swapMat2, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
              Matrix.of_apply] at h
            norm_num at h
            exact h
          have hψ2 : ψ₂ ι = 0 := by simp [ψ₂, hlam]
          have hψ1 : ψ₁ ι = C D 0 0 := by simp [ψ₁, hψ2, D]
          rw [hψ1, hψ2, zero_mul, add_zero]
          exact h00_11
        · have hne : eigMax2 ι - eigMin2 ι ≠ 0 := sub_ne_zero.mpr hlam
          have hψ2 : ψ₂ ι =
              (C (canonicalDiag2 ι) 0 0 - C (canonicalDiag2 ι) 1 1) /
                (eigMax2 ι - eigMin2 ι) :=
            ite_eq_right (fun _ ↦ by contradiction)
          have hψ1 : ψ₁ ι = C (canonicalDiag2 ι) 0 0 - eigMax2 ι * ψ₂ ι := rfl
          rw [hψ1, hψ2]
          change C (canonicalDiag2 ι) 1 1 = _
          field_simp [hne]
          ring
    obtain ⟨Q, hQ, hAQ⟩ := exists_orthogonal_canonicalDiag2 hA
    have hQQ : Q * Qᵀ = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hQ
    calc C A = C (Q * D * Qᵀ) := by rw [← hAQ]
      _ = Q * C D * Qᵀ := hC_rot Q hQ D hD_symm
      _ = Q * (ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • D) * Qᵀ := by rw [hCD_eq]
      _ = ψ₁ ι • (Q * 1 * Qᵀ) + ψ₂ ι • (Q * D * Qᵀ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ψ₁ ι • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ψ₂ ι • A := by
          rw [Matrix.mul_one, hQQ, ← hAQ]
  · rintro ⟨hC_symm, ψ₁, ψ₂, hrepr⟩
    refine ⟨hC_symm, fun Q hQ A hA ↦ ?_⟩
    have hQA_symm : (Q * A * Qᵀ).IsSymm := isSymm_conj_orthogonal hA
    have hQQ : Q * Qᵀ = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hQ
    rw [hrepr (Q * A * Qᵀ) hQA_symm, hrepr A hA, principalInvariants_conj_orthogonal hQ A]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQQ]

/-- Subtype `SymmMat2 → SymmMat2` version of the 2D Rivlin–Ericksen theorem (`thm:isotropy`). -/
theorem isRotationallyInvariant_subtype_iff (C : SymmMat2 → SymmMat2) :
    (∀ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ, ∀ A : SymmMat2,
        (C ⟨Q * A.1 * Qᵀ, isSymm_conj_orthogonal A.2⟩).1 = Q * (C A).1 * Qᵀ) ↔
      ∃ ψ₁ ψ₂ : ℝ × ℝ → ℝ, ∀ A : SymmMat2,
        (C A).1 = ψ₁ (principalInvariants A.1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ₂ (principalInvariants A.1) • A.1 := by
  classical
  let C_ext : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun A ↦ if h : A.IsSymm then (C ⟨A, h⟩).1 else 0
  have hsymm : ∀ A, A.IsSymm → (C_ext A).IsSymm := fun A hA ↦ by
    simp only [C_ext, dite_eq_left hA]
    exact (C ⟨A, hA⟩).2
  have hiff := isRotationallyInvariant_iff_exists_scalar_repr C_ext
  constructor
  · intro hrot
    have hinv : IsRotationallyInvariant C_ext := ⟨hsymm, fun Q hQ A hA ↦ by
      simp only [C_ext, dite_eq_left (isSymm_conj_orthogonal hA), dite_eq_left hA]
      exact hrot Q hQ ⟨A, hA⟩⟩
    obtain ⟨_, ψ₁, ψ₂, hrepr⟩ := hiff.mp hinv
    refine ⟨ψ₁, ψ₂, fun A ↦ ?_⟩
    simpa only [C_ext, dite_eq_left A.2] using hrepr A.1 A.2
  · rintro ⟨ψ₁, ψ₂, hrepr⟩ Q hQ A
    have hrepr' : ∃ ψ₁ ψ₂ : ℝ × ℝ → ℝ, ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm →
        C_ext B = ψ₁ (principalInvariants B) • 1 + ψ₂ (principalInvariants B) • B :=
      ⟨ψ₁, ψ₂, fun B hB ↦ by simpa only [C_ext, dite_eq_left hB] using hrepr ⟨B, hB⟩⟩
    have hrot := (hiff.mpr ⟨hsymm, hrepr'⟩).2 Q hQ A.1 A.2
    simpa only [C_ext, dite_eq_left (isSymm_conj_orthogonal A.2), dite_eq_left A.2] using hrot

/-! ### Viscosity Representation and Dissipativity Characterization -/

/-- Constitutive viscous stress operator (`eq:representation_of_C`):
$$\mathcal{C}(\mathbf{A}) = 2\eta(\alpha, \beta)\,\mathrm{dev}\,\mathbf{A} +
\zeta(\alpha, \beta)\alpha\,\mathbf{I}.$$ -/
def viscosityStress (ζ η : ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * η (alphaInv A, betaInv A)) • deviatoric A +
    (ζ (alphaInv A, betaInv A) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem viscosityStress_def (ζ η : ℝ × ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    viscosityStress ζ η A =
      (2 * η (alphaInv A, betaInv A)) • deviatoric A +
        (ζ (alphaInv A, betaInv A) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

theorem isSymm_viscosityStress (ζ η : ℝ × ℝ → ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) : (viscosityStress ζ η A).IsSymm := by
  rw [viscosityStress_def]
  exact ((isSymm_deviatoric hA).smul _).add ((isSymm_one).smul _)

/-- Any constitutive law defined via `viscosityStress ζ η` is rotationally invariant on
$\mathbb{S}_2$. -/
theorem isRotationallyInvariant_viscosityStress (ζ η : ℝ × ℝ → ℝ) :
    IsRotationallyInvariant (viscosityStress ζ η) := by
  refine ⟨fun A hA ↦ isSymm_viscosityStress ζ η hA, fun Q hQ A _ ↦ ?_⟩
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ
  rw [viscosityStress_def, viscosityStress_def, alphaInv_conj_orthogonal hQ,
    betaInv_conj_orthogonal hQ, deviatoric_conj_orthogonal hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Representation of any rotationally invariant constitutive law with $\psi_1(0, \delta) = 0$
in terms of bulk viscosity $\zeta$ and shear viscosity $\eta$ (`L802-805`). -/
theorem exists_viscosity_repr_of_isRotationallyInvariant
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hC : IsRotationallyInvariant C)
    (hvanish : ∀ ψ₁ ψ₂ : ℝ × ℝ → ℝ,
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
        C A = ψ₁ (principalInvariants A) • 1 + ψ₂ (principalInvariants A) • A) →
      ∀ δ : ℝ, δ ≤ 0 → ψ₁ (0, δ) = 0) :
    ∃ ζ η : ℝ × ℝ → ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      C A = viscosityStress ζ η A := by
  obtain ⟨_, ψ₁, ψ₂, hrepr⟩ := (isRotationallyInvariant_iff_exists_scalar_repr C).mp hC
  have hzero := hvanish ψ₁ ψ₂ hrepr
  let invPair : ℝ × ℝ → ℝ × ℝ := fun ab ↦ (ab.1, (1 / 4 : ℝ) * ab.1 ^ 2 - ab.2 ^ 2)
  let ζ : ℝ × ℝ → ℝ := fun ab ↦
    (1 / ab.1) * ψ₁ (invPair ab) + (1 / 2 : ℝ) * ψ₂ (invPair ab)
  let η : ℝ × ℝ → ℝ := fun ab ↦ (1 / 2 : ℝ) * ψ₂ (invPair ab)
  refine ⟨ζ, η, fun A hA ↦ ?_⟩
  have hinv : invPair (alphaInv A, betaInv A) = principalInvariants A := by
    ext
    · rfl
    · dsimp only [invPair]
      rw [principalInvariants_def]
      dsimp only
      rw [alphaInv_def, betaInv_sq_eq_trace_det hA]
      ring
  have hdev : A = deviatoric A + ((1 / 2 : ℝ) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [deviatoric_def, alphaInv_def, show (Fintype.card (Fin 2) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
      smul_smul, sub_add_cancel]
  have hζ_mul : ζ (alphaInv A, betaInv A) * alphaInv A =
      ψ₁ (principalInvariants A) + (1 / 2 : ℝ) * alphaInv A * ψ₂ (principalInvariants A) := by
    dsimp only [ζ]
    rw [hinv]
    by_cases hα : alphaInv A = 0
    · have hδ : (principalInvariants A).2 ≤ 0 := by
        rw [principalInvariants_def]
        rw [alphaInv_def] at hα
        simpa [hα] using det_le_quarter_trace_sq hA
      have hψ1_0 : ψ₁ (principalInvariants A) = 0 := by
        have hp : principalInvariants A = (0, (principalInvariants A).2) := by
          ext
          · rw [principalInvariants_def, ← alphaInv_def, hα]
          · rfl
        rw [hp]
        exact hzero _ hδ
      simp [hα, hψ1_0]
    · field_simp [hα]
  have hη_mul : 2 * η (alphaInv A, betaInv A) = ψ₂ (principalInvariants A) := by
    dsimp only [η]; rw [hinv]; ring
  rw [hrepr A hA, viscosityStress_def, hη_mul, hζ_mul]
  calc ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ψ₂ (principalInvariants A) • A
      = ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ₂ (principalInvariants A) •
            (deviatoric A + ((1 / 2 : ℝ) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          conv_lhs => rhs; rhs; rw [hdev]
    _ = ψ₂ (principalInvariants A) • deviatoric A +
          (ψ₁ (principalInvariants A) + (1 / 2 : ℝ) * alphaInv A * ψ₂ (principalInvariants A)) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [smul_add, smul_smul, mul_comm (ψ₂ (principalInvariants A)), add_smul]
          abel

/-- Limit-extended viscosity representation (`main.tex:802-805`): given a scalar invariant
representation `C A = ψ₁ (ι_A) • I + ψ₂ (ι_A) • A` satisfying both $\psi_1(0, -\beta^2) = 0$
and existence of the punctured limit $\lim_{\alpha \to 0} \psi_1(\alpha, \frac{1}{4}\alpha^2 -
\beta^2)/\alpha \in \mathbb{R}$ for every $\beta \ge 0$, there exist $\zeta, \eta : \mathbb{R}^2
\to \mathbb{R}$ representing `C` via `viscosityStress`, matching `eq:802` for all $\alpha \ne 0$,
and extending the bulk-viscosity quotient $\zeta(\cdot, \beta) - \eta(\cdot, \beta)$ continuously
across $\alpha = 0$ without relying on division-by-zero totalization. -/
theorem exists_viscosity_repr_with_limit_of_isRotationallyInvariant
    {C : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (hrepr : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      C A = ψ₁ (principalInvariants A) • 1 + ψ₂ (principalInvariants A) • A)
    (hvanish : ∀ β : ℝ, 0 ≤ β → ψ₁ (0, -β ^ 2) = 0)
    (hlim : ∀ β : ℝ, 0 ≤ β → ∃ L : ℝ,
      Filter.Tendsto (fun α : ℝ ↦ ψ₁ (α, (1 / 4 : ℝ) * α ^ 2 - β ^ 2) / α)
        (nhdsWithin 0 {0}ᶜ) (nhds L)) :
    ∃ ζ η : ℝ × ℝ → ℝ,
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → C A = viscosityStress ζ η A) ∧
      (∀ α β : ℝ, η (α, β) = (1 / 2 : ℝ) * ψ₂ (α, (1 / 4 : ℝ) * α ^ 2 - β ^ 2)) ∧
      (∀ α β : ℝ, α ≠ 0 →
        ζ (α, β) = ψ₁ (α, (1 / 4 : ℝ) * α ^ 2 - β ^ 2) / α +
          (1 / 2 : ℝ) * ψ₂ (α, (1 / 4 : ℝ) * α ^ 2 - β ^ 2)) ∧
      (∀ β : ℝ, 0 ≤ β →
        Filter.Tendsto (fun α : ℝ ↦ ζ (α, β) - η (α, β))
          (nhdsWithin 0 {0}ᶜ) (nhds (ζ (0, β) - η (0, β)))) := by
  classical
  let invPair : ℝ × ℝ → ℝ × ℝ := fun ab ↦ (ab.1, (1 / 4 : ℝ) * ab.1 ^ 2 - ab.2 ^ 2)
  let Lfun : ℝ → ℝ := fun β ↦ if hβ : 0 ≤ β then (hlim β hβ).choose else 0
  let η : ℝ × ℝ → ℝ := fun ab ↦ (1 / 2 : ℝ) * ψ₂ (invPair ab)
  let ζ : ℝ × ℝ → ℝ := fun ab ↦
    (if ab.1 = 0 then Lfun ab.2 else ψ₁ (invPair ab) / ab.1) + η ab
  refine ⟨ζ, η, fun A hA ↦ ?_, fun _ _ ↦ rfl, fun α β hα ↦ ?_, fun β hβ ↦ ?_⟩
  · have hinv : invPair (alphaInv A, betaInv A) = principalInvariants A := by
      ext
      · rfl
      · dsimp only [invPair]; rw [principalInvariants_def]; dsimp only
        rw [alphaInv_def, betaInv_sq_eq_trace_det hA]; ring
    have hdev : A = deviatoric A + ((1 / 2 : ℝ) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [deviatoric_def, alphaInv_def, show (Fintype.card (Fin 2) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
        smul_smul, sub_add_cancel]
    have hζ_mul : ζ (alphaInv A, betaInv A) * alphaInv A =
        ψ₁ (principalInvariants A) + (1 / 2 : ℝ) * alphaInv A * ψ₂ (principalInvariants A) := by
      dsimp only [ζ, η]
      by_cases hα : alphaInv A = 0
      · have hψ1_0 : ψ₁ (principalInvariants A) = 0 := by
          rw [← hinv]; dsimp only [invPair]; rw [hα]
          simpa using hvanish (betaInv A) (betaInv_nonneg A)
        simp [hα, hψ1_0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, hinv]; field_simp [hα]
    have hη_mul : 2 * η (alphaInv A, betaInv A) = ψ₂ (principalInvariants A) := by
      dsimp only [η]; rw [hinv]; ring
    rw [hrepr A hA, viscosityStress_def, hη_mul, hζ_mul]
    calc ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ₂ (principalInvariants A) • A
        = ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            ψ₂ (principalInvariants A) •
              (deviatoric A + ((1 / 2 : ℝ) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            conv_lhs => rhs; rhs; rw [hdev]
      _ = ψ₂ (principalInvariants A) • deviatoric A +
            (ψ₁ (principalInvariants A) + (1 / 2 : ℝ) * alphaInv A * ψ₂ (principalInvariants A)) •
              (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [smul_add, smul_smul, mul_comm (ψ₂ (principalInvariants A)), add_smul]
            abel
  · dsimp only [ζ, η, invPair]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
  · have htarget : ζ (0, β) - η (0, β) = (hlim β hβ).choose := by
      simp [ζ, Lfun, hβ]
    rw [htarget]
    refine (hlim β hβ).choose_spec.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
    dsimp only [ζ, invPair]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα, add_sub_cancel_right]

/-- Pointwise Frobenius contraction identity for `viscosityStress` (`eq:dissipative_visc` setup):
$$\langle \mathcal{C}(\mathbf{D}\mathbf{u}), \nabla\mathbf{u} \rangle_{\mathrm{F}} =
\zeta(\alpha, \beta)\alpha^2 + 4\eta(\alpha, \beta)\beta^2.$$ -/
theorem viscosityStress_inner_symmGrad (ζ η : ℝ × ℝ → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪viscosityStress ζ η (infinitesimalStrain M), M⟫_ℝ =
      ζ (alphaInv (infinitesimalStrain M), betaInv (infinitesimalStrain M)) *
        alphaInv (infinitesimalStrain M) ^ 2 +
      4 * η (alphaInv (infinitesimalStrain M), betaInv (infinitesimalStrain M)) *
        betaInv (infinitesimalStrain M) ^ 2 := by
  let A := infinitesimalStrain M
  have hsymm : (viscosityStress ζ η A).IsSymm :=
    isSymm_viscosityStress ζ η (isSymm_infinitesimalStrain M)
  have horth_rot : ⟪viscosityStress ζ η A, infinitesimalRotation M⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_sum_mul]
    have hskew := transpose_infinitesimalRotation M
    have hneg :
        ∑ i : Fin 2, ∑ j : Fin 2, viscosityStress ζ η A i j * infinitesimalRotation M i j =
          -(∑ i : Fin 2, ∑ j : Fin 2, viscosityStress ζ η A i j * infinitesimalRotation M i j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs := hsymm.apply i j
      have hr : infinitesimalRotation M j i = -infinitesimalRotation M i j := by
        simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew i) j
      rw [hs, hr]; ring
    linarith
  have hsplit : ⟪viscosityStress ζ η A, M⟫_ℝ = ⟪viscosityStress ζ η A, A⟫_ℝ := by
    conv_lhs => rw [← infinitesimalStrain_add_infinitesimalRotation M]
    rw [inner_add_right, horth_rot, add_zero]
  rw [hsplit, viscosityStress_def, inner_add_left]
  have h1 : ⟪(2 * η (alphaInv A, betaInv A)) • deviatoric A, A⟫_ℝ =
      4 * η (alphaInv A, betaInv A) * betaInv A ^ 2 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_deviatoric_left,
      real_inner_self_eq_norm_sq, betaInv_sq]
    ring
  have h2 : ⟪(ζ (alphaInv A, betaInv A) * alphaInv A) • (1 : Matrix (Fin 2) (Fin 2) ℝ), A⟫_ℝ =
      ζ (alphaInv A, betaInv A) * alphaInv A ^ 2 := by
    rw [frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_real_inner_eq_sum_mul,
      alphaInv_def]
    simp only [Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte, one_mul,
      Fin.reduceEq, zero_mul, add_zero, zero_add, trace_fin_two]
    ring
  rw [h1, h2]
  ring

/-- **Dissipativity Equivalence** (`eq:dissipative_visc`):
$\mathcal{C}(\mathbf{D}\mathbf{u}) : \nabla\mathbf{u} \ge 0$ for all velocity gradients
$\nabla\mathbf{u} \in \mathbb{R}^{2\times 2}$ if and only if
$\zeta(\alpha,\beta)\alpha^2 + 4\eta(\alpha,\beta)\beta^2 \ge 0$ for all
$(\alpha, \beta) \in \mathbb{R} \times \mathbb{R}_{\ge 0}$. -/
theorem dissipative_viscosityStress_iff (ζ η : ℝ × ℝ → ℝ) :
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ ⟪viscosityStress ζ η (infinitesimalStrain M), M⟫_ℝ) ↔
      (∀ α β : ℝ, 0 ≤ β → 0 ≤ ζ (α, β) * α ^ 2 + 4 * η (α, β) * β ^ 2) := by
  constructor
  · intro h α β hβ
    obtain ⟨A, hA, hα, hβ_eq⟩ := exists_symm_with_invariants α β hβ
    have hM := h A
    rw [viscosityStress_inner_symmGrad, infinitesimalStrain_eq_self_of_isSymm hA,
      hα, hβ_eq] at hM
    exact hM
  · intro h M
    rw [viscosityStress_inner_symmGrad]
    exact h _ _ (betaInv_nonneg _)

end Papers.arxiv_2610_07236
