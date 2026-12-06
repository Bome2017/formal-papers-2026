module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelo, Yingda Cheng,
   "Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
   Equation", arXiv:2606.29002, https://arxiv.org/abs/2606.29002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2606_29002.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Low-Rank Factor Truncation, Transmon Models, and Exact Two-Qubit Solution (`arXiv:2606.29002`)

Formalization of Sections 2.1, 6, and 7 of Jiuhua Hu, Daniel Appelö, and Yingda Cheng, *Gregory
Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad Equation*
(`arXiv:2606.29002`):

1. **Low-Rank Factor Representation and Truncation (Section 6)**:
   - Gram-factor representation `gramFactor V = V * Vᴴ`, horizontal concatenation `horizConcat`,
     and indexed block-column concatenation `sigmaConcat`.
   - Two-stage low-rank factor matrices `gregoryNpiOfflineFactor` (`\widetilde{V}^{n+N_q^{(p)}}`)
     and `gregoryNpiIterateFactor` (`V^{n+N_q^{(p)}, k}`), together with exact factorization
     identities `gramFactor_gregoryNpiOfflineFactor` and `gramFactor_gregoryNpiIterateFactor` for
     orders `2 ≤ p ≤ 9` and `0 ≤ dt`.
   - Preservation of positive semidefiniteness, Hermiticity, and density-matrix validity after
     trace renormalization under arbitrary direct or hierarchical SVD truncation (`V_tr`), plus
     the Frobenius-norm factor-to-density perturbation bound.
2. **Multi-Subsystem Transmon Device Model and Rotating-Wave Frame (Sections 2.1 & 7)**:
   - Single-qudit lowering matrix `singleLowering`, tensor-product lowering operators
     `subsystemLowering` (`a_k`), drift Hamiltonian `transmonDriftHamiltonian` (`H_d`), control
     Hamiltonian `transmonControlHamiltonian` (`H_c(t)`), jump operators `transmonJumpOperators`
     (`\mathcal{L}_{1k}, \mathcal{L}_{2k}`), Lindbladian `transmonLindbladian`, and rotating-wave
     transformed Hamiltonians `rwaDriftHamiltonian` (`\widetilde{H}_d(t)`) and
     `rwaControlHamiltonian` (`\widetilde{H}_c(t)`), with Hermiticity proofs.
3. **Exact Closed-Form Analytic Two-Qubit Solution and Benchmark Configurations (Section 7)**:
   - Exact closed-form analytic solution `twoQubitExactDensity` of the two-qubit Lindblad master
     equation (`Section 7.1`), initial condition `|10⟩⟨10|`, density-matrix preservation for all
     `t ≥ 0`, exact ODE verification `hasDerivAt_twoQubitExactDensity`, and instantiation on the
     paper's benchmark parameters (`J₀₁ = 1/5`, `μ = γ₁ = γ₂ = 1/50`).
   - Multi-subsystem parameter instantiations for the `3 × 20` qudit-resonator system (`Table 3`,
     `main.tex:1045-1061`) and `4 × 4 × 10` two-qudit-resonator CNOT system (`Table 4`,
     `main.tex:1123-1138`), in consistent `ns` / `GHz = ns⁻¹` units.

## Source correspondence

`main.tex` (`arXiv:2606.29002`):
- Section 2.1: `singleLowering`, `subsystemLowering`, `transmonDriftHamiltonian`,
  `transmonControlHamiltonian`, `transmonJumpOperators`, `transmonLindbladian`.
- Section 6: `gramFactor`, `horizConcat`, `sigmaConcat`,
  `gregoryNpiOfflineFactor`, `gregoryNpiIterateFactor`, `gramFactor_gregoryNpiOfflineFactor`,
  `gramFactor_gregoryNpiIterateFactor`, `isDensityMatrix_renormalizeTrace_gramFactor`,
  `frobenius_norm_gramFactor_sub_le`.
- Section 7: `rwaDriftHamiltonian`,
  `rwaControlHamiltonian`, `twoQubitHamiltonian`, `twoQubitJumps`, `twoQubitExactDensity`,
  `twoQubitExactDensity_zero`, `isDensityMatrix_twoQubitExactDensity`,
  `hasDerivAt_twoQubitExactDensity`, `twoQubitPaperBenchmark_exact_solution`,
  `quditResonatorModel`, `twoQuditResonatorModel`.

## Formalization Notes

- `quditResonatorModel` (`Section 7.2`, `Table 3`, `main.tex:1045-1061`) and
  `twoQuditResonatorModel` (`Section 7.3`, `Table 4`, `main.tex:1123-1138, 1164-1167`) convert
  all relaxation/dephasing times from `μs` to `ns` (`× 10³`) to match the `GHz` (`ns⁻¹`)
  Hamiltonian frequencies, and encode `T₂¹ = ∞` in `quditResonatorModel` as `0`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_29002

/-! ### 1. Low-Rank Factor Representation, Two-Stage Assembly, and Truncation (Section 6) -/

section LowRankFactor

/-- Low-rank Gram-factor map `V ↦ V * Vᴴ` representing `\rho = V V^\dagger` (Section 6). -/
@[expose, nolint defsWithUnderscore]
def gramFactor {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ) : Matrix ι ι ℂ := V * Vᴴ

theorem gramFactor_def {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ) :
    gramFactor V = V * Vᴴ := rfl

@[simp, grind =] theorem gramFactor_apply {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ)
    (i j : ι) : gramFactor V i j = ∑ k : r, V i k * star (V j k) := rfl

/-- Every Gram factor `V * Vᴴ` is positive semidefinite. -/
theorem posSemidef_gramFactor {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ) :
    (gramFactor V).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V

/-- Every Gram factor `V * Vᴴ` is Hermitian. -/
theorem isHermitian_gramFactor {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ) :
    (gramFactor V).IsHermitian := (posSemidef_gramFactor V).isHermitian

/-- `gramFactor V = 0` if and only if `V = 0`. -/
theorem gramFactor_eq_zero_iff {ι r : Type*} [Fintype r] (V : Matrix ι r ℂ) :
    gramFactor V = 0 ↔ V = 0 := Matrix.self_mul_conjTranspose_eq_zero

/-- Left-multiplying a low-rank factor `V` by `A` conjugates `gramFactor V` by `A`. -/
theorem gramFactor_mul_left {ι r : Type*} [Fintype ι] [Fintype r]
    (A : Matrix ι ι ℂ) (V : Matrix ι r ℂ) :
    gramFactor (A * V) = A * gramFactor V * Aᴴ := by
  simp only [gramFactor_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Scaling a low-rank factor by a real scalar `c` scales `gramFactor V` by `c ^ 2`. -/
theorem gramFactor_smul_real {ι r : Type*} [Fintype r] (c : ℝ) (V : Matrix ι r ℂ) :
    gramFactor ((c : ℂ) • V) = ((c ^ 2 : ℝ) : ℂ) • gramFactor V := by
  ext i j
  simp only [gramFactor_apply, Matrix.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Scaling a low-rank factor by `\sqrt{c}` (`c ≥ 0`) scales `gramFactor V` by `c`. -/
theorem gramFactor_sqrt_smul {ι r : Type*} [Fintype r] {c : ℝ} (hc : 0 ≤ c)
    (V : Matrix ι r ℂ) :
    gramFactor (((Real.sqrt c : ℝ) : ℂ) • V) = (c : ℂ) • gramFactor V := by
  rw [gramFactor_smul_real, Real.sq_sqrt hc]

/-- Horizontal concatenation `[A  B]` of two low-rank factor matrices. -/
@[expose, nolint defsWithUnderscore]
def horizConcat {ι r₁ r₂ : Type*} (A : Matrix ι r₁ ℂ) (B : Matrix ι r₂ ℂ) :
    Matrix ι (r₁ ⊕ r₂) ℂ := Matrix.fromCols A B

theorem horizConcat_def {ι r₁ r₂ : Type*} (A : Matrix ι r₁ ℂ) (B : Matrix ι r₂ ℂ) :
    horizConcat A B = Matrix.fromCols A B := rfl

@[simp, grind =] theorem horizConcat_apply_inl {ι r₁ r₂ : Type*} (A : Matrix ι r₁ ℂ)
    (B : Matrix ι r₂ ℂ) (i : ι) (j : r₁) : horizConcat A B i (Sum.inl j) = A i j := rfl

@[simp, grind =] theorem horizConcat_apply_inr {ι r₁ r₂ : Type*} (A : Matrix ι r₁ ℂ)
    (B : Matrix ι r₂ ℂ) (i : ι) (j : r₂) : horizConcat A B i (Sum.inr j) = B i j := rfl

/-- Horizontal concatenation `[A  B]` corresponds to summing Gram factors `A Aᴴ + B Bᴴ`. -/
theorem gramFactor_horizConcat {ι r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (A : Matrix ι r₁ ℂ) (B : Matrix ι r₂ ℂ) :
    gramFactor (horizConcat A B) = gramFactor A + gramFactor B := by
  ext i j
  simp [gramFactor_apply, Fintype.sum_sum_type]

/-- Horizontal concatenation of an indexed family of low-rank factor blocks `V k`. -/
@[expose, nolint defsWithUnderscore]
def sigmaConcat {ι κ : Type*} {r : κ → Type*} (V : ∀ k, Matrix ι (r k) ℂ) :
    Matrix ι (Σ k, r k) ℂ := Matrix.of fun i ⟨k, j⟩ ↦ V k i j

theorem sigmaConcat_def {ι κ : Type*} {r : κ → Type*} (V : ∀ k, Matrix ι (r k) ℂ) :
    sigmaConcat V = Matrix.of fun i ⟨k, j⟩ ↦ V k i j := rfl

@[simp, grind =] theorem sigmaConcat_apply {ι κ : Type*} {r : κ → Type*}
    (V : ∀ k, Matrix ι (r k) ℂ) (i : ι) (k : κ) (j : r k) :
    sigmaConcat V i ⟨k, j⟩ = V k i j := rfl

/-- Indexed block-column concatenation corresponds to summing Gram factors `∑ k, V k (V k)ᴴ`. -/
theorem gramFactor_sigmaConcat {ι κ : Type*} [Fintype κ] {r : κ → Type*}
    [∀ k, Fintype (r k)] (V : ∀ k, Matrix ι (r k) ℂ) :
    gramFactor (sigmaConcat V) = ∑ k : κ, gramFactor (V k) := by
  ext i j
  simp [gramFactor_apply, Matrix.sum_apply, Fintype.sum_sigma]

private theorem gregoryWeight_pos_of_le_nine {p j : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    (hj : j ≤ gregorySteps p) : 0 < Quadrature.gregoryWeight p j := by
  have hlt : j < 2 * p - 2 := by rw [gregorySteps_def] at hj; omega
  have hpos := Quadrature.isPositive_gregoryUnitRule hp2 hp9 ⟨j, hlt⟩
  have hw : (Quadrature.gregoryUnitRule p hp2).weights ⟨j, hlt⟩ =
      Quadrature.gregoryWeight p j / ((2 * p - 3 : ℕ) : ℝ) := by
    simp [Quadrature.gregoryUnitRule_weights]
  rw [hw] at hpos
  have hden : (0 : ℝ) < ((2 * p - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_pos_iff_of_pos_right hden).mp hpos

/-- Column index type for the Stage-1 offline low-rank factor `\widetilde{V}^{n+N_q^{(p)}}`. -/
@[nolint defsWithUnderscore]
abbrev OfflineFactorCol (α : Type*) (p : ℕ) (hp : 2 ≤ p)
    (r_hist : Fin (gregorySteps p) → Type*) : Type _ :=
  r_hist ⟨0, by rw [gregorySteps_def]; omega⟩ ⊕
    (Σ ja : Fin (gregorySteps p) × α, r_hist ja.1)

/-- Stage-1 offline low-rank factor matrix `\widetilde{V}^{n+N_q^{(p)}}` (Section 6, lines
836–846), concatenating `U 0 * V^n` with `\sqrt{\omega_j^{(p)} \Delta t} U_j L_\alpha V^{n+j}`
over `j = 0, \dots, N_q^{(p)} - 1` and jump channels `\alpha`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiOfflineFactor {α ι : Type*} [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (hp : 2 ≤ p) (dt : ℝ)
    {r_hist : Fin (gregorySteps p) → Type*}
    (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) :
    Matrix ι (OfflineFactorCol α p hp r_hist) ℂ :=
  let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
  horizConcat (U 0 * V_hist i₀)
    (sigmaConcat fun ja : Fin (gregorySteps p) × α ↦
      ((Real.sqrt (Quadrature.gregoryWeight p ja.1.1 * dt) : ℝ) : ℂ) •
        (U ja.1.1 * L ja.2 * V_hist ja.1))

theorem gregoryNpiOfflineFactor_def {α ι : Type*} [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (hp : 2 ≤ p) (dt : ℝ)
    {r_hist : Fin (gregorySteps p) → Type*}
    (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) :
    gregoryNpiOfflineFactor L U p hp dt V_hist =
      let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
      horizConcat (U 0 * V_hist i₀)
        (sigmaConcat fun ja : Fin (gregorySteps p) × α ↦
          ((Real.sqrt (Quadrature.gregoryWeight p ja.1.1 * dt) : ℝ) : ℂ) •
            (U ja.1.1 * L ja.2 * V_hist ja.1)) := rfl

/-- Exact factorization identity for the Stage-1 offline low-rank matrix:
`\widetilde{V}^{n+N_q^{(p)}} (\widetilde{V}^{n+N_q^{(p)}})^\dagger =
\widetilde{\rho}^{n+N_q^{(p)}}` for `2 ≤ p ≤ 9` and `0 ≤ dt`. -/
theorem gramFactor_gregoryNpiOfflineFactor {α ι : Type*} [Fintype α] [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt : ℝ} (hdt : 0 ≤ dt) {r_hist : Fin (gregorySteps p) → Type*}
    [∀ j, Fintype (r_hist j)] (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) :
    gramFactor (gregoryNpiOfflineFactor L U p hp2 dt V_hist) =
      gregoryNpiOfflineBase L U p dt (fun j ↦ gramFactor (V_hist j)) := by
  rw [gregoryNpiOfflineFactor_def, gregoryNpiOfflineBase_def]
  split_ifs
  dsimp only
  rw [gramFactor_horizConcat, gramFactor_sigmaConcat, gramFactor_mul_left,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : 0 ≤ Quadrature.gregoryWeight p j.1 * dt :=
    mul_nonneg (gregoryWeight_pos_of_le_nine hp2 hp9 j.2.le).le hdt
  simp_rw [gramFactor_sqrt_smul hw, ← Finset.smul_sum, Matrix.mul_assoc,
    gramFactor_mul_left (U j.1) (L _ * V_hist j), gramFactor_mul_left (L _) (V_hist j),
    QuantumInformation.lindbladJumpOp_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

/-- Column index type for the Stage-2 inner Picard low-rank factor `V^{n+N_q^{(p)}, k}`. -/
@[expose, nolint defsWithUnderscore]
def IterateFactorCol.{u, v} (α : Type v) (p : ℕ) (hp : 2 ≤ p)
    (r_hist : Fin (gregorySteps p) → Type u) : ℕ → Type (max u v)
  | 0 => ULift.{v} (r_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩)
  | k + 1 =>
      OfflineFactorCol α p hp r_hist ⊕ (Σ _ : α, IterateFactorCol α p hp r_hist k)

/-- `Fintype` instance for the recursive Stage-2 column index type `IterateFactorCol`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def fintypeIterateFactorCol (α : Type*) [Fintype α] (p : ℕ) (hp : 2 ≤ p)
    (r_hist : Fin (gregorySteps p) → Type*) [∀ j, Fintype (r_hist j)] :
    ∀ k, Fintype (IterateFactorCol α p hp r_hist k)
  | 0 => ULift.fintype _
  | k + 1 =>
      let _ := fintypeIterateFactorCol α p hp r_hist k
      instFintypeSum (OfflineFactorCol α p hp r_hist)
        (Σ _ : α, IterateFactorCol α p hp r_hist k)

/-- Stage-2 online Picard low-rank factor matrix `V^{n+N_q^{(p)}, k}` (Section 6, lines
861–869), initialized at `V^{n+N_q^{(p)}-1}` and appending
`\sqrt{\omega_{N_q^{(p)}}^{(p)} \Delta t} L_\alpha V^{n+N_q^{(p)}, k-1}` to
`\widetilde{V}^{n+N_q^{(p)}}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiIterateFactor.{u, v, w} {α : Type v} {ι : Type w} [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (hp : 2 ≤ p) (dt : ℝ)
    {r_hist : Fin (gregorySteps p) → Type u}
    (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) :
    (k : ℕ) → Matrix ι (IterateFactorCol α p hp r_hist k) ℂ
  | 0 =>
      (V_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩).submatrix id ULift.down
  | k + 1 =>
      horizConcat (gregoryNpiOfflineFactor L U p hp dt V_hist)
        (sigmaConcat fun a : α ↦
          ((Real.sqrt (Quadrature.gregoryWeight p (gregorySteps p) * dt) : ℝ) : ℂ) •
            (L a * gregoryNpiIterateFactor L U p hp dt V_hist k))

theorem gregoryNpiIterateFactor_zero {α ι : Type*} [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (hp : 2 ≤ p) (dt : ℝ)
    {r_hist : Fin (gregorySteps p) → Type*}
    (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) :
    gregoryNpiIterateFactor L U p hp dt V_hist 0 =
      (V_hist ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩).submatrix id ULift.down := rfl

theorem gregoryNpiIterateFactor_succ {α ι : Type*} [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (hp : 2 ≤ p) (dt : ℝ)
    {r_hist : Fin (gregorySteps p) → Type*}
    (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) (k : ℕ) :
    gregoryNpiIterateFactor L U p hp dt V_hist (k + 1) =
      horizConcat (gregoryNpiOfflineFactor L U p hp dt V_hist)
        (sigmaConcat fun a : α ↦
          ((Real.sqrt (Quadrature.gregoryWeight p (gregorySteps p) * dt) : ℝ) : ℂ) •
            (L a * gregoryNpiIterateFactor L U p hp dt V_hist k)) := rfl

/-- Exact factorization identity for every Stage-2 inner Picard iterate:
`V^{n+N_q^{(p)}, k} (V^{n+N_q^{(p)}, k})^\dagger = \rho^{n+N_q^{(p)}, k}` for `2 ≤ p ≤ 9`
and `0 ≤ dt`. -/
theorem gramFactor_gregoryNpiIterateFactor {α ι : Type*} [Fintype α] [Fintype ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt : ℝ} (hdt : 0 ≤ dt) {r_hist : Fin (gregorySteps p) → Type*}
    [∀ j, Fintype (r_hist j)] (V_hist : ∀ j, Matrix ι (r_hist j) ℂ) (k : ℕ) :
    @gramFactor ι (IterateFactorCol α p hp2 r_hist k) (fintypeIterateFactorCol α p hp2 r_hist k)
        (gregoryNpiIterateFactor L U p hp2 dt V_hist k) =
      gregoryNpiIterateCompact L U p dt (fun j ↦ gramFactor (V_hist j)) k := by
  induction k with
  | zero =>
      let _ := fintypeIterateFactorCol α p hp2 r_hist 0
      rw [gregoryNpiIterateFactor_zero, gregoryNpiIterateCompact_zero]
      split_ifs
      ext i j
      simp only [gramFactor_apply]
      exact Equiv.ulift.sum_comp
        (fun x ↦ V_hist ⟨gregorySteps p - 1, _⟩ i x * star (V_hist ⟨gregorySteps p - 1, _⟩ j x))
  | succ k ih =>
      let _ := fintypeIterateFactorCol α p hp2 r_hist k
      change @gramFactor ι _
          (instFintypeSum (OfflineFactorCol α p hp2 r_hist)
            (Σ _ : α, IterateFactorCol α p hp2 r_hist k))
          (gregoryNpiIterateFactor L U p hp2 dt V_hist (k + 1)) = _
      rw [gregoryNpiIterateFactor_succ, gregoryNpiIterateCompact_succ,
        gregoryNpiCompactPicardStep_def, gramFactor_horizConcat,
        gramFactor_gregoryNpiOfflineFactor L U hp2 hp9 hdt V_hist, gramFactor_sigmaConcat]
      have hw : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p) * dt :=
        mul_nonneg (gregoryWeight_pos_of_le_nine hp2 hp9 le_rfl).le hdt
      simp_rw [gramFactor_sqrt_smul hw, ← Finset.smul_sum, gramFactor_mul_left, ih,
        QuantumInformation.lindbladJumpOp_apply]

/-- Any nonzero truncated low-rank factor `V_tr` produces a genuine density matrix after trace
renormalization (Section 6, lines 882–889). -/
theorem isDensityMatrix_renormalizeTrace_gramFactor {ι r' : Type*} [Fintype ι] [Fintype r']
    {V_tr : Matrix ι r' ℂ} (hV : V_tr ≠ 0) :
    QuantumInformation.IsDensityMatrix
      (QuantumInformation.renormalizeTrace (gramFactor V_tr)) :=
  QuantumInformation.isDensityMatrix_renormalizeTrace_of_ne_zero
    (posSemidef_gramFactor V_tr) ((gramFactor_eq_zero_iff V_tr).not.mpr hV)

/-- Hierarchical column-grouped SVD truncation preserves density-matrix validity after trace
renormalization whenever the concatenated truncated factor is nonzero (Section 6, line 882). -/
theorem isDensityMatrix_renormalizeTrace_gramFactor_sigmaConcat {ι κ : Type*}
    [Fintype ι] [Fintype κ] {r' : κ → Type*} [∀ k, Fintype (r' k)]
    {V_groups : ∀ k, Matrix ι (r' k) ℂ} (hV : sigmaConcat V_groups ≠ 0) :
    QuantumInformation.IsDensityMatrix
      (QuantumInformation.renormalizeTrace (gramFactor (sigmaConcat V_groups))) :=
  isDensityMatrix_renormalizeTrace_gramFactor hV

/-- Frobenius-norm perturbation bound from low-rank factor truncation error `‖V - V_tr‖_F` to
density-matrix error `‖V Vᴴ - V_tr V_trᴴ‖_F`. -/
theorem frobenius_norm_gramFactor_sub_le {ι r : Type*} [Fintype ι] [Fintype r]
    (V V_tr : Matrix ι r ℂ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖gramFactor V - gramFactor V_tr‖ ≤ (‖V‖ + ‖V_tr‖) * ‖V - V_tr‖) := by
  open scoped Matrix.Norms.Frobenius in
  have hsplit : gramFactor V - gramFactor V_tr =
      (V - V_tr) * Vᴴ + V_tr * (V - V_tr)ᴴ := by
    simp only [gramFactor_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
    abel
  rw [hsplit]
  calc ‖(V - V_tr) * Vᴴ + V_tr * (V - V_tr)ᴴ‖
      ≤ ‖(V - V_tr) * Vᴴ‖ + ‖V_tr * (V - V_tr)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖V - V_tr‖ * ‖Vᴴ‖ + ‖V_tr‖ * ‖(V - V_tr)ᴴ‖ :=
        add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = (‖V‖ + ‖V_tr‖) * ‖V - V_tr‖ := by
        rw [Matrix.frobenius_norm_conjTranspose, Matrix.frobenius_norm_conjTranspose]; ring

end LowRankFactor

/-! ### 2. Multi-Subsystem Transmon Device Model and Rotating-Wave Frame (Sections 2.1 & 7) -/

section TransmonModel

/-- Single-qudit lowering matrix `a^{(n)}` of dimension `n × n` with `(i, j)` entry `\sqrt{j}`
when `j = i + 1` and `0` otherwise (Section 2.1, lines 249–255). -/
@[expose, nolint defsWithUnderscore]
noncomputable def singleLowering (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if j.1 = i.1 + 1 then ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) else 0

theorem singleLowering_def (n : ℕ) :
    singleLowering n = Matrix.of fun i j : Fin n ↦
      if j.1 = i.1 + 1 then ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) else 0 := rfl

@[simp, grind =] theorem singleLowering_apply (n : ℕ) (i j : Fin n) :
    singleLowering n i j =
      if j.1 = i.1 + 1 then ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) else 0 := rfl

/-- Tensor-product basis index type `Fin (dims 0) × ⋯ × Fin (dims (Q - 1))` for a `Q`-subsystem
quantum device. -/
@[nolint defsWithUnderscore]
abbrev MultiQuditIndex {Q : ℕ} (dims : Fin Q → ℕ) : Type := ∀ q : Fin Q, Fin (dims q)

/-- Multi-subsystem lowering operator `a_k = I_{n_0} ⊗ ⋯ ⊗ a^{(n_k)} ⊗ ⋯ ⊗ I_{n_{Q-1}}` acting
on subsystem `k` (Section 2.1, lines 240–246). -/
@[expose, nolint defsWithUnderscore]
noncomputable def subsystemLowering {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  Matrix.of fun x y : MultiQuditIndex dims ↦
    if ∀ q : Fin Q, q ≠ k → x q = y q then singleLowering (dims k) (x k) (y k) else 0

theorem subsystemLowering_def {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q) :
    subsystemLowering dims k = Matrix.of fun x y : MultiQuditIndex dims ↦
      if ∀ q : Fin Q, q ≠ k → x q = y q then singleLowering (dims k) (x k) (y k) else 0 := rfl

@[simp, grind =] theorem subsystemLowering_apply {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q)
    (x y : MultiQuditIndex dims) :
    subsystemLowering dims k x y =
      if ∀ q : Fin Q, q ≠ k → x q = y q then singleLowering (dims k) (x k) (y k) else 0 := rfl

private def siteOp {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q)
    (M : Matrix (Fin (dims k)) (Fin (dims k)) ℂ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  Matrix.of fun x y : MultiQuditIndex dims ↦
    if ∀ q : Fin Q, q ≠ k → x q = y q then M (x k) (y k) else 0

private theorem subsystemLowering_eq_siteOp {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q) :
    subsystemLowering dims k = siteOp dims k (singleLowering (dims k)) := rfl

private theorem siteOp_conjTranspose {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q)
    (M : Matrix (Fin (dims k)) (Fin (dims k)) ℂ) :
    (siteOp dims k M)ᴴ = siteOp dims k Mᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
  by_cases h : ∀ q : Fin Q, q ≠ k → y q = x q
  · have h' : ∀ q : Fin Q, q ≠ k → x q = y q := fun q hq ↦ (h q hq).symm
    split_ifs; rfl
  · have h' : ¬ ∀ q : Fin Q, q ≠ k → x q = y q := fun h' ↦ h fun q hq ↦ (h' q hq).symm
    split_ifs; simp

private theorem siteOp_mul_apply_of_other {Q : ℕ} (dims : Fin Q → ℕ) {a b : Fin Q} (hab : a ≠ b)
    (A : Matrix (Fin (dims a)) (Fin (dims a)) ℂ)
    (B : Matrix (Fin (dims b)) (Fin (dims b)) ℂ)
    (x y : MultiQuditIndex dims) (hother : ∀ q : Fin Q, q ≠ a → q ≠ b → x q = y q) :
    (siteOp dims a A * siteOp dims b B) x y = A (x a) (y a) * B (x b) (y b) := by
  classical
  let z₀ : MultiQuditIndex dims := Function.update x a (y a)
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply]
  rw [Finset.sum_eq_single z₀]
  · have ha : ∀ q : Fin Q, q ≠ a → x q = z₀ q := fun q hq ↦ by
      simp [z₀, Function.update_of_ne hq]
    have hb : ∀ q : Fin Q, q ≠ b → z₀ q = y q := fun q hq ↦ by
      by_cases hqa : q = a
      · subst hqa; simp [z₀]
      · simp only [z₀, Function.update_of_ne hqa]; exact hother q hqa hq
    have hza : z₀ a = y a := by simp [z₀]
    have hzb : z₀ b = x b := by simp [z₀, Function.update_of_ne hab.symm]
    split_ifs; simp [hza, hzb]
  · intro z _ hne
    by_cases hza : ∀ q : Fin Q, q ≠ a → x q = z q
    · have hne_a : z a ≠ y a := fun hza_eq ↦ hne <| funext fun q ↦ by
        by_cases hqa : q = a
        · subst hqa; simp [z₀, hza_eq]
        · simp [z₀, Function.update_of_ne hqa, (hza q hqa).symm]
      have hnotb : ¬ ∀ q : Fin Q, q ≠ b → z q = y q := fun hzb ↦ hne_a (hzb a hab)
      split_ifs; simp
    · split_ifs <;> simp
  · intro hmem; exact absurd (Finset.mem_univ z₀) hmem

private theorem siteOp_mul_apply_of_not_other {Q : ℕ} (dims : Fin Q → ℕ) {a b : Fin Q}
    (A : Matrix (Fin (dims a)) (Fin (dims a)) ℂ)
    (B : Matrix (Fin (dims b)) (Fin (dims b)) ℂ)
    (x y : MultiQuditIndex dims) (hnot : ¬ ∀ q : Fin Q, q ≠ a → q ≠ b → x q = y q) :
    (siteOp dims a A * siteOp dims b B) x y = 0 := by
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hza : ∀ q : Fin Q, q ≠ a → x q = z q
  · have hnotb : ¬ ∀ q : Fin Q, q ≠ b → z q = y q := fun hzb ↦
      hnot fun q hqa hqb ↦ (hza q hqa).trans (hzb q hqb)
    split_ifs; simp
  · split_ifs <;> simp

private theorem siteOp_comm_of_ne {Q : ℕ} (dims : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l)
    (M : Matrix (Fin (dims k)) (Fin (dims k)) ℂ)
    (N : Matrix (Fin (dims l)) (Fin (dims l)) ℂ) :
    siteOp dims k M * siteOp dims l N = siteOp dims l N * siteOp dims k M := by
  ext x y
  by_cases hother : ∀ q : Fin Q, q ≠ k → q ≠ l → x q = y q
  · have hother' : ∀ q : Fin Q, q ≠ l → q ≠ k → x q = y q := fun q hql hqk ↦ hother q hqk hql
    rw [siteOp_mul_apply_of_other dims hkl M N x y hother,
      siteOp_mul_apply_of_other dims hkl.symm N M x y hother', mul_comm]
  · have hother' : ¬ ∀ q : Fin Q, q ≠ l → q ≠ k → x q = y q :=
      fun h ↦ hother fun q hqk hql ↦ h q hql hqk
    rw [siteOp_mul_apply_of_not_other dims M N x y hother,
      siteOp_mul_apply_of_not_other dims N M x y hother']

private theorem subsystemLowering_comm_of_ne {Q : ℕ} (dims : Fin Q → ℕ) {k l : Fin Q}
    (hkl : k ≠ l) :
    subsystemLowering dims k * subsystemLowering dims l =
      subsystemLowering dims l * subsystemLowering dims k := by
  simp only [subsystemLowering_eq_siteOp]
  exact siteOp_comm_of_ne dims hkl _ _

private theorem subsystemLowering_conjTranspose_comm_of_ne {Q : ℕ} (dims : Fin Q → ℕ)
    {k l : Fin Q} (hkl : k ≠ l) :
    (subsystemLowering dims k)ᴴ * subsystemLowering dims l =
      subsystemLowering dims l * (subsystemLowering dims k)ᴴ := by
  simp only [subsystemLowering_eq_siteOp, siteOp_conjTranspose]
  exact siteOp_comm_of_ne dims hkl _ _

/-- Multi-subsystem transmon drift Hamiltonian `H_d` (Section 2.1, lines 225–238):
`∑_k (\omega_k a_k^\dagger a_k - (\xi_k/2) a_k^\dagger a_k^\dagger a_k a_k +`
`\sum_{l > k} (J_{kl}(a_k^\dagger a_l + a_k a_l^\dagger) -`
`\xi_{kl} a_k^\dagger a_k a_l^\dagger a_l))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def transmonDriftHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (ω ξ : Fin Q → ℝ) (J ξ_cross : Fin Q → Fin Q → ℝ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering dims k
    let nk := akᴴ * ak
    (ω k : ℂ) • nk - ((ξ k / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering dims l
        let nl := alᴴ * al
        ((J k l : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) -
          ((ξ_cross k l : ℝ) : ℂ) • (nk * nl)

theorem transmonDriftHamiltonian_def {Q : ℕ} (dims : Fin Q → ℕ)
    (ω ξ : Fin Q → ℝ) (J ξ_cross : Fin Q → Fin Q → ℝ) :
    transmonDriftHamiltonian dims ω ξ J ξ_cross =
      ∑ k : Fin Q,
        let ak := subsystemLowering dims k
        let nk := akᴴ * ak
        (ω k : ℂ) • nk - ((ξ k / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
            let al := subsystemLowering dims l
            let nl := alᴴ * al
            ((J k l : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) -
              ((ξ_cross k l : ℝ) : ℂ) • (nk * nl) := rfl

/-- Multi-subsystem control Hamiltonian `H_c(t) = \sum_{k=0}^{Q-1} f^k(t)(a_k + a_k^\dagger)`
(Section 2.1, line 259). -/
@[expose, nolint defsWithUnderscore]
noncomputable def transmonControlHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (f : Fin Q → ℝ → ℝ) (t : ℝ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering dims k
    ((f k t : ℝ) : ℂ) • (ak + akᴴ)

theorem transmonControlHamiltonian_def {Q : ℕ} (dims : Fin Q → ℕ)
    (f : Fin Q → ℝ → ℝ) (t : ℝ) :
    transmonControlHamiltonian dims f t =
      ∑ k : Fin Q,
        let ak := subsystemLowering dims k
        ((f k t : ℝ) : ℂ) • (ak + akᴴ) := rfl

/-- Multi-subsystem transmon relaxation and pure-dephasing jump operators
`\mathcal{L}_{1k} = (T_1^k)^{-1/2} a_k` and `\mathcal{L}_{2k} = (T_2^k)^{-1/2} a_k^\dagger a_k`
(Section 2.1, line 263). -/
@[expose, nolint defsWithUnderscore]
noncomputable def transmonJumpOperators {Q : ℕ} (dims : Fin Q → ℕ)
    (T₁ T₂ : Fin Q → ℝ) :
    Fin 2 × Fin Q → Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ
  | ⟨0, k⟩ => ((Real.sqrt (T₁ k))⁻¹ : ℂ) • subsystemLowering dims k
  | ⟨1, k⟩ =>
      let ak := subsystemLowering dims k
      ((Real.sqrt (T₂ k))⁻¹ : ℂ) • (akᴴ * ak)

/-- Multi-subsystem transmon Lindblad dissipator `\mathcal{L}(\rho)` (Section 2.1, lines
269–279). -/
@[expose, nolint defsWithUnderscore]
noncomputable def transmonLindbladian {Q : ℕ} (dims : Fin Q → ℕ)
    (T₁ T₂ : Fin Q → ℝ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ →ₗ[ℂ]
      Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  QuantumInformation.lindbladian (transmonJumpOperators dims T₁ T₂)

/-- Rotating-frame detuning `\eta_{kl} = \omega_k^r - \omega_l^r` (Section 7, line 922). -/
@[expose, nolint defsWithUnderscore]
def rwaDetuning {Q : ℕ} (ωr : Fin Q → ℝ) (k l : Fin Q) : ℝ := ωr k - ωr l

theorem rwaDetuning_def {Q : ℕ} (ωr : Fin Q → ℝ) (k l : Fin Q) :
    rwaDetuning ωr k l = ωr k - ωr l := rfl

/-- Rotating-wave transformed drift Hamiltonian `\widetilde{H}_d(t)` (Section 7, lines
897–911). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rwaDriftHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (ω ωr ξ : Fin Q → ℝ) (J ξ_cross : Fin Q → Fin Q → ℝ) (t : ℝ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering dims k
    let nk := akᴴ * ak
    ((ω k - ωr k : ℝ) : ℂ) • nk - ((ξ k / 2 : ℝ) : ℂ) • (akᴴ * akᴴ * ak * ak) -
      (∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering dims l
        let nl := alᴴ * al
        ((ξ_cross k l : ℝ) : ℂ) • (nk * nl)) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin Q ↦ k < l),
        let al := subsystemLowering dims l
        let η := rwaDetuning ωr k l
        ((J k l : ℝ) : ℂ) •
          (((Real.cos (η * t) : ℝ) : ℂ) • (akᴴ * al + ak * alᴴ) +
            (Complex.I * ((Real.sin (η * t) : ℝ) : ℂ)) • (akᴴ * al - ak * alᴴ))

/-- Rotating-wave transformed control Hamiltonian `\widetilde{H}_c(t)` (Section 7, lines
912–918). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rwaControlHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (pCtrl qCtrl : Fin Q → ℝ → ℝ) (t : ℝ) :
    Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ :=
  ∑ k : Fin Q,
    let ak := subsystemLowering dims k
    ((pCtrl k t : ℝ) : ℂ) • (ak + akᴴ) +
      (Complex.I * ((qCtrl k t : ℝ) : ℂ)) • (ak - akᴴ)

private theorem isHermitian_finset_sum {ι κ : Type*} (s : Finset κ)
    (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).IsHermitian) :
    (∑ k ∈ s, f k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq

private theorem isHermitian_numberOp {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q) :
    ((subsystemLowering dims k)ᴴ * subsystemLowering dims k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem isHermitian_kerrOp {Q : ℕ} (dims : Fin Q → ℕ) (k : Fin Q) :
    let ak := subsystemLowering dims k
    (akᴴ * akᴴ * ak * ak).IsHermitian := by
  dsimp only
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem isHermitian_hoppingSum {Q : ℕ} (dims : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    let ak := subsystemLowering dims k
    let al := subsystemLowering dims l
    (akᴴ * al + ak * alᴴ).IsHermitian := by
  dsimp only
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,
    subsystemLowering_conjTranspose_comm_of_ne dims hkl.symm,
    (subsystemLowering_conjTranspose_comm_of_ne dims hkl).symm, add_comm]

private theorem isHermitian_I_smul_hoppingDiff {Q : ℕ} (dims : Fin Q → ℕ) {k l : Fin Q}
    (hkl : k ≠ l) :
    let ak := subsystemLowering dims k
    let al := subsystemLowering dims l
    (Complex.I • (akᴴ * al - ak * alᴴ)).IsHermitian := by
  dsimp only
  have hcomm1 : (subsystemLowering dims l)ᴴ * subsystemLowering dims k =
      subsystemLowering dims k * (subsystemLowering dims l)ᴴ :=
    subsystemLowering_conjTranspose_comm_of_ne dims hkl.symm
  have hcomm2 : subsystemLowering dims l * (subsystemLowering dims k)ᴴ =
      (subsystemLowering dims k)ᴴ * subsystemLowering dims l :=
    (subsystemLowering_conjTranspose_comm_of_ne dims hkl).symm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    hcomm1, hcomm2, neg_smul, ← smul_neg, neg_sub]

private theorem isHermitian_crossKerr {Q : ℕ} (dims : Fin Q → ℕ) {k l : Fin Q} (hkl : k ≠ l) :
    let ak := subsystemLowering dims k
    let al := subsystemLowering dims l
    ((akᴴ * ak) * (alᴴ * al)).IsHermitian := by
  dsimp only
  have hcomm : (subsystemLowering dims l)ᴴ * subsystemLowering dims l *
      ((subsystemLowering dims k)ᴴ * subsystemLowering dims k) =
      (subsystemLowering dims k)ᴴ * subsystemLowering dims k *
      ((subsystemLowering dims l)ᴴ * subsystemLowering dims l) := by
    calc (subsystemLowering dims l)ᴴ * subsystemLowering dims l *
          ((subsystemLowering dims k)ᴴ * subsystemLowering dims k)
        = (subsystemLowering dims l)ᴴ *
            (subsystemLowering dims l * (subsystemLowering dims k)ᴴ) *
            subsystemLowering dims k := by simp only [Matrix.mul_assoc]
      _ = (subsystemLowering dims l)ᴴ *
            ((subsystemLowering dims k)ᴴ * subsystemLowering dims l) *
            subsystemLowering dims k := by
            rw [(subsystemLowering_conjTranspose_comm_of_ne dims hkl).symm]
      _ = ((subsystemLowering dims l)ᴴ * (subsystemLowering dims k)ᴴ) *
            (subsystemLowering dims l * subsystemLowering dims k) := by
            simp only [Matrix.mul_assoc]
      _ = ((subsystemLowering dims k)ᴴ * (subsystemLowering dims l)ᴴ) *
            (subsystemLowering dims k * subsystemLowering dims l) := by
            have hc1 : (subsystemLowering dims l)ᴴ * (subsystemLowering dims k)ᴴ =
                (subsystemLowering dims k)ᴴ * (subsystemLowering dims l)ᴴ := by
              have h := congrArg Matrix.conjTranspose
                (subsystemLowering_comm_of_ne dims hkl)
              simpa only [Matrix.conjTranspose_mul] using h
            rw [hc1, ← subsystemLowering_comm_of_ne dims hkl]
      _ = (subsystemLowering dims k)ᴴ * subsystemLowering dims k *
          ((subsystemLowering dims l)ᴴ * subsystemLowering dims l) := by
          calc ((subsystemLowering dims k)ᴴ * (subsystemLowering dims l)ᴴ) *
                (subsystemLowering dims k * subsystemLowering dims l)
              = (subsystemLowering dims k)ᴴ *
                  ((subsystemLowering dims l)ᴴ * subsystemLowering dims k) *
                  subsystemLowering dims l := by simp only [Matrix.mul_assoc]
            _ = (subsystemLowering dims k)ᴴ *
                  (subsystemLowering dims k * (subsystemLowering dims l)ᴴ) *
                  subsystemLowering dims l := by
                  rw [subsystemLowering_conjTranspose_comm_of_ne dims hkl.symm]
            _ = (subsystemLowering dims k)ᴴ * subsystemLowering dims k *
                ((subsystemLowering dims l)ᴴ * subsystemLowering dims l) := by
                simp only [Matrix.mul_assoc]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (isHermitian_numberOp dims l).eq,
    (isHermitian_numberOp dims k).eq, hcomm]

private theorem isHermitian_real_smul {ι : Type*} (r : ℝ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- The multi-subsystem transmon drift Hamiltonian `H_d` is Hermitian. -/
theorem isHermitian_transmonDriftHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (ω ξ : Fin Q → ℝ) (J ξ_cross : Fin Q → Fin Q → ℝ) :
    (transmonDriftHamiltonian dims ω ξ J ξ_cross).IsHermitian := by
  rw [transmonDriftHamiltonian_def]
  refine isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_
  refine ((isHermitian_real_smul _ (isHermitian_numberOp dims k)).sub
    (isHermitian_real_smul _ (isHermitian_kerrOp dims k))).add ?_
  refine isHermitian_finset_sum _ _ fun l hl ↦ ?_
  have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
  exact (isHermitian_real_smul _ (isHermitian_hoppingSum dims hkl)).sub
    (isHermitian_real_smul _ (isHermitian_crossKerr dims hkl))

/-- The multi-subsystem transmon control Hamiltonian `H_c(t)` is Hermitian for every `t : ℝ`. -/
theorem isHermitian_transmonControlHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (f : Fin Q → ℝ → ℝ) (t : ℝ) :
    (transmonControlHamiltonian dims f t).IsHermitian := by
  rw [transmonControlHamiltonian_def]
  refine isHermitian_finset_sum Finset.univ _ fun k _ ↦ isHermitian_real_smul _ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- The rotating-wave transformed drift Hamiltonian `\widetilde{H}_d(t)` is Hermitian for every
`t : ℝ`. -/
theorem isHermitian_rwaDriftHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (ω ωr ξ : Fin Q → ℝ) (J ξ_cross : Fin Q → Fin Q → ℝ) (t : ℝ) :
    (rwaDriftHamiltonian dims ω ωr ξ J ξ_cross t).IsHermitian := by
  unfold rwaDriftHamiltonian
  refine isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_
  refine (((isHermitian_real_smul _ (isHermitian_numberOp dims k)).sub
    (isHermitian_real_smul _ (isHermitian_kerrOp dims k))).sub ?_).add ?_
  · refine isHermitian_finset_sum _ _ fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    exact isHermitian_real_smul _ (isHermitian_crossKerr dims hkl)
  · refine isHermitian_finset_sum _ _ fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    refine isHermitian_real_smul _ ((isHermitian_real_smul _
      (isHermitian_hoppingSum dims hkl)).add ?_)
    have hsmul : (Complex.I * ((Real.sin (rwaDetuning ωr k l * t) : ℝ) : ℂ)) •
        ((subsystemLowering dims k)ᴴ * subsystemLowering dims l -
          subsystemLowering dims k * (subsystemLowering dims l)ᴴ) =
        ((Real.sin (rwaDetuning ωr k l * t) : ℝ) : ℂ) •
          (Complex.I • ((subsystemLowering dims k)ᴴ * subsystemLowering dims l -
            subsystemLowering dims k * (subsystemLowering dims l)ᴴ)) := by
      rw [mul_comm, mul_smul]
    rw [hsmul]
    exact isHermitian_real_smul _ (isHermitian_I_smul_hoppingDiff dims hkl)

/-- The rotating-wave transformed control Hamiltonian `\widetilde{H}_c(t)` is Hermitian for every
`t : ℝ`. -/
theorem isHermitian_rwaControlHamiltonian {Q : ℕ} (dims : Fin Q → ℕ)
    (pCtrl qCtrl : Fin Q → ℝ → ℝ) (t : ℝ) :
    (rwaControlHamiltonian dims pCtrl qCtrl t).IsHermitian := by
  unfold rwaControlHamiltonian
  refine isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_
  refine (isHermitian_real_smul _ ?_).add ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · have hsmul : (Complex.I * ((qCtrl k t : ℝ) : ℂ)) •
        (subsystemLowering dims k - (subsystemLowering dims k)ᴴ) =
        ((qCtrl k t : ℝ) : ℂ) •
          (Complex.I • (subsystemLowering dims k - (subsystemLowering dims k)ᴴ)) := by
      rw [mul_comm, mul_smul]
    rw [hsmul]
    refine isHermitian_real_smul _ ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]

/-- The multi-subsystem transmon Lindbladian is traceless on every operator `ρ`. -/
theorem trace_transmonLindbladian_eq_zero {Q : ℕ} (dims : Fin Q → ℕ)
    (T₁ T₂ : Fin Q → ℝ)
    (ρ : Matrix (MultiQuditIndex dims) (MultiQuditIndex dims) ℂ) :
    (transmonLindbladian dims T₁ T₂ ρ).trace = 0 :=
  QuantumInformation.trace_lindbladian_eq_zero _ ρ

end TransmonModel

/-! ### 3. Exact Closed-Form Analytic Two-Qubit Solution and Benchmark Models (Section 7) -/

section TwoQubitAndBenchmarks

/-- Two-qubit dipole-dipole interaction Hamiltonian `H = J_{01}(a_0^\dagger a_1 + a_0 a_1^\dagger)`
in the computational basis `|00⟩, |01⟩, |10⟩, |11⟩` (Section 7.1, line 940). -/
@[expose, nolint defsWithUnderscore]
def twoQubitHamiltonian (J₀₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (J₀₁ : ℂ) else 0

theorem twoQubitHamiltonian_def (J₀₁ : ℝ) :
    twoQubitHamiltonian J₀₁ = Matrix.of fun i j : Fin 4 ↦
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (J₀₁ : ℂ) else 0 := rfl

@[simp, grind =] theorem twoQubitHamiltonian_apply (J₀₁ : ℝ) (i j : Fin 4) :
    twoQubitHamiltonian J₀₁ i j =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (J₀₁ : ℂ) else 0 := rfl

/-- Hermiticity of the two-qubit interaction Hamiltonian `twoQubitHamiltonian J₀₁`. -/
theorem isHermitian_twoQubitHamiltonian (J₀₁ : ℝ) :
    (twoQubitHamiltonian J₀₁).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Four jump operators `\mathcal{L}_{10} = \sqrt{\mu}\,a_0`, `\mathcal{L}_{11} = \sqrt{\mu}\,a_1`,
`\mathcal{L}_{20} = \sqrt{\gamma_1}\,a_0^\dagger a_0`, and
`\mathcal{L}_{21} = \sqrt{\gamma_2}\,a_1^\dagger a_1` for the two-qubit system (Section 7.1,
lines 942–946). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoQubitJumps (μ γ₁ γ₂ : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then ((Real.sqrt μ : ℝ) : ℂ) else 0
  | 1 => Matrix.of fun i j : Fin 4 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then ((Real.sqrt μ : ℝ) : ℂ) else 0
  | 2 => Matrix.of fun i j : Fin 4 ↦
      if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then ((Real.sqrt γ₁ : ℝ) : ℂ) else 0
  | 3 => Matrix.of fun i j : Fin 4 ↦
      if (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then ((Real.sqrt γ₂ : ℝ) : ℂ) else 0

/-- Effective coherence decay parameter `a = (\gamma_1 + \gamma_2)/4` (Section 7.1, line 950). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoQubitDecayRateA (γ₁ γ₂ : ℝ) : ℝ := (γ₁ + γ₂) / 4

/-- Rabi-type oscillation frequency `b = \sqrt{4 J_{01}^2 - a^2}` (Section 7.1, line 951). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoQubitOscFreqB (J₀₁ γ₁ γ₂ : ℝ) : ℝ :=
  Real.sqrt (4 * J₀₁ ^ 2 - (twoQubitDecayRateA γ₁ γ₂) ^ 2)

/-- Exact closed-form density matrix `\rho(t)` of the two-qubit Lindblad master equation from
initial state `\rho(0) = |10\rangle\langle 10|` (Section 7.1, lines 956–991). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoQubitExactDensity (J₀₁ μ γ₁ γ₂ t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := twoQubitDecayRateA γ₁ γ₂
  let b := twoQubitOscFreqB J₀₁ γ₁ γ₂
  let osc := Real.exp (-(μ + a) * t) * (Real.cos (b * t) + (a / b) * Real.sin (b * t))
  let coh := (J₀₁ / b) * Real.exp (-(μ + a) * t) * Real.sin (b * t)
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => ((1 - Real.exp (-μ * t) : ℝ) : ℂ)
    | 1, 1 => (((Real.exp (-μ * t) - osc) / 2 : ℝ) : ℂ)
    | 2, 2 => (((Real.exp (-μ * t) + osc) / 2 : ℝ) : ℂ)
    | 1, 2 => -Complex.I * (coh : ℂ)
    | 2, 1 => Complex.I * (coh : ℂ)
    | _, _ => 0

/-- At `t = 0`, `twoQubitExactDensity` equals the pure initial state `|10⟩⟨10|`. -/
theorem twoQubitExactDensity_zero (J₀₁ μ γ₁ γ₂ : ℝ) :
    twoQubitExactDensity J₀₁ μ γ₁ γ₂ 0 = QuantumInformation.ketbraMatrix ![0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoQubitExactDensity, QuantumInformation.ketbraMatrix_apply]

private noncomputable def twoQubitBlockMatrix (r11 r22 r33 r23 r32 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => r11
    | 1, 1 => r22
    | 2, 2 => r33
    | 1, 2 => r23
    | 2, 1 => r32
    | _, _ => 0

private theorem twoQubitExactDensity_eq_block (J₀₁ μ γ₁ γ₂ t : ℝ) :
    twoQubitExactDensity J₀₁ μ γ₁ γ₂ t =
      let a := twoQubitDecayRateA γ₁ γ₂
      let b := twoQubitOscFreqB J₀₁ γ₁ γ₂
      let osc := Real.exp (-(μ + a) * t) * (Real.cos (b * t) + (a / b) * Real.sin (b * t))
      let coh := (J₀₁ / b) * Real.exp (-(μ + a) * t) * Real.sin (b * t)
      twoQubitBlockMatrix ((1 - Real.exp (-μ * t) : ℝ) : ℂ)
        (((Real.exp (-μ * t) - osc) / 2 : ℝ) : ℂ)
        (((Real.exp (-μ * t) + osc) / 2 : ℝ) : ℂ)
        (-Complex.I * (coh : ℂ)) (Complex.I * (coh : ℂ)) := rfl

private theorem twoQubit_comm_block (J₀₁ : ℝ) (r11 r22 r33 r23 r32 : ℂ) :
    twoQubitHamiltonian J₀₁ * twoQubitBlockMatrix r11 r22 r33 r23 r32 -
      twoQubitBlockMatrix r11 r22 r33 r23 r32 * twoQubitHamiltonian J₀₁ =
      twoQubitBlockMatrix 0 ((J₀₁ : ℂ) * (r32 - r23)) ((J₀₁ : ℂ) * (r23 - r32))
        ((J₀₁ : ℂ) * (r33 - r22)) ((J₀₁ : ℂ) * (r22 - r33)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoQubitHamiltonian, twoQubitBlockMatrix, Matrix.mul_apply] <;>
    ring

private theorem twoQubit_jump_sum_block (μ γ₁ γ₂ : ℝ) (hμ : 0 ≤ μ) (hγ₁ : 0 ≤ γ₁)
    (hγ₂ : 0 ≤ γ₂) (r11 r22 r33 r23 r32 : ℂ) :
    ∑ a : Fin 4, twoQubitJumps μ γ₁ γ₂ a * twoQubitBlockMatrix r11 r22 r33 r23 r32 *
      (twoQubitJumps μ γ₁ γ₂ a)ᴴ =
      twoQubitBlockMatrix ((μ : ℂ) * (r22 + r33)) ((γ₂ : ℂ) * r22) ((γ₁ : ℂ) * r33) 0 0 := by
  have hsqμ : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hμ]
  have hsqγ₁ : (Real.sqrt γ₁ : ℂ) ^ 2 = (γ₁ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ₁]
  have hsqγ₂ : (Real.sqrt γ₂ : ℂ) ^ 2 = (γ₂ : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoQubitJumps, twoQubitBlockMatrix, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_four, Complex.star_def] <;>
    norm_num
  all_goals
    ring_nf
    try rw [hsqμ]
    try rw [hsqγ₁]
    try rw [hsqγ₂]
    ring

private theorem twoQubit_jump_norm_sum (μ γ₁ γ₂ : ℝ) (hμ : 0 ≤ μ) (hγ₁ : 0 ≤ γ₁)
    (hγ₂ : 0 ≤ γ₂) :
    ∑ a : Fin 4, (twoQubitJumps μ γ₁ γ₂ a)ᴴ * twoQubitJumps μ γ₁ γ₂ a =
      Matrix.diagonal
        ![0, (μ : ℂ) + (γ₂ : ℂ), (μ : ℂ) + (γ₁ : ℂ), 2 * (μ : ℂ) + (γ₁ : ℂ) + (γ₂ : ℂ)] := by
  have hsqμ : (Real.sqrt μ : ℂ) * (Real.sqrt μ : ℂ) = (μ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hμ]
  have hsqγ₁ : (Real.sqrt γ₁ : ℂ) * (Real.sqrt γ₁ : ℂ) = (γ₁ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ₁]
  have hsqγ₂ : (Real.sqrt γ₂ : ℂ) * (Real.sqrt γ₂ : ℂ) = (γ₂ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoQubitJumps, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_four, Complex.star_def] <;>
    norm_num
  · rw [hsqμ, hsqγ₂]
  · rw [hsqμ, hsqγ₁]
  · rw [hsqμ, hsqγ₁, hsqγ₂]; ring

private theorem twoQubit_lindbladOp_block (J₀₁ μ γ₁ γ₂ : ℝ)
    (hμ : 0 ≤ μ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (r11 r22 r33 r23 r32 : ℂ) :
    QuantumInformation.lindbladOp (twoQubitHamiltonian J₀₁) (twoQubitJumps μ γ₁ γ₂)
      (twoQubitBlockMatrix r11 r22 r33 r23 r32) =
      twoQubitBlockMatrix ((μ : ℂ) * (r22 + r33))
        (-(μ : ℂ) * r22 - Complex.I * (J₀₁ : ℂ) * (r32 - r23))
        (-(μ : ℂ) * r33 - Complex.I * (J₀₁ : ℂ) * (r23 - r32))
        (-((μ : ℂ) + ((γ₁ : ℂ) + (γ₂ : ℂ)) / 2) * r23 - Complex.I * (J₀₁ : ℂ) * (r33 - r22))
        (-((μ : ℂ) + ((γ₁ : ℂ) + (γ₂ : ℂ)) / 2) * r32 - Complex.I * (J₀₁ : ℂ) * (r22 - r33)) := by
  rw [QuantumInformation.lindbladOp_apply, QuantumInformation.lindbladian_apply,
    ← QuantumInformation.lindbladJumpOp_apply, QuantumInformation.lindbladJumpOp_apply,
    twoQubit_comm_block, twoQubit_jump_sum_block μ γ₁ γ₂ hμ hγ₁ hγ₂,
    twoQubit_jump_norm_sum μ γ₁ γ₂ hμ hγ₁ hγ₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoQubitBlockMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

private theorem matrix_hasDerivAt_of_entries {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {D : Matrix m n ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun τ ↦ F τ i j) (D i j) t) :
    HasDerivAt F D t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let g : (m × n → ℂ) →L[ℝ] Matrix m n ℂ :=
    { toLinearMap :=
        { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let φ' : m × n → ℝ →L[ℝ] ℂ := fun p ↦ ContinuousLinearMap.toSpanSingleton ℝ (D p.1 p.2)
  have hf : HasFDerivAt (fun τ (p : m × n) ↦ F τ p.1 p.2) (ContinuousLinearMap.pi φ') t :=
    hasFDerivAt_pi.mpr fun p ↦ (h p.1 p.2).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  have hclm : g.comp (ContinuousLinearMap.pi φ') = ContinuousLinearMap.toSpanSingleton ℝ D := by
    ext c
    rfl
  rw [← hclm]
  exact g.hasFDerivAt.comp t hf

/-- Exact time-derivative verification: for `0 ≤ μ, γ₁, γ₂` and `0 < 4 J_{01}^2 - a^2`, the
closed-form matrix `twoQubitExactDensity J₀₁ μ γ₁ γ₂ t` solves the two-qubit Lindblad master
equation `\rho'(t) = \mathcal{L}_{H, L}(\rho(t))` for every `t : ℝ`. -/
theorem hasDerivAt_twoQubitExactDensity {J₀₁ μ γ₁ γ₂ : ℝ}
    (hμ : 0 ≤ μ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hb : 0 < 4 * J₀₁ ^ 2 - (twoQubitDecayRateA γ₁ γ₂) ^ 2) (t : ℝ) :
    HasDerivAt (twoQubitExactDensity J₀₁ μ γ₁ γ₂)
      (QuantumInformation.lindbladOp (twoQubitHamiltonian J₀₁) (twoQubitJumps μ γ₁ γ₂)
        (twoQubitExactDensity J₀₁ μ γ₁ γ₂ t)) t := by
  let a := twoQubitDecayRateA γ₁ γ₂
  let b := twoQubitOscFreqB J₀₁ γ₁ γ₂
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hb
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hb_sq : b ^ 2 = 4 * J₀₁ ^ 2 - a ^ 2 := Real.sq_sqrt hb.le
  have hab_sq : a ^ 2 + b ^ 2 = 4 * J₀₁ ^ 2 := by linarith
  let eμ : ℝ → ℝ := fun τ ↦ Real.exp (-μ * τ)
  let ema : ℝ → ℝ := fun τ ↦ Real.exp (-(μ + a) * τ)
  let cbt : ℝ → ℝ := fun τ ↦ Real.cos (b * τ)
  let sbt : ℝ → ℝ := fun τ ↦ Real.sin (b * τ)
  let osc : ℝ → ℝ := fun τ ↦ ema τ * (cbt τ + (a / b) * sbt τ)
  let coh : ℝ → ℝ := fun τ ↦ (J₀₁ / b) * ema τ * sbt τ
  have heμ : ∀ τ, HasDerivAt eμ (-μ * eμ τ) τ := fun τ ↦ by
    have h := (Real.hasDerivAt_exp (-μ * τ)).comp τ ((hasDerivAt_id τ).const_mul (-μ))
    refine h.congr_deriv ?_
    dsimp [eμ]; ring
  have hema : ∀ τ, HasDerivAt ema (-(μ + a) * ema τ) τ := fun τ ↦ by
    have h := (Real.hasDerivAt_exp (-(μ + a) * τ)).comp τ ((hasDerivAt_id τ).const_mul (-(μ + a)))
    refine h.congr_deriv ?_
    dsimp [ema]; ring
  have hcbt : ∀ τ, HasDerivAt cbt (-b * sbt τ) τ := fun τ ↦ by
    have h := (Real.hasDerivAt_cos (b * τ)).comp τ ((hasDerivAt_id τ).const_mul b)
    refine h.congr_deriv ?_
    dsimp [sbt]; ring
  have hsbt : ∀ τ, HasDerivAt sbt (b * cbt τ) τ := fun τ ↦ by
    have h := (Real.hasDerivAt_sin (b * τ)).comp τ ((hasDerivAt_id τ).const_mul b)
    refine h.congr_deriv ?_
    dsimp [cbt]; ring
  have hosc_alg :
      -(μ + a) * osc t + ema t * (-b * sbt t + (a / b) * (b * cbt t)) =
        -μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t := by
    dsimp [osc]
    field_simp [hb_ne]
    linear_combination -ema t * sbt t * hab_sq
  have hosc : HasDerivAt osc (-μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t) t := by
    have hinner : HasDerivAt (fun τ ↦ cbt τ + (a / b) * sbt τ)
        (-b * sbt t + (a / b) * (b * cbt t)) t :=
      (hcbt t).add ((hsbt t).const_mul (a / b))
    exact ((hema t).mul hinner).congr_deriv ((by dsimp [osc]; ring : _ = _).trans hosc_alg)
  have hcoh_alg :
      (J₀₁ / b) * (-(μ + a) * ema t * sbt t + ema t * (b * cbt t)) =
        -(μ + 2 * a) * coh t + J₀₁ * osc t := by
    dsimp [coh, osc]
    field_simp [hb_ne]
    ring
  have hcoh : HasDerivAt coh (-(μ + 2 * a) * coh t + J₀₁ * osc t) t := by
    have hprod : HasDerivAt (fun τ ↦ (J₀₁ / b) * (ema τ * sbt τ))
        ((J₀₁ / b) * (-(μ + a) * ema t * sbt t + ema t * (b * cbt t))) t :=
      ((hema t).mul (hsbt t)).const_mul (J₀₁ / b)
    have hfun : (fun τ ↦ (J₀₁ / b) * (ema τ * sbt τ)) = coh :=
      funext fun τ ↦ (mul_assoc _ _ _).symm
    rw [hfun] at hprod
    exact hprod.congr_deriv hcoh_alg
  have hf00 : HasDerivAt (fun τ ↦ ((1 - eμ τ : ℝ) : ℂ)) (((μ * eμ t : ℝ) : ℂ)) t := by
    have hr : HasDerivAt (fun τ ↦ 1 - eμ τ) (μ * eμ t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (heμ t)).congr_deriv (by ring)
    exact hr.ofReal_comp
  have hf11 : HasDerivAt (fun τ ↦ (((eμ τ - osc τ) / 2 : ℝ) : ℂ))
      ((((-μ * eμ t - (-μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t)) / 2 : ℝ) : ℂ)) t :=
    (((heμ t).sub hosc).div_const 2).ofReal_comp
  have hf22 : HasDerivAt (fun τ ↦ (((eμ τ + osc τ) / 2 : ℝ) : ℂ))
      ((((-μ * eμ t + (-μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t)) / 2 : ℝ) : ℂ)) t :=
    (((heμ t).add hosc).div_const 2).ofReal_comp
  have hf12 : HasDerivAt (fun τ ↦ -Complex.I * (coh τ : ℂ))
      (-Complex.I * (((-(μ + 2 * a) * coh t + J₀₁ * osc t : ℝ) : ℂ))) t :=
    hcoh.ofReal_comp.const_mul (-Complex.I)
  have hf21 : HasDerivAt (fun τ ↦ Complex.I * (coh τ : ℂ))
      (Complex.I * (((-(μ + 2 * a) * coh t + J₀₁ * osc t : ℝ) : ℂ))) t :=
    hcoh.ofReal_comp.const_mul Complex.I
  let D : Matrix (Fin 4) (Fin 4) ℂ :=
    twoQubitBlockMatrix ((μ * eμ t : ℝ) : ℂ)
      (((-μ * eμ t - (-μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t)) / 2 : ℝ) : ℂ)
      (((-μ * eμ t + (-μ * osc t - (4 * J₀₁ ^ 2 / b) * ema t * sbt t)) / 2 : ℝ) : ℂ)
      (-Complex.I * (((-(μ + 2 * a) * coh t + J₀₁ * osc t : ℝ) : ℂ)))
      (Complex.I * (((-(μ + 2 * a) * coh t + J₀₁ * osc t : ℝ) : ℂ)))
  have hD : HasDerivAt (twoQubitExactDensity J₀₁ μ γ₁ γ₂) D t := by
    refine matrix_hasDerivAt_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [twoQubitExactDensity_eq_block, D, twoQubitBlockMatrix, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two]
    · exact hf00
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hf11
    · exact hf12
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hf21
    · exact hf22
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
  have hDeq : D = QuantumInformation.lindbladOp (twoQubitHamiltonian J₀₁) (twoQubitJumps μ γ₁ γ₂)
      (twoQubitExactDensity J₀₁ μ γ₁ γ₂ t) := by
    rw [twoQubitExactDensity_eq_block, twoQubit_lindbladOp_block J₀₁ μ γ₁ γ₂ hμ hγ₁ hγ₂]
    have ha_c : ((twoQubitDecayRateA γ₁ γ₂ : ℝ) : ℂ) = ((γ₁ : ℂ) + (γ₂ : ℂ)) / 4 := by
      dsimp [twoQubitDecayRateA]; push_cast; ring
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [D, a, b, twoQubitBlockMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat, osc, coh, eμ, ema, cbt, sbt]
    · rw [ha_c]; ring
    · rw [ha_c]; ring_nf; rw [hI2]; ring
    · rw [ha_c]; ring
    · rw [ha_c]; ring
    · rw [ha_c]; ring_nf; rw [hI2]; ring
  rwa [hDeq] at hD

/-- Density-matrix preservation: for `0 ≤ μ, γ₁, γ₂`, `0 < 4 J_{01}^2 - a^2`, and `0 ≤ t`,
`twoQubitExactDensity J₀₁ μ γ₁ γ₂ t` is a genuine quantum density matrix. -/
theorem isDensityMatrix_twoQubitExactDensity {J₀₁ μ γ₁ γ₂ t : ℝ}
    (hμ : 0 ≤ μ) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hb : 0 < 4 * J₀₁ ^ 2 - (twoQubitDecayRateA γ₁ γ₂) ^ 2) (ht : 0 ≤ t) :
    QuantumInformation.IsDensityMatrix (twoQubitExactDensity J₀₁ μ γ₁ γ₂ t) := by
  have h0 : QuantumInformation.IsDensityMatrix (twoQubitExactDensity J₀₁ μ γ₁ γ₂ 0) := by
    rw [twoQubitExactDensity_zero]
    exact QuantumInformation.isDensityMatrix_ketbraMatrix (by simp [Fin.sum_univ_four])
  exact QuantumInformation.isDensityMatrix_of_hasDerivAt_lindbladOp
    continuous_const (fun _ ↦ isHermitian_twoQubitHamiltonian J₀₁)
    (hasDerivAt_twoQubitExactDensity hμ hγ₁ hγ₂ hb) h0 ht

/-- Instantiation of the exact two-qubit analytic solution on the Section 7.1 benchmark parameters
`J_{01} = 1/5`, `\mu = \gamma_1 = \gamma_2 = 1/50` (lines 939–946). -/
theorem twoQubitPaperBenchmark_exact_solution (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (twoQubitExactDensity (1 / 5) (1 / 50) (1 / 50) (1 / 50))
      (QuantumInformation.lindbladOp (twoQubitHamiltonian (1 / 5))
        (twoQubitJumps (1 / 50) (1 / 50) (1 / 50))
        (twoQubitExactDensity (1 / 5) (1 / 50) (1 / 50) (1 / 50) t)) t ∧
    QuantumInformation.IsDensityMatrix
      (twoQubitExactDensity (1 / 5) (1 / 50) (1 / 50) (1 / 50) t) := by
  have hb : 0 < 4 * (1 / 5 : ℝ) ^ 2 - (twoQubitDecayRateA (1 / 50) (1 / 50)) ^ 2 := by
    dsimp [twoQubitDecayRateA]; norm_num
  exact ⟨hasDerivAt_twoQubitExactDensity (by norm_num) (by norm_num) (by norm_num) hb t,
    isDensityMatrix_twoQubitExactDensity (by norm_num) (by norm_num) (by norm_num) hb ht⟩

/-- Parameter bundle for a multi-subsystem open transmon quantum device model (Section 2.1 &
Section 7). -/
structure TransmonDeviceModel (Q : ℕ) where
  /-- Subsystem Hilbert space dimensions `(n_0, \dots, n_{Q-1})`. -/
  dims : Fin Q → ℕ
  /-- Transition frequencies `\omega_k \ge 0`. -/
  ω : Fin Q → ℝ
  /-- Self-Kerr coefficients `\xi_k \ge 0`. -/
  ξ : Fin Q → ℝ
  /-- Dipole-dipole coupling coefficients `J_{kl} \ge 0`. -/
  J : Fin Q → Fin Q → ℝ
  /-- Cross-Kerr coefficients `\xi_{kl} \ge 0`. -/
  ξCross : Fin Q → Fin Q → ℝ
  /-- Subsystem relaxation times `T_1^k` (`0` encodes `\infty`, i.e., zero relaxation rate). -/
  T₁ : Fin Q → ℝ
  /-- Subsystem pure-dephasing times `T_2^k` (`0` encodes `\infty`, i.e., zero dephasing rate). -/
  T₂ : Fin Q → ℝ

attribute [nolint defsWithUnderscore] TransmonDeviceModel.dims TransmonDeviceModel.ω
  TransmonDeviceModel.ξ TransmonDeviceModel.J TransmonDeviceModel.ξCross TransmonDeviceModel.T₁
  TransmonDeviceModel.T₂

/-- Drift Hamiltonian `H_d` associated with a `TransmonDeviceModel`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def TransmonDeviceModel.driftHamiltonian {Q : ℕ} (M : TransmonDeviceModel Q) :
    Matrix (MultiQuditIndex M.dims) (MultiQuditIndex M.dims) ℂ :=
  transmonDriftHamiltonian M.dims M.ω M.ξ M.J M.ξCross

/-- Lindblad dissipator `\mathcal{L}` associated with a `TransmonDeviceModel`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def TransmonDeviceModel.lindbladian {Q : ℕ} (M : TransmonDeviceModel Q) :
    Matrix (MultiQuditIndex M.dims) (MultiQuditIndex M.dims) ℂ →ₗ[ℂ]
      Matrix (MultiQuditIndex M.dims) (MultiQuditIndex M.dims) ℂ :=
  transmonLindbladian M.dims M.T₁ M.T₂

/-- Qudit-resonator device configuration (`3 × 20` Hilbert space, Section 7.2, Table 3,
`main.tex:1045-1061`), in consistent `ns` / `GHz = ns⁻¹` units (`T₁⁰ = 80 μs = 80e3 ns`,
`T₁¹ = 0.3892 μs = 0.3892e3 ns`, `T₂⁰ = 26 μs = 26e3 ns`, and `T₂¹ = ∞` encoded by `0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quditResonatorModel : TransmonDeviceModel 2 where
  dims := ![3, 20]
  ω := ![2 * Real.pi * 4.41666, 2 * Real.pi * 6.84081]
  ξ := ![2 * Real.pi * 0.23056, 0]
  J := fun _ _ ↦ 0
  ξCross := fun k l ↦ if k = 0 ∧ l = 1 then 1.176e-3 else 0
  T₁ := ![80e3, 0.3892e3]
  T₂ := ![26e3, 0]

/-- Two-qudit-resonator CNOT device configuration (`4 × 4 × 10` Hilbert space, Section 7.3,
Table 4, `main.tex:1123-1138, 1164-1167`), in consistent `ns` / `GHz = ns⁻¹` units
(`T₁¹, T₁² = 40 μs = 40e3 ns`, `T₁ᴿ = 200 μs = 200e3 ns`, `T₂¹, T₂² = 20 μs = 20e3 ns`,
`T₂ᴿ = 500 μs = 500e3 ns`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoQuditResonatorModel : TransmonDeviceModel 3 where
  dims := ![4, 4, 10]
  ω := ![2 * Real.pi * 4.11, 2 * Real.pi * 4.82, 2 * Real.pi * 7.84]
  ξ := ![2 * Real.pi * 0.220, 2 * Real.pi * 0.225, 2 * Real.pi * 2.83e-5]
  J := fun _ _ ↦ 0
  ξCross := fun k l ↦
    if k = 0 ∧ l = 1 then 2 * Real.pi * 1.00e-6
    else if k = 0 ∧ l = 2 then 2 * Real.pi * 2.49e-3
    else if k = 1 ∧ l = 2 then 2 * Real.pi * 2.52e-3
    else 0
  T₁ := ![40e3, 40e3, 200e3]
  T₂ := ![20e3, 20e3, 500e3]

/-- Non-vacuity witness: both multi-subsystem benchmark models (`3 × 20` qudit-resonator and
`4 × 4 × 10` two-qudit-resonator) have Hermitian drift Hamiltonians and traceless Lindbladians. -/
theorem benchmarkModels_hermitian_and_traceless :
    quditResonatorModel.driftHamiltonian.IsHermitian ∧
    twoQuditResonatorModel.driftHamiltonian.IsHermitian ∧
    (∀ ρ, (quditResonatorModel.lindbladian ρ).trace = 0) ∧
    (∀ ρ, (twoQuditResonatorModel.lindbladian ρ).trace = 0) :=
  ⟨isHermitian_transmonDriftHamiltonian _ _ _ _ _,
    isHermitian_transmonDriftHamiltonian _ _ _ _ _,
    trace_transmonLindbladian_eq_zero _ _ _,
    trace_transmonLindbladian_eq_zero _ _ _⟩

end TwoQubitAndBenchmarks

end Papers.arxiv_2606_29002
