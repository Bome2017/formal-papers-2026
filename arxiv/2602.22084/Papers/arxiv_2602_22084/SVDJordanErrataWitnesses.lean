module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_22084.HermitianPerturbation
public import Papers.arxiv_2602_22084.JordanBlockCharpoly
public import Papers.arxiv_2602_22084.JordanBlockSplitting
public import Papers.arxiv_2602_22084.SingularValueAsymptotics
public import Papers.arxiv_2602_22084.SingularValueTangent
public import Papers.arxiv_2602_22084.TangentSpace

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Concrete Matrix Counterexample Witnesses for Hermitian, SVD, and Jordan-Block Errata

This module formalizes seven concrete matrix counterexamples (on genuine real and complex matrices
satisfying all standing assumptions of the preprint) together with repaired-statement verifications
for the compiled-TeX discrepancies in Sections 6, 7, and 8 of Francesco Hrobat and Yuji
Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`). All proofs rely only on standard Lean axioms.

## Main declarations

- `hermitian_skewHermitian_tangent_counterexample`: `2 × 2` complex Hermitian/skew-Hermitian
  witness (`A = diag(0, 1)`, `E = diag(i, -i)`) showing `E` is traceless skew-Hermitian with
  `⟪x, E x⟫ = i ≠ 0` and `E ∉ T_A`, whereas `Re ⟪x, E x⟫ = 0` and over `ℝ` every `2 × 2`
  skew-symmetric matrix lies in `T_A`.
- `svdTangentPartner_unconjugated_counterexample`: `2 × 2` complex witness (`σ = ![2, 1]`,
  `E₁ = !![0, i; 0, 0]`) showing that omitting complex conjugation in the explicit SVD tangent
  partner formulas destroys skew-Hermiticity of both `S₁` and `S₂`, while `svdTangentLeftPartner`
  and `svdTangentRightPartner` are skew-Hermitian and satisfy `S₁ D₀ + D₀ S₂ = E`.
- `svdTangent_bound_printed_counterexample`: `2 × 2` complex witness showing that the printed
  middle term `S₁ A S₂ + S₂ A S₁` in the non-asymptotic SVD tangent bound can vanish while
  `|σ₀(A + E) - σ₀(A)| > 0`, whereas the repaired bound with `2 • (S₁ A S₂)` holds.
- `jwCommutatorPartner_printed_counterexample`: complex rectangular and square witnesses showing
  that the printed `+B₂ᴴ`/`+B₃ᴴ` signs in the Jordan–Wielandt commutator partner fail both
  skew-Hermiticity and the commutator identity, and omitting conjugate-transpose on `E₂` in `B₃`
  breaks `D B₃ = (√2)⁻¹ E₂ᴴ`, while `jwCommutatorPartner` satisfies both identities.
- `asympSingular_swap_counterexample`: `2 × 2` real witness (`σ = ![2, 1]`, `E = !![0, 0; 1, 0]`)
  showing that swapping `E(i, j)` and `E(j, i)` in the second-order singular value expansion yields
  `7 / 12 ≠ 1 / 3` and fails the `O(t^3)` asymptotic remainder.
- `jordanBlock_quad_coeff_counterexample`: `2 × 2` complex Jordan-block witness showing that the
  quadratic determinant coefficient carries sign `(-1)^n` independent of `r` rather than `(-1)^r`.
- `jordanBlock_alternating_sign_3x3_counterexample`: `3 × 3` complex Jordan-block false-positive
  (`E_A`) and false-negative (`E_B`) witnesses showing that the printed alternating sign `(-1)^r`
  both misclassifies an `O(‖ε‖)` perturbation as splitting at order `‖ε‖^(2/3)` and misses a true
  `Θ(‖ε‖^(2/3))` splitting perturbation.

## Source correspondence

- `main.tex` (`arXiv:2602.22084`):
  - Section 6.1, lines 953–955: `hermitian_skewHermitian_tangent_counterexample`.
  - Section 7 Remark, lines 1090–1091: `svdTangentPartner_unconjugated_counterexample`.
  - Section 7, line 1114: `svdTangent_bound_printed_counterexample`.
  - Section 7, lines 1175–1182: `jwCommutatorPartner_printed_counterexample`.
  - Section 7, line 1195: `asympSingular_swap_counterexample`.
  - Section 8, lines 1239 and 1259:
    `jordanBlock_quad_coeff_counterexample`, `jordanBlock_alternating_sign_3x3_counterexample`.

## Formalization Notes

All seven witnesses in this module formalize concrete counterexamples and repaired statements for
the compiled-TeX discrepancies in Sections 6–8 documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22084

open Filter Metric Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Witness 1: Skew-Hermitian Matrices Outside the Complex Isospectral Tangent Space -/

/-- Counterexample showing that over `ℂ`, a traceless skew-Hermitian matrix `E` need not belong to
the isospectral tangent space of a Hermitian matrix `A` with simple eigenvalues: for
`A = diag(0, 1)`, `E = diag(i, -i)`, and unit eigenvector `x = (1, 0)`, we have `⟪x, E x⟫ = i ≠ 0`
and `¬ IsIsospectralTangent A E`, whereas `Re ⟪x, E x⟫ = 0` always holds and over `ℝ` every
skew-symmetric `2 × 2` matrix lies in the isospectral tangent space of `diag(0, 1)`. -/
theorem hermitian_skewHermitian_tangent_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A.IsHermitian ∧
      Eᴴ = -E ∧
      Matrix.trace E = 0 ∧
      ‖x‖ = 1 ∧
      A *ᵥ x.ofLp = (0 : ℂ) • x.ofLp ∧
      ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℂ = Complex.I ∧
      ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℂ ≠ 0 ∧
      ¬ IsIsospectralTangent A E ∧
      RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℂ = 0 ∧
      ∀ Eℝ : Matrix (Fin 2) (Fin 2) ℝ, Eℝᵀ = -Eℝ →
        IsIsospectralTangent (Matrix.diagonal ![(0 : ℝ), 1]) Eℝ := by
  intro A E x
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hE_skew : Eᴴ = -E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE_tr : Matrix.trace E = 0 := by
    simp [E, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hx_norm : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
  have hx_eig : A *ᵥ x.ofLp = (0 : ℂ) • x.ofLp := by
    ext i; fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinner : ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℂ = Complex.I := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [E, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnot : ¬ IsIsospectralTangent A E := by
    rw [isIsospectralTangent_iff]
    rintro ⟨B, hB⟩
    have h00 := congrFun (congrFun hB 0) 0
    simp [A, E, Matrix.diagonal_mul, Matrix.mul_diagonal] at h00
  have hre : RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℂ = 0 :=
    re_inner_skewHermitian_self hE_skew x
  have hreal : ∀ Eℝ : Matrix (Fin 2) (Fin 2) ℝ, Eℝᵀ = -Eℝ →
      IsIsospectralTangent (Matrix.diagonal ![(0 : ℝ), 1]) Eℝ := by
    intro Eℝ hEℝ
    have hpair : Pairwise (fun i j : Fin 2 ↦ (![(0 : ℝ), 1] i) ≠ (![(0 : ℝ), 1] j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    rw [isIsospectralTangent_iff_diag_conj_diag_eq_zero (X := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (Xinv := 1) (Matrix.one_mul 1) (Matrix.one_mul 1)
      (by simp) hpair]
    intro i
    have hii := congrFun (congrFun hEℝ i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
    simp only [Matrix.one_mul, Matrix.mul_one]
    linarith
  exact ⟨hA, hE_skew, hE_tr, hx_norm, hx_eig, hinner, hinner.symm ▸ Complex.I_ne_zero,
    hnot, hre, hreal⟩

/-! ### Witness 2: Unconjugated Complex SVD Tangent Partners -/

/-- Counterexample showing that omitting complex conjugation in the explicit SVD tangent partner
formulas breaks skew-Hermiticity of both `S₁` and `S₂` over `ℂ`, while the repaired partners
`svdTangentLeftPartner` and `svdTangentRightPartner` are skew-Hermitian and solve
`S₁ * D₀ + D₀ * S₂ = E`. -/
theorem svdTangentPartner_unconjugated_counterexample :
    let σ : Fin 2 → ℝ := ![2, 1]
    let E₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 0, 0]
    let E : Matrix (Fin 2 ⊕ PEmpty) (Fin 2) ℂ := Matrix.fromRows E₁ 0
    let S₁_printed : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = j then 0 else
        ((σ j : ℂ) * E₁ i j + (σ i : ℂ) * E₁ j i) / ((σ j : ℂ) ^ 2 - (σ i : ℂ) ^ 2)
    let S₂_printed : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if i = j then 0 else
        -(((σ j : ℂ) * E₁ j i + (σ i : ℂ) * E₁ i j) / ((σ j : ℂ) ^ 2 - (σ i : ℂ) ^ 2))
    let S₁ := svdTangentLeftPartner σ E (0 : Matrix PEmpty PEmpty ℂ)
    let S₂ := svdTangentRightPartner σ E
    let D₀ : Matrix (Fin 2 ⊕ PEmpty) (Fin 2) ℂ :=
      Matrix.fromRows (Matrix.diagonal fun i ↦ (σ i : ℂ)) 0
    (∀ i, E₁ i i = 0) ∧
      S₁_printedᴴ ≠ -S₁_printed ∧
      S₂_printedᴴ ≠ -S₂_printed ∧
      S₁ᴴ = -S₁ ∧
      S₂ᴴ = -S₂ ∧
      S₁ * D₀ + D₀ * S₂ = E := by
  intro σ E₁ E S₁_printed S₂_printed S₁ S₂ D₀
  have hE₁_diag : ∀ i, E₁ i i = 0 := fun i ↦ by fin_cases i <;> simp [E₁]
  have hS₁_bad : S₁_printedᴴ ≠ -S₁_printed := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [S₁_printed, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      σ, E₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hval : (star (Complex.I / 3) : ℂ) = Complex.I / 3 := by
      convert h01 using 1
      · norm_num
      · norm_num; ring
    have him := congrArg Complex.im hval
    norm_num at him
  have hS₂_bad : S₂_printedᴴ ≠ -S₂_printed := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [S₂_printed, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      σ, E₁, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hval : (star (-(2 * Complex.I / 3)) : ℂ) = -(2 * Complex.I / 3) := by
      convert h01 using 1
      · norm_num
      · norm_num; ring
    have him := congrArg Complex.im hval
    norm_num at him
  have hS₁_skew : S₁ᴴ = -S₁ :=
    svdTangentLeftPartner_conjTranspose σ E (by simp)
  have hS₂_skew : S₂ᴴ = -S₂ :=
    svdTangentRightPartner_conjTranspose σ E
  have hσ0 : ∀ j, σ j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [σ]
  have hσ_pair : Pairwise (fun i j ↦ σ i ^ 2 ≠ σ j ^ 2) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ] <;> norm_num
  have hE_top : ∀ i, E (Sum.inl i) i = 0 := fun i ↦ by
    simpa [E] using hE₁_diag i
  have hsum : S₁ * D₀ + D₀ * S₂ = E :=
    svdTangentPartner_mul_add_mul hσ0 hσ_pair hE_top (0 : Matrix PEmpty PEmpty ℂ)
  exact ⟨hE₁_diag, hS₁_bad, hS₂_bad, hS₁_skew, hS₂_skew, hsum⟩

/-! ### Witness 3: Middle-Term Sign/Order in the Non-Asymptotic SVD Tangent Bound -/

/-- Counterexample showing why `S₁ * A * S₂ + S₂ * A * S₁` in the non-asymptotic SVD tangent bound
fails even for `2 × 2` complex matrices and must be replaced by `(2 : ℂ) • (S₁ * A * S₂)`, together
with verification of the repaired bound. -/
theorem svdTangent_bound_printed_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let S₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, Complex.I]
    let S₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-3 : ℂ) * Complex.I, Complex.I]
    let E := S₁ * A + A * S₂
    S₁ᴴ = -S₁ ∧ S₂ᴴ = -S₂ ∧
      S₁ ^ 2 * A + S₁ * A * S₂ + S₂ * A * S₁ + A * S₂ ^ 2 = 0 ∧
      (1 / 2 : ℝ) * ‖S₁ ^ 2 * A + S₁ * A * S₂ + S₂ * A * S₁ + A * S₂ ^ 2‖ <
        |(A + E).toEuclideanLin.singularValues 0 - A.toEuclideanLin.singularValues 0| ∧
      |(A + E).toEuclideanLin.singularValues 0 - A.toEuclideanLin.singularValues 0| ≤
        (1 / 2 : ℝ) * ‖S₁ ^ 2 * A + (2 : ℂ) • (S₁ * A * S₂) + A * S₂ ^ 2‖ := by
  intro A S₁ S₂ E
  have hS₁ : S₁ᴴ = -S₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁]
  have hS₂ : S₂ᴴ = -S₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
  have hprint0 : S₁ ^ 2 * A + S₁ * A * S₂ + S₂ * A * S₁ + A * S₂ ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, S₁, S₂, sq, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring_nf; simp [Complex.I_sq]
  have hsvA : A.toEuclideanLin.singularValues 0 = 1 := by
    have hnorm : ‖A‖ = A.toEuclideanLin.singularValues 0 := by
      rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
      exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin
    rw [← hnorm]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [one_mul, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (A.toEuclideanLin x).ofLp 0 = x.ofLp 1 := by
        simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      have h1 : (A.toEuclideanLin x).ofLp 1 = 0 := by
        simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, norm_zero]
      linarith [sq_nonneg ‖x.ofLp 0‖]
    · have h := Matrix.norm_apply_le_l2_opNorm A 0 1
      simpa [A] using h
  have hsvAE : 1 < (A + E).toEuclideanLin.singularValues 0 := by
    have hnorm : ‖A + E‖ = (A + E).toEuclideanLin.singularValues 0 := by
      rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
      exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (A + E).toEuclideanLin
    rw [← hnorm]
    have h := Matrix.norm_apply_le_l2_opNorm (A + E) 0 1
    have hentry : (A + E) 0 1 = 1 + 2 * Complex.I := by
      simp [E, A, S₁, S₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    rw [hentry] at h
    have hlt : (1 : ℝ) < ‖(1 + 2 * Complex.I : ℂ)‖ := by
      refine (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    exact hlt.trans_le h
  have hrepaired :
      |(A + E).toEuclideanLin.singularValues 0 - A.toEuclideanLin.singularValues 0| ≤
        (1 / 2 : ℝ) * ‖S₁ ^ 2 * A + (2 : ℂ) • (S₁ * A * S₂) + A * S₂ ^ 2‖ :=
    (abs_singularValues_sub_svdTangent_le A hS₁ hS₂ 0).1
  refine ⟨hS₁, hS₂, hprint0, ?_, hrepaired⟩
  rw [hprint0, norm_zero, mul_zero, hsvA, abs_of_pos (sub_pos.mpr hsvAE)]
  linarith

/-! ### Witness 4: Jordan–Wielandt Commutator Partner Block Signs and `B₃` Adjoint -/

/-- Counterexample showing that retaining `+B₂ᴴ` and `+B₃ᴴ` in the Jordan–Wielandt commutator
partner violates both skew-Hermiticity and the commutator identity `D_JW B - B D_JW = Qᴴ M_E Q`,
and omitting the conjugate transpose on `E₂` in `B₃` breaks `D B₃ = (√2)⁻¹ E₂ᴴ`, while the repaired
`jwCommutatorPartner` satisfies both skew-Hermiticity and the commutator identity. -/
theorem jwCommutatorPartner_printed_counterexample :
    let σ : Fin 2 → ℝ := ![2, 1]
    let E₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let E₂ : Matrix (Fin 1) (Fin 2) ℂ :=
      Matrix.of fun _ j ↦ if j = 0 then Complex.I else 0
    let B_printed : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks
        (Matrix.fromBlocks (jwPartnerB1 σ E₁) (jwPartnerB2 σ E₁)
          (jwPartnerB2 σ E₁)ᴴ (jwPartnerB1 σ E₁))
        (Matrix.fromRows (jwPartnerB3 σ E₂) (jwPartnerB3 σ E₂))
        (Matrix.fromCols (jwPartnerB3 σ E₂)ᴴ (jwPartnerB3 σ E₂)ᴴ)
        0
    let Q := jordanWielandtUnitary ℂ (Fin 2) (Fin 1)
    let M_E : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) ((Fin 2 ⊕ Fin 2) ⊕ Fin 1) ℂ :=
      (Matrix.fromRows E₁ E₂).blockDilation.submatrix
        (jordanWielandtPermEquiv (Fin 2) (Fin 1)) (jordanWielandtPermEquiv (Fin 2) (Fin 1))
    let E₂_sq : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 0, 0]
    let B₃_printed : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      E₂_sq i j / (((Real.sqrt 2 : ℝ) : ℂ) * (σ i : ℂ))
    B_printedᴴ ≠ -B_printed ∧
      jwDiagDilation ℂ σ * B_printed - B_printed * jwDiagDilation ℂ σ ≠ Qᴴ * M_E * Q ∧
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * B₃_printed ≠
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • E₂_sqᴴ) ∧
      (jwCommutatorPartner σ E₁ E₂)ᴴ = -jwCommutatorPartner σ E₁ E₂ ∧
      jwDiagDilation ℂ σ * jwCommutatorPartner σ E₁ E₂ -
          jwCommutatorPartner σ E₁ E₂ * jwDiagDilation ℂ σ =
        Qᴴ * M_E * Q := by
  intro σ E₁ E₂ B_printed Q M_E E₂_sq B₃_printed
  have hσ0 : ∀ i, σ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_ne : Pairwise (fun i j ↦ σ i ≠ σ j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hσ_add : ∀ i j, σ i + σ j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [σ]
  have hE₁ : ∀ i, E₁ i i = 0 := fun i ↦ by fin_cases i <;> simp [E₁]
  have hskew_rep : (jwCommutatorPartner σ E₁ E₂)ᴴ = -jwCommutatorPartner σ E₁ E₂ :=
    jwCommutatorPartner_conjTranspose σ E₁ E₂
  have hcomm_rep :
      jwDiagDilation ℂ σ * jwCommutatorPartner σ E₁ E₂ -
          jwCommutatorPartner σ E₁ E₂ * jwDiagDilation ℂ σ =
        Qᴴ * M_E * Q :=
    jwDiagDilation_mul_jwCommutatorPartner_sub hσ0 hσ_ne hσ_add hE₁ E₂
  have hB2_01 : jwPartnerB2 σ E₁ 0 1 = -((1 : ℂ) / 6) := by
    simp only [jwPartnerB2_apply, σ, E₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply]
    norm_num
  have hB_not_skew : B_printedᴴ ≠ -B_printed := by
    intro h
    have hentry := congrFun (congrFun h (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr 1))
    simp only [B_printed, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      star_star] at hentry
    rw [hB2_01] at hentry
    norm_num at hentry
  have hB_not_comm :
      jwDiagDilation ℂ σ * B_printed - B_printed * jwDiagDilation ℂ σ ≠ Qᴴ * M_E * Q := by
    rw [← hcomm_rep]
    intro h
    have hentry := congrFun (congrFun h (Sum.inl (Sum.inr 1))) (Sum.inl (Sum.inl 0))
    rw [jwDiagDilation_def, jwCommutatorPartner_def] at hentry
    simp only [B_printed, Matrix.sub_apply, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.neg_apply, Matrix.conjTranspose_apply, hB2_01] at hentry
    simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one] at hentry
    norm_num at hentry
  have hB3_bad :
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * B₃_printed ≠
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • E₂_sqᴴ) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [B₃_printed, Matrix.diagonal_mul, Matrix.of_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, σ, E₂_sq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    have h2 : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hI0 : Complex.I = 0 := by
      have hmul : (((Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) *
          (((2 : ℝ) : ℂ) * (Complex.I / (((Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)))) = 0 := by
        rw [h01]; simp
      have hsimp : (((Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) *
          (((2 : ℝ) : ℂ) * (Complex.I / (((Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)))) =
          ((2 : ℝ) : ℂ) * Complex.I := by
        field_simp [hsqrt, h2]
      rw [hsimp] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left h2
    exact Complex.I_ne_zero hI0
  exact ⟨hB_not_skew, hB_not_comm, hB3_bad, hskew_rep, hcomm_rep⟩

/-! ### Witness 5: Index Swap in the Second-Order Singular Value Asymptotic Expansion -/

/-- Counterexample showing the `E(i, j)` / `E(j, i)` swap in the second-order singular value
expansion: for `σ = ![2, 1]` and `E = !![0, 0; 1, 0]`, the repaired second-order coefficient at
`i = 0` is `1 / 3`, whereas the printed numerator `(σᵢ E(j, i) + σⱼ E(i, j))^2` gives `7 / 12`
and fails the `O(t^3)` asymptotic expansion. -/
theorem asympSingular_swap_counterexample :
    let σ : Fin 2 → ℝ := ![2, 1]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let c_repaired : ℝ := (1 / (2 * σ 0)) * (∑ j ≠ (0 : Fin 2), E j 0 ^ 2 +
      ∑ j ≠ (0 : Fin 2), (σ 0 * E 0 j + σ j * E j 0) ^ 2 / (σ 0 ^ 2 - σ j ^ 2))
    let c_printed : ℝ := (1 / (2 * σ 0)) * (∑ j ≠ (0 : Fin 2), E j 0 ^ 2 +
      ∑ j ≠ (0 : Fin 2), (σ 0 * E j 0 + σ j * E 0 j) ^ 2 / (σ 0 ^ 2 - σ j ^ 2))
    c_repaired = 1 / 3 ∧ c_printed = 7 / 12 ∧ c_repaired ≠ c_printed ∧
      ¬ ((fun t : ℝ ↦ (Matrix.diagonal σ + t • E).toEuclideanLin.singularValues 0 -
        (σ 0 + t ^ 2 * c_printed)) =O[𝓝 0] fun t : ℝ ↦ t ^ 3) := by
  intro σ E c_repaired c_printed
  have hrep : c_repaired = 1 / 3 := by
    simp [c_repaired, σ, E, Fin.sum_univ_two]; norm_num
  have hprt : c_printed = 7 / 12 := by
    simp [c_printed, σ, E, Fin.sum_univ_two]; norm_num
  refine ⟨hrep, hprt, by rw [hrep, hprt]; norm_num, fun hO ↦ ?_⟩
  have hstrict : StrictAnti σ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [σ]
  have hpos : ∀ j, 0 < σ j := fun j ↦ by fin_cases j <;> norm_num [σ]
  have hE : ∀ j, E j j = 0 := fun j ↦ by fin_cases j <;> simp [E]
  have hgood := isBigO_singularValues_secondOrder hstrict hpos hE 0
  have hdiff : (fun t : ℝ ↦ t ^ 2 * (c_printed - c_repaired)) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
    have hsub := hgood.sub hO
    refine hsub.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [c_repaired, c_printed]
    simp only [Fin.val_zero]
    ring
  rw [hrep, hprt] at hdiff
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  let t : ℝ := min (δ / 2) (1 / (8 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_ball : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hineq := hball ht_ball
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos ht_pos] at hineq
  have h1 : (7 / 12 - 1 / 3 : ℝ) = 1 / 4 := by norm_num
  rw [h1, show |(1 / 4 : ℝ)| = 1 / 4 from by norm_num] at hineq
  have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have h2 : t ^ 2 * (1 / 4) ≤ t ^ 2 * (C * t) := by nlinarith
  have h3 : 1 / 4 ≤ C * t := le_of_mul_le_mul_left h2 ht_sq
  have h4 : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht_pos.le
  have h5 : t ≤ 1 / (8 * (|C| + 1)) := min_le_right _ _
  have h6 : |C| * t ≤ |C| / (8 * (|C| + 1)) :=
    (mul_le_mul_of_nonneg_left h5 (abs_nonneg C)).trans_eq (by ring)
  have h7 : |C| / (8 * (|C| + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [abs_nonneg C]
  linarith

/-! ### Witness 6: `2 × 2` Jordan-Block Quadratic Determinant Sign -/

/-- Counterexample showing why the sign in the nilpotent Jordan-block quadratic determinant
coefficient is `(-1)^n` independent of `r` rather than `(-1)^r`: for `n = 2` and
`E = diag(1, -1) = J * B - B * J`, `det (J + ε • E) = -ε^2`, matching
`(-1)^2 * E 1 1 * E 0 0 = -1`, whereas the printed 1-indexed sign `(-1)^1 * E 1 1 * E 0 0` gives
`+1 ≠ -1`. -/
theorem jordanBlock_quad_coeff_counterexample :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.jordanBlock 0 2 * B - B * Matrix.jordanBlock 0 2
    (jordanBlockDetPoly 2 E).coeff 2 = -1 ∧
      (-1 : ℂ) ^ 2 * (E ⟨1, by decide⟩ ⟨1, by decide⟩ * E ⟨0, by decide⟩ 0) = -1 ∧
      (-1 : ℂ) ^ 1 * (E ⟨1, by decide⟩ ⟨1, by decide⟩ * E ⟨0, by decide⟩ 0) = 1 := by
  intro B E
  have hE : E = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.jordanBlock_apply]
  have hdet : jordanBlockDetPoly 2 E = -Polynomial.X ^ 2 := by
    rw [jordanBlockDetPoly_def, hE, Matrix.det_fin_two]
    simp [Matrix.jordanBlock_apply, sq]
  refine ⟨by rw [hdet]; simp, ?_, ?_⟩ <;> simp [hE]

/-! ### Witness 7: `3 × 3` Jordan-Block False-Positive and False-Negative Splitting Witnesses -/

private lemma mem_spectrum_iff_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ M.charpoly.IsRoot lam := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Polynomial.IsRoot.def, Matrix.charpoly, Matrix.charmatrix,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom lam).mapMatrix
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix M) =
      lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hmat]

/-- `3 × 3` Jordan-block counterexample showing that the printed alternating sign `(-1)^r` in the
splitting condition produces both a false positive and a false negative:
- For `E_A = !![1, 0, 0; 1, -2, 0; 0, -1, 1]`, the printed alternating sum is `2 ≠ 0`, yet the
  true unweighted sum is `0`, `(0, 2) ∉ newtonSupport 3 E_A`, the characteristic polynomial factors
  as `(X - ε)^2 (X + 2 ε)`, and every eigenvalue of `J + ε • E_A` satisfies `‖lam‖ ≤ 2 * ‖ε‖`.
- For `E_B = !![1, 0, 0; -1, 0, 0; 0, 1, -1]`, the printed alternating sum is `0`, yet the true
  unweighted sum is `2 ≠ 0`, `(jordanBlockDetPoly 3 E_B).coeff 2 = -2`,
  `(0, 2) ∈ newtonSupport 3 E_B`, and `J + ε • E_B` exhibits genuine two-sided
  `Θ(‖ε‖ ^ (2 / 3))` eigenvalue splitting. -/
theorem jordanBlock_alternating_sign_3x3_counterexample :
    let E_A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 1, -2, 0; 0, -1, 1]
    let E_B : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; -1, 0, 0; 0, 1, -1]
    ((∃ B : Matrix (Fin 3) (Fin 3) ℂ,
        E_A = Matrix.jordanBlock 0 3 * B - B * Matrix.jordanBlock 0 3) ∧
      ((-1 : ℂ) ^ 1 * E_A 2 1 * E_A 0 0 + (-1 : ℂ) ^ 2 * E_A 2 2 * E_A 1 0 = 2 ∧
        (-1 : ℂ) ^ 1 * E_A 2 1 * E_A 0 0 + (-1 : ℂ) ^ 2 * E_A 2 2 * E_A 1 0 ≠ 0) ∧
      (∑ r : Fin (3 - 1),
        E_A ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_A ⟨r.1, by omega⟩ ⟨0, by omega⟩ = 0) ∧
      (jordanBlockDetPoly 3 E_A).coeff 2 = 0 ∧
      (0, 2) ∉ newtonSupport 3 E_A ∧
      (∀ ε : ℂ, (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_A).charpoly =
        (Polynomial.X - Polynomial.C ε) ^ 2 * (Polynomial.X + Polynomial.C (2 * ε))) ∧
      (∀ ε : ℂ, ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_A),
        ‖lam‖ ≤ 2 * ‖ε‖)) ∧
    ((∃ B : Matrix (Fin 3) (Fin 3) ℂ,
        E_B = Matrix.jordanBlock 0 3 * B - B * Matrix.jordanBlock 0 3) ∧
      ((-1 : ℂ) ^ 1 * E_B 2 1 * E_B 0 0 + (-1 : ℂ) ^ 2 * E_B 2 2 * E_B 1 0 = 0) ∧
      ((∑ r : Fin (3 - 1),
        E_B ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_B ⟨r.1, by omega⟩ ⟨0, by omega⟩ = 2) ∧
        (∑ r : Fin (3 - 1),
          E_B ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_B ⟨r.1, by omega⟩ ⟨0, by omega⟩) ≠ 0) ∧
      (jordanBlockDetPoly 3 E_B).coeff 2 = -2 ∧
      (0, 2) ∈ newtonSupport 3 E_B ∧
      (∃ (c₁ C δ : ℝ), 0 < c₁ ∧ c₁ ≤ C ∧ 0 < δ ∧
        ∀ ε : ℂ, 0 < ‖ε‖ → ‖ε‖ < δ →
          (spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_B)).Nonempty ∧
            ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_B),
              c₁ * ‖ε‖ ^ ((2 : ℝ) / 3) ≤ ‖lam‖ ∧ ‖lam‖ ≤ C * ‖ε‖ ^ ((2 : ℝ) / 3))) := by
  intro E_A E_B
  have hEA_comm : ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
      E_A = Matrix.jordanBlock 0 3 * B - B * Matrix.jordanBlock 0 3 := by
    refine ⟨!![0, 0, 0; 1, 0, 0; 1, -1, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E_A, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Matrix.jordanBlock_apply]
    norm_num
  have hEA_printed :
      (-1 : ℂ) ^ 1 * E_A 2 1 * E_A 0 0 + (-1 : ℂ) ^ 2 * E_A 2 2 * E_A 1 0 = 2 := by
    simp [E_A]; norm_num
  have hEA_true :
      ∑ r : Fin (3 - 1),
        E_A ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_A ⟨r.1, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp [E_A, Fin.sum_univ_two]
  have hEA_coeff : (jordanBlockDetPoly 3 E_A).coeff 2 = 0 := by
    rw [det_jordanBlock_add_smul_quad_coeff (by omega : 2 ≤ 3) hEA_comm, hEA_true, mul_zero]
  have hEA_not_supp : (0, 2) ∉ newtonSupport 3 E_A := by
    rw [mem_newtonSupport_zero_two_iff (by omega : 2 ≤ 3) hEA_comm, not_not]
    exact hEA_true
  have hEA_charpoly : ∀ ε : ℂ, (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_A).charpoly =
      (Polynomial.X - Polynomial.C ε) ^ 2 * (Polynomial.X + Polynomial.C (2 * ε)) := by
    intro ε
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.jordanBlock_apply, E_A]
    ring
  have hEA_eig_le : ∀ ε : ℂ, ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_A),
      ‖lam‖ ≤ 2 * ‖ε‖ := by
    intro ε lam hlam
    rw [mem_spectrum_iff_isRoot_charpoly, hEA_charpoly ε, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hlam
    rcases mul_eq_zero.mp hlam with h1 | h2
    · have heq : lam = ε := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      rw [heq]; linarith [norm_nonneg ε]
    · have heq : lam = -(2 * ε) := eq_neg_of_add_eq_zero_left h2
      rw [heq, norm_neg, norm_mul, Complex.norm_ofNat]
  have hEB_comm : ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
      E_B = Matrix.jordanBlock 0 3 * B - B * Matrix.jordanBlock 0 3 := by
    refine ⟨!![0, 0, 0; 1, 0, 0; -1, 1, 0], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E_B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Matrix.jordanBlock_apply]
  have hEB_printed :
      (-1 : ℂ) ^ 1 * E_B 2 1 * E_B 0 0 + (-1 : ℂ) ^ 2 * E_B 2 2 * E_B 1 0 = 0 := by
    simp [E_B]
  have hEB_true :
      ∑ r : Fin (3 - 1),
        E_B ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_B ⟨r.1, by omega⟩ ⟨0, by omega⟩ = 2 := by
    simp [E_B, Fin.sum_univ_two]; norm_num
  have hEB_true_ne :
      (∑ r : Fin (3 - 1),
        E_B ⟨2, by omega⟩ ⟨r.1 + 1, by omega⟩ * E_B ⟨r.1, by omega⟩ ⟨0, by omega⟩) ≠ 0 := by
    rw [hEB_true]; norm_num
  have hEB_coeff : (jordanBlockDetPoly 3 E_B).coeff 2 = -2 := by
    rw [det_jordanBlock_add_smul_quad_coeff (by omega : 2 ≤ 3) hEB_comm, hEB_true]
    norm_num
  have hEB_supp : (0, 2) ∈ newtonSupport 3 E_B :=
    (mem_newtonSupport_zero_two_iff (by omega : 2 ≤ 3) hEB_comm).mpr hEB_true_ne
  have hEB_split :
      ∃ (c₁ C δ : ℝ), 0 < c₁ ∧ c₁ ≤ C ∧ 0 < δ ∧
        ∀ ε : ℂ, 0 < ‖ε‖ → ‖ε‖ < δ →
          (spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_B)).Nonempty ∧
            ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock (0 : ℂ) 3 + ε • E_B),
              c₁ * ‖ε‖ ^ ((2 : ℝ) / 3) ≤ ‖lam‖ ∧ ‖lam‖ ≤ C * ‖ε‖ ^ ((2 : ℝ) / 3) := by
    simpa only [Nat.cast_ofNat] using
      repaired_jordanBlock_eigenvalue_splitting (by omega : 2 ≤ 3) hEB_comm hEB_true_ne
  exact ⟨⟨hEA_comm, ⟨hEA_printed, by rw [hEA_printed]; norm_num⟩, hEA_true, hEA_coeff,
    hEA_not_supp, hEA_charpoly, hEA_eig_le⟩,
    ⟨hEB_comm, hEB_printed, ⟨hEB_true, hEB_true_ne⟩, hEB_coeff, hEB_supp, hEB_split⟩⟩

end Papers.arxiv_2602_22084

end

end
