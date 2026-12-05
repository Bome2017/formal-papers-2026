module

public import Papers.arxiv_2608_09603.Convergence
public import Papers.arxiv_2608_09603.Spectrum
public import Papers.arxiv_2608_09603.ParameterSelection

/-!
# Liquid Crystal Double Saddle Point Benchmarks and Joint Non-Vacuity Verification

This module formalizes the discrete liquid crystal director model setup from Section 5 (Examples 1
and 2, with mesh index `l ≥ 1`, primal dimension `n = 3 l`, and constraint/potential dimensions
`m = p = l` satisfying `m + p < n` for `l ≥ 1`) and establishes concrete intended-domain
non-vacuity theorems verifying simultaneously all main hypotheses and conclusions of
`arXiv:2608.09603v1` (Proposition 1, Algorithm 1, Theorems 1–4, Remark 1, and the Section 4
Frobenius, trace, and parameter-estimation identities) on a genuine two-cell (`l = 2`,
`n = 6, m = 2, p = 2`) coupled system with nonzero rank-deficient `C`, unit-vector Jacobian
`B * Bᵀ = 1`, SPD blocks `A` and `D`, and `(A - Cᵀ * D⁻¹ * C).PosDef`.

## Main declarations

- `Papers.arxiv_2608_09603.liquidCrystalCriticalAlpha`,
  `Papers.arxiv_2608_09603.liquidCrystalOffStateAlpha`,
  `Papers.arxiv_2608_09603.liquidCrystalOnStateAlpha`,
  `Papers.arxiv_2608_09603.liquidCrystalAlphaFamily`,
  `Papers.arxiv_2608_09603.liquidCrystalMeshStep`: physical switching parameters and uniform
  piecewise linear FEM mesh step size `h = 1 / (l + 1)` from Section 5 (Examples 1 and 2).
- `Papers.arxiv_2608_09603.liquidCrystalUnitDirectorConstraint`: discrete unit-length director
  constraint `∀ j, (u j) ^ 2 + (v j) ^ 2 + (w j) ^ 2 = 1` (Section 5, Examples 1 and 2).
- `Papers.arxiv_2608_09603.liquidCrystalDirectorJacobian`,
  `Papers.arxiv_2608_09603.liquidCrystalDirectorJacobian_mul_transpose`: linearized unit-director
  constraint matrix `B : Matrix I (I × Fin 3) ℝ` satisfying `B * Bᵀ = 1` whenever the nodal
  director `(u_j, v_j, w_j)` has unit Euclidean length (Sections 1 and 5).
- `Papers.arxiv_2608_09603.exists_liquidCrystal_joint_bpt_benchmark`: concrete `l = 2` (`n = 6`,
  `m = 2`, `p = 2`, `m + p < n`) liquid-crystal DSP system jointly instantiating and verifying
  Proposition 1, Algorithm 1, Theorem 1, Remark 1, Theorem 2, Theorem 3, and Section 4
  Frobenius/trace/estimator formulas.
- `Papers.arxiv_2608_09603.exists_liquidCrystal_theorem4_witness`: explicit Case I (`μ = 1`) and
  Case II (`μ = 3 / 2`) eigenpair witnesses instantiating Theorem 4
  (`bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one` and
  `bptPrecondMatrix_eigenpair_ne_one`) on the two-cell liquid-crystal system.

## Source correspondence

- `arXiv:2608.09603v1`:
  - Section 1 and Section 5 (Examples 1 and 2): `liquidCrystalCriticalAlpha`,
    `liquidCrystalOffStateAlpha`, `liquidCrystalOnStateAlpha`, `liquidCrystalAlphaFamily`,
    `liquidCrystalMeshStep`, `liquidCrystalUnitDirectorConstraint`,
    `liquidCrystalDirectorJacobian`, `liquidCrystalDirectorJacobian_mul_transpose`,
    `exists_liquidCrystal_joint_bpt_benchmark`, `exists_liquidCrystal_theorem4_witness`.
-/

public section

namespace Papers.arxiv_2608_09603

open Filter Matrix Polynomial
open scoped Matrix.Norms.Frobenius

/-! ### 1. Discrete Liquid Crystal Director Constraints and Example Parameters -/

/-- Reference critical switching value `α_c = 2.721`. -/
noncomputable def liquidCrystalCriticalAlpha : ℝ := 2721 / 1000

/-- Off-state switching parameter `α̂ = 0.5 α_c`. -/
noncomputable def liquidCrystalOffStateAlpha : ℝ := (1 / 2 : ℝ) * liquidCrystalCriticalAlpha

/-- On-state switching parameter `α̂ = 1.5 α_c`. -/
noncomputable def liquidCrystalOnStateAlpha : ℝ := (3 / 2 : ℝ) * liquidCrystalCriticalAlpha

/-- Parametric switching family `α̂(k) = 0.5 k α_c`. -/
noncomputable def liquidCrystalAlphaFamily (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (k : ℝ) * liquidCrystalCriticalAlpha

/-- Uniform piecewise linear finite element mesh step size `h = 1 / (l + 1)`. -/
noncomputable def liquidCrystalMeshStep (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

/-- Strict positivity of `liquidCrystalMeshStep l` and upper bound `≤ 1` for every `l : ℕ`. -/
theorem liquidCrystalMeshStep_mem_Ioc (l : ℕ) :
    liquidCrystalMeshStep l ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [liquidCrystalMeshStep, Set.mem_Ioc]
  have hden : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  exact ⟨one_div_pos.mpr (by linarith), div_le_one_of_le₀ hden (by positivity)⟩

/-- Nodal unit-vector constraint `u_j^2 + v_j^2 + w_j^2 = 1` for every node `j : I`. -/
def liquidCrystalUnitDirectorConstraint {I : Type*} (u v w : I → ℝ) : Prop :=
  ∀ j : I, (u j) ^ 2 + (v j) ^ 2 + (w j) ^ 2 = 1

/-- Definitional unfolding of `liquidCrystalUnitDirectorConstraint`. -/
theorem liquidCrystalUnitDirectorConstraint_def {I : Type*} (u v w : I → ℝ) :
    liquidCrystalUnitDirectorConstraint u v w ↔
      ∀ j : I, (u j) ^ 2 + (v j) ^ 2 + (w j) ^ 2 = 1 := by
  rfl

/-- Normalized Jacobian block `B : Matrix I (I × Fin 3) ℝ` of the nodal director constraint
`(1 / 2) * (u_j^2 + v_j^2 + w_j^2 - 1) = 0`, whose `j`-th row places `(u_j, v_j, w_j)` at node `j`
and `0` at all `j' ≠ j`. -/
def liquidCrystalDirectorJacobian {I : Type*} [DecidableEq I] (u v w : I → ℝ) :
    Matrix I (I × Fin 3) ℝ :=
  Matrix.of fun i ⟨j, c⟩ ↦
    if i = j then
      match c with
      | 0 => u i
      | 1 => v i
      | 2 => w i
    else 0

/-- **Exact row-orthonormality under unit-director constraints**: whenever `(u, v, w)` satisfies
`liquidCrystalUnitDirectorConstraint u v w`, the constraint matrix
`B = liquidCrystalDirectorJacobian u v w` satisfies `B * Bᵀ = 1` (and hence `B.HasFullRowRank`). -/
theorem liquidCrystalDirectorJacobian_mul_transpose {I : Type*} [Fintype I] [DecidableEq I]
    {u v w : I → ℝ} (hunit : liquidCrystalUnitDirectorConstraint u v w) :
    let B := liquidCrystalDirectorJacobian u v w
    B * Bᵀ = 1 ∧ B.HasFullRowRank := by
  intro B
  have hBBt : B * Bᵀ = 1 := by
    ext i k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hik : i = k
    · subst hik
      rw [Finset.sum_eq_single i]
      · simp [B, liquidCrystalDirectorJacobian, Fin.sum_univ_three, ← sq, hunit i]
      · intro j _ hji
        simp [B, liquidCrystalDirectorJacobian, Ne.symm hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rw [Matrix.one_apply_ne hik]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [B, liquidCrystalDirectorJacobian, Ne.symm hik]
      · simp [B, liquidCrystalDirectorJacobian, hij]
  exact ⟨hBBt, hasFullRowRank_of_mul_transpose_eq_one hBBt⟩

/-! ### 2. Joint Intended-Domain Verification on a Two-Cell (`l = 2`) Liquid-Crystal System -/

/-- **Joint intended-domain non-vacuity and end-to-end consistency theorem**: on the two-cell
(`l = 2`) liquid-crystal index geometry `n = Fin 2 × Fin 3` (`card n = 6`), `m = Fin 2`
(`card m = 2`), `p = Fin 2` (`card p = 2`) with `card m + card p < card n`, there exist a
unit-length director field `(u, v, w)` (`B = liquidCrystalDirectorJacobian u v w`, `B * Bᵀ = 1`),
symmetric positive definite matrices `A` and `D`, a nonzero rank-deficient coupling matrix `C`, and
positive parameters `α, β > 0` satisfying the spectral parameter bound `α / β ≤ (1 / 4) *
λ_min(A) ^ 2`, such that simultaneously:
1. `dspMatrix A B C D` and `bptQ A B C D α β` are invertible and `bptSolve` computes `bptQ⁻¹ *ᵥ r`;
2. `(A - Cᵀ * D⁻¹ * C).PosDef` holds (`ρ(A⁻¹ Cᵀ D⁻¹ C) < 1`), and `bptStep` converges globally to
   `(dspMatrix A B C D)⁻¹ *ᵥ d` for every right-hand side `d` and initial vector `u₀`;
3. `bptPrecondMatrix A B C D α β` has eigenvalue `1` with algebraic multiplicity at least `2`, and
   every complex eigenvalue is real and lies in `(0, 1 + λ_max(Cᵀ D⁻¹ C) / λ_min(A)]`;
4. `‖bptQ A B C D α β - dspMatrix A B C D‖_F ^ 2 = (α ^ 2 + β ^ 2) * 2 + ‖C‖_F ^ 2`, and the
   estimated parameters `α_est = bptAlphaEst B C D` and `β_est = bptBetaEst A B α_est (1 / 1000)`
   are strictly positive. -/
theorem exists_liquidCrystal_joint_bpt_benchmark :
    let u : Fin 2 → ℝ := ![(3 / 5 : ℝ), 0]
    let v : Fin 2 → ℝ := ![(4 / 5 : ℝ), 1]
    let w : Fin 2 → ℝ := ![0, 0]
    let B : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ := liquidCrystalDirectorJacobian u v w
    let A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := (2 : ℝ) • 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ :=
      Matrix.of fun k j ↦ if k = 0 ∧ j = (0, 2) then 1 else 0
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    ∃ (hA : A.PosDef) (hD : D.PosDef),
      Fintype.card (Fin 2) + Fintype.card (Fin 2) < Fintype.card (Fin 2 × Fin 3) ∧
      liquidCrystalUnitDirectorConstraint u v w ∧
      B * Bᵀ = 1 ∧ B.HasFullRowRank ∧ C ≠ 0 ∧ IsRankDeficient C ∧
      (A - Cᵀ * D⁻¹ * C).PosDef ∧
      spectralRadius ℂ ((A⁻¹ * (Cᵀ * D⁻¹ * C)).map Complex.ofReal) < 1 ∧
      IsUnit (dspMatrix A B C D) ∧ IsUnit (bptQ A B C D α β) ∧
      (∀ r, bptSolve A B C D α β r = (bptQ A B C D α β)⁻¹ *ᵥ r) ∧
      (∀ d u₀, Tendsto (fun k : ℕ ↦ (bptStep A B C D α β d)^[k] u₀)
        atTop (nhds ((dspMatrix A B C D)⁻¹ *ᵥ d))) ∧
      α / β ≤ (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue) ^ 2 ∧
      2 ≤ (bptPrecondMatrix A B C D α β).charpoly.rootMultiplicity 1 ∧
      (∀ μ ∈ spectrum ℂ ((bptPrecondMatrix A B C D α β).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioc 0
          (1 + (posSemidef_transpose_mul_inv_mul hD C).isHermitian.isSymm.maxEigenvalue /
            hA.isHermitian.isSymm.minEigenvalue)) ∧
      ‖bptQ A B C D α β - dspMatrix A B C D‖ ^ 2 = (α ^ 2 + β ^ 2) * 2 + ‖C‖ ^ 2 ∧
      0 < bptAlphaEst B C D ∧
      0 < bptBetaEst A B (bptAlphaEst B C D) (1 / 1000) := by
  intro u v w B A D C α β
  have hA : A.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hD : D.PosDef := PosDef.one
  have hunit : liquidCrystalUnitDirectorConstraint u v w := fun j ↦ by
    fin_cases j <;> norm_num [u, v, w]
  obtain ⟨hBBt, hB⟩ := liquidCrystalDirectorJacobian_mul_transpose hunit
  have hC_ne : C ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 0) (0, 2)
    simp [C] at h
  have hC_def : IsRankDeficient C := by
    rw [isRankDeficient_iff]
    have hfac : C = Matrix.of ![![(1 : ℝ)], ![0]] * Matrix.of ![C 0] := by
      ext k j; fin_cases k <;> simp [C, Matrix.mul_apply]
    have hle : C.rank ≤ 1 := hfac ▸ (Matrix.rank_mul_le_left _ _).trans
      (by simpa using (Matrix.of ![![(1 : ℝ)], ![0]]).rank_le_width)
    have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2 × Fin 3)) = 2 := by decide
    omega
  have hCtDC_entry : ∀ i j : Fin 2 × Fin 3,
      (Cᵀ * D⁻¹ * C) i j = if i = (0, 2) ∧ j = (0, 2) then 1 else 0 := by
    intro i j
    rw [show D⁻¹ = 1 from inv_one, Matrix.mul_one, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [C]
  have hsub_diag : A - Cᵀ * D⁻¹ * C =
      diagonal (fun i : Fin 2 × Fin 3 ↦ if i = (0, 2) then 1 else 2) := by
    ext i j
    rw [Matrix.sub_apply, hCtDC_entry i j]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = (0, 2)
      · simp [A, hi]; norm_num
      · simp [A, hi]
    · have hnot : ¬ (i = (0, 2) ∧ j = (0, 2)) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
      simp [A, hij, hnot]
  have hsub_pd : (A - Cᵀ * D⁻¹ * C).PosDef := by
    rw [hsub_diag, posDef_diagonal_iff]
    intro i; by_cases hi : i = (0, 2) <;> simp [hi]
  have hminA : hA.isHermitian.isSymm.minEigenvalue = 2 := by
    refine le_antisymm ?_
      (hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_)
    · have hv : (Pi.single (0, 0) 1 : Fin 2 × Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
        simpa using congr_fun h0 (0, 0)
      have heigA : A *ᵥ (Pi.single (0, 0) 1 : Fin 2 × Fin 3 → ℝ) =
          (2 : ℝ) • Pi.single (0, 0) 1 := by
        dsimp only [A]
        rw [smul_mulVec, one_mulVec]
      exact (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heigA).1
    · simp [A, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  have hα : 0 < α := by norm_num [α]
  have hβ : 0 < β := by norm_num [β]
  have hparam : α / β ≤ (1 / 4) * (hA.isHermitian.isSymm.minEigenvalue) ^ 2 := by
    rw [hminA]; norm_num [α, β]
  have hα_est : 0 < bptAlphaEst B C D := bptAlphaEst_pos hB hC_ne hD
  have hβ_est : 0 < bptBetaEst A B (bptAlphaEst B C D) (1 / 1000) :=
    bptBetaEst_pos hA hB hα_est.le ⟨by norm_num, by norm_num⟩
  refine ⟨hA, hD, by decide, hunit, hBBt, hB, hC_ne, hC_def, hsub_pd,
    (sub_posDef_iff_spectralRadius_inv_mul_lt_one hA hD C).mp hsub_pd,
    (isUnit_dspMatrix_iff_hasFullRowRank hA hD B C).mpr hB,
    isUnit_bptQ hA hD B C hα hβ,
    bptSolve_eq_bptQ_inv_mulVec hA hD B C hα hβ,
    bpt_converges_of_sub_posDef hA hD hB hsub_pd hα hβ,
    hparam,
    by simpa using card_le_rootMultiplicity_one_bptPrecondMatrix hA hD B C hα hβ,
    fun μ hμ ↦ bptPrecondMatrix_spectrum_of_mul_transpose_eq_one C hA hD hBBt hα hβ hparam hμ,
    by simpa using frobenius_norm_sq_bptQ_sub_dspMatrix_of_mul_transpose_eq_one A hBBt C D α β,
    hα_est, hβ_est⟩

/-- **Concrete Theorem 4 eigenstructure witness on the two-cell (`l = 2`) liquid-crystal system**:
instantiates both Case I (`bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one` at
`μ = 1`) and Case II (`bptPrecondMatrix_eigenpair_ne_one` at `μ = 3 / 2`) on the two-cell system
(`n = Fin 2 × Fin 3`, `m = Fin 2`, `p = Fin 2`) used in
`exists_liquidCrystal_joint_bpt_benchmark`. -/
theorem exists_liquidCrystal_theorem4_witness :
    let u : Fin 2 → ℝ := ![(3 / 5 : ℝ), 0]
    let v : Fin 2 → ℝ := ![(4 / 5 : ℝ), 1]
    let w : Fin 2 → ℝ := ![0, 0]
    let B : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ := liquidCrystalDirectorJacobian u v w
    let A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := (2 : ℝ) • 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2 × Fin 3) ℝ :=
      Matrix.of fun k j ↦ if k = 0 ∧ j = (0, 2) then 1 else 0
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    let x₁ : Fin 2 × Fin 3 → ℝ := fun j ↦ if j = (1, 2) then 1 else 0
    let z₁ : Fin 2 → ℝ := ![0, 1]
    let x₂ : Fin 2 × Fin 3 → ℝ := fun j ↦ if j = (0, 2) then 1 else 0
    let z₂ : Fin 2 → ℝ := ![1, 0]
    let μ : ℝ := 3 / 2
    vec3 x₁ (0 : Fin 2 → ℝ) z₁ ≠ 0 ∧
    bptPrecondMatrix A B C D α β *ᵥ vec3 x₁ 0 z₁ = vec3 x₁ 0 z₁ ∧
    vec3 x₂ (0 : Fin 2 → ℝ) z₂ ≠ 0 ∧
    μ ≠ 1 ∧
    bptPrecondMatrix A B C D α β *ᵥ vec3 x₂ 0 z₂ = μ • vec3 x₂ 0 z₂ ∧
    ((1 - μ) • A - (((1 + α * β) * μ ^ 2 - 2 * μ + 1) / (β * μ)) • (Bᵀ * B) +
      Cᵀ * D⁻¹ * C) *ᵥ x₂ = 0 ∧
    let a := x₂ ⬝ᵥ (A *ᵥ x₂)
    let b := x₂ ⬝ᵥ ((Bᵀ * B) *ᵥ x₂)
    let c := x₂ ⬝ᵥ ((Cᵀ * D⁻¹ * C) *ᵥ x₂)
    μ ^ 2 - ((β * a + 2 * b + β * c) / (β * a + α * β * b + b)) * μ +
      b / (β * a + α * β * b + b) = 0 := by
  intro u v w B A D C α β x₁ z₁ x₂ z₂ μ
  have hA : A.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hD : D.PosDef := PosDef.one
  have hunit : liquidCrystalUnitDirectorConstraint u v w := fun j ↦ by
    fin_cases j <;> norm_num [u, v, w]
  obtain ⟨hBBt, hB⟩ := liquidCrystalDirectorJacobian_mul_transpose hunit
  have hα : 0 < α := by norm_num [α]
  have hβ : 0 < β := by norm_num [β]
  have hu₁_ne : vec3 x₁ (0 : Fin 2 → ℝ) z₁ ≠ 0 := fun h0 ↦ by
    have hx := congr_fun (vec3_eq_zero_iff.mp h0).1 (1, 2)
    simp [x₁] at hx
  have hBx₁ : B *ᵥ x₁ = 0 := by
    ext i
    fin_cases i <;>
      simp [B, liquidCrystalDirectorJacobian, x₁, u, v, w, Matrix.mulVec, dotProduct]
  have hCtz₁ : Cᵀ *ᵥ z₁ = 0 := by
    ext j
    simp [C, z₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig₁ : bptPrecondMatrix A B C D α β *ᵥ vec3 x₁ 0 z₁ = vec3 x₁ 0 z₁ :=
    (bptPrecondMatrix_mulVec_vec3_eq_self_iff_of_mul_transpose_eq_one
      C hA hD hBBt hα hβ x₁ 0 z₁).mpr
      ⟨rfl, by rw [hCtz₁, smul_zero, sub_zero]; exact hBx₁,
        by rw [hCtz₁]; exact Submodule.zero_mem _⟩
  have hu₂_ne : vec3 x₂ (0 : Fin 2 → ℝ) z₂ ≠ 0 := fun h0 ↦ by
    have hx := congr_fun (vec3_eq_zero_iff.mp h0).1 (0, 2)
    simp [x₂] at hx
  have hμ1 : μ ≠ 1 := by norm_num [μ]
  have hBx₂ : B *ᵥ x₂ = 0 := by
    ext i
    fin_cases i <;>
      simp [B, liquidCrystalDirectorJacobian, x₂, u, v, w, Matrix.mulVec, dotProduct]
  have hCx₂ : C *ᵥ x₂ = z₂ := by
    ext k
    fin_cases k <;>
      simp [C, x₂, z₂, Matrix.mulVec, dotProduct]
  have hCtz₂ : Cᵀ *ᵥ z₂ = x₂ := by
    ext j
    simp [C, x₂, z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig₂ : bptPrecondMatrix A B C D α β *ᵥ vec3 x₂ 0 z₂ = μ • vec3 x₂ 0 z₂ := by
    rw [bptPrecondMatrix_mulVec_vec3_eq_smul_iff_system hA hD B C hα hβ]
    refine ⟨?_, by simp [hBx₂], by simp [hCx₂, D]⟩
    ext j
    simp only [A, smul_mulVec, one_mulVec, hBx₂, hCtz₂, mulVec_zero, smul_zero, add_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, μ]
    ring
  obtain ⟨_, _, _, _, _, hprimal, hquad⟩ :=
    bptPrecondMatrix_eigenpair_ne_one C hA hD hB hα hβ hu₂_ne heig₂ hμ1
  exact ⟨hu₁_ne, heig₁, hu₂_ne, hμ1, heig₂, hprimal, hquad⟩

end Papers.arxiv_2608_09603
