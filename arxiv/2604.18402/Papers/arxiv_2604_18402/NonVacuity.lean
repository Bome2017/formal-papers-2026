module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2604_18402.Identifiability
public import Papers.arxiv_2604_18402.KernelDerivatives
public import Papers.arxiv_2604_18402.NystromKDM

import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Non-Vacuity Witnesses and Statement-Discrepancy Counterexamples for Adaptive KDM

This module provides non-degenerate intended-domain inhabitation witnesses and explicit finite
probability-space counterexamples for Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman
Owhadi, *Adaptive Kernel Selection for Kernelized Diffusion Maps* (`arXiv:2604.18402v1`):

1. **Positive definiteness of isotropic Gaussian kernels and joint Nyström witness**:
   `KernelizedDiffusionMaps.isPDKernel_isoGaussianKernel` establishes `IsPDKernel` for
   `isoGaussianKernel σ` on `EuclideanSpace ℝ (Fin d)` for every dimension `d : ℕ` and bandwidth
   `σ : ℝ`. `KernelizedDiffusionMaps.witness_gaussian_nystrom_joint` constructs a concrete
   2-kernel, 2-landmark, 3-sample instance on `EuclideanSpace ℝ (Fin 2)` using `isoGaussianKernel`
   at bandwidths `1` and `2` and coordinate partial derivatives `partialCoord`, jointly inhabiting
   positive definiteness of the landmark Gram matrices, uniform coercivity
   `γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v)` with `γ = 1 - Real.exp (-1 / 8) > 0`, uniform positive
   definiteness of `mixLReg 3 k z dk 1 β` on `simplex 2`, and global minimum attainment on
   `simplex 2`.
2. **Orthonormal Procrustes alignment, `SubR^2` invariance, and sign-fixing witness**:
   `KernelizedDiffusionMaps.witness_procrustes_and_sign_fixing` constructs non-equal, non-opposite
   `3 × 2` column-orthonormal matrices `U` and `Utilde` with `subR2Score U Utilde = 1` and an
   explicit `O(2)` Procrustes minimizer `Q_star`, together with a non-axis-aligned unit vector and
   anchor in `EuclideanSpace ℝ (Fin 3)` whose sign ambiguity is resolved by `signAligned`.
3. **Multi-fold union bound factor in cross-validation consistency**:
   `KernelizedDiffusionMaps.counterexample_cv_consistency_missing_F_factor` constructs a `Fin 10`
   uniform probability space with `F = 2` folds and `M = 2` Gaussian kernel candidates satisfying
   all standing and fold-concentration hypotheses where the unadjusted single-candidate deviation
   bound `2 * r * exp(-c * N_f * t^2)` fails at `t = 1` while the `F`-adjusted union bound holds.
4. **Held-out Rayleigh-quotient cross-validation without test-Rayleigh concentration**:
   `KernelizedDiffusionMaps.counterexample_rayleigh_cv_without_test_rayleigh_conc` constructs a
   `Fin 2` uniform probability space with `2 × 2` test-fold matrices whose eigenvalues match the
   population eigenvalues identically (`0` estimation error) for every fold sample size `N_f`, yet
   whose held-out Rayleigh quotients select the suboptimal candidate with probability `1`.

## Main declarations

* `KernelizedDiffusionMaps.isPDKernel_isoGaussianKernel`
* `KernelizedDiffusionMaps.witness_gaussian_nystrom_joint`
* `KernelizedDiffusionMaps.witness_procrustes_and_sign_fixing`
* `KernelizedDiffusionMaps.counterexample_cv_consistency_missing_F_factor`
* `KernelizedDiffusionMaps.counterexample_rayleigh_cv_without_test_rayleigh_conc`

## Source correspondence

In `main_19042026.tex` (`arXiv:2604.18402v1`):

* `\label{prop:pd-mixture}`, `\label{prop:existence-minimizer}`:
  `KernelizedDiffusionMaps.isPDKernel_isoGaussianKernel`,
  `KernelizedDiffusionMaps.witness_gaussian_nystrom_joint`.
* `\label{prop:sign-fixing}`, `\label{subsec:exp-protocol}`:
  `KernelizedDiffusionMaps.witness_procrustes_and_sign_fixing`.
* `\label{thm:cv-consistency}` (line 828):
  `KernelizedDiffusionMaps.counterexample_cv_consistency_missing_F_factor`.
* `\label{prop:rayleigh-eigval-equiv}` (lines 877–887):
  `KernelizedDiffusionMaps.counterexample_rayleigh_cv_without_test_rayleigh_conc`.

## Formalization Notes

Two statement discrepancies in `main_19042026.tex`
(`arXiv:2604.18402v1`) are documented via compiling counterexamples on finite probability spaces:

1. **Multi-fold union bound factor (`\label{thm:cv-consistency}`, line 828)**: in the proof of
   cross-validation consistency, the union bound over `r` eigenvalues and `F` folds produces
   `2 * r * F * exp(-c * N_f * t^2)`, which is then bounded above by `2 * r * exp(-c * N_f * t^2)`
   under `F ≥ 1` (whereas `F ≥ 2` reverses that inequality).
   `KernelizedDiffusionMaps.counterexample_cv_consistency_missing_F_factor` exhibits an explicit
   `F = 2` probability space on `Fin 10` satisfying all assumptions of the theorem where the
   unadjusted `2 * r * exp(-c * N_f * t^2)` bound is violated at `t = 1` (`4 / 5 > 2 * exp(-1)`),
   while the `F`-adjusted union bound `2 * r * F * exp(-c * N_f * t^2)` holds.
2. **Held-out test Rayleigh concentration (`\label{prop:rayleigh-eigval-equiv}`, lines 877–887)**:
   the proposition invokes only the eigenvalue-concentration assumptions of
   `\label{thm:cv-consistency}` without explicitly assuming convergence or concentration of the
   held-out test-fold Rayleigh quotients evaluated at the training-fold vectors.
   `KernelizedDiffusionMaps.counterexample_rayleigh_cv_without_test_rayleigh_conc` exhibits an
   explicit `Fin 2` probability space with `2 × 2` test-fold operators whose eigenvalues equal the
   population eigenvalues identically (`0` estimation error) for all `N_f`, yet whose held-out
   Rayleigh CV score does not converge to the population risk and selects the suboptimal candidate
   with probability `1`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix ENNReal

namespace KernelizedDiffusionMaps

/-! ### 1. Positive Definiteness of Isotropic Gaussian Kernels and Nyström Witness -/

section GaussianNystromWitness

private lemma complex_exp_neg_inv_mul_sq (σ r : ℝ) :
    Complex.exp (-((2 * σ ^ 2)⁻¹ * r ^ 2 : ℝ)) = ((Real.exp (-r ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  congr 2
  ring

/-- For every dimension `d : ℕ` and bandwidth `σ : ℝ`, the isotropic Gaussian kernel
`isoGaussianKernel σ` on `EuclideanSpace ℝ (Fin d)` is positive definite (`IsPDKernel`). -/
theorem isPDKernel_isoGaussianKernel {d : ℕ} (σ : ℝ) :
    IsPDKernel (isoGaussianKernel (d := d) σ) := by
  rw [isPDKernel_iff]
  refine ⟨isoGaussianKernel_symm σ, fun n x c ↦ ?_⟩
  have hpsd := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d))
    (c := (2 * σ ^ 2)⁻¹) (by positivity)
  have hsum := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x (fun i ↦ (c i : ℂ))
  have hcast :
      (∑ i : Fin n, ∑ j : Fin n,
        star (c i : ℂ) * Complex.exp (-((2 * σ ^ 2)⁻¹ * ‖x i - x j‖ ^ 2 : ℝ)) * (c j : ℂ)) =
      ((∑ i : Fin n, ∑ j : Fin n, c i * c j * isoGaussianKernel σ (x i) (x j) : ℝ) : ℂ) := by
    simp only [complex_exp_neg_inv_mul_sq, isoGaussianKernel_def, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcast] at hsum
  exact RCLike.ofReal_nonneg.mp hsum

private lemma norm_sq_zero_sub_single_zero :
    ‖(0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [EuclideanSpace.single]

private lemma norm_sq_single_zero_sub_zero :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - 0‖ ^ 2 = 1 := by
  rw [norm_sub_rev]
  exact norm_sq_zero_sub_single_zero

/-- Concrete non-degenerate `2`-kernel, `2`-landmark, `3`-sample Gaussian mixture witness on
`EuclideanSpace ℝ (Fin 2)` with bandwidths `(1, 2)` and regularization `λ = 1`, jointly
inhabiting positive definiteness of each kernel and landmark Gram matrix, uniform coercivity
`γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v)` with `γ = 1 - Real.exp (-1 / 8) > 0`, uniform positive
definiteness of `mixLReg 3 k z dk 1 β` on `simplex 2`, and global minimum attainment on
`simplex 2`. -/
theorem witness_gaussian_nystrom_joint :
    let σ : Fin 2 → ℝ := ![1, 2]
    let k : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ℓ ↦ isoGaussianKernel (σ ℓ)
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 1]
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let dk : Fin 2 → Fin 3 → Fin 2 → Fin 2 → ℝ :=
      fun ℓ i j m ↦ partialCoord (fun y ↦ isoGaussianKernel (σ ℓ) y (z m)) (x i) j
    let γ : ℝ := 1 - Real.exp (-1 / 8)
    (∀ ℓ : Fin 2, IsPDKernel (k ℓ)) ∧
      (∀ β ∈ simplex 2, IsPDKernel (mixtureKernel k β)) ∧
      (∀ ℓ : Fin 2, (nystromW (k ℓ) z).PosDef) ∧
      0 < γ ∧
      (∀ β ∈ simplex 2, ∀ v : Fin 2 → ℝ, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v)) ∧
      (∀ β ∈ simplex 2, (mixLReg 3 k z dk 1 β).PosDef) ∧
      (∃ β_star ∈ simplex 2,
        IsMinOn (fun β ↦ -Matrix.trace (mixSigma 3 k x z β)) (simplex 2) β_star) := by
  intro σ k z x dk γ
  have hk_pd : ∀ ℓ : Fin 2, IsPDKernel (k ℓ) := fun ℓ ↦ isPDKernel_isoGaussianKernel (σ ℓ)
  have hγ : 0 < γ := by
    dsimp only [γ]
    have hexp_lt : Real.exp (-1 / 8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hW_entry00 : ∀ ℓ : Fin 2, nystromW (k ℓ) z 0 0 = 1 := fun ℓ ↦ by
    rw [nystromW_apply]
    exact isoGaussianKernel_self (σ ℓ) (z 0)
  have hW_entry11 : ∀ ℓ : Fin 2, nystromW (k ℓ) z 1 1 = 1 := fun ℓ ↦ by
    rw [nystromW_apply]
    exact isoGaussianKernel_self (σ ℓ) (z 1)
  have hW_entry10 : ∀ ℓ : Fin 2, nystromW (k ℓ) z 1 0 = nystromW (k ℓ) z 0 1 := fun ℓ ↦ by
    rw [nystromW_apply, nystromW_apply]
    exact isoGaussianKernel_symm (σ ℓ) (z 1) (z 0)
  have hr_pos : ∀ ℓ : Fin 2, 0 < nystromW (k ℓ) z 0 1 := fun ℓ ↦ by
    rw [nystromW_apply]
    exact isoGaussianKernel_pos (σ ℓ) (z 0) (z 1)
  have hr_le : ∀ ℓ : Fin 2, nystromW (k ℓ) z 0 1 ≤ Real.exp (-1 / 8) := by
    intro ℓ
    rw [nystromW_apply]
    dsimp only [k]
    rw [isoGaussianKernel_def]
    have hz01 : z 0 - z 1 = (0 : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 0 1 := rfl
    rw [hz01, norm_sq_zero_sub_single_zero]
    fin_cases ℓ <;> simp [σ, Real.exp_le_exp] <;> norm_num
  have hW_quad : ∀ ℓ : Fin 2, ∀ v : Fin 2 → ℝ,
      γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (nystromW (k ℓ) z *ᵥ v) := by
    intro ℓ v
    set r := nystromW (k ℓ) z 0 1
    have hquad_eq : v ⬝ᵥ (nystromW (k ℓ) z *ᵥ v) =
        (1 - r) * (v 0 ^ 2 + v 1 ^ 2) + r * (v 0 + v 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hW_entry00 ℓ, hW_entry11 ℓ,
        hW_entry10 ℓ, r]
      ring
    have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    have hr1 : 0 ≤ r * (v 0 + v 1) ^ 2 := mul_nonneg (hr_pos ℓ).le (sq_nonneg _)
    have hγ_le : γ ≤ 1 - r := by
      dsimp only [γ]
      linarith [hr_le ℓ]
    have hr2 : γ * (v 0 ^ 2 + v 1 ^ 2) ≤ (1 - r) * (v 0 ^ 2 + v 1 ^ 2) :=
      mul_le_mul_of_nonneg_right hγ_le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hquad_eq, hvv]
    linarith
  have hW_symm : ∀ ℓ : Fin 2, (nystromW (k ℓ) z)ᵀ = nystromW (k ℓ) z :=
    fun ℓ ↦ nystromW_transpose (isoGaussianKernel_symm (σ ℓ)) z
  have hW_pd : ∀ ℓ : Fin 2, (nystromW (k ℓ) z).PosDef := by
    intro ℓ
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hW_symm ℓ
    · simp only [star_trivial]
      have hv_pos : 0 < v ⬝ᵥ v := by
        simpa only [star_trivial] using Matrix.dotProduct_star_self_pos_iff.mpr hv
      exact lt_of_lt_of_le (mul_pos hγ hv_pos) (hW_quad ℓ v)
  have hmixW_quad : ∀ β ∈ simplex 2, ∀ v : Fin 2 → ℝ,
      γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (mixW k z β *ᵥ v) := by
    intro β hβ v
    have hsum_eq : v ⬝ᵥ (mixW k z β *ᵥ v) =
        ∑ ℓ : Fin 2, β ℓ * (v ⬝ᵥ (nystromW (k ℓ) z *ᵥ v)) := by
      rw [mixW_def, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsum_eq]
    calc γ * (v ⬝ᵥ v)
        = (∑ ℓ : Fin 2, β ℓ) * (γ * (v ⬝ᵥ v)) := by rw [sum_eq_one_of_mem_simplex hβ, one_mul]
      _ = ∑ ℓ : Fin 2, β ℓ * (γ * (v ⬝ᵥ v)) := Finset.sum_mul _ _ _
      _ ≤ ∑ ℓ : Fin 2, β ℓ * (v ⬝ᵥ (nystromW (k ℓ) z *ᵥ v)) :=
          Finset.sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left (hW_quad ℓ v) (nonneg_of_mem_simplex hβ ℓ)
  have hmixLReg_pd : ∀ β ∈ simplex 2, (mixLReg 3 k z dk 1 β).PosDef :=
    fun β hβ ↦ uniform_pd_mixLReg k z dk zero_lt_one hγ hW_symm hmixW_quad hβ
  have hcont_C : ∀ (i : Fin 3) (m : Fin 2), Continuous fun β : Fin 2 → ℝ ↦ mixC k x z β i m := by
    intro i m
    have heq : (fun β : Fin 2 → ℝ ↦ mixC k x z β i m) =
        fun β ↦ ∑ ℓ : Fin 2, β ℓ * nystromC (k ℓ) x z i m := by
      ext β
      rw [mixC_def, Matrix.sum_apply]
      simp [Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact continuous_finsetSum _ fun ℓ _ ↦ (continuous_apply ℓ).mul continuous_const
  have hcont_obj : Continuous fun β : Fin 2 → ℝ ↦ -Matrix.trace (mixSigma 3 k x z β) := by
    refine Continuous.neg (continuous_finsetSum _ fun m _ ↦ ?_)
    simp only [Matrix.diag_apply]
    have heq : (fun β : Fin 2 → ℝ ↦ mixSigma 3 k x z β m m) =
        fun β ↦ ((3 : ℝ)⁻¹) * ∑ i : Fin 3, mixC k x z β i m * mixC k x z β i m := by
      ext β
      rw [mixSigma_def, nystromSigma_def]
      simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [heq]
    exact continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ (hcont_C i m).mul (hcont_C i m))
  obtain ⟨β_star, hβ_star, hmin⟩ :=
    (isCompact_simplex 2).exists_isMinOn simplex_nonempty hcont_obj.continuousOn
  exact ⟨hk_pd, fun β hβ ↦ isPDKernel_mixtureKernel hk_pd hβ, hW_pd, hγ, hmixW_quad,
    hmixLReg_pd, β_star, hβ_star, hmin⟩

end GaussianNystromWitness

/-! ### 2. Orthonormal Procrustes Alignment and Sign-Fixing Witness -/

section ProcrustesAndSignFixingWitness

open scoped Matrix.Norms.Frobenius in
/-- Concrete non-degenerate `3 × 2` column-orthonormal basis pair `(U, Utilde)` with `Utilde ≠ U`
and `Utilde ≠ -U`, `O(2)` Procrustes minimizer `Q_star` achieving zero alignment error and
`subR2Score U Utilde = 1`, together with a non-axis-aligned unit vector `u` and anchor `a` in
`EuclideanSpace ℝ (Fin 3)` whose sign ambiguity is resolved by `signAligned a u = -u`. -/
theorem witness_procrustes_and_sign_fixing :
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    let Utilde : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0
    let Q_star : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![(3 / 5 : ℝ), 4 / 5, 0])
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (![(-1 : ℝ), 0, 0])
    HasOrthonormalCols U ∧
      HasOrthonormalCols Utilde ∧
      Utilde ≠ U ∧
      Utilde ≠ -U ∧
      subR2Score U Utilde = 1 ∧
      Q_star ∈ OrthogonalGroupMatrix 2 ∧
      ‖Utilde * Q_star - U‖ ^ 2 = 0 ∧
      (∀ Q ∈ OrthogonalGroupMatrix 2, 0 ≤ ‖Utilde * Q - U‖ ^ 2) ∧
      ‖u‖ = 1 ∧
      ⟪a, u⟫_ℝ ≠ 0 ∧
      signAligned a u = -u ∧
      0 < ⟪a, signAligned a u⟫_ℝ ∧
      ‖signAligned a u - a‖ ^ 2 < ‖u - a‖ ^ 2 := by
  intro U Utilde Q_star u a
  have hU : HasOrthonormalCols U := by
    rw [hasOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hUtilde : HasOrthonormalCols Utilde := by
    rw [hasOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Utilde, Matrix.mul_apply, Fin.sum_univ_three]
  have hne : Utilde ≠ U := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Utilde, U] at h00
  have hne_neg : Utilde ≠ -U := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [Utilde, U] at h01
  have hQ_star : Q_star ∈ OrthogonalGroupMatrix 2 := by
    rw [mem_orthogonalGroupMatrix_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_star, Matrix.mul_apply, Fin.sum_univ_two]
  have hUQ : Utilde * Q_star = U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Utilde, Q_star, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hsubR2 : subR2Score U Utilde = 1 := by
    rw [subR2Score_eq_one_iff zero_lt_two hU hUtilde]
    exact ⟨Q_star, hQ_star, hUQ.symm⟩
  have hnorm_zero : ‖Utilde * Q_star - U‖ ^ 2 = 0 := by
    rw [hUQ, sub_self, norm_zero, zero_pow two_ne_zero]
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u, Fin.sum_univ_three]
    norm_num
  have hu_norm : ‖u‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (by rw [hu_sq, one_pow])
  have hau_val : ⟪a, u⟫_ℝ = -3 / 5 := by
    simp [a, u, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hau : ⟪a, u⟫_ℝ ≠ 0 := by
    rw [hau_val]
    norm_num
  have halign : signAligned a u = -u := by
    rw [signAligned_def, signAnchor_neg_of_inner_nonpos (by linarith [hau_val]), neg_one_smul]
  have hpos_inner : 0 < ⟪a, signAligned a u⟫_ℝ := inner_signAligned_pos hau
  have hu_ne_align : u ≠ signAligned a u := by
    intro heq
    rw [← heq] at hpos_inner
    linarith [hau_val]
  have hstrict_min : ‖signAligned a u - a‖ ^ 2 < ‖u - a‖ ^ 2 :=
    (sign_fixing_unique_min hu_norm hau).2.2.1 u (Set.mem_insert u _) hu_ne_align
  exact ⟨hU, hUtilde, hne, hne_neg, hsubR2, hQ_star, hnorm_zero, fun _ _ ↦ sq_nonneg _,
    hu_norm, hau, halign, hpos_inner, hstrict_min⟩

end ProcrustesAndSignFixingWitness

/-! ### 3. Counterexamples to Source Statement Discrepancies -/

section Counterexamples

private lemma exp_bound_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have hb := Real.exp_bound' hx0 hx1 (by decide : 0 < 4)
  have hsum : (∑ m ∈ Finset.range 4, x ^ m / m.factorial) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  linarith

private lemma two_mul_exp_neg_one_lt : 2 * Real.exp (-1) < 4 / 5 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 5
  have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / i.factorial) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hval] at hsum
  have hinv : Real.exp (-1) ≤ 24 / 65 := by
    rw [Real.exp_neg]
    have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 65 / 24) hsum
    linarith
  linarith

private lemma four_div_five_le_four_mul_exp_neg_one : (4 : ℝ) / 5 ≤ 4 * Real.exp (-1) := by
  have hub := exp_bound_four (zero_le_one' ℝ) le_rfl
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : (96 : ℝ) / 261 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have hle := inv_anti₀ hexp_pos (by linarith : Real.exp 1 ≤ 261 / 96)
    linarith
  linarith

private lemma four_div_ten_le_two_mul_exp_neg_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 23 / 20) :
    (4 : ℝ) / 10 ≤ 2 * Real.exp (-t ^ 2) := by
  have ht_sq : t ^ 2 ≤ 529 / 400 := by nlinarith
  have hhalf : Real.exp (529 / 800) ≤ 2 := by
    have hb := exp_bound_four (by norm_num : (0 : ℝ) ≤ 529 / 800)
      (by norm_num : (529 : ℝ) / 800 ≤ 1)
    linarith
  have hfull : Real.exp (529 / 400) ≤ 4 := by
    have hsplit : (529 : ℝ) / 400 = 529 / 800 + 529 / 800 := by ring
    rw [hsplit, Real.exp_add]
    nlinarith [Real.exp_pos (529 / 800)]
  have hinv : (1 : ℝ) / 4 ≤ Real.exp (-(529 / 400)) := by
    rw [Real.exp_neg]
    have hle := inv_anti₀ (Real.exp_pos (529 / 400)) hfull
    linarith
  have hmono : Real.exp (-(529 / 400)) ≤ Real.exp (-t ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma eight_div_ten_le_two_mul_exp_neg_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 43 / 50) :
    (8 : ℝ) / 10 ≤ 2 * Real.exp (-t ^ 2) := by
  have ht_sq : t ^ 2 ≤ 1849 / 2500 := by nlinarith
  have hfull : Real.exp (1849 / 2500) ≤ 5 / 2 := by
    have hb := exp_bound_four (by norm_num : (0 : ℝ) ≤ 1849 / 2500)
      (by norm_num : (1849 : ℝ) / 2500 ≤ 1)
    linarith
  have hinv : (2 : ℝ) / 5 ≤ Real.exp (-(1849 / 2500)) := by
    rw [Real.exp_neg]
    have hle := inv_anti₀ (Real.exp_pos (1849 / 2500)) hfull
    linarith
  have hmono : Real.exp (-(1849 / 2500)) ≤ Real.exp (-t ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sum_fin_ten (g : Fin 10 → ℝ) :
    ∑ ω : Fin 10, g ω =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma uniformFin10_measure_eq_ofReal (s : Set (Fin 10)) :
    (PMF.ofFintype (fun _ : Fin 10 ↦ ((10 : ℝ≥0∞)⁻¹))
      (by simp [Finset.sum_const, ENNReal.mul_inv_cancel])).toMeasure s =
      ENNReal.ofReal ((∑ ω : Fin 10, s.indicator (fun _ ↦ (1 : ℝ)) ω) / 10) := by
  classical
  let p : PMF (Fin 10) := PMF.ofFintype (fun _ : Fin 10 ↦ ((10 : ℝ≥0∞)⁻¹))
    (by simp [Finset.sum_const, ENNReal.mul_inv_cancel])
  change p.toMeasure s = _
  rw [PMF.toMeasure_apply_fintype p s]
  have hsum : (∑ ω : Fin 10, s.indicator p ω) =
      ENNReal.ofReal (∑ ω : Fin 10, s.indicator (fun _ ↦ (1 : ℝ)) ω) * (10 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ s <;> simp [p, hω]
  rw [hsum, div_eq_mul_inv, ENNReal.ofReal_mul
    (Finset.sum_nonneg fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 10)]
  norm_num

/-- **Counterexample to unadjusted multi-fold union bound in cross-validation consistency**:
on the uniform probability space `Ω = Fin 10` with `F = 2` folds, `M = 2` Gaussian kernel
candidates (`isoGaussianKernel 1` and `isoGaussianKernel 2` on `EuclideanSpace ℝ (Fin 1)`), `r = 1`
mode, `N_f = 1`, `c_const = 1`, and strict population margin `Δ = 1`:
1. Both candidate kernels satisfy `IsPDKernel` and `k c x x ≤ 1`;
2. `cStar = 0` is the unique population minimizer of `popRisk` with margin `Δ = 1`;
3. Every fold estimate `μHat f c j` satisfies the sub-Gaussian concentration bound
   `P {ω | t < |μHat f c j ω - μInf c j|} ≤ ENNReal.ofReal (2 * Real.exp (-1 * 1 * t ^ 2))`
   for all `t ≥ 0`;
4. Yet at `t = 1`, the empirical CV deviation probability
   `P {ω | 1 * 1 < |empRisk 1 ω - popRisk 1|}` and the empirical risk inversion probability
   `P {ω | empRisk 1 ω < empRisk 0 ω}` both equal `4 / 5`, strictly exceeding the unadjusted
   single-candidate bound `ENNReal.ofReal (2 * 1 * Real.exp (-1 * 1 * 1 ^ 2))` (whereas the
   `F`-adjusted union bound `ENNReal.ofReal (2 * 1 * 2 * Real.exp (-1 * 1 * 1 ^ 2))` holds). -/
theorem counterexample_cv_consistency_missing_F_factor :
    let p : PMF (Fin 10) := PMF.ofFintype (fun _ : Fin 10 ↦ ((10 : ℝ≥0∞)⁻¹))
      (by simp [Finset.sum_const, ENNReal.mul_inv_cancel])
    let P : MeasureTheory.Measure (Fin 10) := p.toMeasure
    let k : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun c ↦ if c = 0 then isoGaussianKernel 1 else isoGaussianKernel 2
    let μInf : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 2 else 1
    let popRisk : Fin 2 → ℝ := fun c ↦ -∑ j : Fin 1, μInf c j
    let μHat : Fin 2 → Fin 2 → Fin 1 → Fin 10 → ℝ := fun f c _ ω ↦
      if c = 0 then 2
      else 1 +
        if f = 0 then (if ω.val < 4 then (23 / 20 : ℝ) else if ω.val < 8 then (43 / 50 : ℝ) else 0)
        else (if ω.val < 4 then (43 / 50 : ℝ) else if ω.val < 8 then (23 / 20 : ℝ) else 0)
    let empRisk : Fin 2 → Fin 10 → ℝ :=
      fun c ω ↦ -((2 : ℝ)⁻¹) * ∑ f : Fin 2, ∑ j : Fin 1, μHat f c j ω
    MeasureTheory.IsProbabilityMeasure P ∧
      (∀ c : Fin 2, IsPDKernel (k c)) ∧
      (∀ c : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 1), k c x x ≤ 1) ∧
      popRisk 0 = -2 ∧
      popRisk 1 = -1 ∧
      (0 : ℝ) < 1 ∧
      (∀ c : Fin 2, c ≠ 0 → popRisk 0 + 1 ≤ popRisk c) ∧
      (∀ (f : Fin 2) (c : Fin 2) (j : Fin 1) {t : ℝ}, 0 ≤ t →
        P {ω : Fin 10 | t < |μHat f c j ω - μInf c j|} ≤
          ENNReal.ofReal (2 * Real.exp (-1 * (1 : ℝ) * t ^ 2))) ∧
      ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) <
        P {ω : Fin 10 | (1 : ℝ) * 1 < |empRisk 1 ω - popRisk 1|} ∧
      ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) <
        P {ω : Fin 10 | empRisk 1 ω < empRisk 0 ω} ∧
      P {ω : Fin 10 | (1 : ℝ) * 1 < |empRisk 1 ω - popRisk 1|} ≤
        ENNReal.ofReal (2 * (1 : ℝ) * 2 * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) := by
  intro p P k μInf popRisk μHat empRisk
  have hprob : MeasureTheory.IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure p
  have hk_pd : ∀ c : Fin 2, IsPDKernel (k c) := by
    intro c
    fin_cases c
    · exact isPDKernel_isoGaussianKernel 1
    · exact isPDKernel_isoGaussianKernel 2
  have hk_diag : ∀ c : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 1), k c x x ≤ 1 := by
    intro c x
    fin_cases c <;> simp [k]
  have hpop0 : popRisk 0 = -2 := by simp [popRisk, μInf]
  have hpop1 : popRisk 1 = -1 := by simp [popRisk, μInf]
  have hmargin : ∀ c : Fin 2, c ≠ 0 → popRisk 0 + 1 ≤ popRisk c := by
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    · simp [hpop0, hpop1]
      norm_num
  have hconc : ∀ (f : Fin 2) (c : Fin 2) (j : Fin 1) {t : ℝ}, 0 ≤ t →
      P {ω : Fin 10 | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (-1 * (1 : ℝ) * t ^ 2)) := by
    intro f c j t ht
    have hexp_simp : -1 * (1 : ℝ) * t ^ 2 = -t ^ 2 := by ring
    rw [hexp_simp]
    fin_cases c
    · dsimp
      have hempty : {ω : Fin 10 | t < |μHat f 0 j ω - μInf 0 j|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, μHat, μInf]
        norm_num
        exact ht
      rw [hempty, MeasureTheory.measure_empty]
      exact zero_le
    · dsimp
      by_cases ht_hi : 23 / 20 ≤ t
      · have hempty : {ω : Fin 10 | t < |μHat f 1 j ω - μInf 1 j|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, μHat, μInf]
          fin_cases f <;> fin_cases ω <;> norm_num <;> linarith
        rw [hempty, MeasureTheory.measure_empty]
        exact zero_le
      · push Not at ht_hi
        by_cases ht_mid : 43 / 50 ≤ t
        · let S_mid : Set (Fin 10) :=
            {ω : Fin 10 | if f = 0 then ω.val < 4 else (4 ≤ ω.val ∧ ω.val < 8)}
          have hsub : {ω : Fin 10 | t < |μHat f 1 j ω - μInf 1 j|} ⊆ S_mid := by
            intro ω hω
            simp only [Set.mem_ofPred_eq, μHat, μInf, S_mid] at hω ⊢
            fin_cases f <;> fin_cases ω <;> simp at hω ⊢ <;> linarith
          have hcard :
              (∑ ω : Fin 10, S_mid.indicator (fun _ ↦ (1 : ℝ)) ω) / 10 = 4 / 10 := by
            rw [sum_fin_ten]
            fin_cases f <;> simp [S_mid, Set.indicator] <;> norm_num
          calc P {ω : Fin 10 | t < |μHat f 1 j ω - μInf 1 j|}
              ≤ P S_mid := MeasureTheory.measure_mono hsub
            _ = ENNReal.ofReal (4 / 10) := by
                rw [uniformFin10_measure_eq_ofReal, hcard]
            _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2)) :=
                ENNReal.ofReal_le_ofReal (four_div_ten_le_two_mul_exp_neg_sq ht ht_hi)
        · push Not at ht_mid
          let S_lt8 : Set (Fin 10) := {ω : Fin 10 | ω.val < 8}
          have hsub : {ω : Fin 10 | t < |μHat f 1 j ω - μInf 1 j|} ⊆ S_lt8 := by
            intro ω hω
            simp only [Set.mem_ofPred_eq, μHat, μInf, S_lt8] at hω ⊢
            fin_cases f <;> fin_cases ω <;> simp at hω ⊢ <;> linarith
          have hcard :
              (∑ ω : Fin 10, S_lt8.indicator (fun _ ↦ (1 : ℝ)) ω) / 10 = 8 / 10 := by
            rw [sum_fin_ten]
            simp [S_lt8, Set.indicator]
            norm_num
          calc P {ω : Fin 10 | t < |μHat f 1 j ω - μInf 1 j|}
              ≤ P S_lt8 := MeasureTheory.measure_mono hsub
            _ = ENNReal.ofReal (8 / 10) := by
                rw [uniformFin10_measure_eq_ofReal, hcard]
            _ ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2)) :=
                ENNReal.ofReal_le_ofReal (eight_div_ten_le_two_mul_exp_neg_sq ht ht_mid)
  have hemp0 : ∀ ω : Fin 10, empRisk 0 ω = -2 := fun ω ↦ by
    simp [empRisk, μHat, Fin.sum_univ_two]
  have hemp1_lt8 : ∀ ω : Fin 10, ω.val < 8 → empRisk 1 ω = -(401 / 200) := by
    intro ω hω
    simp only [empRisk, μHat, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    fin_cases ω <;> simp at hω ⊢ <;> norm_num
  have hemp1_ge8 : ∀ ω : Fin 10, ¬ω.val < 8 → empRisk 1 ω = -1 := by
    intro ω hω
    simp only [empRisk, μHat, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    fin_cases ω <;> simp at hω ⊢ <;> norm_num
  have hset_dev : {ω : Fin 10 | (1 : ℝ) * 1 < |empRisk 1 ω - popRisk 1|} =
      {ω : Fin 10 | ω.val < 8} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hpop1]
    by_cases hω : ω.val < 8
    · rw [hemp1_lt8 ω hω]
      norm_num
      exact hω
    · rw [hemp1_ge8 ω hω]
      norm_num
      exact Nat.not_lt.mp hω
  have hset_sel : {ω : Fin 10 | empRisk 1 ω < empRisk 0 ω} = {ω : Fin 10 | ω.val < 8} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hemp0 ω]
    by_cases hω : ω.val < 8
    · rw [hemp1_lt8 ω hω]
      norm_num
      exact hω
    · rw [hemp1_ge8 ω hω]
      norm_num
      exact Nat.not_lt.mp hω
  have hmeas_lt8 : P {ω : Fin 10 | ω.val < 8} = ENNReal.ofReal (4 / 5) := by
    have hcard :
        (∑ ω : Fin 10, ({ω : Fin 10 | ω.val < 8} : Set (Fin 10)).indicator (fun _ ↦ (1 : ℝ)) ω) /
          10 = 4 / 5 := by
      rw [sum_fin_ten]
      simp [Set.indicator]
      norm_num
    rw [uniformFin10_measure_eq_ofReal, hcard]
  have hsimp_exp : -1 * (1 : ℝ) * (1 : ℝ) ^ 2 = -1 := by ring
  have hviol_dev :
      ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) <
        P {ω : Fin 10 | (1 : ℝ) * 1 < |empRisk 1 ω - popRisk 1|} := by
    rw [hset_dev, hmeas_lt8, hsimp_exp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4 / 5)).mpr
      (by simpa using two_mul_exp_neg_one_lt)
  have hviol_sel :
      ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) <
        P {ω : Fin 10 | empRisk 1 ω < empRisk 0 ω} := by
    rw [hset_sel, hmeas_lt8, hsimp_exp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4 / 5)).mpr
      (by simpa using two_mul_exp_neg_one_lt)
  have hF_holds :
      P {ω : Fin 10 | (1 : ℝ) * 1 < |empRisk 1 ω - popRisk 1|} ≤
        ENNReal.ofReal (2 * (1 : ℝ) * 2 * Real.exp (-1 * (1 : ℝ) * (1 : ℝ) ^ 2)) := by
    rw [hset_dev, hmeas_lt8, hsimp_exp]
    exact ENNReal.ofReal_le_ofReal (by linarith [four_div_five_le_four_mul_exp_neg_one])
  exact ⟨hprob, hk_pd, hk_diag, hpop0, hpop1, zero_lt_one, hmargin, hconc,
    hviol_dev, hviol_sel, hF_holds⟩

/-- **Counterexample to Rayleigh-quotient cross-validation equivalence without test-Rayleigh
concentration**: on the uniform probability space `Ω = Fin 2` with `F = 1` fold, `M = 2` Gaussian
kernel candidates (`isoGaussianKernel 1` and `isoGaussianKernel 2` on `EuclideanSpace ℝ (Fin 1)`),
`r = 1` mode, and `2 × 2` test-fold matrices `sigmaTest c` and `LTest c = 1`:
1. Both candidate kernels satisfy `IsPDKernel` and `k c x x ≤ 1`;
2. `cStar = 0` is the unique population minimizer of `popRisk` with margin `Δ = 1`;
3. For every fold sample size `N_f : ℕ`, the in-fold eigenvalue estimates `μHat 0 c 0 ω = μInf c 0`
   have zero error and satisfy the concentration bound for all `t ≥ 0`;
4. The test-fold operators satisfy `(sigmaTest c).PosSemidef`, `(LTest c).PosDef`, and admit
   `μInf c 0` as a genuine generalized pencil eigenvalue (`Matrix.IsPencilEigenpair`);
5. Yet evaluated at the training vectors `aTrain 0 c 0 = ![1, 0]`, the held-out Rayleigh CV score
   satisfies `rayleighCV 0 ω = 0` and `rayleighCV 1 ω = -1` for all `ω`, so `rayleighCV 0` stays
   at constant distance `2` from `popRisk 0 = -2` and the Rayleigh CV selector chooses the
   suboptimal candidate `1 ≠ 0` with probability `1` for every `N_f : ℕ` (strictly exceeding the
   consistency bound at `N_f = 16`). -/
theorem counterexample_rayleigh_cv_without_test_rayleigh_conc :
    let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ ((2 : ℝ≥0∞)⁻¹))
      (by simp [Finset.sum_const, ENNReal.mul_inv_cancel])
    let P : MeasureTheory.Measure (Fin 2) := p.toMeasure
    let k : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun c ↦ if c = 0 then isoGaussianKernel 1 else isoGaussianKernel 2
    let μInf : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 2 else 1
    let popRisk : Fin 2 → ℝ := fun c ↦ -∑ j : Fin 1, μInf c j
    let μHat : Fin 1 → Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ c j _ ↦ μInf c j
    let sigmaTest : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun c ↦ if c = 0 then Matrix.diagonal ![0, 2] else Matrix.diagonal ![1, 0]
    let LTest : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let aTrain : Fin 1 → Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ ![1, 0]
    let rayleighCV : Fin 2 → Fin 2 → ℝ := fun c _ ↦
      -((1 : ℝ)⁻¹) * ∑ f : Fin 1, ∑ j : Fin 1,
        (aTrain f c j ⬝ᵥ (sigmaTest c *ᵥ aTrain f c j)) /
          (aTrain f c j ⬝ᵥ (LTest c *ᵥ aTrain f c j))
    MeasureTheory.IsProbabilityMeasure P ∧
      (∀ c : Fin 2, IsPDKernel (k c)) ∧
      (∀ c : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 1), k c x x ≤ 1) ∧
      popRisk 0 = -2 ∧
      popRisk 1 = -1 ∧
      (0 : ℝ) < 1 ∧
      (∀ c : Fin 2, c ≠ 0 → popRisk 0 + 1 ≤ popRisk c) ∧
      (∀ (N_f : ℕ) (f : Fin 1) (c : Fin 2) (j : Fin 1) {t : ℝ}, 0 ≤ t →
        P {ω : Fin 2 | t < |μHat f c j ω - μInf c j|} ≤
          ENNReal.ofReal (2 * Real.exp (-1 * (N_f : ℝ) * t ^ 2))) ∧
      (∀ c : Fin 2, (sigmaTest c).PosSemidef ∧ (LTest c).PosDef) ∧
      Matrix.IsPencilEigenpair (sigmaTest 0) (LTest 0) (μInf 0 0) (![0, 1] : Fin 2 → ℝ) ∧
      Matrix.IsPencilEigenpair (sigmaTest 1) (LTest 1) (μInf 1 0) (![1, 0] : Fin 2 → ℝ) ∧
      (∀ c : Fin 2, aTrain 0 c 0 ≠ 0 ∧ 0 < aTrain 0 c 0 ⬝ᵥ (LTest c *ᵥ aTrain 0 c 0)) ∧
      (∀ ω : Fin 2, rayleighCV 0 ω = 0 ∧ rayleighCV 1 ω = -1) ∧
      (∀ ω : Fin 2, |rayleighCV 0 ω - popRisk 0| = 2) ∧
      (∀ ω : Fin 2, rayleighCV 1 ω < rayleighCV 0 ω) ∧
      P {ω : Fin 2 | rayleighCV 1 ω < rayleighCV 0 ω} = 1 ∧
      ENNReal.ofReal
          (2 * (2 : ℝ) * 1 * Real.exp (-1 * (16 : ℝ) * (1 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2))) <
        P {ω : Fin 2 | rayleighCV 1 ω < rayleighCV 0 ω} := by
  intro p P k μInf popRisk μHat sigmaTest LTest aTrain rayleighCV
  have hprob : MeasureTheory.IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure p
  have hk_pd : ∀ c : Fin 2, IsPDKernel (k c) := by
    intro c
    fin_cases c
    · exact isPDKernel_isoGaussianKernel 1
    · exact isPDKernel_isoGaussianKernel 2
  have hk_diag : ∀ c : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 1), k c x x ≤ 1 := by
    intro c x
    fin_cases c <;> simp [k]
  have hpop0 : popRisk 0 = -2 := by simp [popRisk, μInf]
  have hpop1 : popRisk 1 = -1 := by simp [popRisk, μInf]
  have hmargin : ∀ c : Fin 2, c ≠ 0 → popRisk 0 + 1 ≤ popRisk c := by
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    · simp [hpop0, hpop1]
      norm_num
  have hconc : ∀ (N_f : ℕ) (f : Fin 1) (c : Fin 2) (j : Fin 1) {t : ℝ}, 0 ≤ t →
      P {ω : Fin 2 | t < |μHat f c j ω - μInf c j|} ≤
        ENNReal.ofReal (2 * Real.exp (-1 * (N_f : ℝ) * t ^ 2)) := by
    intro N_f f c j t ht
    have hempty : {ω : Fin 2 | t < |μHat f c j ω - μInf c j|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, μHat, sub_self,
        abs_zero]
      exact ht
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le
  have hops : ∀ c : Fin 2, (sigmaTest c).PosSemidef ∧ (LTest c).PosDef := by
    intro c
    refine ⟨?_, Matrix.PosDef.one⟩
    fin_cases c
    · refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> simp
    · refine Matrix.PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> simp
  have heig0 : Matrix.IsPencilEigenpair (sigmaTest 0) (LTest 0) (μInf 0 0)
      (![0, 1] : Fin 2 → ℝ) := by
    rw [Matrix.isPencilEigenpair_iff]
    refine ⟨fun hzero ↦ ?_, ?_⟩
    · have h1 := congrFun hzero 1
      simp at h1
    · ext i
      fin_cases i <;> simp [sigmaTest, LTest, μInf, Matrix.mulVec_diagonal]
  have heig1 : Matrix.IsPencilEigenpair (sigmaTest 1) (LTest 1) (μInf 1 0)
      (![1, 0] : Fin 2 → ℝ) := by
    rw [Matrix.isPencilEigenpair_iff]
    refine ⟨fun hzero ↦ ?_, ?_⟩
    · have h0 := congrFun hzero 0
      simp at h0
    · ext i
      fin_cases i <;> simp [sigmaTest, LTest, μInf, Matrix.mulVec_diagonal]
  have htrain : ∀ c : Fin 2, aTrain 0 c 0 ≠ 0 ∧ 0 < aTrain 0 c 0 ⬝ᵥ (LTest c *ᵥ aTrain 0 c 0) := by
    intro c
    refine ⟨fun hzero ↦ ?_, ?_⟩
    · have h0 := congrFun hzero 0
      simp [aTrain] at h0
    · simp [aTrain, LTest, dotProduct, Fin.sum_univ_two]
  have hray_val : ∀ ω : Fin 2, rayleighCV 0 ω = 0 ∧ rayleighCV 1 ω = -1 := by
    intro ω
    constructor
    · simp [rayleighCV, aTrain, sigmaTest, LTest, dotProduct, Matrix.mulVec_diagonal,
        Fin.sum_univ_two]
    · simp [rayleighCV, aTrain, sigmaTest, LTest, dotProduct, Matrix.mulVec_diagonal,
        Fin.sum_univ_two]
  have hdist : ∀ ω : Fin 2, |rayleighCV 0 ω - popRisk 0| = 2 := by
    intro ω
    rw [(hray_val ω).1, hpop0]
    norm_num
  have hlt : ∀ ω : Fin 2, rayleighCV 1 ω < rayleighCV 0 ω := by
    intro ω
    rw [(hray_val ω).1, (hray_val ω).2]
    norm_num
  have hprob_one : P {ω : Fin 2 | rayleighCV 1 ω < rayleighCV 0 ω} = 1 := by
    have huniv : {ω : Fin 2 | rayleighCV 1 ω < rayleighCV 0 ω} = Set.univ := by
      ext ω
      simp [hlt ω]
    rw [huniv, MeasureTheory.measure_univ]
  have hviol_bound :
      ENNReal.ofReal
          (2 * (2 : ℝ) * 1 * Real.exp (-1 * (16 : ℝ) * (1 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2))) <
        P {ω : Fin 2 | rayleighCV 1 ω < rayleighCV 0 ω} := by
    rw [hprob_one]
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hexp_inv : Real.exp (-4) ≤ 1 / 5 := by
      rw [Real.exp_neg]
      have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 5) h4
      linarith
    have harg : -1 * (16 : ℝ) * (1 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2) = -4 := by norm_num
    rw [harg]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  exact ⟨hprob, hk_pd, hk_diag, hpop0, hpop1, zero_lt_one, hmargin, hconc, hops,
    heig0, heig1, htrain, hray_val, hdist, hlt, hprob_one, hviol_bound⟩

end Counterexamples

end KernelizedDiffusionMaps
