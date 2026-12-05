module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2605_24666.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral Whitening, Rayleigh Bounds, and Perturbation Estimates for EDMD

Foundational spectral, realification, and perturbation estimates for Extended Dynamic Mode
Decomposition (EDMD) concentration under standard Lean axioms:

1. **Operator norms, constants, and Rayleigh bounds**: `linftyOpNorm`, `l2OpNorm`, `dictLp`,
   `popGramMinEig`, `edmdConcConst`, `popGramMinEig_pos`, `popGramMinEig_eq_inf_abs`,
   `popGramMinEig_le_sq_of_bound`, and `popGramMinEig_le_l2OpNorm`.
2. **Spectral whitening, realification, and deterministic perturbation**: `gramInvSqrt`,
   `outerSelf`, `outerProd`, `edmd_error_of_whitened_bounds`, and Matrix Bernstein / Bochner
   integral helpers.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Appendix
  `\label{sec:proofs-finite}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2605_24666

/-! ### 1. Matrix Operator Norms, Constants, and Rayleigh Bounds -/

section LinftyNormDef

open scoped Matrix.Norms.Operator

/-- The `L^∞` operator norm `‖A‖_∞` of a matrix `A : Matrix m n 𝕜`. -/
noncomputable def linftyOpNorm {m n 𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) : ℝ := ‖A‖

/-- Definitional formula for `linftyOpNorm`. -/
lemma linftyOpNorm_def {m n 𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    linftyOpNorm A =
      ((Finset.univ : Finset m).sup fun i : m ↦ ∑ j : n, ‖A i j‖₊ : ℝ≥0) :=
  Matrix.linfty_opNorm_def A

/-- Compatibility of `linftyOpNorm` with `‖A‖` under `open scoped Matrix.Norms.Operator`. -/
lemma linftyOpNorm_eq_norm {m n 𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] (A : Matrix m n 𝕜) : linftyOpNorm A = ‖A‖ := rfl

private lemma linftyOpNorm_le_of_rowSumAbs_le {m n 𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype m] [Fintype n] {A : Matrix m n 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ i : m, rowSumAbs A i ≤ r) : linftyOpNorm A ≤ r := by
  calc
    linftyOpNorm A
        = ((Finset.univ.sup fun a : m ↦ ∑ b : n, ‖A a b‖₊ : ℝ≥0) : ℝ) :=
      linftyOpNorm_def A
    _ ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ ?_)
      have ha : ((∑ b : n, ‖A a b‖₊ : ℝ≥0) : ℝ) ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ) := by
        simpa [coe_nnNorm, rowSumAbs_def] using hrow a
      exact NNReal.coe_le_coe.mp ha
    _ = r := rfl

end LinftyNormDef

section L2NormDef

open scoped Matrix.Norms.L2Operator

/-- The Euclidean (`L²`) operator norm `‖A‖_2` of a matrix `A : Matrix m n 𝕜`. -/
noncomputable def l2OpNorm {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) : ℝ := ‖A‖

/-- Definitional formula for `l2OpNorm`. -/
lemma l2OpNorm_def {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    l2OpNorm A =
      ‖(Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A‖ :=
  Matrix.l2_opNorm_def A

/-- Compatibility of `l2OpNorm` with `‖A‖` under `open scoped Matrix.Norms.L2Operator`. -/
lemma l2OpNorm_eq_norm {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) : l2OpNorm A = ‖A‖ := rfl

end L2NormDef

section ConstantsAndRayleigh

/-- Canonical `L²(μ)` embedding of a measurable, uniformly bounded dictionary `ψ`. -/
noncomputable def dictLp {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {Ntilde : ℕ} (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) : Fin Ntilde → Lp ℂ 2 μ :=
  fun i ↦ (MemLp.of_bound (p := 2) (μ := μ) (hψ_meas i).aestronglyMeasurable D
    (Eventually.of_forall (hψ_bdd i))).toLp (ψ i)

/-- Almost-everywhere evaluation of `dictLp`. -/
lemma dictLp_coeFn {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {Ntilde : ℕ} (ψ : Fin Ntilde → M → ℂ) (hψ_meas : ∀ i, Measurable (ψ i))
    {D : ℝ} (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (i : Fin Ntilde) :
    ⇑(dictLp μ ψ hψ_meas hψ_bdd i) =ᵐ[μ] ψ i :=
  (MemLp.of_bound (p := 2) (μ := μ) (hψ_meas i).aestronglyMeasurable D
    (Eventually.of_forall (hψ_bdd i))).coeFn_toLp

/-- `L²(μ)` norm bound for embedded dictionary observables. -/
lemma norm_dictLp_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] {Ntilde : ℕ} (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 ≤ D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (i : Fin Ntilde) :
    ‖dictLp μ ψ hψ_meas hψ_bdd i‖ ≤ D := by
  have hmem : MemLp (ψ i) 2 μ :=
    MemLp.of_bound (p := 2) (μ := μ) (hψ_meas i).aestronglyMeasurable D
      (Eventually.of_forall (hψ_bdd i))
  change ‖hmem.toLp (ψ i)‖ ≤ D
  rw [Lp.norm_toLp (ψ i) hmem]
  have h1 : eLpNorm (ψ i) 2 μ ≤ (μ Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal D :=
    eLpNorm_le_of_ae_bound (hψ_meas i).aestronglyMeasurable (Eventually.of_forall (hψ_bdd i))
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
  exact ENNReal.toReal_le_of_le_ofReal hD h1

/-- `L²(μ)` norm bound for Koopman images of embedded dictionary observables. -/
lemma norm_koopmanOp_dictLp_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hmap : μ.map F ≤ C • μ) {Ntilde : ℕ} (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 ≤ D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (i : Fin Ntilde) :
    ‖koopmanOp F hF hC hmap (dictLp μ ψ hψ_meas hψ_bdd i)‖ ≤ D := by
  have hmem : MemLp (ψ i) 2 μ :=
    MemLp.of_bound (p := 2) (μ := μ) (hψ_meas i).aestronglyMeasurable D
      (Eventually.of_forall (hψ_bdd i))
  have hcomp := memLp_comp_of_map_le_smul hF hC hmap hmem
  change ‖koopmanOp F hF hC hmap (hmem.toLp (ψ i))‖ ≤ D
  rw [← toLp_comp_eq_koopmanOp hF hC hmap hmem, Lp.norm_toLp (ψ i ∘ F) hcomp]
  have h1 :
      eLpNorm (ψ i ∘ F) 2 μ ≤ (μ Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal D :=
    eLpNorm_le_of_ae_bound hcomp.aestronglyMeasurable (Eventually.of_forall (hψF_bdd i))
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
  exact ENNReal.toReal_le_of_le_ofReal hD h1

/-- Minimum eigenvalue `λ_min` of the Hermitian population Gram matrix `popGramMatrix μ ψL2`
for `0 < Ntilde`. -/
noncomputable def popGramMinEig {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
    (isHermitian_popGramMatrix μ ψL2).eigenvalues

/-- Definitional unfolding of `popGramMinEig`. -/
lemma popGramMinEig_def {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde) :
    popGramMinEig μ ψL2 hNtilde =
      Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
        (isHermitian_popGramMatrix μ ψL2).eigenvalues := rfl

/-- Finite-sample EDMD concentration constant
`C_EDMD = (4 * Ntilde^(3/2) * D^2 / λ_min) * (1 + gNorm / λ_min)`. -/
noncomputable def edmdConcConst (Ntilde : ℕ) (D lamMin gNorm : ℝ) : ℝ :=
  (4 * Ntilde * Real.sqrt Ntilde * D ^ 2 / lamMin) * (1 + gNorm / lamMin)

/-- Definitional unfolding of `edmdConcConst`. -/
lemma edmdConcConst_def (Ntilde : ℕ) (D lamMin gNorm : ℝ) :
    edmdConcConst Ntilde D lamMin gNorm =
      (4 * Ntilde * Real.sqrt Ntilde * D ^ 2 / lamMin) * (1 + gNorm / lamMin) := rfl

/-- Power-exponent form `Ntilde ^ (3 / 2 : ℝ)` of `edmdConcConst`. -/
@[simp]
lemma edmdConcConst_eq_rpow (Ntilde : ℕ) (D lamMin gNorm : ℝ) :
    edmdConcConst Ntilde D lamMin gNorm =
      (4 * (Ntilde : ℝ) ^ (3 / 2 : ℝ) * D ^ 2 / lamMin) * (1 + gNorm / lamMin) := by
  rw [edmdConcConst_def, mul_assoc (4 : ℝ) (Ntilde : ℝ) (Real.sqrt Ntilde), Real.sqrt_eq_rpow,
    ← Real.rpow_one_add' (Nat.cast_nonneg Ntilde) (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
  norm_num

/-- Nonnegativity of `edmdConcConst`. -/
lemma edmdConcConst_nonneg {Ntilde : ℕ} {D lamMin gNorm : ℝ}
    (hlam : 0 < lamMin) (hg : 0 ≤ gNorm) :
    0 ≤ edmdConcConst Ntilde D lamMin gNorm := by
  rw [edmdConcConst_def]
  positivity

/-- Strict positivity of `edmdConcConst` for `0 < Ntilde` and `0 < D`. -/
lemma edmdConcConst_pos {Ntilde : ℕ} (hN : 0 < Ntilde) {D lamMin gNorm : ℝ} (hD : 0 < D)
    (hlam : 0 < lamMin) (hg : 0 ≤ gNorm) :
    0 < edmdConcConst Ntilde D lamMin gNorm := by
  rw [edmdConcConst_def]
  have h1G : 0 < 1 + gNorm / lamMin := by positivity
  exact mul_pos (div_pos (by positivity) hlam) h1G

/-- Comparison between `√Ntilde * 8 * κ * t` and `edmdConcConst * t`. -/
lemma sqrt_mul_eight_mul_le_edmdConcConst {Ntilde : ℕ} {D lamMin gNorm t : ℝ}
    (hlam : 0 < lamMin) (hle : lamMin ≤ gNorm) (ht : 0 ≤ t) :
    Real.sqrt Ntilde * (8 * (Ntilde * D ^ 2 / lamMin) * t) ≤
      edmdConcConst Ntilde D lamMin gNorm * t := by
  rw [edmdConcConst_def]
  have hG_ge : 2 ≤ 1 + gNorm / lamMin := by
    have hdiv : 1 ≤ gNorm / lamMin := (one_le_div hlam).mpr hle
    linarith
  calc
    Real.sqrt Ntilde * (8 * (Ntilde * D ^ 2 / lamMin) * t)
        = (4 * Ntilde * Real.sqrt Ntilde * D ^ 2 / lamMin) * 2 * t := by ring
    _ ≤ (4 * Ntilde * Real.sqrt Ntilde * D ^ 2 / lamMin) * (1 + gNorm / lamMin) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_ge (by positivity)) ht

/-- Positivity of `popGramMinEig` when `ψL2` is `ℂ`-linearly independent. -/
theorem popGramMinEig_pos {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde)
    (hlin : LinearIndependent ℂ ψL2) :
    0 < popGramMinEig μ ψL2 hNtilde := by
  rw [popGramMinEig_def, Finset.lt_inf'_iff ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩]
  intro i _
  exact (posDef_popGramMatrix μ ψL2 hlin).eigenvalues_pos i

/-- Under linear independence, `popGramMinEig` equals the minimum of the eigenvalue moduli. -/
theorem popGramMinEig_eq_inf_abs {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde)
    (hlin : LinearIndependent ℂ ψL2) :
    popGramMinEig μ ψL2 hNtilde =
      Finset.univ.inf' ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩
        (fun i ↦ |(isHermitian_popGramMatrix μ ψL2).eigenvalues i|) := by
  rw [popGramMinEig_def]
  refine Finset.inf'_congr (H := ⟨⟨0, hNtilde⟩, Finset.mem_univ _⟩) rfl fun i _ ↦ ?_
  exact (abs_of_pos ((posDef_popGramMatrix μ ψL2 hlin).eigenvalues_pos i)).symm

private lemma sum_norm_sq_eq_re_star_dotProduct {n : Type*} [Fintype n] (v : n → ℂ) :
    ∑ i : n, ‖v i‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [dotProduct]
  simp_rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [Complex.re_sum]
  norm_cast

private lemma sum_norm_sq_mulVec_of_isometry {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) :
    ∑ i : n, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_star_dotProduct, sum_norm_sq_eq_re_star_dotProduct,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma popGramMinEig_mul_norm_sq_le {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde) (x : Fin Ntilde → ℂ) :
    popGramMinEig μ ψL2 hNtilde * ∑ i : Fin Ntilde, ‖x i‖ ^ 2 ≤
      (star x ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ x)).re := by
  let hG := isHermitian_popGramMatrix μ ψL2
  let U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ := hG.eigenvectorUnitary
  let y : Fin Ntilde → ℂ := Uᴴ *ᵥ x
  have hU_iso : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hy_norm : ∑ i : Fin Ntilde, ‖y i‖ ^ 2 = ∑ i : Fin Ntilde, ‖x i‖ ^ 2 :=
    sum_norm_sq_mulVec_of_isometry hU_iso x
  have hspec_mat : popGramMatrix μ ψL2 =
      U * (Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) * Uᴴ) := by
    rw [← Matrix.mul_assoc]
    exact hG.spectral_theorem
  have hspec : star x ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ x) =
      ∑ i : Fin Ntilde, (hG.eigenvalues i : ℂ) * (star y i * y i) := by
    conv_lhs => rw [hspec_mat]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose U (star x)]
    have hU : Uᵀ *ᵥ star x = star y := by
      ext i
      simp [y, Matrix.mulVec, dotProduct, mul_comm]
    rw [hU, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hre : (star x ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ x)).re =
      ∑ i : Fin Ntilde, hG.eigenvalues i * ‖y i‖ ^ 2 := by
    rw [hspec, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre, ← hy_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper bound `popGramMinEig ≤ D ^ 2` when each observable has `L²(μ)` norm at most `D`. -/
theorem popGramMinEig_le_sq_of_bound {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ)
    (hNtilde : 0 < Ntilde) {D : ℝ} (hψ_bdd : ∀ i, ‖ψL2 i‖ ≤ D) :
    popGramMinEig μ ψL2 hNtilde ≤ D ^ 2 := by
  let i0 : Fin Ntilde := ⟨0, hNtilde⟩
  let e0 : Fin Ntilde → ℂ := Pi.single i0 1
  have he0_norm : ∑ i : Fin Ntilde, ‖e0 i‖ ^ 2 = 1 := by
    simp [e0, Pi.single_apply, apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]
  have he0_gram : (star e0 ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ e0)).re = ‖ψL2 i0‖ ^ 2 := by
    have hc : star e0 ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ e0) = (‖ψL2 i0‖ ^ 2 : ℝ) := by
      simp [e0, Matrix.mulVec_single, inner_self_eq_norm_sq_to_K]
    exact congrArg Complex.re hc
  have hray := popGramMinEig_mul_norm_sq_le μ ψL2 hNtilde e0
  rw [he0_norm, mul_one, he0_gram] at hray
  exact hray.trans (pow_le_pow_left₀ (norm_nonneg _) (hψ_bdd i0) 2)

/-- Upper bound `popGramMinEig ≤ l2OpNorm (popGramMatrix μ ψL2)`. -/
theorem popGramMinEig_le_l2OpNorm {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (hNtilde : 0 < Ntilde) :
    popGramMinEig μ ψL2 hNtilde ≤ l2OpNorm (popGramMatrix μ ψL2) := by
  let hG := isHermitian_popGramMatrix μ ψL2
  let i0 : Fin Ntilde := ⟨0, hNtilde⟩
  calc
    popGramMinEig μ ψL2 hNtilde
        ≤ hG.eigenvalues i0 := Finset.inf'_le _ (Finset.mem_univ i0)
    _ ≤ |hG.eigenvalues i0| := le_abs_self _
    _ = ‖hG.eigenvalues i0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖hG.eigenvalues‖ := norm_le_pi_norm hG.eigenvalues i0
    _ = l2OpNorm (popGramMatrix μ ψL2) := by
        rw [l2OpNorm_eq_norm, ← hG.l2_opNorm_eq_norm_eigenvalues]

end ConstantsAndRayleigh

/-! ### 2. Spectral Whitening, Realification Bridges, and Finite-Sample EDMD Concentration -/

section Concentration

open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma l2_opNorm_conj_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, |d i| ≤ c) :
    ‖(U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  let v : n → ℂ :=
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *ᵥ x.ofLp
  change ‖WithLp.toLp 2 v‖ ≤ c * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  have hof : (WithLp.toLp 2 v).ofLp = v := rfl
  rw [PiLp.norm_sq_eq_of_L2, hof, mul_pow, PiLp.norm_sq_eq_of_L2]
  simp only [v, ← Matrix.mulVec_mulVec]
  rw [sum_norm_sq_mulVec_of_isometry (Unitary.coe_star_mul_self U)]
  simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hUh : ((U : Matrix n n ℂ)ᴴ)ᴴ * (U : Matrix n n ℂ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self U
  rw [Finset.mul_sum]
  calc
    ∑ i : n, |d i| ^ 2 * ‖((U : Matrix n n ℂ)ᴴ *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ i : n, c ^ 2 * ‖((U : Matrix n n ℂ)ᴴ *ᵥ x.ofLp) i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
    _ = ∑ i : n, c ^ 2 * ‖x.ofLp i‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, sum_norm_sq_mulVec_of_isometry hUh x.ofLp]

/-- Inverse square root `G^{-1/2}` of a Hermitian matrix `G`, defined spectrally. -/
noncomputable def gramInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) : Matrix n n ℂ :=
  (hG.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i ↦ (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ

private noncomputable def gramSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) : Matrix n n ℂ :=
  (hG.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hG.eigenvalues i) : ℂ)) *
    (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ

private lemma conj_diagonal_mul_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (a b : n → ℂ) :
    ((U : Matrix n n ℂ) * Matrix.diagonal a * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal b * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ a i * b i) *
        (U : Matrix n n ℂ)ᴴ := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  calc
    ((U : Matrix n n ℂ) * Matrix.diagonal a * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * Matrix.diagonal b * (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * Matrix.diagonal a *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal b * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (Matrix.diagonal a * Matrix.diagonal b) *
          (U : Matrix n n ℂ)ᴴ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ a i * b i) *
          (U : Matrix n n ℂ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma isHermitian_conj_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ).IsHermitian := by
  change ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
    (U : Matrix n n ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- `gramInvSqrt hG` is Hermitian. -/
lemma isHermitian_gramInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) : (gramInvSqrt hG).IsHermitian :=
  isHermitian_conj_diagonal_real hG.eigenvectorUnitary _

private lemma isHermitian_gramSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) : (gramSqrt hG).IsHermitian :=
  isHermitian_conj_diagonal_real hG.eigenvectorUnitary _

private lemma gramSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (hpos : ∀ i, 0 < hG.eigenvalues i) :
    gramSqrt hG * gramSqrt hG = G := by
  rw [gramSqrt, conj_diagonal_mul_conj_diagonal]
  have hdiag : (fun i : n ↦ (Real.sqrt (hG.eigenvalues i) : ℂ) *
      (Real.sqrt (hG.eigenvalues i) : ℂ)) =
      RCLike.ofReal ∘ hG.eigenvalues := by
    ext i
    change ((Real.sqrt (hG.eigenvalues i) : ℝ) : ℂ) * (Real.sqrt (hG.eigenvalues i) : ℝ) =
      ((hG.eigenvalues i : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos i).le]
  rw [hdiag]
  exact hG.spectral_theorem.symm

private lemma gramInvSqrt_mul_gramSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (hpos : ∀ i, 0 < hG.eigenvalues i) :
    gramInvSqrt hG * gramSqrt hG = 1 := by
  rw [gramInvSqrt, gramSqrt, conj_diagonal_mul_conj_diagonal]
  have hdiag : (fun i : n ↦ (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ) *
      (Real.sqrt (hG.eigenvalues i) : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos i)),
      Complex.ofReal_one]
  rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hG.eigenvectorUnitary

private lemma gramSqrt_mul_gramInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (hpos : ∀ i, 0 < hG.eigenvalues i) :
    gramSqrt hG * gramInvSqrt hG = 1 := by
  rw [gramSqrt, gramInvSqrt, conj_diagonal_mul_conj_diagonal]
  have hdiag : (fun i : n ↦ (Real.sqrt (hG.eigenvalues i) : ℂ) *
      (((Real.sqrt (hG.eigenvalues i))⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext i
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hpos i)),
      Complex.ofReal_one]
  rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hG.eigenvectorUnitary

/-- Whitening identity `G^{-1/2} G G^{-1/2} = I` for positive-definite `G`. -/
lemma gramInvSqrt_mul_gram_mul_gramInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (hpos : ∀ i, 0 < hG.eigenvalues i) :
    gramInvSqrt hG * G * gramInvSqrt hG = 1 := by
  calc
    gramInvSqrt hG * G * gramInvSqrt hG
        = gramInvSqrt hG * (gramSqrt hG * gramSqrt hG) * gramInvSqrt hG := by
          rw [gramSqrt_mul_self hG hpos]
    _ = (gramInvSqrt hG * gramSqrt hG) * (gramSqrt hG * gramInvSqrt hG) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [gramInvSqrt_mul_gramSqrt hG hpos, gramSqrt_mul_gramInvSqrt hG hpos]
    _ = 1 := Matrix.one_mul 1

private lemma gramInvSqrt_mul_self_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) (hpos : ∀ i, 0 < hG.eigenvalues i) :
    gramInvSqrt hG * gramInvSqrt hG = G⁻¹ := by
  have hright : G * (gramInvSqrt hG * gramInvSqrt hG) = 1 := by
    calc
      G * (gramInvSqrt hG * gramInvSqrt hG)
          = (gramSqrt hG * gramSqrt hG) * (gramInvSqrt hG * gramInvSqrt hG) := by
            rw [gramSqrt_mul_self hG hpos]
      _ = gramSqrt hG * ((gramSqrt hG * gramInvSqrt hG) * gramInvSqrt hG) := by
            simp only [Matrix.mul_assoc]
      _ = gramSqrt hG * (1 * gramInvSqrt hG) := by
            rw [gramSqrt_mul_gramInvSqrt hG hpos]
      _ = gramSqrt hG * gramInvSqrt hG := by rw [Matrix.one_mul]
      _ = 1 := gramSqrt_mul_gramInvSqrt hG hpos
  exact (Matrix.inv_eq_right_inv hright).symm

/-- Spectral norm bound `‖G^{-1/2}‖_2 ≤ λ_min^{-1/2}`. -/
lemma l2_opNorm_gramInvSqrt_le {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) {lamMin : ℝ} (hlam : 0 < lamMin)
    (hle : ∀ i, lamMin ≤ hG.eigenvalues i) :
    ‖gramInvSqrt hG‖ ≤ (Real.sqrt lamMin)⁻¹ := by
  refine l2_opNorm_conj_diagonal_le hG.eigenvectorUnitary _ (by positivity) fun i ↦ ?_
  have hpos : 0 < Real.sqrt (hG.eigenvalues i) := Real.sqrt_pos.mpr (hlam.trans_le (hle i))
  rw [abs_of_pos (inv_pos.mpr hpos)]
  exact inv_anti₀ (Real.sqrt_pos.mpr hlam) (Real.sqrt_le_sqrt (hle i))

/-- Euclidean norm-squared bound `‖G^{-1/2} v‖_2^2 ≤ λ_min^{-1} ‖v‖_2^2`. -/
lemma sum_norm_sq_gramInvSqrt_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.IsHermitian) {lamMin : ℝ} (hlam : 0 < lamMin)
    (hle : ∀ i, lamMin ≤ hG.eigenvalues i) (v : n → ℂ) :
    ∑ i : n, ‖(gramInvSqrt hG *ᵥ v) i‖ ^ 2 ≤ lamMin⁻¹ * ∑ i : n, ‖v i‖ ^ 2 := by
  let U : Matrix n n ℂ := hG.eigenvectorUnitary
  let w : n → ℂ := Uᴴ *ᵥ v
  have hUh : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hw_norm : ∑ i : n, ‖w i‖ ^ 2 = ∑ i : n, ‖v i‖ ^ 2 :=
    sum_norm_sq_mulVec_of_isometry hUh v
  have hmul : gramInvSqrt hG *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun j ↦ (((Real.sqrt (hG.eigenvalues j))⁻¹ : ℝ) : ℂ)) *ᵥ w) := by
    simp only [gramInvSqrt, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, w, U]
  rw [hmul, sum_norm_sq_mulVec_of_isometry (Unitary.coe_star_mul_self hG.eigenvectorUnitary)]
  simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  rw [← hw_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : |(Real.sqrt (hG.eigenvalues i))⁻¹| ^ 2 = (hG.eigenvalues i)⁻¹ := by
    rw [sq_abs, inv_pow, Real.sq_sqrt (hlam.trans_le (hle i)).le]
  rw [hsq]
  exact inv_anti₀ hlam (hle i)

private lemma star_dotProduct_gram_mulVec {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (x y : Fin Ntilde → ℂ) :
    star x ⬝ᵥ (popGramMatrix μ ψL2 *ᵥ y) =
      ⟪∑ i : Fin Ntilde, x i • ψL2 i, ∑ j : Fin Ntilde, y j • ψL2 j⟫_ℂ := by
  rw [sum_inner]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, popGramMatrix_apply, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma star_dotProduct_cross_mulVec {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ) (K_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (x y : Fin Ntilde → ℂ) :
    star x ⬝ᵥ (popCrossMatrix ψL2 K_op *ᵥ y) =
      ⟪∑ i : Fin Ntilde, x i • ψL2 i, ∑ j : Fin Ntilde, y j • K_op (ψL2 j)⟫_ℂ := by
  rw [sum_inner]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, popCrossMatrix_apply, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sum_norm_le_sqrt_card_mul_norm {n : Type*} [Fintype n]
    (v : EuclideanSpace ℂ n) :
    ∑ j : n, ‖v.ofLp j‖ ≤ Real.sqrt (Fintype.card n) * ‖v‖ := by
  have hcs : (∑ j : n, (1 : ℝ) * ‖v.ofLp j‖) ^ 2 ≤
      (∑ _j : n, (1 : ℝ) ^ 2) * ∑ j : n, ‖v.ofLp j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖v.ofLp j‖)
  have hnorm2 : ∑ j : n, ‖v.ofLp j‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hnorm2] at hcs
  rw [← Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n)), ← mul_pow] at hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp hcs

/-- Spectral norm bound `‖G^{-1/2} A‖_2 ≤ √Ntilde * D` for the whitened cross-covariance. -/
lemma l2_opNorm_gramInvSqrt_mul_popCrossMatrix_le {M : Type*} [MeasurableSpace M]
    (μ : Measure M) {Ntilde : ℕ} (ψL2 : Fin Ntilde → Lp ℂ 2 μ)
    (hlin : LinearIndependent ℂ ψL2) (K_op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {D : ℝ} (hD : 0 ≤ D) (hKψ : ∀ j, ‖K_op (ψL2 j)‖ ≤ D) :
    ‖gramInvSqrt (isHermitian_popGramMatrix μ ψL2) * popCrossMatrix ψL2 K_op‖ ≤
      Real.sqrt Ntilde * D := by
  let G := popGramMatrix μ ψL2
  let hG := isHermitian_popGramMatrix μ ψL2
  let A := popCrossMatrix ψL2 K_op
  have hpos : ∀ i, 0 < hG.eigenvalues i := (posDef_popGramMatrix μ ψL2 hlin).eigenvalues_pos
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let y : Fin Ntilde → ℂ := (gramInvSqrt hG * A) *ᵥ v.ofLp
  let z : Fin Ntilde → ℂ := gramInvSqrt hG *ᵥ y
  change ‖WithLp.toLp 2 y‖ ≤ Real.sqrt Ntilde * D * ‖v‖
  have hGz : G *ᵥ z = A *ᵥ v.ofLp := by
    calc
      G *ᵥ z = G *ᵥ (gramInvSqrt hG *ᵥ ((gramInvSqrt hG * A) *ᵥ v.ofLp)) := rfl
      _ = (G * (gramInvSqrt hG * gramInvSqrt hG) * A) *ᵥ v.ofLp := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (G * G⁻¹ * A) *ᵥ v.ofLp := by rw [gramInvSqrt_mul_self_eq_inv hG hpos]
      _ = (1 * A) *ᵥ v.ofLp := by
            rw [Matrix.mul_nonsing_inv G
              ((Matrix.isUnit_iff_isUnit_det G).mp (posDef_popGramMatrix μ ψL2 hlin).isUnit)]
      _ = A *ᵥ v.ofLp := by rw [Matrix.one_mul]
  have hy_eq : y = gramSqrt hG *ᵥ z := by
    simp only [z, Matrix.mulVec_mulVec, gramSqrt_mul_gramInvSqrt hG hpos, Matrix.one_mulVec]
  have hy_norm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = (star z ⬝ᵥ (G *ᵥ z)).re := by
    have hof : (WithLp.toLp 2 y).ofLp = y := rfl
    rw [PiLp.norm_sq_eq_of_L2, hof]
    rw [sum_norm_sq_eq_re_star_dotProduct, hy_eq, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      (isHermitian_gramSqrt hG).eq, gramSqrt_mul_self hG hpos]
  have hL2_norm_sq : ‖∑ i : Fin Ntilde, z i • ψL2 i‖ ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
    have hc : (‖∑ i : Fin Ntilde, z i • ψL2 i‖ ^ 2 : ℝ) =
        (star z ⬝ᵥ (G *ᵥ z)).re := by
      rw [star_dotProduct_gram_mulVec, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact hc.trans hy_norm_sq.symm
  have hL2_norm : ‖∑ i : Fin Ntilde, z i • ψL2 i‖ = ‖WithLp.toLp 2 y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hL2_norm_sq
  have hcs_inner : ‖∑ i : Fin Ntilde, z i • ψL2 i‖ ^ 2 ≤
      ‖∑ i : Fin Ntilde, z i • ψL2 i‖ * ‖∑ j : Fin Ntilde, v.ofLp j • K_op (ψL2 j)‖ := by
    calc
      ‖∑ i : Fin Ntilde, z i • ψL2 i‖ ^ 2
          = (star z ⬝ᵥ (G *ᵥ z)).re := by rw [hL2_norm_sq, hy_norm_sq]
      _ = (star z ⬝ᵥ (A *ᵥ v.ofLp)).re := by rw [hGz]
      _ ≤ ‖star z ⬝ᵥ (A *ᵥ v.ofLp)‖ := Complex.re_le_norm _
      _ = ‖⟪∑ i : Fin Ntilde, z i • ψL2 i, ∑ j : Fin Ntilde, v.ofLp j • K_op (ψL2 j)⟫_ℂ‖ := by
            rw [star_dotProduct_cross_mulVec]
      _ ≤ ‖∑ i : Fin Ntilde, z i • ψL2 i‖ * ‖∑ j : Fin Ntilde, v.ofLp j • K_op (ψL2 j)‖ :=
            norm_inner_le_norm _ _
  have hy_le_sum : ‖WithLp.toLp 2 y‖ ≤ ‖∑ j : Fin Ntilde, v.ofLp j • K_op (ψL2 j)‖ := by
    rw [← hL2_norm]
    by_cases h0 : ‖∑ i : Fin Ntilde, z i • ψL2 i‖ = 0
    · rw [h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs_inner)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  calc
    ‖WithLp.toLp 2 y‖
        ≤ ‖∑ j : Fin Ntilde, v.ofLp j • K_op (ψL2 j)‖ := hy_le_sum
    _ ≤ ∑ j : Fin Ntilde, ‖v.ofLp j • K_op (ψL2 j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin Ntilde, ‖v.ofLp j‖ * ‖K_op (ψL2 j)‖ := by simp_rw [norm_smul]
    _ ≤ ∑ j : Fin Ntilde, ‖v.ofLp j‖ * D :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hKψ j) (norm_nonneg _)
    _ = (∑ j : Fin Ntilde, ‖v.ofLp j‖) * D := by rw [← Finset.sum_mul]
    _ ≤ (Real.sqrt Ntilde * ‖v‖) * D := by
        simpa only [Fintype.card_fin] using
          mul_le_mul_of_nonneg_right (sum_norm_le_sqrt_card_mul_norm v) hD
    _ = Real.sqrt Ntilde * D * ‖v‖ := by ring

private noncomputable def realifyVec {n : Type*} : (n → ℂ) ≃ₗ[ℝ] (n ⊕ n → ℝ) where
  toFun v := Sum.elim (fun i ↦ RCLike.re (v i)) (fun i ↦ RCLike.im (v i))
  invFun w := fun i ↦ ⟨w (Sum.inl i), w (Sum.inr i)⟩
  left_inv v := by ext i; rfl
  right_inv w := by ext i; rcases i with i | i <;> rfl
  map_add' u v := by ext i; rcases i with i | i <;> simp
  map_smul' c v := by ext i; rcases i with i | i <;> simp

@[simp]
private lemma realifyVec_inl {n : Type*} (v : n → ℂ) (i : n) :
    realifyVec v (Sum.inl i) = (v i).re := rfl

@[simp]
private lemma realifyVec_inr {n : Type*} (v : n → ℂ) (i : n) :
    realifyVec v (Sum.inr i) = (v i).im := rfl

private lemma realify_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    A.realify *ᵥ realifyVec v = realifyVec (A *ᵥ v) := by
  ext i
  rcases i with i | i
  · simp only [realifyVec_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr, RCLike.re_to_complex,
      RCLike.im_to_complex, realifyVec_inr, neg_mul, Complex.re_sum, Complex.mul_re,
      sub_eq_add_neg]
    rw [← Finset.sum_add_distrib]
  · simp only [realifyVec_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
      RCLike.im_to_complex, realifyVec_inl, Complex.im_sum, Complex.mul_im,
      Finset.sum_add_distrib]
    ring

private lemma norm_toLp_realifyVec {n : Type*} [Fintype n] (v : n → ℂ) :
    ‖WithLp.toLp 2 (realifyVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : (WithLp.toLp 2 (realifyVec v)).ofLp = realifyVec v := rfl
  have h2 : (WithLp.toLp 2 v).ofLp = v := rfl
  rw [PiLp.norm_sq_eq_of_L2, h1, PiLp.norm_sq_eq_of_L2, h2]
  simp only [Fintype.sum_sum_type, realifyVec_inl, realifyVec_inr, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Realification preserves the spectral (`L²`) operator norm. -/
lemma l2_opNorm_realify {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DecidableEq (n ⊕ n)] (A : Matrix m n ℂ) :
    ‖A.realify‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
    let v : n → ℂ := realifyVec.symm w.ofLp
    have hw : w.ofLp = realifyVec v := (realifyVec.apply_symm_apply w.ofLp).symm
    change ‖WithLp.toLp 2 (A.realify *ᵥ w.ofLp)‖ ≤ ‖A‖ * ‖w‖
    rw [hw, realify_mulVec, norm_toLp_realifyVec]
    have h2 : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
      simpa using A.l2_opNorm_mulVec (WithLp.toLp 2 v)
    have h3 : ‖WithLp.toLp 2 v‖ = ‖w‖ := by
      rw [← norm_toLp_realifyVec v, ← hw]
    rwa [h3] at h2
  · rw [Matrix.l2_opNorm_def A]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.realify) fun v ↦ ?_
    change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A.realify‖ * ‖v‖
    rw [← norm_toLp_realifyVec, ← realify_mulVec]
    have h1 : ‖WithLp.toLp 2 (A.realify *ᵥ realifyVec v.ofLp)‖ ≤
        ‖A.realify‖ * ‖WithLp.toLp 2 (realifyVec v.ofLp)‖ := by
      simpa using A.realify.l2_opNorm_mulVec (WithLp.toLp 2 (realifyVec v.ofLp))
    rwa [norm_toLp_realifyVec] at h1

/-- Realification preserves positive semidefiniteness. -/
lemma posSemidef_realify {n : Type*} [Finite n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : A.realify.PosSemidef := by
  let := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm_realify) fun w ↦ ?_
  let v : n → ℂ := realifyVec.symm w
  have hw : w = realifyVec v := (realifyVec.apply_symm_apply w).symm
  rw [hw]
  change (Sum.elim (fun i ↦ RCLike.re (v i)) (fun i ↦ RCLike.im (v i)) ⬝ᵥ
    (A.realify *ᵥ Sum.elim (fun i ↦ RCLike.re (v i)) (fun i ↦ RCLike.im (v i)))) ≥ 0
  rw [Matrix.dotProduct_realify_mulVec]
  simpa only [dotProduct, Complex.conj_mul', Complex.re_sum, RCLike.re_to_complex] using
    hA.re_dotProduct_nonneg v

/-- Realification is monotone in the Loewner order. -/
lemma realify_le_realify {n : Type*} [Finite n]
    {A B : Matrix n n ℂ} (hAB : A ≤ B) : A.realify ≤ B.realify := by
  let := Fintype.ofFinite n
  rw [Matrix.le_iff] at hAB ⊢
  have hsub : B.realify - A.realify = (B - A).realify := by
    symm
    rw [sub_eq_add_neg B A, Matrix.realify_add, Matrix.realify_neg,
      ← sub_eq_add_neg B.realify A.realify]
  rw [hsub]
  exact posSemidef_realify hAB

/-- Transpose infinity-norm bound `‖Bᵀ‖_∞ ≤ √n * ‖B‖_2` for an `n × n` complex matrix `B`. -/
lemma linftyOpNorm_transpose_le_sqrt_mul_l2OpNorm {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) :
    linftyOpNorm Bᵀ ≤ Real.sqrt n * l2OpNorm B := by
  have hnn : 0 ≤ Real.sqrt n * l2OpNorm B := by
    rw [l2OpNorm_eq_norm]
    exact mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg B)
  refine linftyOpNorm_le_of_rowSumAbs_le hnn fun i ↦ ?_
  rw [rowSumAbs_def]
  let ei : EuclideanSpace ℂ (Fin n) := PiLp.single 2 i 1
  have hei_norm : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
  have hcol : (∑ j : Fin n, ‖B j i‖ ^ 2) ≤ (l2OpNorm B) ^ 2 := by
    have hmul : (B *ᵥ ei.ofLp) = fun j ↦ B j i := by
      ext j
      simp [ei, Matrix.mulVec_single]
    have h1 := B.l2_opNorm_mulVec ei
    rw [hei_norm, mul_one, ← l2OpNorm_eq_norm] at h1
    have h2 : ∑ j : Fin n, ‖B j i‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (B *ᵥ ei.ofLp)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rw [hmul]
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : (∑ j : Fin n, (1 : ℝ) * ‖Bᵀ i j‖) ^ 2 ≤
      (∑ _j : Fin n, (1 : ℝ) ^ 2) * ∑ j : Fin n, ‖Bᵀ i j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖Bᵀ i j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Matrix.transpose_apply] at hcs
  have hsq : (∑ j : Fin n, ‖B j i‖) ^ 2 ≤ (Real.sqrt n * l2OpNorm B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg n))
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hnn).mp hsq

/-- Rank-one Hermitian outer product `u uᴴ` of a complex vector `u`. -/
def outerSelf {n : Type*} (u : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ u i * star (u j)

/-- Entrywise formula for `outerSelf`. -/
@[simp, grind =]
lemma outerSelf_apply {n : Type*} (u : n → ℂ) (i j : n) :
    outerSelf u i j = u i * star (u j) := rfl

/-- `outerSelf u` is Hermitian. -/
lemma isHermitian_outerSelf {n : Type*} (u : n → ℂ) :
    (outerSelf u).IsHermitian := by
  ext i j
  simp [outerSelf, mul_comm]

/-- `outerSelf u` is positive semidefinite. -/
lemma posSemidef_outerSelf {n : Type*} [Finite n] (u : n → ℂ) :
    (outerSelf u).PosSemidef := by
  let := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_outerSelf u) fun x ↦ ?_
  have hc : star x ⬝ᵥ (outerSelf u *ᵥ x) =
      star (∑ j : n, star (u j) * x j) * (∑ j : n, star (u j) * x j) := by
    rw [star_sum, Finset.sum_mul]
    simp only [dotProduct, Matrix.mulVec, outerSelf_apply, Pi.star_apply,
      Finset.mul_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hc]
  exact star_mul_self_nonneg _

private lemma outerSelf_sq {n : Type*} [Fintype n] [DecidableEq n] (u : n → ℂ) :
    outerSelf u ^ 2 = ((∑ l : n, ‖u l‖ ^ 2 : ℝ) : ℂ) • outerSelf u := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply, outerSelf_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : ((‖u l‖ ^ 2 : ℝ) : ℂ) = star (u l) * u l := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [hl]
  ring

/-- Loewner square bound `(u uᴴ)^2 ≤ κ (u uᴴ)` when `‖u‖_2^2 ≤ κ`. -/
lemma outerSelf_sq_le {n : Type*} [Fintype n] [DecidableEq n] (u : n → ℂ) {κ : ℝ}
    (hu : ∑ l : n, ‖u l‖ ^ 2 ≤ κ) :
    outerSelf u ^ 2 ≤ (κ : ℂ) • outerSelf u := by
  rw [outerSelf_sq, Matrix.le_iff]
  have hsmul : (κ : ℂ) • outerSelf u - ((∑ l : n, ‖u l‖ ^ 2 : ℝ) : ℂ) • outerSelf u =
      ((κ - ∑ l : n, ‖u l‖ ^ 2 : ℝ) : ℂ) • outerSelf u := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    ring
  rw [hsmul]
  exact (posSemidef_outerSelf u).smul (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hu))

/-- Spectral norm bound `‖u uᴴ‖_2 ≤ κ` when `‖u‖_2^2 ≤ κ`. -/
lemma l2_opNorm_outerSelf_le {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℂ) {κ : ℝ} (hu : ∑ l : n, ‖u l‖ ^ 2 ≤ κ) :
    ‖outerSelf u‖ ≤ κ := by
  have hκ : 0 ≤ κ := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hu
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hκ fun x ↦ ?_
  let v : n → ℂ := outerSelf u *ᵥ x.ofLp
  change ‖WithLp.toLp 2 v‖ ≤ κ * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκ (norm_nonneg _))).mp ?_
  have hof : (WithLp.toLp 2 v).ofLp = v := rfl
  rw [PiLp.norm_sq_eq_of_L2, hof, mul_pow, PiLp.norm_sq_eq_of_L2]
  have hv : ∑ i : n, ‖v i‖ ^ 2 = (∑ i : n, ‖u i‖ ^ 2) * ‖∑ j : n, star (u j) * x.ofLp j‖ ^ 2 := by
    simp only [v, Matrix.mulVec, dotProduct, outerSelf_apply, mul_assoc,
      ← Finset.mul_sum, norm_mul, mul_pow, ← Finset.sum_mul]
  have hcs : ‖∑ j : n, star (u j) * x.ofLp j‖ ^ 2 ≤
      (∑ j : n, ‖u j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    calc
      ‖∑ j : n, star (u j) * x.ofLp j‖ ^ 2
          ≤ (∑ j : n, ‖star (u j) * x.ofLp j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j : n, ‖u j‖ * ‖x.ofLp j‖) ^ 2 := by simp only [norm_mul, norm_star]
      _ ≤ (∑ j : n, ‖u j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖x.ofLp j‖)
  rw [hv]
  calc
    (∑ i : n, ‖u i‖ ^ 2) * ‖∑ j : n, star (u j) * x.ofLp j‖ ^ 2
        ≤ (∑ i : n, ‖u i‖ ^ 2) * ((∑ j : n, ‖u j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑ i : n, ‖u i‖ ^ 2) ^ 2 * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by ring
    _ ≤ κ ^ 2 * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rank-one outer product `u wᵀ` of complex vectors `u, w`. -/
def outerProd {n : Type*} (u w : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ u i * w j

/-- Entrywise formula for `outerProd`. -/
@[simp, grind =]
lemma outerProd_apply {n : Type*} (u w : n → ℂ) (i j : n) :
    outerProd u w i j = u i * w j := rfl

/-- Spectral norm bound `‖u wᵀ‖_2 ≤ ‖u‖_2 ‖w‖_2`. -/
lemma l2_opNorm_outerProd_le {n : Type*} [Fintype n] [DecidableEq n]
    (u w : n → ℂ) :
    ‖outerProd u w‖ ≤ Real.sqrt (∑ i : n, ‖u i‖ ^ 2) * Real.sqrt (∑ j : n, ‖w j‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let v : n → ℂ := outerProd u w *ᵥ x.ofLp
  change ‖WithLp.toLp 2 v‖ ≤
    Real.sqrt (∑ i : n, ‖u i‖ ^ 2) * Real.sqrt (∑ j : n, ‖w j‖ ^ 2) * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hof : (WithLp.toLp 2 v).ofLp = v := rfl
  rw [PiLp.norm_sq_eq_of_L2, hof, mul_pow, PiLp.norm_sq_eq_of_L2]
  have hv : ∑ i : n, ‖v i‖ ^ 2 = (∑ i : n, ‖u i‖ ^ 2) * ‖∑ j : n, w j * x.ofLp j‖ ^ 2 := by
    simp only [v, Matrix.mulVec, dotProduct, outerProd_apply, mul_assoc,
      ← Finset.mul_sum, norm_mul, mul_pow, ← Finset.sum_mul]
  have hcs : ‖∑ j : n, w j * x.ofLp j‖ ^ 2 ≤
      (∑ j : n, ‖w j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    calc
      ‖∑ j : n, w j * x.ofLp j‖ ^ 2
          ≤ (∑ j : n, ‖w j * x.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j : n, ‖w j‖ * ‖x.ofLp j‖) ^ 2 := by simp only [norm_mul]
      _ ≤ (∑ j : n, ‖w j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖w j‖) (fun j ↦ ‖x.ofLp j‖)
  rw [hv, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma conj_diagonal_sub_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (a b : n → ℂ) :
    ((U : Matrix n n ℂ) * Matrix.diagonal a * (U : Matrix n n ℂ)ᴴ) -
      ((U : Matrix n n ℂ) * Matrix.diagonal b * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ a i - b i) *
        (U : Matrix n n ℂ)ᴴ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Deterministic perturbation bound: whitened Gram and cross-covariance deviations `δ₁ ≤ 1/2`
and `δ₂` imply full column rank of `Xmat` and an explicit `L²` operator-norm error bound for
`Xmat.pinv * Ymat - G⁻¹ * A`. -/
lemma edmd_error_of_whitened_bounds {Ntilde m : ℕ} (hm_pos : 0 < m)
    {G : Matrix (Fin Ntilde) (Fin Ntilde) ℂ} (hG : G.IsHermitian)
    {lamMin : ℝ} (hlam : 0 < lamMin) (hle : ∀ i, lamMin ≤ hG.eigenvalues i)
    (A : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) {bPop : ℝ}
    (hbPop : ‖gramInvSqrt hG * A‖ ≤ bPop) (Xmat Ymat : Matrix (Fin m) (Fin Ntilde) ℂ)
    {δ₁ δ₂ : ℝ} (hδ₁_nn : 0 ≤ δ₁) (hδ₁_half : δ₁ ≤ 1 / 2)
    (hGhat : ‖gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Xmat)) * gramInvSqrt hG - 1‖ ≤ δ₁)
    (hAhat : ‖gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)) - gramInvSqrt hG * A‖ ≤ δ₂) :
    Function.Injective Xmat.mulVec ∧
      ‖Xmat.pinv * Ymat - G⁻¹ * A‖ ≤
        (Real.sqrt lamMin)⁻¹ * (2 * δ₁ * bPop + (2 * δ₁ + 1) * δ₂) := by
  let Ghat : Matrix (Fin Ntilde) (Fin Ntilde) ℂ := ((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Xmat)
  let Ahat : Matrix (Fin Ntilde) (Fin Ntilde) ℂ := ((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)
  let H : Matrix (Fin Ntilde) (Fin Ntilde) ℂ := gramInvSqrt hG * Ghat * gramInvSqrt hG
  have hGhat_herm : Ghat.IsHermitian := by
    ext i j
    simp [Ghat, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hH_herm : H.IsHermitian := by
    change (gramInvSqrt hG * Ghat * gramInvSqrt hG)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_gramInvSqrt hG).eq,
      hGhat_herm.eq, ← Matrix.mul_assoc]
  let U : Matrix.unitaryGroup (Fin Ntilde) ℂ := hH_herm.eigenvectorUnitary
  have hU_mul : (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
      (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hspecH : H = (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) *
      (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ := hH_herm.spectral_theorem
  have h1_spec : (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) =
      (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
        Matrix.diagonal (fun _ : Fin Ntilde ↦ (1 : ℂ)) *
        (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hH_sub_spec : H - 1 = (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
      Matrix.diagonal (fun i ↦ ((hH_herm.eigenvalues i - 1 : ℝ) : ℂ)) *
      (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ := by
    conv_lhs => rw [hspecH, h1_spec, conj_diagonal_sub_conj_diagonal]
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_one]
    rfl
  have heig_sub : ∀ i : Fin Ntilde, |hH_herm.eigenvalues i - 1| ≤ δ₁ := fun i ↦ by
    let ei : Fin Ntilde → ℂ := Pi.single i 1
    let vi : Fin Ntilde → ℂ := (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *ᵥ ei
    have hvi_norm : ‖WithLp.toLp 2 vi‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hof : (WithLp.toLp 2 vi).ofLp = vi := rfl
      rw [PiLp.norm_sq_eq_of_L2, hof]
      rw [sum_norm_sq_mulVec_of_isometry (Unitary.coe_star_mul_self U)]
      simp [ei, Pi.single_apply, apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]
    have hmul : (H - 1) *ᵥ vi = ((hH_herm.eigenvalues i - 1 : ℝ) : ℂ) • vi := by
      rw [hH_sub_spec]
      simp only [vi, ← Matrix.mulVec_mulVec]
      have hUei : (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ *ᵥ
          ((U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *ᵥ ei) = ei := by
        rw [Matrix.mulVec_mulVec]
        have hu : (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ *
            (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) = 1 := Unitary.coe_star_mul_self U
        rw [hu, Matrix.one_mulVec]
      rw [hUei]
      have hdiag_ei : (Matrix.diagonal (fun i ↦ ((hH_herm.eigenvalues i - 1 : ℝ) : ℂ))) *ᵥ ei =
          ((hH_herm.eigenvalues i - 1 : ℝ) : ℂ) • ei := by
        ext x
        rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases h : x = i
        · subst h; simp [ei]
        · simp [ei, h]
      rw [hdiag_ei, Matrix.mulVec_smul]
    have hop := (H - 1).l2_opNorm_mulVec (WithLp.toLp 2 vi)
    rw [hvi_norm, mul_one] at hop
    have hnorm_vi : ‖(EuclideanSpace.equiv (Fin Ntilde) ℂ).symm ((H - 1) *ᵥ vi)‖ =
        |hH_herm.eigenvalues i - 1| := by
      have hsm : (EuclideanSpace.equiv (Fin Ntilde) ℂ).symm ((H - 1) *ᵥ vi) =
          ((hH_herm.eigenvalues i - 1 : ℝ) : ℂ) • WithLp.toLp 2 vi := by
        ext k
        exact congrFun hmul k
      rw [hsm, norm_smul, hvi_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_vi] at hop
    exact hop.trans hGhat
  have heig_ge : ∀ i : Fin Ntilde, 1 / 2 ≤ hH_herm.eigenvalues i := fun i ↦ by
    have hab := abs_sub_le_iff.mp (heig_sub i)
    linarith
  have heig_pos : ∀ i : Fin Ntilde, 0 < hH_herm.eigenvalues i := fun i ↦
    lt_of_lt_of_le (by norm_num) (heig_ge i)
  let Hinv : Matrix (Fin Ntilde) (Fin Ntilde) ℂ :=
    (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
      Matrix.diagonal (fun i ↦ (((hH_herm.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
      (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ
  have hH_mul_Hinv : H * Hinv = 1 := by
    rw [hspecH, conj_diagonal_mul_conj_diagonal]
    have hdiag : (fun i : Fin Ntilde ↦ (RCLike.ofReal ∘ hH_herm.eigenvalues) i *
        (((hH_herm.eigenvalues i)⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext i
      change ((hH_herm.eigenvalues i : ℝ) : ℂ) * ((hH_herm.eigenvalues i)⁻¹ : ℝ) = 1
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (heig_pos i).ne', Complex.ofReal_one]
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hHinv_eq : H⁻¹ = Hinv := Matrix.inv_eq_right_inv hH_mul_Hinv
  have hHinv_sub_norm : ‖H⁻¹ - 1‖ ≤ 2 * δ₁ := by
    rw [hHinv_eq]
    have hsub : Hinv - 1 = (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) *
        Matrix.diagonal (fun i ↦ (((hH_herm.eigenvalues i)⁻¹ - 1 : ℝ) : ℂ)) *
        (U : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)ᴴ := by
      dsimp only [Hinv]
      rw [h1_spec, conj_diagonal_sub_conj_diagonal]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [hsub]
    refine l2_opNorm_conj_diagonal_le U _ (by positivity) fun i ↦ ?_
    have hid : (hH_herm.eigenvalues i)⁻¹ - 1 =
        (1 - hH_herm.eigenvalues i) / hH_herm.eigenvalues i := by
      field_simp [(heig_pos i).ne']
    rw [hid, abs_div, abs_of_pos (heig_pos i), abs_sub_comm]
    calc
      |hH_herm.eigenvalues i - 1| / hH_herm.eigenvalues i
          ≤ δ₁ / (1 / 2) := div_le_div₀ hδ₁_nn (heig_sub i) (by norm_num) (heig_ge i)
      _ = 2 * δ₁ := by ring
  have hGpos : ∀ i, 0 < hG.eigenvalues i := fun i ↦ hlam.trans_le (hle i)
  have hGhat_inv_right : Ghat * (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG) = 1 := by
    have hGhat_eq : Ghat = gramSqrt hG * H * gramSqrt hG := by
      simp only [H, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gramSqrt hG) (gramInvSqrt hG), gramSqrt_mul_gramInvSqrt hG hGpos,
        Matrix.one_mul, gramInvSqrt_mul_gramSqrt hG hGpos, Matrix.mul_one]
    calc
      Ghat * (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG)
          = (gramSqrt hG * H * gramSqrt hG) * (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG) := by
            rw [hGhat_eq]
      _ = gramSqrt hG * (H * ((gramSqrt hG * gramInvSqrt hG) * H⁻¹)) * gramInvSqrt hG := by
            simp only [Matrix.mul_assoc]
      _ = gramSqrt hG * (H * H⁻¹) * gramInvSqrt hG := by
            rw [gramSqrt_mul_gramInvSqrt hG hGpos, Matrix.one_mul]
      _ = gramSqrt hG * 1 * gramInvSqrt hG := by rw [hHinv_eq, hH_mul_Hinv]
      _ = 1 := by rw [Matrix.mul_one, gramSqrt_mul_gramInvSqrt hG hGpos]
  have hHinv_mul_H : Hinv * H = 1 := by
    rw [hspecH, conj_diagonal_mul_conj_diagonal]
    have hdiag : (fun i : Fin Ntilde ↦ (((hH_herm.eigenvalues i)⁻¹ : ℝ) : ℂ) *
        (RCLike.ofReal ∘ hH_herm.eigenvalues) i) = fun _ ↦ (1 : ℂ) := by
      ext i
      change ((hH_herm.eigenvalues i)⁻¹ : ℝ) * ((hH_herm.eigenvalues i : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (heig_pos i).ne', Complex.ofReal_one]
    rw [hdiag, Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hGhat_inv_left : (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG) * Ghat = 1 := by
    have hGhat_eq : Ghat = gramSqrt hG * H * gramSqrt hG := by
      simp only [H, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (gramSqrt hG) (gramInvSqrt hG), gramSqrt_mul_gramInvSqrt hG hGpos,
        Matrix.one_mul, gramInvSqrt_mul_gramSqrt hG hGpos, Matrix.mul_one]
    calc
      (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG) * Ghat
          = (gramInvSqrt hG * H⁻¹ * gramInvSqrt hG) * (gramSqrt hG * H * gramSqrt hG) := by
            rw [hGhat_eq]
      _ = gramInvSqrt hG * (H⁻¹ * ((gramInvSqrt hG * gramSqrt hG) * H)) * gramSqrt hG := by
            simp only [Matrix.mul_assoc]
      _ = gramInvSqrt hG * (H⁻¹ * H) * gramSqrt hG := by
            rw [gramInvSqrt_mul_gramSqrt hG hGpos, Matrix.one_mul]
      _ = gramInvSqrt hG * 1 * gramSqrt hG := by rw [hHinv_eq, hHinv_mul_H]
      _ = 1 := by rw [Matrix.mul_one, gramInvSqrt_mul_gramSqrt hG hGpos]
  have hGhat_inv_eq : Ghat⁻¹ = gramInvSqrt hG * H⁻¹ * gramInvSqrt hG :=
    Matrix.inv_eq_right_inv hGhat_inv_right
  have hm_ne : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hm_pos).ne'
  have hXX_eq : Xmatᴴ * Xmat = ((m : ℝ) : ℂ) • Ghat := by
    simp only [Ghat, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  let Xinv : Matrix (Fin Ntilde) (Fin Ntilde) ℂ :=
    ((m : ℝ)⁻¹ : ℂ) • Ghat⁻¹
  have hXX_right : (Xmatᴴ * Xmat) * Xinv = 1 := by
    rw [hXX_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul,
      hGhat_inv_eq, hGhat_inv_right]
  have hXX_left : Xinv * (Xmatᴴ * Xmat) = 1 := by
    rw [hXX_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
      hGhat_inv_eq, hGhat_inv_left]
  have hXX_unit : IsUnit (Xmatᴴ * Xmat) := ⟨⟨Xmatᴴ * Xmat, Xinv, hXX_right, hXX_left⟩, rfl⟩
  refine ⟨(Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Xmat).mp hXX_unit, ?_⟩
  have hpinv_eq : Xmat.pinv * Ymat = Ghat⁻¹ * Ahat := by
    rw [Matrix.pinv_eq_of_mulVec_injective
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Xmat).mp hXX_unit),
      Matrix.mul_assoc, hXX_eq]
    have hXY_eq : Xmatᴴ * Ymat = ((m : ℝ) : ℂ) • Ahat := by
      simp only [Ahat, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    have hinv_smul : (((m : ℝ) : ℂ) • Ghat)⁻¹ = ((m : ℝ)⁻¹ : ℂ) • Ghat⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul,
        hGhat_inv_eq, hGhat_inv_right]
    rw [hXY_eq, hinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul]
  have hdiff : Xmat.pinv * Ymat - G⁻¹ * A =
      gramInvSqrt hG *
        ((H⁻¹ - 1) * (gramInvSqrt hG * Ahat - gramInvSqrt hG * A) +
          (H⁻¹ - 1) * (gramInvSqrt hG * A) +
          (gramInvSqrt hG * Ahat - gramInvSqrt hG * A)) := by
    let g := gramInvSqrt hG
    let Δ := g * Ahat - g * A
    have h1 : (H⁻¹ - 1) * Δ + (H⁻¹ - 1) * (g * A) + Δ = H⁻¹ * (g * Ahat) - g * A := by
      rw [← Matrix.mul_add, show Δ + g * A = g * Ahat from sub_add_cancel _ _,
        Matrix.sub_mul, Matrix.one_mul]
      exact sub_add_sub_cancel (H⁻¹ * (g * Ahat)) (g * Ahat) (g * A)
    rw [hpinv_eq, hGhat_inv_eq, ← gramInvSqrt_mul_self_eq_inv hG hGpos]
    change g * H⁻¹ * g * Ahat - (g * g) * A = g * ((H⁻¹ - 1) * Δ + (H⁻¹ - 1) * (g * A) + Δ)
    rw [h1, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hdiff]
  have hg_norm : ‖gramInvSqrt hG‖ ≤ (Real.sqrt lamMin)⁻¹ :=
    l2_opNorm_gramInvSqrt_le hG hlam hle
  let g := gramInvSqrt hG
  let Δ := g * Ahat - g * A
  have ht1 : ‖(H⁻¹ - 1) * Δ‖ ≤ (2 * δ₁) * δ₂ :=
    (Matrix.l2_opNorm_mul (H⁻¹ - 1) Δ).trans
      (mul_le_mul hHinv_sub_norm hAhat (norm_nonneg _) (by positivity))
  have ht2 : ‖(H⁻¹ - 1) * (g * A)‖ ≤ (2 * δ₁) * bPop :=
    (Matrix.l2_opNorm_mul (H⁻¹ - 1) (g * A)).trans
      (mul_le_mul hHinv_sub_norm hbPop (norm_nonneg _) (by positivity))
  have hinner : ‖(H⁻¹ - 1) * Δ + (H⁻¹ - 1) * (g * A) + Δ‖ ≤
      (2 * δ₁) * δ₂ + (2 * δ₁) * bPop + δ₂ :=
    (norm_add_le ((H⁻¹ - 1) * Δ + (H⁻¹ - 1) * (g * A)) Δ).trans
      (add_le_add ((norm_add_le ((H⁻¹ - 1) * Δ) ((H⁻¹ - 1) * (g * A))).trans
        (add_le_add ht1 ht2)) hAhat)
  have houter : ‖g * ((H⁻¹ - 1) * Δ + (H⁻¹ - 1) * (g * A) + Δ)‖ ≤
      (Real.sqrt lamMin)⁻¹ * ((2 * δ₁) * δ₂ + (2 * δ₁) * bPop + δ₂) :=
    (Matrix.l2_opNorm_mul g _).trans
      (mul_le_mul hg_norm hinner (norm_nonneg _) (by positivity))
  have hid : (Real.sqrt lamMin)⁻¹ * ((2 * δ₁) * δ₂ + (2 * δ₁) * bPop + δ₂) =
      (Real.sqrt lamMin)⁻¹ * (2 * δ₁ * bPop + (2 * δ₁ + 1) * δ₂) := by ring
  exact houter.trans_eq hid

private noncomputable def entryCLM (n : Type*) [Fintype n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Entrywise evaluation of a Bochner integral of real matrices. -/
lemma integral_matrix_apply {Ω n : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω)
    [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℝ} (hA : Integrable A P_prob) (i j : n) :
    (∫ ω, A ω ∂P_prob) i j = ∫ ω, A ω i j ∂P_prob :=
  (ContinuousLinearMap.integral_comp_comm (entryCLM n i j) hA).symm

/-- Entrywise measurability implies measurability of a real matrix-valued function. -/
lemma measurable_matrix_of_entries {α n : Type*} [MeasurableSpace α]
    [Finite n] {g : α → Matrix n n ℝ}
    (hg : ∀ i j, Measurable (fun x ↦ g x i j)) : Measurable g := by
  classical
  let := Fintype.ofFinite n
  have heq : g = fun x ↦ ∑ i : n, ∑ j : n, (g x i j) • Matrix.single i j (1 : ℝ) := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (by simp), Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (hg i j).smul_const _

/-- The Bochner integral of an a.e. positive-semidefinite real matrix is positive semidefinite. -/
lemma posSemidef_integral {Ω n : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω)
    [Fintype n] [DecidableEq n] {P : Ω → Matrix n n ℝ} (hP : Integrable P P_prob)
    (hpsd : ∀ᵐ ω ∂P_prob, (P ω).PosSemidef) : (∫ ω, P ω ∂P_prob).PosSemidef := by
  have hsymm : (∫ ω, P ω ∂P_prob).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, integral_matrix_apply P_prob hP j i,
      integral_matrix_apply P_prob hP i j]
    refine integral_congr_ae ?_
    filter_upwards [hpsd] with ω hω
    exact congrFun (congrFun hω.isHermitian.isSymm.eq i) j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun w ↦ ?_
  let quadCLM : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ w ⬝ᵥ (M *ᵥ w)
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  change 0 ≤ quadCLM (∫ ω, P ω ∂P_prob)
  rw [← ContinuousLinearMap.integral_comp_comm quadCLM hP]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hpsd] with ω hω
  exact hω.dotProduct_mulVec_nonneg w

/-- Monotonicity of the Bochner integral with respect to the Loewner order. -/
lemma integral_le_of_ae_le {Ω n : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω)
    [Fintype n] [DecidableEq n] {A B : Ω → Matrix n n ℝ} (hA : Integrable A P_prob)
    (hB : Integrable B P_prob) (hle : ∀ᵐ ω ∂P_prob, A ω ≤ B ω) :
    ∫ ω, A ω ∂P_prob ≤ ∫ ω, B ω ∂P_prob := by
  rw [Matrix.le_iff, ← integral_sub hB hA]
  refine posSemidef_integral P_prob (hB.sub hA) ?_
  filter_upwards [hle] with ω hω
  exact Matrix.le_iff.mp hω

/-- Matrix variance inequality `𝔼[(R - 𝔼[R])^2] ≤ 𝔼[R^2]` in the Loewner order for symmetric `R`. -/
lemma integral_sub_integral_sq_le {Ω n : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω)
    [IsProbabilityMeasure P_prob] [Fintype n] [DecidableEq n] {R : Ω → Matrix n n ℝ}
    (hR : Integrable R P_prob) (hR2 : Integrable (fun ω ↦ R ω ^ 2) P_prob)
    (hR_symm : ∀ ω, (R ω).IsSymm) :
    ∫ ω, (R ω - ∫ ω', R ω' ∂P_prob) ^ 2 ∂P_prob ≤ ∫ ω, R ω ^ 2 ∂P_prob := by
  let E : Matrix n n ℝ := ∫ ω', R ω' ∂P_prob
  have hE_symm : E.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    change (∫ ω, R ω ∂P_prob) j i = (∫ ω, R ω ∂P_prob) i j
    rw [integral_matrix_apply P_prob hR j i, integral_matrix_apply P_prob hR i j]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      congrFun (congrFun (hR_symm ω).eq i) j)
  let mulRightE : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * E
      map_add' := fun M N ↦ Matrix.add_mul M N E
      map_smul' := fun c M ↦ Matrix.smul_mul c M E }
  let mulLeftE : Matrix n n ℝ →L[ℝ] Matrix n n ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ E * M
      map_add' := fun M N ↦ Matrix.mul_add E M N
      map_smul' := fun c M ↦ Matrix.mul_smul E c M }
  have hRE : Integrable (fun ω ↦ R ω * E) P_prob := mulRightE.integrable_comp hR
  have hER : Integrable (fun ω ↦ E * R ω) P_prob := mulLeftE.integrable_comp hR
  have hEE : Integrable (fun _ : Ω ↦ E ^ 2) P_prob := integrable_const (E ^ 2)
  have h12 : Integrable (fun ω ↦ R ω ^ 2 - R ω * E) P_prob := hR2.sub hRE
  have h123 : Integrable (fun ω ↦ R ω ^ 2 - R ω * E - E * R ω) P_prob := h12.sub hER
  have hexp : (fun ω ↦ (R ω - E) ^ 2) =
      fun ω ↦ (R ω ^ 2 - R ω * E - E * R ω) + E ^ 2 := by
    ext ω i j
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hexp, integral_add h123 hEE, integral_sub h12 hER, integral_sub hR2 hRE,
    integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  have h1 : ∫ ω, R ω * E ∂P_prob = E ^ 2 := by
    rw [sq]
    exact ContinuousLinearMap.integral_comp_comm mulRightE hR
  have h2 : ∫ ω, E * R ω ∂P_prob = E ^ 2 := by
    rw [sq]
    exact ContinuousLinearMap.integral_comp_comm mulLeftE hR
  rw [h1, h2]
  have hsub : (∫ ω, R ω ^ 2 ∂P_prob) - E ^ 2 - E ^ 2 + E ^ 2 = (∫ ω, R ω ^ 2 ∂P_prob) - E ^ 2 := by
    abel
  rw [hsub, Matrix.le_iff, sub_sub_cancel]
  have hE2_herm : (E ^ 2).IsHermitian := by
    ext i j
    simp only [sq, Matrix.conjTranspose_apply, Matrix.mul_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : E j k = E k j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hE_symm k) j
    have h2 : E k i = E i k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hE_symm i) k
    rw [h1, h2, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hE2_herm fun w ↦ ?_
  have hE2 : E ^ 2 = Eᵀ * E := by rw [sq, hE_symm.eq]
  rw [hE2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((E *ᵥ w) i)

/-- Realification of block-diagonal matrices is monotone in each diagonal block. -/
lemma realify_fromBlocks_le {n : Type*} [Finite n]
    {A₁ B₁ A₂ B₂ : Matrix n n ℂ} (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    (Matrix.fromBlocks A₁ 0 0 A₂).realify ≤ (Matrix.fromBlocks B₁ 0 0 B₂).realify := by
  let := Fintype.ofFinite n
  refine realify_le_realify ?_
  rw [Matrix.le_iff] at h₁ h₂ ⊢
  have hsub : Matrix.fromBlocks B₁ 0 0 B₂ - Matrix.fromBlocks A₁ 0 0 A₂ =
      Matrix.fromBlocks (B₁ - A₁) 0 0 (B₂ - A₂) := by
    ext (i | i) (j | j) <;> simp
  rw [hsub]
  have hherm : (Matrix.fromBlocks (B₁ - A₁) 0 0 (B₂ - A₂)).IsHermitian := by
    ext (i | i) (j | j)
    · simp [Matrix.conjTranspose_apply, ← h₁.isHermitian.apply j i]
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, ← h₂.isHermitian.apply j i]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hval : star x ⬝ᵥ (Matrix.fromBlocks (B₁ - A₁) 0 0 (B₂ - A₂) *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ ((B₁ - A₁) *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ ((B₂ - A₂) *ᵥ (x ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, Function.comp_apply, Finset.mul_sum]
  rw [hval]
  exact add_nonneg (h₁.dotProduct_mulVec_nonneg _) (h₂.dotProduct_mulVec_nonneg _)

/-- Matrix Bernstein tail probability bound specialized to scalar variance proxy `v • I`. -/
lemma bernstein_tail_le_rho_of_le {Ω d : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω}
    [IsProbabilityMeasure P_prob] [Fintype d] [DecidableEq d] [Nonempty d]
    {m : ℕ} {Z : Fin m → Ω → Matrix d d ℝ} (hZ_ind : iIndepFun Z P_prob)
    (hZ_meas : ∀ k, AEMeasurable (Z k) P_prob) {b : ℝ} (hb : 0 ≤ b)
    (hZ_symm : ∀ k, ∀ᵐ ω ∂P_prob, (Z k ω).IsSymm) (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P_prob = 0)
    (hZ_bdd : ∀ k, ∀ᵐ ω ∂P_prob, ‖Z k ω‖ ≤ b) {v : ℝ} (hv_pos : 0 < v)
    (hV_le : ∑ k : Fin m, ∫ ω, Z k ω ^ 2 ∂P_prob ≤ v • (1 : Matrix d d ℝ))
    {s rho : ℝ} (hs_pos : 0 < s)
    (htail : 4 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (v + b * s / 3)) ≤ rho) :
    P_prob.real {ω | s ≤ ‖∑ k : Fin m, Z k ω‖} ≤ rho := by
  let V : Matrix d d ℝ := v • (1 : Matrix d d ℝ)
  have hV_psd : V.PosSemidef := Matrix.PosDef.one.posSemidef.smul hv_pos.le
  have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas hb
    (fun k _ ↦ hZ_symm k) (fun k _ ↦ hZ_mean k) (fun k _ ↦ hZ_bdd k)
    hV_psd hV_le hs_pos.le (Or.inl hs_pos)
  have hV_dim : V.intrinsicDim = Fintype.card d := by
    rw [Matrix.intrinsicDim_smul_of_pos (1 : Matrix d d ℝ) hv_pos, Matrix.intrinsicDim_one]
  have hV_norm : ‖V‖ = v := by
    rw [← hV_psd.lambdaMax_eq_norm, Matrix.IsSymm.lambdaMax_smul Matrix.isSymm_one hv_pos.le,
      Matrix.lambdaMax_one, mul_one]
  rw [hV_dim, hV_norm] at hbern
  exact hbern.trans htail

end Concentration

end Papers.arxiv_2605_24666
