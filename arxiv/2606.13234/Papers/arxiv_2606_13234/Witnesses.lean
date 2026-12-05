module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.LyapunovParams
public import Papers.arxiv_2606_13234.SwitchingIntegrators

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Section 6 Gaussian-Mixture Witness and Section 5 Splitting-Coefficient Counterexample

Witnesses and erratum counterexample for A. Sharma, *Switching Hamiltonian Monte Carlo for
sampling from mixture distributions* (`arXiv:2606.13234v1`), under standard Lean axioms:
1. **Section 6 Gaussian mixture (`main.tex:1385-1412`)**: defines `exp6Weights`, `exp6Mean`,
   `exp6Cov`, `exp6Prec`, `exp6Potential`, `exp6Q`, `exp6Phi`, `exp6Lam`, and proves jointly
   `IsAssumption1`, `IsAssumption2`, `IsAssumption3`, `SatisfiesDetailedBalance`,
   `IsStationarySwitching`, `0 < partitionZ`, `IsProbabilityMeasure`, and `LambdaCondition`.
2. **Splitting-coefficient counterexample (`main.tex:1250-1265`)**: defines `opS_cal_paperTypo`
   (`1 / 2` on `[B, [B, E]]`, line 1264), constructs `erratum1264TestFn` in `C_c^∞`, and proves
   `O(h^4)` remainder for `opS_cal` (`1 / 12`) while refuting `O(h^4)` for `opS_cal_paperTypo`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace ContDiff Gradient

namespace Papers.arxiv_2606_13234

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Section 6 Two-Dimensional Gaussian Mixture Witness (`main.tex:1385-1412`) -/

/-- Mixture weights `α₁ = 7 / 10`, `α₂ = 1 / 2` for the Section 6 bivariate Gaussian mixture. -/
def exp6Weights : Fin 2 → ℝ := ![7 / 10, 1 / 2]
/-- Definitional unfolding of `exp6Weights`. -/
theorem exp6Weights_def : exp6Weights = ![7 / 10, 1 / 2] := rfl
/-- First mixture weight `exp6Weights 0 = 7 / 10`. -/
@[simp] theorem exp6Weights_zero : exp6Weights 0 = 7 / 10 := rfl
/-- Second mixture weight `exp6Weights 1 = 1 / 2`. -/
@[simp] theorem exp6Weights_one : exp6Weights 1 = 1 / 2 := rfl
/-- Strict positivity of both mixture weights in `exp6Weights`. -/
theorem exp6Weights_pos (i : Fin 2) : 0 < exp6Weights i := by fin_cases i <;> simp
/-- Component mean vectors `m₁ = (1, 1)` and `m₂ = (-2, -1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def exp6Mean : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-2, -1]]
/-- Definitional unfolding of `exp6Mean`. -/
theorem exp6Mean_def : exp6Mean = ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-2, -1]] := rfl
/-- First component covariance matrix `Σ₁ = [[2, 1/10], [1/10, 1/2]]`. -/
def exp6Cov₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1 / 10], ![1 / 10, 1 / 2]]
/-- Second component covariance matrix `Σ₂ = [[1, -1/10], [-1/10, 1]]`. -/
def exp6Cov₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(1 / 10)], ![-(1 / 10), 1]]
/-- Indexed family of Section 6 component covariance matrices. -/
def exp6Cov : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![exp6Cov₁, exp6Cov₂]
/-- Inverse precision matrix `Σ₁⁻¹ = (100 / 99) • [[1/2, -1/10], [-1/10, 2]]`. -/
def exp6Prec₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  (100 / 99 : ℝ) • Matrix.of ![![1 / 2, -(1 / 10)], ![-(1 / 10), 2]]
/-- Inverse precision matrix `Σ₂⁻¹ = (100 / 99) • [[1, 1/10], [1/10, 1]]`. -/
def exp6Prec₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  (100 / 99 : ℝ) • Matrix.of ![![1, 1 / 10], ![1 / 10, 1]]
/-- Indexed family of Section 6 component precision matrices. -/
def exp6Prec : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![exp6Prec₁, exp6Prec₂]

/-- Exact matrix inverse identities `Σ₁ * Σ₁⁻¹ = I` and `Σ₂ * Σ₂⁻¹ = I`. -/
theorem exp6Cov_mul_prec : (exp6Cov₁ * exp6Prec₁ = 1 ∧ exp6Prec₁ * exp6Cov₁ = 1) ∧
    (exp6Cov₂ * exp6Prec₂ = 1 ∧ exp6Prec₂ * exp6Cov₂ = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (ext a b; fin_cases a <;> fin_cases b <;>
    simp [exp6Cov₁, exp6Cov₂, exp6Prec₁, exp6Prec₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num)
/-- `(exp6Cov i)⁻¹` equals `exp6Prec i` for both components `i : Fin 2`. -/
theorem exp6Cov_inv_eq_prec (i : Fin 2) : (exp6Cov i)⁻¹ = exp6Prec i := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    exact Matrix.inv_eq_right_inv
      (by first | exact exp6Cov_mul_prec.1.1 | exact exp6Cov_mul_prec.2.1)

/-- Quadratic component potentials `U_i(x) = (1 / 2) ⟪x - m_i, Σ_i⁻¹ (x - m_i)⟫` on `ℝ²`. -/
def exp6Potential (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - exp6Mean i, Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) (x - exp6Mean i)⟫_ℝ
/-- Definitional unfolding of `exp6Potential`. -/
theorem exp6Potential_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : exp6Potential i x =
    (1 / 2 : ℝ) *
      ⟪x - exp6Mean i, Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) (x - exp6Mean i)⟫_ℝ := rfl
/-- Matching identity between `exp (-exp6Potential i x)` and the Gaussian quadratic form. -/
theorem exp_neg_exp6Potential_eq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-exp6Potential i x) =
      Real.exp (-⟪x - exp6Mean i, (exp6Cov i)⁻¹.toEuclideanLin (x - exp6Mean i)⟫_ℝ / 2) := by
  rw [exp6Potential_def, exp6Cov_inv_eq_prec, Matrix.toEuclideanCLM_apply]; ring_nf

/-- Smooth bounded detailed-balance switching generator with `q_{ij}(x) = α_j exp (-U_j(x))`. -/
def exp6Q (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
  if i = j then -∑ k ∈ Finset.univ.erase i, exp6Weights k * Real.exp (-exp6Potential k x)
  else exp6Weights j * Real.exp (-exp6Potential j x)
/-- Entrywise evaluation of `exp6Q`. -/
@[simp] theorem exp6Q_apply (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : exp6Q x i j =
    if i = j then -∑ k ∈ Finset.univ.erase i, exp6Weights k * Real.exp (-exp6Potential k x)
    else exp6Weights j * Real.exp (-exp6Potential j x) := rfl

/-- Refreshment angle `φ = π / 4` from Section 6. -/
def exp6Phi : ℝ := Real.pi / 4
/-- Definitional unfolding of `exp6Phi`. -/
theorem exp6Phi_def : exp6Phi = Real.pi / 4 := rfl
/-- Gradient Lipschitz constant `L = 3` for `exp6Potential`. -/
def exp6L : ℝ := 3
/-- Off-diagonal switching Lipschitz constant `L_q = 5` for `exp6Q`. -/
def exp6Lq : ℝ := 5
/-- Uniform switching entry bound `qBound = 1` for `exp6Q`. -/
def exp6QBound : ℝ := 1
/-- Dissipativity rate `κ = 1 / 5` for `exp6Potential`. -/
def exp6Kappa : ℝ := 1 / 5
/-- Dissipativity offset `ℓ = 60` for `exp6Potential`. -/
def exp6Ell : ℝ := 60
/-- Refreshment rate `λ` chosen above the `LambdaCondition` threshold at `φ = π / 4`. -/
def exp6Lam : ℝ :=
  1 + max (2 * Real.sqrt 2 * exp6L / Real.sqrt exp6Kappa / Real.sin exp6Phi ^ 2)
    (Real.sqrt 2 * exp6L / Real.sqrt exp6Kappa / (2 * (1 - Real.cos exp6Phi)))

private lemma exp6Prec_isHermitian (i : Fin 2) : (exp6Prec i).IsHermitian := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [exp6Prec, exp6Prec₁, exp6Prec₂]
private lemma inner_exp6Prec_symm (i : Fin 2) (u v : E2) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) v⟫_ℝ =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) u⟫_ℝ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i)
  have hadj : T.adjoint = T := by
    dsimp [T]; rw [Matrix.adjoint_toEuclideanCLM, (exp6Prec_isHermitian i).eq]
  rw [← ContinuousLinearMap.adjoint_inner_left T v u, hadj, real_inner_comm]
private lemma inner_riemann_euclid2 (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_euclid2 (u : E2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma exp6Prec_clm_coords (y : E2) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec 0) y 0 = (50 / 99) * y 0 - (10 / 99) * y 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec 0) y 1 = -(10 / 99) * y 0 + (200 / 99) * y 1) ∧
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec 1) y 0 = (100 / 99) * y 0 + (10 / 99) * y 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec 1) y 1 = (10 / 99) * y 0 + (100 / 99) * y 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two] <;>
    [change (100 / 99 : ℝ) * (1 / 2) * y 0 + (100 / 99 : ℝ) * -(1 / 10) * y 1 = _;
     change (100 / 99 : ℝ) * -(1 / 10) * y 0 + (100 / 99 : ℝ) * 2 * y 1 = _;
     change (100 / 99 : ℝ) * 1 * y 0 + (100 / 99 : ℝ) * (1 / 10) * y 1 = _;
     change (100 / 99 : ℝ) * (1 / 10) * y 0 + (100 / 99 : ℝ) * 1 * y 1 = _] <;> ring
private lemma exp6Prec_quad_lower (i : Fin 2) (y : E2) :
    (2 / 5 : ℝ) * ‖y‖ ^ 2 ≤ ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) y⟫_ℝ := by
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ := exp6Prec_clm_coords y
  rw [norm_sq_euclid2, inner_riemann_euclid2]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    [rw [h00, h01]; rw [h10, h11]] <;> nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1)]
private lemma norm_exp6Prec_apply_le (i : Fin 2) (y : E2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) y‖ ≤ 3 * ‖y‖ := by
  obtain ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ := exp6Prec_clm_coords y
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) y‖ ^ 2 ≤ (3 * ‖y‖) ^ 2 := by
    rw [norm_sq_euclid2, mul_pow, norm_sq_euclid2]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      [rw [h00, h01]; rw [h10, h11]] <;> nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 - y 1)]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) y), norm_nonneg y]
private lemma exp6Potential_lower (i : Fin 2) (x : E2) :
    (1 / 5 : ℝ) * ‖x - exp6Mean i‖ ^ 2 ≤ exp6Potential i x := by
  rw [exp6Potential_def]; linarith [exp6Prec_quad_lower i (x - exp6Mean i)]
private lemma exp6Potential_nonneg (i : Fin 2) (x : E2) : 0 ≤ exp6Potential i x :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (exp6Potential_lower i x)
private lemma contDiff_exp6Potential {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n (exp6Potential i) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i)).contDiff.comp
      (contDiff_id.sub contDiff_const)))
private lemma hasFDerivAt_exp6Potential (i : Fin 2) (x : E2) : HasFDerivAt (exp6Potential i)
    (InnerProductSpace.toDual ℝ E2 (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) (x - exp6Mean i)))
    x := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i)
  have hu : HasFDerivAt (fun z : E2 ↦ z - exp6Mean i) (ContinuousLinearMap.id ℝ E2) x :=
    (hasFDerivAt_id x).sub_const (exp6Mean i)
  have hv : HasFDerivAt (fun z ↦ T (z - exp6Mean i)) T x :=
    (T.hasFDerivAt.comp x hu).congr_fderiv (by ext y; simp)
  refine ((hu.inner ℝ hv).const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext y; change (1 / 2 : ℝ) * (⟪x - exp6Mean i, T y⟫_ℝ + ⟪y, T (x - exp6Mean i)⟫_ℝ) =
      ⟪T (x - exp6Mean i), y⟫_ℝ
    linarith [inner_exp6Prec_symm i (x - exp6Mean i) y, real_inner_comm y (T (x - exp6Mean i))])
private lemma gradient_exp6Potential (i : Fin 2) (x : E2) :
    gradient (exp6Potential i) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) (x - exp6Mean i) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_exp6Potential i x)).gradient
private lemma exp6Q_of_ne (x : E2) {i j : Fin 2} (hij : i ≠ j) :
    exp6Q x i j = exp6Weights j * Real.exp (-exp6Potential j x) := by simp [exp6Q_apply, hij]
private lemma exp6Q_diag (x : E2) (i : Fin 2) : exp6Q x i i =
    -∑ k ∈ Finset.univ.erase i, exp6Weights k * Real.exp (-exp6Potential k x) := by
  simp [exp6Q_apply]
private lemma exp6Q_diag_eq (x : E2) (i : Fin 2) :
    exp6Q x i i = -(exp6Weights (i + 1) * Real.exp (-exp6Potential (i + 1) x)) := by
  rw [exp6Q_diag]; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]; rfl
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]; rfl
private lemma contDiff_exp6Q {n : WithTop ℕ∞} (i j : Fin 2) :
    ContDiff ℝ n (fun x ↦ exp6Q x i j) := by
  have hr (k : Fin 2) : ContDiff ℝ n (fun x ↦ exp6Weights k * Real.exp (-exp6Potential k x)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_exp6Potential k).neg)
  by_cases hij : i = j
  · subst hij; rw [funext fun x ↦ exp6Q_diag x i]; exact (ContDiff.sum fun k _ ↦ hr k).neg
  · rw [funext fun x ↦ exp6Q_of_ne x hij]; exact hr j
private lemma isMarkovSwitchingMatrix_exp6Q : IsMarkovSwitchingMatrix exp6Q := fun x ↦ by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [exp6Q_of_ne x hij]; exact (mul_pos (exp6Weights_pos j) (Real.exp_pos _)).le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exp6Q_diag,
      Finset.sum_congr rfl fun j hj ↦ exp6Q_of_ne x (Finset.ne_of_mem_erase hj).symm]; ring
private lemma exp6Q_abs_le_one (i j : Fin 2) (x : E2) : |exp6Q x i j| ≤ 1 := by
  have hr (k : Fin 2) : exp6Weights k * Real.exp (-exp6Potential k x) ≤ 1 := by
    have hexp : Real.exp (-exp6Potential k x) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [exp6Potential_nonneg k x])
    have hw : exp6Weights k ≤ 1 := by fin_cases k <;> simp <;> norm_num
    nlinarith [exp6Weights_pos k]
  by_cases hij : i = j
  · subst hij; rw [exp6Q_diag_eq, abs_neg,
      abs_of_pos (mul_pos (exp6Weights_pos _) (Real.exp_pos _))]; exact hr (i + 1)
  · rw [exp6Q_of_ne x hij, abs_of_pos (mul_pos (exp6Weights_pos j) (Real.exp_pos _))]; exact hr j
private lemma exp6Q_offDiag_lipschitz {k l : Fin 2} (hkl : k ≠ l) (x y : E2) :
    |exp6Q x k l - exp6Q y k l| ≤ exp6Lq * ‖x - y‖ := by
  let r : E2 → ℝ := fun z ↦ exp6Weights l * Real.exp (-exp6Potential l z)
  rw [exp6Q_of_ne x hkl, exp6Q_of_ne y hkl, ← Real.norm_eq_abs, show exp6Lq = 5 from rfl]
  have hfd : ∀ z, HasFDerivAt r (InnerProductSpace.toDual ℝ E2
      ((-r z) • gradient (exp6Potential l) z)) z := fun z ↦ by
    have hU := hasFDerivAt_exp6Potential l z; rw [← gradient_exp6Potential l z] at hU
    have hfd₀ :=
      ((Real.hasDerivAt_exp (-exp6Potential l z)).comp_hasFDerivAt z hU.neg).const_mul
        (exp6Weights l)
    exact hfd₀.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [r]; ring)
  have hbound : ∀ z ∈ (Set.univ : Set E2), ‖fderiv ℝ r z‖ ≤ 5 := fun z _ ↦ by
    rw [(hfd z).fderiv, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos (exp6Weights_pos l) (Real.exp_pos _))]
    let u := ‖z - exp6Mean l‖
    have hu_exp : u * Real.exp (-(1 / 5 : ℝ) * u ^ 2) ≤ 2 := by
      have hexp1 : u ≤ 2 * Real.exp ((1 / 5 : ℝ) * u ^ 2) := by
        nlinarith [sq_nonneg (u - 5 / 4), Real.add_one_le_exp ((1 / 5 : ℝ) * u ^ 2)]
      have hmul := mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos (-(1 / 5 : ℝ) * u ^ 2)).le
      rwa [mul_assoc, ← Real.exp_add, show (1 / 5 : ℝ) * u ^ 2 + -(1 / 5 : ℝ) * u ^ 2 = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    have hexp_le : Real.exp (-exp6Potential l z) ≤ Real.exp (-(1 / 5 : ℝ) * u ^ 2) :=
      Real.exp_le_exp.mpr (by dsimp [u]; linarith [exp6Potential_lower l z])
    have hgrad_le : ‖gradient (exp6Potential l) z‖ ≤ 3 * u := by
      rw [gradient_exp6Potential]; exact norm_exp6Prec_apply_le l (z - exp6Mean l)
    have h1 : r z ≤ (7 / 10) * Real.exp (-(1 / 5 : ℝ) * u ^ 2) := mul_le_mul
      (by fin_cases l <;> simp; norm_num) hexp_le (Real.exp_pos _).le (by norm_num)
    nlinarith [mul_le_mul h1 hgrad_le (norm_nonneg _) (by positivity)]
  simpa [r, norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hfd z).differentiableAt) hbound (mem_univ y) (mem_univ x)

/-- Verification of `IsAssumption1` for the Section 6 bivariate Gaussian mixture. -/
theorem isAssumption1_exp6 : IsAssumption1 exp6Potential exp6Q exp6L exp6Lq exp6QBound := by
  rw [isAssumption1_iff]
  refine ⟨by norm_num [exp6L], by norm_num [exp6Lq], by norm_num [exp6QBound],
    fun k ↦ contDiff_exp6Potential k, fun k x y ↦ ?_, isMarkovSwitchingMatrix_exp6Q,
    fun k l x y hkl ↦ exp6Q_offDiag_lipschitz hkl x y, fun k l x ↦ exp6Q_abs_le_one k l x⟩
  rw [gradient_exp6Potential, gradient_exp6Potential, ← map_sub,
    show x - exp6Mean k - (y - exp6Mean k) = x - y by abel, show exp6L = 3 from rfl]
  exact norm_exp6Prec_apply_le k (x - y)

/-- Verification of `IsAssumption2` for the Section 6 bivariate Gaussian mixture. -/
theorem isAssumption2_exp6 : IsAssumption2 exp6Potential exp6Q exp6Kappa exp6Ell := by
  rw [isAssumption2_iff]; refine ⟨by norm_num [exp6Kappa], fun i x ↦ ?_, fun i j x hij ↦ ?_⟩
  · rw [gradient_exp6Potential, map_sub, inner_sub_right, show exp6Kappa = 1 / 5 from rfl,
      show exp6Ell = 60 from rfl]
    let Tm := Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec i) (exp6Mean i)
    have hm_sq : ‖exp6Mean i‖ ^ 2 ≤ 5 := by
      rw [norm_sq_euclid2]; fin_cases i <;> simp [exp6Mean] <;> norm_num
    have hTm_sq : ‖Tm‖ ^ 2 ≤ 45 := by
      nlinarith [norm_exp6Prec_apply_le i (exp6Mean i), norm_nonneg Tm, norm_nonneg (exp6Mean i)]
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm x Tm)
    nlinarith [exp6Prec_quad_lower i x, sq_nonneg ((1 / 5 : ℝ) * ‖x‖ - (5 / 2 : ℝ) * ‖Tm‖),
      sq_nonneg ((2 / 5 : ℝ) * ‖x‖ - ‖Tm‖)]
  · rw [exp6Q_of_ne x hij]; exact mul_pos (exp6Weights_pos j) (Real.exp_pos _)
/-- Detailed balance of `exp6Q` with respect to `(exp6Potential, exp6Weights)`. -/
theorem satisfiesDetailedBalance_exp6 :
    SatisfiesDetailedBalance exp6Potential exp6Weights exp6Q := by
  rw [satisfiesDetailedBalance_iff]; intro x i j hij
  rw [exp6Q_of_ne x hij.symm, exp6Q_of_ne x hij]; ring
/-- Stationarity of `exp6Q` with respect to `(exp6Potential, exp6Weights)`. -/
theorem isStationarySwitching_exp6 : IsStationarySwitching exp6Potential exp6Weights exp6Q :=
  satisfiesDetailedBalance_exp6.isStationarySwitching isMarkovSwitchingMatrix_exp6Q
/-- Strict positivity of the normalizing constant `partitionZ` for the Section 6 mixture. -/
theorem partitionZ_exp6_pos : 0 < partitionZ exp6Potential exp6Weights :=
  partitionZ_pos isAssumption1_exp6 isAssumption2_exp6 exp6Weights_pos
/-- `targetMeasure exp6Potential exp6Weights` is a probability measure on `RegimeState 2 2`. -/
theorem isProbabilityMeasure_targetMeasure_exp6 :
    IsProbabilityMeasure (targetMeasure exp6Potential exp6Weights) :=
  isProbabilityMeasure_targetMeasure isAssumption1_exp6 isAssumption2_exp6 exp6Weights_pos

private lemma norm_iteratedFDeriv_exp6Potential_le (j : Fin 2) (k : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ k (exp6Potential j) x‖ ≤ 60 * (1 + ‖x‖) ^ 2 := by
  have hm : ‖exp6Mean j‖ ≤ 3 := by
    have hsq : ‖exp6Mean j‖ ^ 2 ≤ 9 := by
      rw [norm_sq_euclid2]; fin_cases j <;> simp [exp6Mean] <;> norm_num
    nlinarith [norm_nonneg (exp6Mean j)]
  have hxm : ‖x - exp6Mean j‖ ≤ 4 * (1 + ‖x‖) := by
    linarith [norm_sub_le x (exp6Mean j), norm_nonneg x]
  let dualCLM := (InnerProductSpace.toDual ℝ E2).toContinuousLinearEquiv.toContinuousLinearMap
  let L := dualCLM.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec j))
  have hfderiv2_eq : fderiv ℝ (fderiv ℝ (exp6Potential j)) = fun _ ↦ L := by
    have hf1 : fderiv ℝ (exp6Potential j) = fun y ↦ L y - L (exp6Mean j) := by
      ext y v; rw [(hasFDerivAt_exp6Potential j y).fderiv]; simp [L, dualCLM, map_sub]
    ext y u v; rw [hf1, (L.hasFDerivAt.sub_const _).fderiv]
  have hL_norm : ‖L‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ by
    change ‖(InnerProductSpace.toDual ℝ E2) (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec j) y)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]; exact norm_exp6Prec_apply_le j y
  have h1_le : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  rcases k with _ | _ | _ | k
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (exp6Potential_nonneg j x),
      exp6Potential_def]
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (x - exp6Mean j)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (exp6Prec j) (x - exp6Mean j)))
    nlinarith [norm_exp6Prec_apply_le j (x - exp6Mean j), norm_nonneg (x - exp6Mean j)]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      ← TauCeti.norm_gradient_eq_norm_fderiv, gradient_exp6Potential]
    nlinarith [norm_exp6Prec_apply_le j (x - exp6Mean j), norm_nonneg x]
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfderiv2_eq,
      norm_iteratedFDeriv_zero]; nlinarith
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hfderiv2_eq,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; positivity
private lemma norm_iteratedFDeriv_exp_neg_exp6Potential_le (j : Fin 2) (k : ℕ) (x : E2) :
    ‖iteratedFDeriv ℝ k (fun y ↦ Real.exp (-exp6Potential j y)) x‖ ≤
      (k.factorial : ℝ) * (60 * (1 + ‖x‖) ^ 2) ^ k := by
  let D : ℝ := 60 * (1 + ‖x‖) ^ 2; have h1D : 1 ≤ D := by dsimp [D]; nlinarith [norm_nonneg x]
  have hg_bound : ∀ i ≤ k, ‖iteratedFDeriv ℝ i Real.exp (-exp6Potential j x)‖ ≤ 1 := fun i _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hexp_d := congrFun (iteratedDeriv_exp_const_mul i 1) (-exp6Potential j x)
    simp only [one_pow, one_mul] at hexp_d
    rw [hexp_d, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [exp6Potential_nonneg j x])
  have hf_bound : ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDeriv ℝ i (-exp6Potential j) x‖ ≤ D ^ i := fun i hi1 _ ↦ by
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact (norm_iteratedFDeriv_exp6Potential_le j i x).trans (le_self_pow₀ h1D (by omega))
  simpa [Function.comp_def, D] using norm_iteratedFDeriv_comp_le (N := (⊤ : ℕ∞ω))
    Real.contDiff_exp (contDiff_exp6Potential j).neg (by simp) x hg_bound hf_bound
private lemma derivPolyFactor_exp6_le : ∃ C_dpf > 0, ∀ q : PhaseSpace 2,
    derivPolyFactor exp6Potential exp6Q q ≤ C_dpf * (1 + ‖q.1‖ + ‖q.2‖) ^ 16 := by
  let C_k : ℕ → ℝ := fun k ↦ 120 + 8 * ((k.factorial : ℝ) * 60 ^ k)
  refine ⟨3 + ∑ k ∈ Finset.range 9, C_k k, by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range 9) ↦
      show (0 : ℝ) ≤ C_k k by dsimp only [C_k]; positivity], fun q ↦ ?_⟩
  let B : ℝ := 1 + ‖q.1‖ + ‖q.2‖
  have h1B : 1 ≤ B := by dsimp only [B]; linarith [norm_nonneg q.1, norm_nonneg q.2]
  have hxB : 1 + ‖q.1‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg q.2]
  have hlin : 1 + ‖q.1‖ + ‖q.2‖ ≤ 3 * B ^ 16 := by
    have hB16 : B ≤ B ^ 16 := le_self_pow₀ h1B (by norm_num); dsimp only [B] at hB16 ⊢; linarith
  have hk_bound : ∀ k ∈ Finset.range 9,
      (∑ j : Fin 2, ‖iteratedFDeriv ℝ k (exp6Potential j) q.1‖) +
        ∑ a : Fin 2, ∑ b : Fin 2, ‖iteratedFDeriv ℝ k (fun x ↦ exp6Q x a b) q.1‖ ≤
        C_k k * B ^ 16 := fun k hk ↦ by
    have hk8 : k ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow2k : ((1 + ‖q.1‖) ^ 2) ^ k ≤ B ^ 16 := by
      rw [← pow_mul]; exact (pow_le_pow_left₀ (by positivity) hxB (2 * k)).trans
        (pow_le_pow_right₀ h1B (by omega))
    have hU_sum : ∑ j : Fin 2, ‖iteratedFDeriv ℝ k (exp6Potential j) q.1‖ ≤ 120 * B ^ 16 := by
      have hpow2 : (1 + ‖q.1‖) ^ 2 ≤ B ^ 16 :=
        (pow_le_pow_left₀ (by positivity) hxB 2).trans (pow_le_pow_right₀ h1B (by norm_num))
      rw [Fin.sum_univ_two]; nlinarith [norm_iteratedFDeriv_exp6Potential_le 0 k q.1,
        norm_iteratedFDeriv_exp6Potential_le 1 k q.1]
    have hrate_le (j : Fin 2) :
        ‖iteratedFDeriv ℝ k (fun x ↦ exp6Weights j * Real.exp (-exp6Potential j x)) q.1‖ ≤
          (k.factorial : ℝ) * 60 ^ k * B ^ 16 := by
      have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y ↦ Real.exp (-exp6Potential j y)) q.1 :=
        ((Real.contDiff_exp.comp (contDiff_exp6Potential (n := (⊤ : ℕ∞)) j).neg).contDiffAt).of_le
          (by exact_mod_cast le_top)
      change ‖iteratedFDeriv ℝ k (fun x ↦ exp6Weights j • Real.exp (-exp6Potential j x)) q.1‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul,
        Real.norm_of_nonneg (exp6Weights_pos j).le]
      have hw1 : exp6Weights j ≤ 1 := by fin_cases j <;> simp <;> norm_num
      have hexp := norm_iteratedFDeriv_exp_neg_exp6Potential_le j k q.1; rw [mul_pow] at hexp
      linarith [mul_le_mul hw1 hexp (norm_nonneg _) zero_le_one,
        mul_le_mul_of_nonneg_left hpow2k (show 0 ≤ (k.factorial : ℝ) * 60 ^ k by positivity)]
    have hQ_entry (a b : Fin 2) : ‖iteratedFDeriv ℝ k (fun x ↦ exp6Q x a b) q.1‖ ≤
        2 * ((k.factorial : ℝ) * 60 ^ k * B ^ 16) := by
      have hpos : (0 : ℝ) ≤ (k.factorial : ℝ) * 60 ^ k * B ^ 16 := by positivity
      by_cases hab : a = b
      · subst hab; rw [show (fun x ↦ exp6Q x a a) =
            -(fun x ↦ exp6Weights (a + 1) * Real.exp (-exp6Potential (a + 1) x)) from
            funext fun x ↦ exp6Q_diag_eq x a, iteratedFDeriv_neg_apply, norm_neg]
        linarith [hrate_le (a + 1)]
      · rw [funext fun x ↦ exp6Q_of_ne x hab]; linarith [hrate_le b]
    have hQ_sum : ∑ a : Fin 2, ∑ b : Fin 2, ‖iteratedFDeriv ℝ k (fun x ↦ exp6Q x a b) q.1‖ ≤
        8 * ((k.factorial : ℝ) * 60 ^ k * B ^ 16) := by
      simp only [Fin.sum_univ_two]
      linarith [hQ_entry 0 0, hQ_entry 0 1, hQ_entry 1 0, hQ_entry 1 1]
    dsimp only [C_k]; linarith [hU_sum, hQ_sum]
  rw [derivPolyFactor_def]; have hsum := Finset.sum_le_sum hk_bound
  rw [← Finset.sum_mul] at hsum; linarith
private lemma integrable_norm_pow_gaussian_vel2 (M : ℕ) :
    Integrable (fun v : E2 ↦ ‖v‖ ^ M * Real.exp (-‖v‖ ^ 2 / 2)) volume := by
  let U0 : Fin 1 → E2 → ℝ := fun _ v ↦ ‖v‖ ^ 2 / 2; let Q0 : E2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  have hgrad0 : ∀ v, gradient (U0 0) v = v := fun v ↦ by
    simpa [U0, div_eq_inv_mul, mul_comm] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 v
  have h1 : IsAssumption1 U0 Q0 1 1 0 := isAssumption1_iff.mpr ⟨zero_lt_one, zero_lt_one, le_rfl,
    fun _ ↦ (contDiff_norm_sq ℝ).div_const 2, fun _ x y ↦ by rw [hgrad0, hgrad0, one_mul],
    fun _ ↦ Matrix.isMarkovGenerator_zero, fun k l _ _ hkl ↦ absurd (Subsingleton.elim k l) hkl,
    fun _ _ _ ↦ by simp [Q0]⟩
  have h2 : IsAssumption2 U0 Q0 1 0 := isAssumption2_iff.mpr ⟨zero_lt_one,
    fun _ v ↦ by rw [hgrad0, real_inner_self_eq_norm_sq]; linarith,
    fun i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩
  simpa [U0, neg_div] using integrable_norm_pow_mul_exp_neg_potential h1 h2 M 0
/-- Verification of `IsAssumption3` for `(exp6Potential, exp6Q)` for arbitrary quadratic Lyapunov
parameters `(a, b, c)`. -/
theorem isAssumption3_exp6 (a b c : ℝ) : IsAssumption3 exp6Potential exp6Q a b c := by
  rw [isAssumption3_iff]
  refine ⟨fun i ↦ contDiff_exp6Potential i, fun i j ↦ contDiff_exp6Q i j, fun N i ↦ ?_⟩
  obtain ⟨C_dpf, hC_pos, hdpf⟩ := derivPolyFactor_exp6_le
  let C_W : ℝ := 1 + |a| + |b| + |c|
  have hW_bound (p : PhaseSpace 2) : |lyapunovW a b c p| ≤ C_W * (1 + ‖p.1‖ + ‖p.2‖) ^ 2 := by
    rw [lyapunovW_apply, lyapunovQuad_apply]; let S : ℝ := (1 + ‖p.1‖ + ‖p.2‖) ^ 2
    have hcs : |c * ⟪p.1, p.2⟫_ℝ| ≤ |c| * (‖p.1‖ * ‖p.2‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)
    have htri : |1 + (a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * ⟪p.1, p.2⟫_ℝ)| ≤
        1 + |a| * ‖p.1‖ ^ 2 + |b| * ‖p.2‖ ^ 2 + |c| * (‖p.1‖ * ‖p.2‖) := by
      have ha : |a * ‖p.1‖ ^ 2| = |a| * ‖p.1‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p.1‖)]
      have hb : |b * ‖p.2‖ ^ 2| = |b| * ‖p.2‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p.2‖)]
      linarith [abs_add_le (1 : ℝ) (a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2 + c * ⟪p.1, p.2⟫_ℝ),
        abs_add_le (a * ‖p.1‖ ^ 2 + b * ‖p.2‖ ^ 2) (c * ⟪p.1, p.2⟫_ℝ),
        abs_add_le (a * ‖p.1‖ ^ 2) (b * ‖p.2‖ ^ 2), (abs_one : |(1 : ℝ)| = 1)]
    have hS0 : 1 ≤ S ∧ ‖p.1‖ ^ 2 ≤ S ∧ ‖p.2‖ ^ 2 ≤ S ∧ ‖p.1‖ * ‖p.2‖ ≤ S := by
      dsimp only [S]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    change _ ≤ C_W * S; dsimp only [C_W]
    nlinarith [hS0.1, hS0.2.1, hS0.2.2.1, hS0.2.2.2, abs_nonneg a, abs_nonneg b, abs_nonneg c]
  let K : ℕ := 16 * N + 2
  have h1u (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ K ≤ (2 : ℝ) ^ K * (1 + u ^ K) := by
    rcases le_total u 1 with h | h
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + u ≤ 2) K).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hu K]))
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + u ≤ 2 * u) K).trans
        (by rw [mul_pow]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity])
  let C_tot : ℝ := C_dpf ^ N * C_W * (2 : ℝ) ^ K * (2 : ℝ) ^ K
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  have hx_int : Integrable (fun x : E2 ↦
      C_tot * ((1 + ‖x‖ ^ K) * Real.exp (-exp6Potential i x))) volume :=
    (((integrable_exp_neg_potential isAssumption1_exp6 isAssumption2_exp6 i).add
      (integrable_norm_pow_mul_exp_neg_potential isAssumption1_exp6 isAssumption2_exp6 K
        i)).const_mul C_tot).congr (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have hv_int : Integrable (fun v : E2 ↦ (1 + ‖v‖ ^ K) * Real.exp (-‖v‖ ^ 2 / 2)) volume :=
    (integrable_gaussian_velocity.add (integrable_norm_pow_gaussian_vel2 K)).congr
      (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
  have hmaj_int : Integrable (fun p : PhaseSpace 2 ↦ C_tot *
      ((1 + ‖p.1‖ ^ K) * Real.exp (-exp6Potential i p.1)) *
      ((1 + ‖p.2‖ ^ K) * Real.exp (-‖p.2‖ ^ 2 / 2))) volume := by
    rw [Measure.volume_eq_prod]; exact hx_int.mul_prod hv_int
  have hcont : Continuous (fun p : PhaseSpace 2 ↦ derivPolyFactor exp6Potential exp6Q p ^ N *
      lyapunovW a b c p * Real.exp (-exp6Potential i p.1 - ‖p.2‖ ^ 2 / 2)) :=
    (((continuous_derivPolyFactor (fun j ↦ contDiff_exp6Potential j)
      (fun j l ↦ contDiff_exp6Q j l)).pow N).mul (continuous_lyapunovW a b c)).mul
      (Real.continuous_exp.comp (((contDiff_exp6Potential (n := (⊤ : ℕ∞)) i).continuous.comp
        continuous_fst).neg.sub (((continuous_norm.comp continuous_snd).pow 2).div_const 2)))
  refine hmaj_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (pow_pos (derivPolyFactor_pos exp6Potential exp6Q p) N),
    abs_of_pos (Real.exp_pos _), show Real.exp (-exp6Potential i p.1 - ‖p.2‖ ^ 2 / 2) =
      Real.exp (-exp6Potential i p.1) * Real.exp (-‖p.2‖ ^ 2 / 2) by
        rw [sub_eq_add_neg, ← neg_div, Real.exp_add]]
  have hdpf_N : derivPolyFactor exp6Potential exp6Q p ^ N ≤
      C_dpf ^ N * (1 + ‖p.1‖ + ‖p.2‖) ^ (16 * N) := by
    simpa [mul_pow, ← pow_mul] using pow_le_pow_left₀ (derivPolyFactor_pos _ _ p).le (hdpf p) N
  have hprod_B : derivPolyFactor exp6Potential exp6Q p ^ N * |lyapunovW a b c p| ≤
      C_dpf ^ N * C_W * (1 + ‖p.1‖ + ‖p.2‖) ^ K := by
    simpa [K, pow_add, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul hdpf_N (hW_bound p) (abs_nonneg _) (by positivity)
  have hsplit : (1 + ‖p.1‖ + ‖p.2‖) ^ K ≤
      (2 : ℝ) ^ K * (2 : ℝ) ^ K * ((1 + ‖p.1‖ ^ K) * (1 + ‖p.2‖ ^ K)) := by
    have hmul : (1 + ‖p.1‖ + ‖p.2‖) ^ K ≤ (1 + ‖p.1‖) ^ K * (1 + ‖p.2‖) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]) K
    exact hmul.trans ((mul_le_mul (h1u ‖p.1‖ (norm_nonneg _)) (h1u ‖p.2‖ (norm_nonneg _))
      (by positivity) (by positivity)).trans_eq (by ring))
  have hstep1 : derivPolyFactor exp6Potential exp6Q p ^ N * |lyapunovW a b c p| ≤
      C_tot * ((1 + ‖p.1‖ ^ K) * (1 + ‖p.2‖ ^ K)) := by
    dsimp only [C_tot]; rw [mul_assoc (C_dpf ^ N * C_W) ((2 : ℝ) ^ K) ((2 : ℝ) ^ K), mul_assoc]
    exact hprod_B.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
  exact (mul_le_mul_of_nonneg_right hstep1 (by positivity)).trans_eq (by ring)

/-- Angle range `0 < exp6Phi ∧ exp6Phi ≤ π / 2` for `exp6Phi = π / 4`. -/
theorem exp6Phi_bounds : 0 < exp6Phi ∧ exp6Phi ≤ Real.pi / 2 := by
  rw [exp6Phi_def]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
/-- Verification of `LambdaCondition` on the Section 6 bivariate Gaussian mixture. -/
theorem lambdaCondition_exp6 : LambdaCondition exp6L exp6Kappa exp6Phi exp6Lam :=
  lambdaCondition_iff.mpr ⟨exp6Phi_bounds.1, exp6Phi_bounds.2, by rw [exp6Lam]; linarith⟩
/-- Joint non-vacuity witness showing that all standing regularity, coercivity, detailed-balance,
polynomial-decay, probability-target, and refreshment-rate hypotheses hold simultaneously on the
Section 6 two-component bivariate Gaussian mixture. -/
theorem exists_section6_gaussian_mixture_joint_witness :
    (∀ i, 0 < exp6Weights i) ∧ IsAssumption1 exp6Potential exp6Q exp6L exp6Lq exp6QBound ∧
      IsAssumption2 exp6Potential exp6Q exp6Kappa exp6Ell ∧
      SatisfiesDetailedBalance exp6Potential exp6Weights exp6Q ∧
      IsStationarySwitching exp6Potential exp6Weights exp6Q ∧
      0 < partitionZ exp6Potential exp6Weights ∧
      IsProbabilityMeasure (targetMeasure exp6Potential exp6Weights) ∧
      LambdaCondition exp6L exp6Kappa exp6Phi exp6Lam ∧
      IsAssumption3 exp6Potential exp6Q (lyapA exp6L exp6Kappa exp6Phi exp6Lam) lyapB
        (lyapC exp6L exp6Kappa exp6Phi exp6Lam) :=
  ⟨exp6Weights_pos, isAssumption1_exp6, isAssumption2_exp6, satisfiesDetailedBalance_exp6,
    isStationarySwitching_exp6, partitionZ_exp6_pos, isProbabilityMeasure_targetMeasure_exp6,
    lambdaCondition_exp6, isAssumption3_exp6 _ _ _⟩

/-! ### 2. Counterexample for the `1 / 2` Splitting-Defect Formula (`main.tex:1264`) -/

section Erratum1264
variable {d m : ℕ}
/-- Primal splitting operator written with the `1 / 2` coefficient on `[B, [B, E]]` appearing in
line 1264 of `arXiv:2606.13234v1` (in place of the sharp `1 / 12` coefficient in `opS_cal`). -/
def opS_cal_paperTypo (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  (1 / 2 : ℝ) • commOp (opB U) (commOp (opB U) (opE φ lam)) f -
  (1 / 24 : ℝ) • commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f +
  (1 / 12 : ℝ) • commOp (fun h ↦ opB U h + opE φ lam h)
    (commOp (fun h ↦ opB U h + opE φ lam h) (opS Q)) f -
  (1 / 24 : ℝ) • commOp (opS Q) (commOp (opS Q) (fun h ↦ opB U h + opE φ lam h)) f
/-- Definitional unfolding of `opS_cal_paperTypo`. -/
theorem opS_cal_paperTypo_def (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) : opS_cal_paperTypo U Q φ lam f =
    (1 / 2 : ℝ) • commOp (opB U) (commOp (opB U) (opE φ lam)) f -
    (1 / 24 : ℝ) • commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f +
    (1 / 12 : ℝ) • commOp (fun h ↦ opB U h + opE φ lam h)
      (commOp (fun h ↦ opB U h + opE φ lam h) (opS Q)) f -
    (1 / 24 : ℝ) • commOp (opS Q) (commOp (opS Q) (fun h ↦ opB U h + opE φ lam h)) f := rfl
/-- Pointwise evaluation of `opS_cal_paperTypo`. -/
@[simp, grind =] theorem opS_cal_paperTypo_apply (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) : opS_cal_paperTypo U Q φ lam f z =
    (1 / 2 : ℝ) * commOp (opB U) (commOp (opB U) (opE φ lam)) f z -
    (1 / 24 : ℝ) * commOp (opE φ lam) (commOp (opE φ lam) (opB U)) f z +
    (1 / 12 : ℝ) * commOp (fun h ↦ opB U h + opE φ lam h)
      (commOp (fun h ↦ opB U h + opE φ lam h) (opS Q)) f z -
    (1 / 24 : ℝ) * commOp (opS Q) (commOp (opS Q) (fun h ↦ opB U h + opE φ lam h)) f z := rfl
/-- Exact pointwise difference `opS_cal - opS_cal_paperTypo = -(5 / 12) [B, [B, E]]`. -/
theorem opS_cal_sub_paperTypo (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam : ℝ)
    (f : RegimeState d m → ℝ) (z : RegimeState d m) :
    opS_cal U Q φ lam f z - opS_cal_paperTypo U Q φ lam f z =
      -(5 / 12 : ℝ) * commOp (opB U) (commOp (opB U) (opE φ lam)) f z := by
  rw [opS_cal_apply, opS_cal_paperTypo_apply]; ring
/-- Third-order operator Taylor polynomial `I + s F + (s² / 2) F² + (s³ / 6) F³`. -/
def erratum1264Taylor3 {X : Type*} (F : (X → ℝ) → (X → ℝ)) (s : ℝ) (g : X → ℝ) (z : X) : ℝ :=
  g z + s * F g z + (s ^ 2 / 2) * F (F g) z + (s ^ 3 / 6) * F (F (F g)) z
/-- Five-stage symmetric splitting Taylor composition `T_S(h/2) T_E(h/2) T_B(h) T_E(h/2) T_S(h/2)`
analyzed in lines 1250–1265 of `arXiv:2606.13234v1`. -/
def erratum1264SebesTaylor (U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ) (φ lam h : ℝ)
    (f : RegimeState d m → ℝ) : RegimeState d m → ℝ :=
  erratum1264Taylor3 (opS Q) (h / 2) (erratum1264Taylor3 (opE φ lam) (h / 2)
    (erratum1264Taylor3 (opB U) h (erratum1264Taylor3 (opE φ lam) (h / 2)
      (erratum1264Taylor3 (opS Q) (h / 2) f))))
end Erratum1264

/-- Full-refreshment angle `φ = π / 2` used in the erratum counterexample. -/
def erratum1264Phi : ℝ := Real.pi / 2
/-- Refreshment rate `λ = 100` satisfying `LambdaCondition` on the Section 6 witness. -/
def erratum1264Lam : ℝ := 100
/-- Verification of `LambdaCondition` for `(exp6L, exp6Kappa, π / 2, 100)`. -/
theorem lambdaCondition_erratum1264 :
    LambdaCondition exp6L exp6Kappa erratum1264Phi erratum1264Lam := by
  rw [lambdaCondition_iff, show erratum1264Phi = Real.pi / 2 from rfl,
    show erratum1264Lam = 100 from rfl, show exp6L = 3 from rfl, show exp6Kappa = 1 / 5 from rfl,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsk : (1 / 3 : ℝ) < Real.sqrt (1 / 5) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨by linarith [Real.pi_pos], le_rfl, max_lt ?_ ?_⟩
  · rw [one_pow, div_one, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [sub_zero, mul_one, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]; nlinarith
/-- Smooth radial bump on `ℝ²` equal to `1` on `closedBall 0 2` and `0` off `ball 0 3`. -/
def erratum1264Bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨2, 3, by norm_num, by norm_num⟩
/-- Smooth compactly supported test function `f((x, v), i) = ψ(x) * (v₀ * ψ(v))`. -/
def erratum1264TestFn (z : RegimeState 2 2) : ℝ :=
  erratum1264Bump z.1.1 * (z.1.2 0 * erratum1264Bump z.1.2)
private lemma coord_eq_innerSL (k : Fin 2) (v : E2) :
    v k = innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) v := by
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; fin_cases k <;> simp
private lemma contDiff_coord_euclid2 {n : WithTop ℕ∞} (k : Fin 2) :
    ContDiff ℝ n (fun v : E2 ↦ v k) := by
  rw [show (fun v : E2 ↦ v k) = ⇑(innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) from
    funext (coord_eq_innerSL k)]; exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff
/-- Every regime slice of `erratum1264TestFn` is `C^∞`. -/
theorem contDiff_erratum1264TestFn (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace 2 ↦ erratum1264TestFn (p, i)) :=
  ((erratum1264Bump.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
    (((contDiff_coord_euclid2 0).comp contDiff_snd).mul
      ((erratum1264Bump.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd))
/-- Every regime slice of `erratum1264TestFn` has compact support on `PhaseSpace 2`. -/
theorem hasCompactSupport_erratum1264TestFn (i : Fin 2) :
    HasCompactSupport (fun p : PhaseSpace 2 ↦ erratum1264TestFn (p, i)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : PhaseSpace 2) 3) fun p hp ↦ ?_
  rw [Function.mem_support] at hp; rw [Metric.mem_closedBall, dist_zero_right, norm_phase_eq_max]
  refine max_le (by_contra fun hx ↦ hp ?_) (by_contra fun hv ↦ hp ?_)
  · rw [erratum1264TestFn, erratum1264Bump.zero_of_le_dist
      (by rw [dist_zero_right]; exact (not_le.mp hx).le), zero_mul]
  · have h0 : erratum1264Bump p.2 = 0 := erratum1264Bump.zero_of_le_dist
      (by rw [dist_zero_right]; exact (not_le.mp hv).le)
    rw [erratum1264TestFn, h0, mul_zero, mul_zero]
private lemma integral_stdGaussian_eq_zero_of_odd {k : E2 → ℝ} (hodd : ∀ w, k (-w) = -k w) :
    ∫ w, k w ∂(stdGaussian E2) = 0 := by
  let ρ : E2 → ℝ := fun w ↦ (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2)
  have hstd : stdGaussian E2 = volume.withDensity fun w ↦ ENNReal.ofReal (ρ w) := by
    simpa [ρ] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2))
  rw [hstd, TauCeti.Probability.integral_withDensity_ofReal
    (by dsimp [ρ]; fun_prop : Continuous ρ).aemeasurable
    (ae_of_all _ fun w ↦ by dsimp [ρ]; positivity)]
  have hneg := integral_neg_eq_self (fun w ↦ ρ w • k w) (volume : Measure E2)
  rw [show (fun w ↦ ρ (-w) • k (-w)) = fun w ↦ -(ρ w • k w) from funext fun w ↦ by
    simp [ρ, hodd w], integral_neg] at hneg; linarith
private lemma opR_half_pi_apply (g : RegimeState 2 2 → ℝ) (p : PhaseSpace 2) (i : Fin 2) :
    opR erratum1264Phi g (p, i) = ∫ w : E2, g ((p.1, w), i) ∂(stdGaussian E2) := by
  rw [opR_apply, show erratum1264Phi = Real.pi / 2 from rfl, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; simp
private lemma gradient_of_eq_on_ball {F : E2 → ℝ} {v : E2} {r : ℝ} (c₀ c₁ c : ℝ) (hv : ‖v‖ < r)
    (hF : ∀ w : E2, ‖w‖ < r → F w = c₀ * w 0 + c₁ * w 1 + c) :
    gradient F v = WithLp.toLp 2 ![c₀, c₁] := by
  have hev : F =ᶠ[𝓝 v] fun w ↦ innerSL ℝ (WithLp.toLp 2 ![c₀, c₁]) w + c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by rwa [Metric.mem_ball, dist_zero_right] : v ∈ Metric.ball 0 r)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [hF w hw, innerSL_apply_apply, inner_riemann_euclid2]; simp
  rw [hev.gradient_eq]; exact (hasGradientAt_iff_hasFDerivAt.mpr
    (((innerSL ℝ (WithLp.toLp 2 ![c₀, c₁])).hasFDerivAt.add_const c).congr_fderiv
      (by ext z; simp))).gradient
private lemma opB_of_eq_on_ball {U : Fin 2 → E2 → ℝ} {g : RegimeState 2 2 → ℝ}
    {x v : E2} {i : Fin 2} {r : ℝ} (c₀ c₁ c : ℝ) (hv : ‖v‖ < r)
    (hg : ∀ w, ‖w‖ < r → g ((x, w), i) = c₀ * w 0 + c₁ * w 1 + c) :
    opB U g ((x, v), i) = -(gradient (U i) x 0 * c₀ + gradient (U i) x 1 * c₁) := by
  rw [opB_apply, gradient_of_eq_on_ball (F := fun w ↦ g ((x, w), i)) c₀ c₁ c hv hg,
    inner_riemann_euclid2]; simp
private lemma opE_of_eq_on_ball {φ lam : ℝ} {g : RegimeState 2 2 → ℝ}
    {x v : E2} {i : Fin 2} {r : ℝ} (c₀ c₁ c : ℝ) (hx : ‖x‖ < r)
    (hg : ∀ y, ‖y‖ < r → g ((y, v), i) = c₀ * y 0 + c₁ * y 1 + c) : opE φ lam g ((x, v), i) =
      (v 0 * c₀ + v 1 * c₁) + lam * (opR φ g ((x, v), i) - g ((x, v), i)) := by
  rw [opE_apply, gradient_of_eq_on_ball (F := fun y ↦ g ((y, v), i)) c₀ c₁ c hx hg,
    inner_riemann_euclid2]; simp
private lemma opB_parity (U : Fin 2 → E2 → ℝ) {s : ℝ} {g : RegimeState 2 2 → ℝ}
    (hs : ∀ x v i, g ((x, -v), i) = s * g ((x, v), i)) (x v : E2) (i : Fin 2) :
    opB U g ((x, -v), i) = -s * opB U g ((x, v), i) := by
  let Lneg : E2 ≃ₗᵢ[ℝ] E2 := LinearIsometryEquiv.neg ℝ; let F : E2 → ℝ := fun w ↦ g ((x, w), i)
  have hgrad := TauCeti.gradient_comp_linearIsometryEquiv_right Lneg F v
  rw [show F ∘ Lneg = s • F from funext fun w ↦ hs x w i, TauCeti.gradient_const_smul,
    RCLike.conj_to_real] at hgrad
  have hv : gradient F (-v) = (-s) • gradient F v := by
    simpa [Lneg, neg_smul] using congrArg Neg.neg hgrad.symm
  simp only [opB_apply, F] at hv ⊢; simp only [hv, inner_smul_right]; ring
private lemma erratum1264Bump_eq_one_of_norm_lt_two {x : E2} (hx : ‖x‖ < 2) :
    erratum1264Bump x = 1 := erratum1264Bump.one_of_mem_closedBall
  (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.le)
private lemma opB_erratum1264TestFn_on_ball (x : E2) {v : E2} (hv : ‖v‖ < 2) (i : Fin 2) :
    opB exp6Potential erratum1264TestFn ((x, v), i) =
      -(gradient (exp6Potential i) x 0 * erratum1264Bump x) := by
  rw [opB_of_eq_on_ball (erratum1264Bump x) 0 0 hv fun w hw ↦ by
    simp [erratum1264TestFn, erratum1264Bump_eq_one_of_norm_lt_two hw]]; ring
private lemma gradient_exp6Potential_zero_coord0 (y : E2) :
    gradient (exp6Potential 0) y 0 = (50 / 99 : ℝ) * y 0 - (10 / 99 : ℝ) * y 1 - 40 / 99 := by
  rw [gradient_exp6Potential, (exp6Prec_clm_coords (y - exp6Mean 0)).1.1]; simp [exp6Mean]; ring
private lemma gradient_exp6Potential_at_origin :
    gradient (exp6Potential 0) 0 = WithLp.toLp 2 ![-40 / 99, -190 / 99] := by
  ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · rw [gradient_exp6Potential_zero_coord0]; simp; norm_num
  · rw [gradient_exp6Potential, (exp6Prec_clm_coords (0 - exp6Mean 0)).1.2]
    simp [exp6Mean]; norm_num

/-- Exact evaluation `[B, [B, E]] erratum1264TestFn ((0, 0), 0) = 200 / 9801` at `φ = π / 2`. -/
theorem commOp_B_B_E_erratum1264TestFn_eq (lam : ℝ) :
    commOp (opB exp6Potential) (commOp (opB exp6Potential) (opE erratum1264Phi lam))
      erratum1264TestFn ((0, 0), 0) = 200 / 9801 := by
  let U := exp6Potential; let f := erratum1264TestFn
  have hf_odd (x v : E2) (i : Fin 2) : f ((x, -v), i) = (-1 : ℝ) * f ((x, v), i) := by
    simp [f, erratum1264TestFn, erratum1264Bump.neg v]
  have hRf (p : PhaseSpace 2) (i : Fin 2) : opR erratum1264Phi f (p, i) = 0 := by
    rw [opR_half_pi_apply]
    exact integral_stdGaussian_eq_zero_of_odd fun w ↦ by simpa using hf_odd p.1 w i
  have hBf_even (x v : E2) (i : Fin 2) :
      opB U f ((x, -v), i) = (1 : ℝ) * opB U f ((x, v), i) := by
    simpa using opB_parity U hf_odd x v i
  have hRBBf : opR erratum1264Phi (opB U (opB U f)) ((0, 0), 0) = 0 := by
    rw [opR_half_pi_apply]
    exact integral_stdGaussian_eq_zero_of_odd fun w ↦ by simpa using opB_parity U hBf_even 0 w 0
  have h0_lt2 : ‖(0 : E2)‖ < 2 := by simp
  have h0_lt1 : ‖(0 : E2)‖ < 1 := by simp
  have hEBBf : opE erratum1264Phi lam (opB U (opB U f)) ((0, 0), 0) = 0 := by
    have hBBf_0 : opB U (opB U f) ((0, 0), 0) = 0 := by
      rw [opB_of_eq_on_ball 0 0 (-(gradient (U 0) 0 0 * erratum1264Bump 0)) h0_lt2
        fun w hw ↦ by simpa [U, f] using opB_erratum1264TestFn_on_ball 0 hw 0]; ring
    rw [opE_apply, inner_zero_left, hRBBf, hBBf_0]; ring
  have hEf_ball (x v : E2) (hx : ‖x‖ < 1) (hv : ‖v‖ < 1) :
      opE erratum1264Phi lam f ((x, v), 0) = -lam * v 0 := by
    rw [opE_of_eq_on_ball 0 0 (v 0) (by linarith : ‖x‖ < 2) fun y hy ↦ by
      simp [f, erratum1264TestFn, erratum1264Bump_eq_one_of_norm_lt_two hy,
        erratum1264Bump_eq_one_of_norm_lt_two (by linarith : ‖v‖ < 2)], hRf]
    simp [f, erratum1264TestFn, erratum1264Bump_eq_one_of_norm_lt_two (by linarith : ‖x‖ < 2),
      erratum1264Bump_eq_one_of_norm_lt_two (by linarith : ‖v‖ < 2)]
  have hBEf_ball (v : E2) (hv : ‖v‖ < 1) :
      opB U (opE erratum1264Phi lam f) ((0, v), 0) = lam * gradient (U 0) 0 0 := by
    rw [opB_of_eq_on_ball (-lam) 0 0 hv fun w hw ↦ by simpa using hEf_ball 0 w h0_lt1 hw]; ring
  let cR : ℝ := opR erratum1264Phi (opB U f) ((0, 0), 0)
  have hEBf_ball (v : E2) (hv : ‖v‖ < 1) : opE erratum1264Phi lam (opB U f) ((0, v), 0) =
      -(50 / 99 : ℝ) * v 0 + (10 / 99 : ℝ) * v 1 + lam * (cR - 40 / 99) := by
    have hcR_eq : opR erratum1264Phi (opB U f) ((0, v), 0) = cR := by
      dsimp only [cR]; rw [opR_half_pi_apply, opR_half_pi_apply]
    have hBf0 : opB U f ((0, v), 0) = 40 / 99 := by
      rw [show opB U f ((0, v), 0) = _ from opB_erratum1264TestFn_on_ball 0 (by linarith) 0,
        erratum1264Bump_eq_one_of_norm_lt_two h0_lt2, gradient_exp6Potential_zero_coord0 0]
      norm_num
    rw [opE_of_eq_on_ball (-(50 / 99)) (10 / 99) (40 / 99) h0_lt2 fun y hy ↦ by
      rw [show opB U f ((y, v), 0) = _ from opB_erratum1264TestFn_on_ball y (by linarith) 0,
        erratum1264Bump_eq_one_of_norm_lt_two hy, gradient_exp6Potential_zero_coord0 y]; ring,
      hcR_eq, hBf0]; ring
  have hBEBf : opB U (opE erratum1264Phi lam (opB U f)) ((0, 0), 0) = -100 / 9801 := by
    rw [opB_of_eq_on_ball (-(50 / 99)) (10 / 99) (lam * (cR - 40 / 99)) h0_lt1 hEBf_ball,
      show gradient (U 0) 0 = _ from gradient_exp6Potential_at_origin]; simp; norm_num
  have hB_commBE :
      opB U (commOp (opB U) (opE erratum1264Phi lam) f) ((0, 0), 0) = 100 / 9801 := by
    rw [opB_of_eq_on_ball (50 / 99) (-(10 / 99))
      (lam * gradient (U 0) 0 0 - lam * (cR - 40 / 99)) h0_lt1 fun w hw ↦ by
        rw [commOp_apply, hBEf_ball w hw, hEBf_ball w hw]; ring,
      show gradient (U 0) 0 = _ from gradient_exp6Potential_at_origin]; simp; norm_num
  rw [commOp_apply, commOp_apply, hB_commBE, hBEBf, hEBBf]; norm_num

/-- Non-vanishing of `[B, [B, E]] erratum1264TestFn ((0, 0), 0)`. -/
theorem commOp_B_B_E_erratum1264TestFn_ne_zero (lam : ℝ) :
    commOp (opB exp6Potential) (commOp (opB exp6Potential) (opE erratum1264Phi lam))
      erratum1264TestFn ((0, 0), 0) ≠ 0 := by
  rw [commOp_B_B_E_erratum1264TestFn_eq]; norm_num
/-- Disagreement between `opS_cal` (`1 / 12`) and `opS_cal_paperTypo` (`1 / 2`). -/
theorem opS_cal_ne_opS_cal_paperTypo_exp6 :
    opS_cal exp6Potential exp6Q erratum1264Phi erratum1264Lam erratum1264TestFn ((0, 0), 0) ≠
      opS_cal_paperTypo exp6Potential exp6Q erratum1264Phi erratum1264Lam
        erratum1264TestFn ((0, 0), 0) := fun heq ↦ by
  have hsub := opS_cal_sub_paperTypo exp6Potential exp6Q erratum1264Phi erratum1264Lam
    erratum1264TestFn ((0, 0), 0)
  rw [heq, sub_self, commOp_B_B_E_erratum1264TestFn_eq] at hsub; norm_num at hsub

/-! #### Invariant Separable Test Submodule and Five-Stage Taylor Remainder -/

private def IsVelFactor (b : E2 → ℝ) : Prop :=
  (ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b) ∨ ∃ r s : ℕ, b = fun v ↦ (v 0) ^ r * (v 1) ^ s
private def ErratumGenSet : Set (RegimeState 2 2 → ℝ) := {g | ∃ (a : E2 → Fin 2 → ℝ) (b : E2 → ℝ),
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ a x i)) ∧ IsVelFactor b ∧ g = fun z ↦ a z.1.1 z.2 * b z.1.2}
private def ErratumSubmodule : Submodule ℝ (RegimeState 2 2 → ℝ) := Submodule.span ℝ ErratumGenSet
private lemma contDiff_and_integrable_of_isVelFactor {b : E2 → ℝ} (hb : IsVelFactor b) :
    ContDiff ℝ (⊤ : ℕ∞) b ∧ Integrable b (stdGaussian E2) := by
  rcases hb with ⟨hcd, hsupp⟩ | ⟨r, s, rfl⟩
  · obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
    exact ⟨hcd, (integrable_const C).mono' hcd.continuous.aestronglyMeasurable
      (ae_of_all _ fun w ↦ hC w)⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 ↦ (v 0) ^ r * (v 1) ^ s) :=
      ((contDiff_coord_euclid2 0).pow r).mul ((contDiff_coord_euclid2 1).pow s)
    refine ⟨hcd, ?_⟩; by_cases hrs : r + s = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hrs; simp
    · have hmem := IsGaussian.memLp_id (stdGaussian E2) ((r + s : ℕ) : ℝ≥0) ENNReal.coe_ne_top
      have hint : Integrable (fun w : E2 ↦ ‖w‖ ^ (r + s)) (stdGaussian E2) := by
        simpa only [ENNReal.coe_toReal, NNReal.coe_natCast, id_eq, Real.rpow_natCast] using
          hmem.integrable_norm_rpow (by exact_mod_cast hrs) ENNReal.coe_ne_top
      refine hint.mono' hcd.continuous.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le w 0) r)
        (pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le w 1) s)
        (by positivity) (by positivity)
private lemma smooth_and_gaussIntegrable_of_mem {g : RegimeState 2 2 → ℝ}
    (hg : g ∈ ErratumSubmodule) : (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace 2 ↦ g (p, i))) ∧
      ∀ (x : E2) (i : Fin 2), Integrable (fun w ↦ g ((x, w), i)) (stdGaussian E2) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    obtain ⟨hb_cd, hb_int⟩ := contDiff_and_integrable_of_isVelFactor hb
    exact ⟨fun i ↦ ((ha i).comp contDiff_fst).mul (hb_cd.comp contDiff_snd),
      fun x i ↦ hb_int.const_mul (a x i)⟩
  · exact ⟨fun _ ↦ contDiff_const, fun _ _ ↦ integrable_zero _ _ _⟩
  · rintro _ _ _ _ ⟨hc₁, hi₁⟩ ⟨hc₂, hi₂⟩
    exact ⟨fun i ↦ (hc₁ i).add (hc₂ i), fun x i ↦ (hi₁ x i).add (hi₂ x i)⟩
  · rintro c _ _ ⟨hc, hi⟩; exact ⟨fun i ↦ contDiff_const.mul (hc i), fun x i ↦ (hi x i).smul c⟩
private lemma opB_add_on_sub {g₁ g₂ : RegimeState 2 2 → ℝ}
    (h₁ : g₁ ∈ ErratumSubmodule) (h₂ : g₂ ∈ ErratumSubmodule) :
    opB exp6Potential (g₁ + g₂) = opB exp6Potential g₁ + opB exp6Potential g₂ :=
  funext fun ⟨p, i⟩ ↦ opB_add exp6Potential
    ((((smooth_and_gaussIntegrable_of_mem h₁).1 i).differentiable (by simp)).comp
      ((differentiable_const p.1).prodMk differentiable_id) p.2)
    ((((smooth_and_gaussIntegrable_of_mem h₂).1 i).differentiable (by simp)).comp
      ((differentiable_const p.1).prodMk differentiable_id) p.2)
private lemma opE_add_on_sub {g₁ g₂ : RegimeState 2 2 → ℝ}
    (h₁ : g₁ ∈ ErratumSubmodule) (h₂ : g₂ ∈ ErratumSubmodule) :
    opE erratum1264Phi erratum1264Lam (g₁ + g₂) =
      opE erratum1264Phi erratum1264Lam g₁ + opE erratum1264Phi erratum1264Lam g₂ := by
  ext ⟨p, i⟩; obtain ⟨hc₁, hi₁⟩ := smooth_and_gaussIntegrable_of_mem h₁
  obtain ⟨hc₂, hi₂⟩ := smooth_and_gaussIntegrable_of_mem h₂
  exact opE_add erratum1264Phi erratum1264Lam
    (((hc₁ i).differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const p.2))
      p.1)
    (((hc₂ i).differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const p.2))
      p.1)
    (by simpa [erratum1264Phi] using hi₁ p.1 i) (by simpa [erratum1264Phi] using hi₂ p.1 i)
private lemma gradient_monomial_euclid2 (r s : ℕ) (v : E2) :
    gradient (fun w : E2 ↦ (w 0) ^ r * (w 1) ^ s) v = WithLp.toLp 2
      ![(r : ℝ) * (v 0) ^ (r - 1) * (v 1) ^ s, (v 0) ^ r * ((s : ℝ) * (v 1) ^ (s - 1))] := by
  let ℓ₀ := innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  let ℓ₁ := innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h0 : HasFDerivAt (fun w : E2 ↦ (w 0) ^ r) (((r : ℝ) * (v 0) ^ (r - 1)) • ℓ₀) v := by
    rw [show (fun w : E2 ↦ (w 0) ^ r) = (fun t : ℝ ↦ t ^ r) ∘ ℓ₀ from
      funext fun w ↦ by dsimp [Function.comp]; rw [← coord_eq_innerSL 0 w]]
    exact ((hasDerivAt_pow r (ℓ₀ v)).comp_hasFDerivAt v ℓ₀.hasFDerivAt).congr_fderiv
      (by rw [← coord_eq_innerSL 0 v])
  have h1 : HasFDerivAt (fun w : E2 ↦ (w 1) ^ s) (((s : ℝ) * (v 1) ^ (s - 1)) • ℓ₁) v := by
    rw [show (fun w : E2 ↦ (w 1) ^ s) = (fun t : ℝ ↦ t ^ s) ∘ ℓ₁ from
      funext fun w ↦ by dsimp [Function.comp]; rw [← coord_eq_innerSL 1 w]]
    exact ((hasDerivAt_pow s (ℓ₁ v)).comp_hasFDerivAt v ℓ₁.hasFDerivAt).congr_fderiv
      (by rw [← coord_eq_innerSL 1 v])
  refine (hasGradientAt_iff_hasFDerivAt.mpr ((h0.mul h1).congr_fderiv ?_)).gradient
  ext z; simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [← coord_eq_innerSL 0 z, ← coord_eq_innerSL 1 z, inner_riemann_euclid2]; simp; ring
private lemma isVelFactor_grad_coord (k : Fin 2) {b : E2 → ℝ} (hb : IsVelFactor b) :
    ∃ (c : ℝ) (b' : E2 → ℝ), IsVelFactor b' ∧ ∀ v, gradient b v k = c * b' v := by
  rcases hb with ⟨hb_cd, hb_supp⟩ | ⟨r, s, rfl⟩
  · refine ⟨1, fun v ↦ gradient b v k, Or.inl
      ⟨(contDiff_coord_euclid2 k).comp (hb_cd.gradient_right (by simp)),
        hb_supp.gradient.mono fun v hv ↦ by
          rw [Function.mem_support] at hv ⊢; intro h0; apply hv; rw [h0]; simp⟩,
      fun v ↦ (one_mul _).symm⟩
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · exact ⟨r, fun v ↦ (v 0) ^ (r - 1) * (v 1) ^ s, Or.inr ⟨r - 1, s, rfl⟩,
        fun v ↦ by rw [gradient_monomial_euclid2]; simp; ring⟩
    · exact ⟨s, fun v ↦ (v 0) ^ r * (v 1) ^ (s - 1), Or.inr ⟨r, s - 1, rfl⟩,
        fun v ↦ by rw [gradient_monomial_euclid2]; simp; ring⟩
private lemma opS_mem_sub {g : RegimeState 2 2 → ℝ} (hg : g ∈ ErratumSubmodule) :
    opS exp6Q g ∈ ErratumSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    refine Submodule.subset_span ⟨fun x i ↦ ∑ j : Fin 2, exp6Q x i j * a x j, b,
      fun i ↦ ContDiff.sum fun j _ ↦ (contDiff_exp6Q i j).mul (ha j), hb, ?_⟩
    ext ⟨p, i⟩; simp only [opS_apply, Finset.sum_mul, mul_assoc]
  · rw [show opS exp6Q (0 : RegimeState 2 2 → ℝ) = 0 from
      funext fun ⟨p, i⟩ ↦ by rw [opS_apply]; simp]; exact ErratumSubmodule.zero_mem
  · intro g₁ g₂ _ _ ih₁ ih₂
    rw [funext (opS_add exp6Q g₁ g₂)]; exact ErratumSubmodule.add_mem ih₁ ih₂
  · intro c g _ ih; rw [show opS exp6Q (c • g) = c • opS exp6Q g from funext (opS_smul exp6Q c g)]
    exact ErratumSubmodule.smul_mem c ih
private lemma opB_mem_sub {g : RegimeState 2 2 → ℝ} (hg : g ∈ ErratumSubmodule) :
    opB exp6Potential g ∈ ErratumSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    have ha_k (k i : Fin 2) :
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ -(gradient (exp6Potential i) x k * a x i)) :=
      (((contDiff_coord_euclid2 k).comp
        ((contDiff_exp6Potential (n := (⊤ : ℕ∞)) i).gradient_right (by simp))).mul (ha i)).neg
    obtain ⟨c₀, b₀, hb₀, hg₀⟩ := isVelFactor_grad_coord 0 hb
    obtain ⟨c₁, b₁, hb₁, hg₁⟩ := isVelFactor_grad_coord 1 hb
    rw [show opB exp6Potential (fun z : RegimeState 2 2 ↦ a z.1.1 z.2 * b z.1.2) =
        c₀ • (fun z ↦ -(gradient (exp6Potential z.2) z.1.1 0 * a z.1.1 z.2) * b₀ z.1.2) +
        c₁ • (fun z ↦ -(gradient (exp6Potential z.2) z.1.1 1 * a z.1.1 z.2) * b₁ z.1.2) from
      funext fun ⟨⟨x, v⟩, i⟩ ↦ by
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, opB_apply,
          show (fun w ↦ a x i * b w) = a x i • b from rfl, TauCeti.gradient_const_smul,
          RCLike.conj_to_real, inner_smul_right, inner_riemann_euclid2, hg₀ v, hg₁ v]; ring]
    exact ErratumSubmodule.add_mem
      (ErratumSubmodule.smul_mem _ (Submodule.subset_span ⟨_, _, ha_k 0, hb₀, rfl⟩))
      (ErratumSubmodule.smul_mem _ (Submodule.subset_span ⟨_, _, ha_k 1, hb₁, rfl⟩))
  · rw [show opB exp6Potential (0 : RegimeState 2 2 → ℝ) = 0 from
      funext fun ⟨p, i⟩ ↦ by rw [opB_apply]; simp]; exact ErratumSubmodule.zero_mem
  · intro g₁ g₂ h₁ h₂ ih₁ ih₂; rw [opB_add_on_sub h₁ h₂]; exact ErratumSubmodule.add_mem ih₁ ih₂
  · intro c g _ ih
    rw [show opB exp6Potential (c • g) = c • opB exp6Potential g from
      funext fun ⟨p, i⟩ ↦ opB_smul exp6Potential c g p i]; exact ErratumSubmodule.smul_mem c ih
private lemma isVelFactor_mul_coord (k : Fin 2) {b : E2 → ℝ} (hb : IsVelFactor b) :
    IsVelFactor (fun v ↦ v k * b v) := by
  rcases hb with ⟨hcd, hsupp⟩ | ⟨r, s, rfl⟩
  · exact Or.inl ⟨(contDiff_coord_euclid2 k).mul hcd, hsupp.mul_left⟩
  · rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    exacts [Or.inr ⟨r + 1, s, funext fun _ ↦ by ring⟩, Or.inr ⟨r, s + 1, funext fun _ ↦ by ring⟩]
private lemma opE_mem_sub {g : RegimeState 2 2 → ℝ} (hg : g ∈ ErratumSubmodule) :
    opE erratum1264Phi erratum1264Lam g ∈ ErratumSubmodule := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, ha, hb, rfl⟩; let cInt : ℝ := ∫ w, b w ∂(stdGaussian E2)
    have ha_grad (k i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ gradient (fun y ↦ a y i) x k) :=
      (contDiff_coord_euclid2 k).comp ((ha i).gradient_right (by simp))
    rw [show opE erratum1264Phi erratum1264Lam
        (fun z : RegimeState 2 2 ↦ a z.1.1 z.2 * b z.1.2) =
        ((fun z ↦ gradient (fun y ↦ a y z.2) z.1.1 0 * (z.1.2 0 * b z.1.2)) +
          (fun z ↦ gradient (fun y ↦ a y z.2) z.1.1 1 * (z.1.2 1 * b z.1.2))) +
        ((erratum1264Lam * cInt) • (fun z ↦ a z.1.1 z.2 * ((z.1.2 0) ^ 0 * (z.1.2 1) ^ 0)) +
          (-erratum1264Lam) • (fun z ↦ a z.1.1 z.2 * b z.1.2)) from funext fun ⟨⟨x, v⟩, i⟩ ↦ by
      have hgrad_x : gradient (fun y ↦ a y i * b v) x = b v • gradient (fun y ↦ a y i) x := by
        rw [show (fun y ↦ a y i * b v) = b v • fun y ↦ a y i from funext fun y ↦ mul_comm _ _,
          TauCeti.gradient_const_smul, RCLike.conj_to_real]
      have hR_x : opR erratum1264Phi (fun z : RegimeState 2 2 ↦ a z.1.1 z.2 * b z.1.2)
          ((x, v), i) = a x i * cInt := by
        rw [opR_half_pi_apply]; dsimp only; exact integral_const_mul (a x i) b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, opE_apply, hgrad_x,
        inner_smul_right, inner_riemann_euclid2, hR_x, pow_zero, mul_one]; ring]
    exact ErratumSubmodule.add_mem
      (ErratumSubmodule.add_mem
        (Submodule.subset_span ⟨_, _, ha_grad 0, isVelFactor_mul_coord 0 hb, rfl⟩)
        (Submodule.subset_span ⟨_, _, ha_grad 1, isVelFactor_mul_coord 1 hb, rfl⟩))
      (ErratumSubmodule.add_mem
        (ErratumSubmodule.smul_mem _ (Submodule.subset_span ⟨a, _, ha, Or.inr ⟨0, 0, rfl⟩, rfl⟩))
        (ErratumSubmodule.smul_mem _ (Submodule.subset_span ⟨a, b, ha, hb, rfl⟩)))
  · rw [show opE erratum1264Phi erratum1264Lam (0 : RegimeState 2 2 → ℝ) = 0 from
      funext fun ⟨p, i⟩ ↦ by rw [opE_apply, opR_apply]; simp]; exact ErratumSubmodule.zero_mem
  · intro g₁ g₂ h₁ h₂ ih₁ ih₂; rw [opE_add_on_sub h₁ h₂]; exact ErratumSubmodule.add_mem ih₁ ih₂
  · intro c g _ ih
    rw [show opE erratum1264Phi erratum1264Lam (c • g) =
      c • opE erratum1264Phi erratum1264Lam g from
      funext fun ⟨p, i⟩ ↦ opE_smul erratum1264Phi erratum1264Lam c g p i]
    exact ErratumSubmodule.smul_mem c ih
private lemma erratum1264TestFn_mem_sub : erratum1264TestFn ∈ ErratumSubmodule :=
  Submodule.subset_span ⟨fun x _ ↦ erratum1264Bump x, fun v ↦ v 0 * erratum1264Bump v,
    fun _ ↦ erratum1264Bump.contDiff, Or.inl ⟨(contDiff_coord_euclid2 0).mul
      erratum1264Bump.contDiff, erratum1264Bump.hasCompactSupport.mul_left⟩, rfl⟩
private def linS : Module.End ℝ ErratumSubmodule :=
  ⟨⟨fun u ↦ ⟨opS exp6Q u.1, opS_mem_sub u.2⟩, fun u v ↦ Subtype.ext (funext (opS_add _ u.1 v.1))⟩,
    fun c u ↦ Subtype.ext (funext (opS_smul _ c u.1))⟩
private def linB : Module.End ℝ ErratumSubmodule :=
  ⟨⟨fun u ↦ ⟨opB exp6Potential u.1, opB_mem_sub u.2⟩,
    fun u v ↦ Subtype.ext (opB_add_on_sub u.2 v.2)⟩,
    fun c u ↦ Subtype.ext (funext fun ⟨p, i⟩ ↦ opB_smul _ c u.1 p i)⟩
private def linE : Module.End ℝ ErratumSubmodule :=
  ⟨⟨fun u ↦ ⟨opE erratum1264Phi erratum1264Lam u.1, opE_mem_sub u.2⟩,
    fun u v ↦ Subtype.ext (opE_add_on_sub u.2 v.2)⟩,
    fun c u ↦ Subtype.ext (funext fun ⟨p, i⟩ ↦ opE_smul _ _ c u.1 p i)⟩

section AlgebraBCH
variable {M : Type*} [AddCommGroup M] [Module ℝ M]
private def poly3End (P₁ P₂ P₃ : Module.End ℝ M) (h : ℝ) : Module.End ℝ M :=
  1 + h • P₁ + h ^ 2 • P₂ + h ^ 3 • P₃
private def tEnd3 (F : Module.End ℝ M) (s : ℝ) : Module.End ℝ M :=
  1 + s • F + (s ^ 2 / 2) • F ^ 2 + (s ^ 3 / 6) • F ^ 3
private def commEnd (F G : Module.End ℝ M) : Module.End ℝ M := F * G - G * F
private def defectEnd (X Y : Module.End ℝ M) : Module.End ℝ M :=
  (1 / 12 : ℝ) • commEnd X (commEnd X Y) - (1 / 24 : ℝ) • commEnd Y (commEnd Y X)
private def prodRemEnd (P₁ P₂ P₃ Q₁ Q₂ Q₃ : Module.End ℝ M) (h : ℝ) : Module.End ℝ M :=
  (P₃ * Q₁ + P₂ * Q₂ + P₁ * Q₃) + h • (P₃ * Q₂ + P₂ * Q₃) + h ^ 2 • (P₃ * Q₃)
private lemma poly3End_mul (P₁ P₂ P₃ Q₁ Q₂ Q₃ : Module.End ℝ M) (h : ℝ) :
    poly3End P₁ P₂ P₃ h * poly3End Q₁ Q₂ Q₃ h = poly3End (P₁ + Q₁) (P₂ + P₁ * Q₁ + Q₂)
      (P₃ + P₂ * Q₁ + P₁ * Q₂ + Q₃) h + h ^ 4 • prodRemEnd P₁ P₂ P₃ Q₁ Q₂ Q₃ h := by
  simp only [poly3End, prodRemEnd, mul_add, add_mul, one_mul, mul_one, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_smul]
  rw [show h * h = h ^ 2 by ring, show h * h ^ 2 = h ^ 3 by ring, show h ^ 2 * h = h ^ 3 by ring,
    show h * h ^ 3 = h ^ 4 by ring, show h ^ 2 * h ^ 2 = h ^ 4 by ring,
    show h ^ 3 * h = h ^ 4 by ring, show h ^ 2 * h ^ 3 = h ^ 4 * h by ring,
    show h ^ 3 * h ^ 2 = h ^ 4 * h by ring, show h ^ 3 * h ^ 3 = h ^ 4 * h ^ 2 by ring]
  simp only [← smul_smul]; module
private lemma tEnd3_eq_poly3 (F : Module.End ℝ M) (h : ℝ) :
    tEnd3 F h = poly3End F ((1 / 2 : ℝ) • F ^ 2) ((1 / 6 : ℝ) • F ^ 3) h := by
  simp only [tEnd3, poly3End, smul_smul, show h ^ 2 / 2 = h ^ 2 * (1 / 2) by ring,
    show h ^ 3 / 6 = h ^ 3 * (1 / 6) by ring]
private lemma tEnd3_half_eq_poly3 (F : Module.End ℝ M) (h : ℝ) : tEnd3 F (h / 2) =
    poly3End ((1 / 2 : ℝ) • F) ((1 / 8 : ℝ) • F ^ 2) ((1 / 48 : ℝ) • F ^ 3) h := by
  simp only [tEnd3, poly3End, smul_smul, show h / 2 = h * (1 / 2) by ring,
    show (h * (1 / 2)) ^ 2 / 2 = h ^ 2 * (1 / 8) by ring,
    show (h * (1 / 2)) ^ 3 / 6 = h ^ 3 * (1 / 48) by ring]
private def IsBoundedEnd (F : ℝ → Module.End ℝ M) : Prop :=
  ∀ (φ : M →ₗ[ℝ] ℝ) (u : M), ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 → |φ (F h u)| ≤ C
private inductive IsPolyEnd : (ℝ → Module.End ℝ M) → Prop
  | const (A : Module.End ℝ M) : IsPolyEnd (fun _ ↦ A)
  | h_smul {F : ℝ → Module.End ℝ M} : IsPolyEnd F → IsPolyEnd (fun h ↦ h • F h)
  | add {F G : ℝ → Module.End ℝ M} : IsPolyEnd F → IsPolyEnd G → IsPolyEnd (fun h ↦ F h + G h)
  | mul {F G : ℝ → Module.End ℝ M} : IsPolyEnd F → IsPolyEnd G → IsPolyEnd (fun h ↦ F h * G h)
private lemma IsPolyEnd.pow_smul (k : ℕ) {F : ℝ → Module.End ℝ M} (hF : IsPolyEnd F) :
    IsPolyEnd (fun h ↦ h ^ k • F h) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => simpa [pow_succ', mul_smul] using ih.h_smul
private lemma IsPolyEnd.comp_bounded {G : ℝ → Module.End ℝ M} (hG : IsPolyEnd G) :
    ∀ {F : ℝ → Module.End ℝ M}, IsBoundedEnd F → IsBoundedEnd (fun h ↦ F h * G h) := by
  induction hG with
  | const A => exact fun hF φ u ↦ hF φ (A u)
  | h_smul _ ih =>
      intro F hF φ u; obtain ⟨C, hC0, hC⟩ := ih hF φ u; refine ⟨C, hC0, fun h hh ↦ ?_⟩
      change |φ (F h (h • _))| ≤ C; rw [map_smul, map_smul, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hC h hh)
  | add _ _ ih₁ ih₂ =>
      intro F hF φ u; obtain ⟨C₁, hC₁0, hC₁⟩ := ih₁ hF φ u; obtain ⟨C₂, hC₂0, hC₂⟩ := ih₂ hF φ u
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun h hh ↦ ?_⟩
      change |φ (F h (_ + _))| ≤ C₁ + C₂; rw [map_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ h hh) (hC₂ h hh))
  | mul _ _ ih₁ ih₂ => intro F hF φ u; simpa [mul_assoc] using ih₂ (ih₁ hF) φ u
private lemma IsPolyEnd.bounded {G : ℝ → Module.End ℝ M} (hG : IsPolyEnd G) : IsBoundedEnd G := by
  simpa using hG.comp_bounded (F := fun _ ↦ 1) fun φ u ↦ ⟨|φ u|, abs_nonneg _, fun _ _ ↦ le_rfl⟩
private def HasOrder3 (F : ℝ → Module.End ℝ M) (P₁ P₂ P₃ : Module.End ℝ M) : Prop :=
  ∃ R : ℝ → Module.End ℝ M, IsPolyEnd R ∧ ∀ h, F h = poly3End P₁ P₂ P₃ h + h ^ 4 • R h
private lemma isPolyEnd_poly3 (P₁ P₂ P₃ : Module.End ℝ M) : IsPolyEnd (poly3End P₁ P₂ P₃) :=
  (((IsPolyEnd.const 1).add (IsPolyEnd.const P₁).h_smul).add
    ((IsPolyEnd.const P₂).pow_smul 2)).add ((IsPolyEnd.const P₃).pow_smul 3)
private lemma HasOrder3.mul {F G : ℝ → Module.End ℝ M} {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Module.End ℝ M}
    (hF : HasOrder3 F P₁ P₂ P₃) (hG : HasOrder3 G Q₁ Q₂ Q₃) : HasOrder3 (fun h ↦ F h * G h)
      (P₁ + Q₁) (P₂ + P₁ * Q₁ + Q₂) (P₃ + P₂ * Q₁ + P₁ * Q₂ + Q₃) := by
  obtain ⟨RF, hRF, hFeq⟩ := hF; obtain ⟨RG, hRG, hGeq⟩ := hG
  have hpRem : IsPolyEnd (prodRemEnd P₁ P₂ P₃ Q₁ Q₂ Q₃) :=
    ((IsPolyEnd.const _).add (IsPolyEnd.const _).h_smul).add ((IsPolyEnd.const _).pow_smul 2)
  refine ⟨fun h ↦ prodRemEnd P₁ P₂ P₃ Q₁ Q₂ Q₃ h + poly3End P₁ P₂ P₃ h * RG h +
      RF h * poly3End Q₁ Q₂ Q₃ h + h ^ 4 • (RF h * RG h),
    (((hpRem.add ((isPolyEnd_poly3 _ _ _).mul hRG)).add
      (hRF.mul (isPolyEnd_poly3 _ _ _))).add ((hRF.mul hRG).pow_smul 4)), fun h ↦ ?_⟩
  dsimp only; rw [hFeq h, hGeq h, add_mul, mul_add, mul_add, poly3End_mul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]; module
private lemma sebes_tEnd3_expansion (B E S : Module.End ℝ M) :
    ∃ Rem : ℝ → Module.End ℝ M, IsBoundedEnd Rem ∧ ∀ h : ℝ,
      tEnd3 S (h / 2) * (tEnd3 E (h / 2) * (tEnd3 B h * (tEnd3 E (h / 2) * tEnd3 S (h / 2)))) =
        tEnd3 (B + E + S) h + h ^ 3 • (defectEnd B E + defectEnd (B + E) S) + h ^ 4 • Rem h := by
  have hFull (X : Module.End ℝ M) :
      HasOrder3 (tEnd3 X) X ((1 / 2 : ℝ) • X ^ 2) ((1 / 6 : ℝ) • X ^ 3) :=
    ⟨fun _ ↦ 0, IsPolyEnd.const 0, fun h ↦ by simp [tEnd3_eq_poly3]⟩
  have hHalf (Y : Module.End ℝ M) : HasOrder3 (fun h ↦ tEnd3 Y (h / 2))
      ((1 / 2 : ℝ) • Y) ((1 / 8 : ℝ) • Y ^ 2) ((1 / 48 : ℝ) • Y ^ 3) :=
    ⟨fun _ ↦ 0, IsPolyEnd.const 0, fun h ↦ by simp [tEnd3_half_eq_poly3]⟩
  have hStrang (X Y : Module.End ℝ M) : HasOrder3 (fun h ↦ tEnd3 Y (h / 2) *
      (tEnd3 X h * tEnd3 Y (h / 2))) (X + Y) ((1 / 2 : ℝ) • (X + Y) ^ 2)
      ((1 / 6 : ℝ) • (X + Y) ^ 3 + defectEnd X Y) := by
    obtain ⟨R, hR, heq⟩ := (hHalf Y).mul ((hFull X).mul (hHalf Y))
    refine ⟨R, hR, fun h ↦ (heq h).trans ?_⟩; congr 1
    simp only [poly3End, defectEnd, commEnd, sq, pow_three, mul_add, add_mul, sub_eq_add_neg,
      mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg, smul_smul, mul_assoc]
    module
  obtain ⟨Rem, hRem_poly, hexp⟩ := (hHalf S).mul ((hStrang B E).mul (hHalf S))
  refine ⟨Rem, hRem_poly.bounded, fun h ↦ ?_⟩; have hexp_h := hexp h; dsimp only at hexp_h
  rw [show tEnd3 S (h / 2) *
      (tEnd3 E (h / 2) * (tEnd3 B h * (tEnd3 E (h / 2) * tEnd3 S (h / 2)))) =
    tEnd3 S (h / 2) * ((tEnd3 E (h / 2) * (tEnd3 B h * tEnd3 E (h / 2))) * tEnd3 S (h / 2)) by
      simp only [mul_assoc], hexp_h, tEnd3_eq_poly3]
  simp only [poly3End, defectEnd, commEnd, sq, pow_three, mul_add, add_mul, sub_eq_add_neg,
    mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg, smul_smul, mul_assoc]
  module
end AlgebraBCH

private abbrev opA6 := opA exp6Potential exp6Q erratum1264Phi erratum1264Lam
private lemma tEnd3_sub_val {L : Module.End ℝ ErratumSubmodule}
    {F : (RegimeState 2 2 → ℝ) → (RegimeState 2 2 → ℝ)} (hL : ∀ u, (L u).1 = F u.1)
    (s : ℝ) (u : ErratumSubmodule) :
    ((tEnd3 L s u : ErratumSubmodule) : RegimeState 2 2 → ℝ) = erratum1264Taylor3 F s u.1 := by
  ext z; change u.1 z + s * (L u).1 z + s ^ 2 / 2 * (L (L u)).1 z +
    s ^ 3 / 6 * (L (L (L u))).1 z = _; rw [hL, hL, hL, hL, hL, hL]; rfl
private lemma linA_val (u : ErratumSubmodule) :
    (((linB + linE + linS : Module.End ℝ ErratumSubmodule) u : ErratumSubmodule) :
      RegimeState 2 2 → ℝ) = opA6 u.1 := by ext z; simp [opA6, opA_def, linB, linE, linS]
private lemma commEnd_val {X Y : Module.End ℝ ErratumSubmodule}
    {FX FY : (RegimeState 2 2 → ℝ) → (RegimeState 2 2 → ℝ)}
    (hX : ∀ u, (X u).1 = FX u.1) (hY : ∀ u, (Y u).1 = FY u.1) (u : ErratumSubmodule) :
    (commEnd X Y u).1 = commOp FX FY u.1 := by
  ext z; change (X (Y u)).1 z - (Y (X u)).1 z = _; rw [hX, hY, hY, hX, commOp_apply]
private lemma defect_linBES_val (u : ErratumSubmodule) :
    (((defectEnd linB linE + defectEnd (linB + linE) linS : Module.End ℝ ErratumSubmodule) u :
      ErratumSubmodule) : RegimeState 2 2 → ℝ) =
      opS_cal exp6Potential exp6Q erratum1264Phi erratum1264Lam u.1 := by
  let opBE := fun h ↦ opB exp6Potential h + opE erratum1264Phi erratum1264Lam h
  have hB : ∀ v, (linB v).1 = opB exp6Potential v.1 := fun _ ↦ rfl
  have hE : ∀ v, (linE v).1 = opE erratum1264Phi erratum1264Lam v.1 := fun _ ↦ rfl
  have hS : ∀ v, (linS v).1 = opS exp6Q v.1 := fun _ ↦ rfl
  have hBE : ∀ v, ((linB + linE) v).1 = opBE v.1 := fun _ ↦ rfl
  ext z; change ((1 / 12 : ℝ) * (commEnd linB (commEnd linB linE) u).1 z -
    (1 / 24 : ℝ) * (commEnd linE (commEnd linE linB) u).1 z) +
    ((1 / 12 : ℝ) * (commEnd (linB + linE) (commEnd (linB + linE) linS) u).1 z -
      (1 / 24 : ℝ) * (commEnd linS (commEnd linS (linB + linE)) u).1 z) = _
  rw [commEnd_val hB (commEnd_val hB hE), commEnd_val hE (commEnd_val hE hB),
    commEnd_val hBE (commEnd_val hBE hS), commEnd_val hS (commEnd_val hS hBE), opS_cal_apply]
  dsimp only [opBE]; ring

/-- Sharp repaired `O(h^4)` remainder bound for the five-stage Taylor operator with the `1 / 12`
splitting defect operator `opS_cal` on `erratum1264TestFn`. -/
theorem erratum1264_sebesTaylor_repaired_bound (z₀ : RegimeState 2 2) :
    ∃ C ≥ 0, ∀ h : ℝ, |h| ≤ 1 →
      |erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi erratum1264Lam h
          erratum1264TestFn z₀ -
        (erratum1264TestFn z₀ +
          h * opA exp6Potential exp6Q erratum1264Phi erratum1264Lam erratum1264TestFn z₀ +
          (h ^ 2 / 2) * opA exp6Potential exp6Q erratum1264Phi erratum1264Lam
            (opA exp6Potential exp6Q erratum1264Phi erratum1264Lam erratum1264TestFn) z₀ +
          h ^ 3 * ((1 / 6) * opA exp6Potential exp6Q erratum1264Phi erratum1264Lam
            (opA exp6Potential exp6Q erratum1264Phi erratum1264Lam
              (opA exp6Potential exp6Q erratum1264Phi erratum1264Lam erratum1264TestFn)) z₀ +
            opS_cal exp6Potential exp6Q erratum1264Phi erratum1264Lam erratum1264TestFn z₀))| ≤
        C * |h| ^ 4 := by
  let u₀ : ErratumSubmodule := ⟨erratum1264TestFn, erratum1264TestFn_mem_sub⟩
  let ev : ErratumSubmodule →ₗ[ℝ] ℝ := ⟨⟨fun u ↦ u.1 z₀, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  obtain ⟨Rem, hRem_bdd, hexp⟩ := sebes_tEnd3_expansion linB linE linS
  obtain ⟨C, hC0, hC⟩ := hRem_bdd ev u₀; refine ⟨C, hC0, fun h hh ↦ ?_⟩
  have hval := congrArg ev (congrArg (fun T : Module.End ℝ ErratumSubmodule ↦ T u₀) (hexp h))
  have hlhs : ev ((tEnd3 linS (h / 2) * (tEnd3 linE (h / 2) *
      (tEnd3 linB h * (tEnd3 linE (h / 2) * tEnd3 linS (h / 2))))) u₀) =
      erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi erratum1264Lam h
        erratum1264TestFn z₀ := by
    have hS3 (s u) := tEnd3_sub_val (L := linS) (F := opS exp6Q) (fun _ ↦ rfl) s u
    have hE3 (s u) := tEnd3_sub_val (L := linE) (F := opE erratum1264Phi erratum1264Lam)
      (fun _ ↦ rfl) s u
    have hB3 (s u) := tEnd3_sub_val (L := linB) (F := opB exp6Potential) (fun _ ↦ rfl) s u
    change (((tEnd3 linS (h / 2) (tEnd3 linE (h / 2) (tEnd3 linB h
      (tEnd3 linE (h / 2) (tEnd3 linS (h / 2) u₀)))) : ErratumSubmodule) :
        RegimeState 2 2 → ℝ) z₀) = _; rw [hS3, hE3, hB3, hE3, hS3]; rfl
  let A_end := linB + linE + linS; have hA1 : (A_end u₀).1 = opA6 u₀.1 := linA_val u₀
  have hA2 : ((A_end ^ 2) u₀).1 = opA6 (opA6 u₀.1) := by
    rw [sq]; change (A_end (A_end u₀)).1 = _; rw [linA_val, hA1]
  have hA3 : ((A_end ^ 3) u₀).1 = opA6 (opA6 (opA6 u₀.1)) := by
    rw [pow_three]; change (A_end ((A_end * A_end) u₀)).1 = _; rw [linA_val, ← sq, hA2]
  rw [hlhs] at hval
  change erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi erratum1264Lam h
      erratum1264TestFn z₀ = (u₀.1 z₀ + h * (A_end u₀).1 z₀ + h ^ 2 / 2 * ((A_end ^ 2) u₀).1 z₀ +
      h ^ 3 / 6 * ((A_end ^ 3) u₀).1 z₀) +
      h ^ 3 * (((defectEnd linB linE + defectEnd (linB + linE) linS) u₀).1 z₀) +
      h ^ 4 * ev (Rem h u₀) at hval
  rw [congrFun hA1 z₀, congrFun hA2 z₀, congrFun hA3 z₀,
    congrFun (defect_linBES_val u₀) z₀] at hval; dsimp only [u₀, opA6] at hval
  rw [show erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi erratum1264Lam h
      erratum1264TestFn z₀ - _ = h ^ 4 * ev (Rem h u₀) by linarith, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC h hh) (by positivity)

/-- Complete domain counterexample for the `1 / 2` coefficient on `[B, [B, E]]` in line 1264 of
`arXiv:2606.13234v1`: under all standing assumptions on the Section 6 witness, the five-stage
Taylor remainder with `opS_cal_paperTypo` divided by `h^3` converges to `-250 / 29403 ≠ 0`. -/
theorem erratum1264_sebesTaylor_counterexample :
    let U := exp6Potential; let w := exp6Weights; let Q := exp6Q
    let φ := erratum1264Phi; let lam := erratum1264Lam; let f := erratum1264TestFn
    let z₀ : RegimeState 2 2 := ((0, 0), 0)
    (∀ i, 0 < w i) ∧ IsAssumption1 U Q exp6L exp6Lq exp6QBound ∧
      IsAssumption2 U Q exp6Kappa exp6Ell ∧ SatisfiesDetailedBalance U w Q ∧
      IsStationarySwitching U w Q ∧ LambdaCondition exp6L exp6Kappa φ lam ∧
      IsAssumption3 U Q (lyapA exp6L exp6Kappa φ lam) lyapB (lyapC exp6L exp6Kappa φ lam) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p ↦ f (p, i)) ∧ HasCompactSupport (fun p ↦ f (p, i))) ∧
      opS_cal U Q φ lam f z₀ ≠ opS_cal_paperTypo U Q φ lam f z₀ ∧
      Tendsto (fun h : ℝ ↦
        (erratum1264SebesTaylor U Q φ lam h f z₀ -
          (f z₀ + h * opA U Q φ lam f z₀ + (h ^ 2 / 2) * opA U Q φ lam (opA U Q φ lam f) z₀ +
            h ^ 3 * ((1 / 6) * opA U Q φ lam (opA U Q φ lam (opA U Q φ lam f)) z₀ +
              opS_cal_paperTypo U Q φ lam f z₀))) / h ^ 3)
        (𝓝[≠] 0) (𝓝 (-(250 / 29403 : ℝ))) ∧
      ¬ ∃ (C : ℝ) (h₀ : ℝ), 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
        |erratum1264SebesTaylor U Q φ lam h f z₀ -
          (f z₀ + h * opA U Q φ lam f z₀ + (h ^ 2 / 2) * opA U Q φ lam (opA U Q φ lam f) z₀ +
            h ^ 3 * ((1 / 6) * opA U Q φ lam (opA U Q φ lam (opA U Q φ lam f)) z₀ +
              opS_cal_paperTypo U Q φ lam f z₀))| ≤ C * h ^ 4 := by
  dsimp only; let f := erratum1264TestFn; let z₀ : RegimeState 2 2 := ((0, 0), 0)
  have hdiff_op : opS_cal exp6Potential exp6Q erratum1264Phi erratum1264Lam f z₀ -
      opS_cal_paperTypo exp6Potential exp6Q erratum1264Phi erratum1264Lam f z₀ =
      -(250 / 29403 : ℝ) := by
    rw [opS_cal_sub_paperTypo, commOp_B_B_E_erratum1264TestFn_eq]; norm_num
  obtain ⟨C₁, hC₁0, hrem⟩ := erratum1264_sebesTaylor_repaired_bound z₀
  let remTrue (h : ℝ) : ℝ := erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi
      erratum1264Lam h f z₀ - (f z₀ + h * opA6 f z₀ + (h ^ 2 / 2) * opA6 (opA6 f) z₀ +
      h ^ 3 * ((1 / 6) * opA6 (opA6 (opA6 f)) z₀ +
        opS_cal exp6Potential exp6Q erratum1264Phi erratum1264Lam f z₀))
  let remTypo (h : ℝ) : ℝ := erratum1264SebesTaylor exp6Potential exp6Q erratum1264Phi
      erratum1264Lam h f z₀ - (f z₀ + h * opA6 f z₀ + (h ^ 2 / 2) * opA6 (opA6 f) z₀ +
      h ^ 3 * ((1 / 6) * opA6 (opA6 (opA6 f)) z₀ +
        opS_cal_paperTypo exp6Potential exp6Q erratum1264Phi erratum1264Lam f z₀))
  have hrem_diff (h : ℝ) : remTypo h - remTrue h = h ^ 3 * -(250 / 29403 : ℝ) := by
    rw [← hdiff_op]; dsimp only [remTypo, remTrue]; ring
  refine ⟨exp6Weights_pos, isAssumption1_exp6, isAssumption2_exp6, satisfiesDetailedBalance_exp6,
    isStationarySwitching_exp6, lambdaCondition_erratum1264, isAssumption3_exp6 _ _ _,
    fun i ↦ ⟨contDiff_erratum1264TestFn i, hasCompactSupport_erratum1264TestFn i⟩,
    opS_cal_ne_opS_cal_paperTypo_exp6, ?_, ?_⟩
  · have htend_zero : Tendsto (fun h : ℝ ↦ remTrue h / h ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hball := Metric.ball_mem_nhds (0 : ℝ)
        (lt_min zero_lt_one (by positivity : 0 < ε / (C₁ + 1)))
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hh hne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.dist_eq, sub_zero, abs_div, abs_pow]
      have hdiv : |remTrue h| / |h| ^ 3 ≤ C₁ * |h| := by
        rw [div_le_iff₀ (pow_pos (abs_pos.mpr hne) 3),
          show C₁ * |h| * |h| ^ 3 = C₁ * |h| ^ 4 by ring]
        exact hrem h (hh.trans_le (min_le_left _ _)).le
      have hlt := mul_lt_mul_of_pos_left (hh.trans_le (min_le_right _ _))
        (by positivity : 0 < C₁ + 1)
      rw [mul_div_cancel₀ ε (by positivity)] at hlt
      exact hdiv.trans_lt (hlt.trans_le' (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)))
    refine (zero_add (-(250 / 29403 : ℝ)) ▸ htend_zero.add_const (-(250 / 29403 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hne
    change _ = remTypo h / h ^ 3
    rw [show remTypo h = remTrue h + h ^ 3 * -(250 / 29403 : ℝ) by linarith [hrem_diff h],
      add_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hne)]
  · rintro ⟨C, h₀, hh₀_pos, hbound⟩
    let D : ℝ := max (C + C₁) 1; let h : ℝ := min 1 (min h₀ ((100 / 29403 : ℝ) / D))
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hh_pos : 0 < h := lt_min zero_lt_one (lt_min hh₀_pos (by positivity))
    have hb_typo : |remTypo h| ≤ C * h ^ 4 :=
      hbound h hh_pos ((min_le_right _ _).trans (min_le_left _ _))
    have hb_true : |remTrue h| ≤ C₁ * h ^ 4 := by
      simpa only [abs_of_pos hh_pos] using
        hrem h (le_trans (abs_of_pos hh_pos).le (min_le_left _ _))
    have hgap : (250 / 29403 : ℝ) * h ^ 3 ≤ (C + C₁) * h ^ 4 := by
      have h1 : |h ^ 3 * -(250 / 29403 : ℝ)| = (250 / 29403 : ℝ) * h ^ 3 := by
        rw [abs_mul, abs_pow, abs_of_pos hh_pos, abs_neg, abs_of_pos (by norm_num)]; ring
      rw [← h1, ← hrem_diff h]; linarith [abs_sub (remTypo h) (remTrue h)]
    have hCh : (C + C₁) * h ≤ 100 / 29403 :=
      (mul_le_mul_of_nonneg_right (le_max_left (C + C₁) 1) hh_pos.le).trans
        ((le_div_iff₀' hD_pos).mp ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_le_mul_of_nonneg_left hCh (pow_pos hh_pos 3).le, pow_pos hh_pos 3]

end Papers.arxiv_2606_13234
