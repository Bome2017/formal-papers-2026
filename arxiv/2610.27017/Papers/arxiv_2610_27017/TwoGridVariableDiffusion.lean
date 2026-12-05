module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27017.MultigridVCycle
public import Papers.arxiv_2610_27017.BenchmarkPDEs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Normed

/-!
# Variable-Diffusion Two-Grid Convergence and Data-Driven GPR Multigrid Acceleration

Formalizes nonnegative diagonal perturbation bounds for Ruge–Stüben multigrid operators,
time-uniform weighted Jacobi smoothing and full-weighting prolongation approximation for
variable-diffusion Riesz space fractional diffusion systems, two-grid and one-coarse-level V-cycle
contraction over $(0, 1]$, and end-to-end Gaussian process regression (GPR) accelerated multigrid
convergence across all benchmark problems from `Fde_arxiv.tex`
(`arXiv:2610.27017v1`, Sections 3–5), under standard Lean axioms.

## Main declarations

1. **Diagonal Perturbations**: `diagPerturbation_spectralRadius_le`,
   `exists_min_energyNorm0_sub_mulVec`, `diagPerturbation_approximation_of_bounds`,
   `diagPerturbation_approximation_sup_inf`, `diagPerturbation_approximation_property`.
2. **Time-Uniform Smoothing & Approximation**: `IsNonnegBoundedDiffusion`, `gridPointT_mem_Ioc`,
   `pdeSystemMatrix`, `pdeSystemMatrix_eq_zeroDiffusion_add_diag`, `posDef_pdeSystemMatrix`,
   `pdeSystemMatrix_diagNormalized_maxEigenvalue_le`, `pdeSystemMatrix_time_uniform_smoothing`,
   `pdeSystemMatrix_approximation_of_bound`, `pdeSystemMatrix_time_uniform_approximation`.
3. **Variable-Diffusion Convergence & $(0, 1]$ Window**: `twoGridIterStep_zero_one_iterate_sub_sol`,
   `tendsto_iter_of_spectralRadius_lt_one`, `pdeSystemMatrix_twoGrid_convergence`,
   `two_rpow_lt_two_mul`, `two_mul_zeroDiffusionDiag_div_supNorm_eq`,
   `one_lt_two_mul_zeroDiffusionDiag_div_supNorm`,
   `pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc`.
4. **GPR + Multigrid Synthesis & Benchmarks**: `gprClampedOmega_pdeSystemMatrix_convergence`,
   `isNonnegBoundedDiffusion_example31ZeroPDE`, `isNonnegBoundedDiffusion_example31VarPDE`,
   `isNonnegBoundedDiffusion_example51PDE`, `isNonnegBoundedDiffusion_example52PDE`,
   `isAdmissibleCoarsestLevel_benchmarkTestGrid`, `benchmark_examples_gpr_twoGrid_convergence`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 3–5):
  - Lemma 3.4 (`\label{yl4.4}`, lines 893–934): `diagPerturbation_spectralRadius_le`.
  - Lemma 3.5 (`\label{xyl2}`, lines 937–970): `exists_min_energyNorm0_sub_mulVec`,
    `diagPerturbation_approximation_of_bounds`, `diagPerturbation_approximation_sup_inf`,
    `diagPerturbation_approximation_property`.
  - Decomposition $A_N^{(m)} = A_N + \frac{1}{\eta_1} D^{(m)}$ & Corollary 3.1 (`\label{tl1}`,
    lines 974–992): `IsNonnegBoundedDiffusion`, `pdeSystemMatrix`, `posDef_pdeSystemMatrix`,
    `pdeSystemMatrix_eq_zeroDiffusion_add_diag`, `pdeSystemMatrix_diagNormalized_maxEigenvalue_le`,
    `pdeSystemMatrix_time_uniform_smoothing`.
  - Corollary 3.2 (lines 994–1014): `pdeSystemMatrix_approximation_of_bound`,
    `pdeSystemMatrix_time_uniform_approximation`.
  - Theorem 3.3 (`\label{TH3.3}`, lines 1020–1022): `twoGridIterStep_zero_one_iterate_sub_sol`,
    `tendsto_iter_of_spectralRadius_lt_one`, `pdeSystemMatrix_twoGrid_convergence`.
  - Corollary 3.3 & Figure 1 (`\label{energy}`, lines 1025–1081): `two_rpow_lt_two_mul`,
    `two_mul_zeroDiffusionDiag_div_supNorm_eq`, `one_lt_two_mul_zeroDiffusionDiag_div_supNorm`,
    `pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc`.
  - Sections 3–5 GPR-accelerated multigrid & Examples 3.1, 5.1, 5.2 (lines 1100–1482):
    `gprClampedOmega_pdeSystemMatrix_convergence`, `isNonnegBoundedDiffusion_example31ZeroPDE`,
    `isNonnegBoundedDiffusion_example31VarPDE`, `isNonnegBoundedDiffusion_example51PDE`,
    `isNonnegBoundedDiffusion_example52PDE`, `isAdmissibleCoarsestLevel_benchmarkTestGrid`,
    `benchmark_examples_gpr_twoGrid_convergence`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Kronecker Matrix Real Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. Nonnegative Diagonal Perturbations of Ruge–Stüben Operators -/

section DiagonalPerturbations

/-- Nonnegative diagonal perturbation stability of diagonally preconditioned spectral radii: for
SPD $A$ on nonempty $I$ and $d \ge 0$, $B = A + \mathrm{diag}(d)$ is SPD and satisfies
$\rho(\mathrm{diag}(B)^{-1} B) \le \rho(\mathrm{diag}(A)^{-1} A)$. -/
theorem diagPerturbation_spectralRadius_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    let B := A + Matrix.diagonal d
    ∃ hB : B.PosDef,
      1 ≤ hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ∧
      hB.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ∧
      spectralRadius ℂ (((Matrix.diagonal B.diag)⁻¹ * B).map Complex.ofReal) ≤
        spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) := by
  obtain ⟨_, h1_le, _⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  obtain ⟨hB, hmax_le, hrad_le⟩ := Matrix.diagInv_mul_spectralRadius_add_diagonal_le hA hd
  exact ⟨hB, h1_le, hmax_le, hrad_le⟩

/-- Attainment of the coarse-grid weighted $\ell^2$ approximation minimum
$\min_{e^H} \|e^h - P e^H\|_{0, A}^2$ for any SPD matrix $A$ and prolongation $P$. -/
theorem exists_min_energyNorm0_sub_mulVec {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I J ℝ) (e : I → ℝ) :
    ∃ e_H_min : J → ℝ, ∀ e_H : J → ℝ,
      Matrix.energyNorm0 A (e - P *ᵥ e_H_min) ^ 2 ≤ Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 := by
  let scale : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ Real.sqrt (A i i) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }
  let T : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I := scale.comp P.mulVecLin
  have hnorm_eq : ∀ e_H : J → ℝ,
      ‖scale e - T e_H‖ ^ 2 = Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 := fun e_H ↦ by
    rw [EuclideanSpace.norm_sq_eq, Matrix.energyNorm0_sq hA, Matrix.energyInner0_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Real.sqrt (A i i) * e i - Real.sqrt (A i i) * (P *ᵥ e_H) i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt hA.diag_pos.le]
    simp only [Pi.sub_apply]; ring
  let K : Submodule ℝ (EuclideanSpace ℝ I) := LinearMap.range T
  obtain ⟨e_H_min, he_min⟩ := (K.orthogonalProjectionOnto (scale e)).2
  have hproj_eq : T e_H_min = K.starProjection (scale e) :=
    he_min.trans (K.coe_orthogonalProjectionOnto_apply (scale e))
  refine ⟨e_H_min, fun e_H ↦ ?_⟩
  rw [← hnorm_eq e_H_min, ← hnorm_eq e_H, hproj_eq]
  set z := scale e - K.starProjection (scale e); set w := K.starProjection (scale e) - T e_H
  have hw_mem : w ∈ K := K.sub_mem (hproj_eq ▸ LinearMap.mem_range_self T e_H_min)
    (LinearMap.mem_range_self T e_H)
  rw [show scale e - T e_H = z + w by dsimp [z, w]; abel, norm_add_sq_real,
    K.starProjection_inner_eq_zero (scale e) w hw_mem]
  linarith [sq_nonneg ‖w‖]

/-- Prolongation approximation property under nonnegative diagonal perturbation with explicit
diagonal lower and upper bounds $0 < a_{\min} \le a_{ii}$ and $0 \le d_i \le d_{\max}$. -/
theorem diagPerturbation_approximation_of_bounds {I J : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype J] {A : Matrix I I ℝ} (hA : A.PosDef) {a_min d_max : ℝ}
    (ha_min : 0 < a_min) (hdiag : ∀ i, a_min ≤ A i i) (hd_max : 0 ≤ d_max)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ d_max) (P : Matrix I J ℝ) {β : ℝ} (hβ : 0 < β)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * Matrix.energyNorm1 A e ^ 2) :
    let B := A + Matrix.diagonal d
    let β_pert := β * (1 + d_max / a_min)
    0 < β_pert ∧ ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      Matrix.energyNorm0 B (e - P *ᵥ e_H) ^ 2 ≤ β_pert * Matrix.energyNorm1 B e ^ 2 :=
  ⟨mul_pos hβ (add_pos_of_pos_of_nonneg one_pos (div_nonneg hd_max ha_min.le)),
    Matrix.approximation_property_add_diagonal hA ha_min hdiag hd_max hd P happrox⟩

/-- Prolongation approximation property under nonnegative diagonal perturbation with exact extremal
diagonal constants $d_{\max} = \max_i d_i$ and $a_{\min} = \min_i a_{ii}$. -/
theorem diagPerturbation_approximation_sup_inf {I J : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype J] {A : Matrix I I ℝ} (hA : A.PosDef)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (P : Matrix I J ℝ) {β : ℝ} (hβ : 0 < β)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * Matrix.energyNorm1 A e ^ 2) :
    let B := A + Matrix.diagonal d
    let d_max := Finset.univ.sup' Finset.univ_nonempty d
    let a_min := Finset.univ.inf' Finset.univ_nonempty A.diag
    0 < a_min ∧ 0 ≤ d_max ∧ 0 < β * (1 + d_max / a_min) ∧
      ∀ e : I → ℝ, ∃ e_H : J → ℝ,
        Matrix.energyNorm0 B (e - P *ᵥ e_H) ^ 2 ≤
          (β * (1 + d_max / a_min)) * Matrix.energyNorm1 B e ^ 2 := by
  intro B d_max a_min
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.diag_pos
  have ha_min_le : ∀ i : I, a_min ≤ A i i := fun i ↦ Finset.inf'_le A.diag (Finset.mem_univ i)
  have hd_max_nonneg : 0 ≤ d_max := (hd i₀).trans (Finset.le_sup' d (Finset.mem_univ i₀))
  have hd_bounds : ∀ i : I, 0 ≤ d i ∧ d i ≤ d_max := fun i ↦
    ⟨hd i, Finset.le_sup' d (Finset.mem_univ i)⟩
  obtain ⟨hβ_pert, happ⟩ := diagPerturbation_approximation_of_bounds hA ha_min_pos ha_min_le
    hd_max_nonneg hd_bounds P hβ happrox
  exact ⟨ha_min_pos, hd_max_nonneg, hβ_pert, happ⟩

/-- Exact minimum-attainment form of the nonnegative diagonal perturbation approximation theorem
with $d_{\max} = \max_i d_i$ and $a_{\min} = \min_i a_{ii}$. -/
theorem diagPerturbation_approximation_property {I J : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype J] {A : Matrix I I ℝ} (hA : A.PosDef)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (P : Matrix I J ℝ) {β : ℝ} (hβ : 0 < β)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * Matrix.energyNorm1 A e ^ 2) :
    let B := A + Matrix.diagonal d
    let d_max := Finset.univ.sup' Finset.univ_nonempty d
    let a_min := Finset.univ.inf' Finset.univ_nonempty A.diag
    0 < a_min ∧ 0 ≤ d_max ∧ 0 < β * (1 + d_max / a_min) ∧
      ∀ e : I → ℝ, ∃ e_H_min : J → ℝ,
        (∀ e_H : J → ℝ,
          Matrix.energyNorm0 B (e - P *ᵥ e_H_min) ^ 2 ≤ Matrix.energyNorm0 B (e - P *ᵥ e_H) ^ 2) ∧
        Matrix.energyNorm0 B (e - P *ᵥ e_H_min) ^ 2 ≤
          (β * (1 + d_max / a_min)) * Matrix.energyNorm1 B e ^ 2 := by
  intro B d_max a_min
  have hB : B.PosDef := hA.add_posSemidef (Matrix.PosSemidef.diagonal hd)
  obtain ⟨ha_min, hd_max, hβ_pert, happ⟩ :=
    diagPerturbation_approximation_sup_inf hA hd P hβ happrox
  refine ⟨ha_min, hd_max, hβ_pert, fun e ↦ ?_⟩
  obtain ⟨e_H_min, hmin⟩ := exists_min_energyNorm0_sub_mulVec hB P e
  obtain ⟨e_H, he_H⟩ := happ e
  exact ⟨e_H_min, hmin, (hmin e_H).trans he_H⟩

end DiagonalPerturbations

/-! ### 2. Standing Diffusion Hypothesis and Time-Uniform Ruge–Stüben Properties -/

section TimeUniformSmoothingAndApproximation

/-- Standing nonnegativity and uniform boundedness condition on the diffusion coefficient $d$ of a
`RieszDiffusionPDE` over $(x_L, x_R) \times (y_L, y_R) \times (0, T]$. -/
def IsNonnegBoundedDiffusion (P : RieszDiffusionPDE) : Prop :=
  (∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T, 0 ≤ P.d x y t) ∧
    ∃ dHat : ℝ, 0 ≤ dHat ∧
      ∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T, P.d x y t ≤ dHat

/-- Definitional unfolding of `IsNonnegBoundedDiffusion`. -/
theorem isNonnegBoundedDiffusion_def (P : RieszDiffusionPDE) :
    IsNonnegBoundedDiffusion P ↔
      (∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T, 0 ≤ P.d x y t) ∧
      ∃ dHat : ℝ, 0 ≤ dHat ∧
        ∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T,
          P.d x y t ≤ dHat := by rfl

@[simp, grind =]
theorem isNonnegBoundedDiffusion_iff (P : RieszDiffusionPDE) :
    IsNonnegBoundedDiffusion P ↔
      (∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T, 0 ≤ P.d x y t) ∧
      ∃ dHat : ℝ, 0 ≤ dHat ∧
        ∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T,
          P.d x y t ≤ dHat := by rfl

/-- Every discrete time node $t_m = m (T / M)$ for $1 \le m \le M$ and $T > 0$ lies in $(0, T]$. -/
theorem gridPointT_mem_Ioc {T : ℝ} (hT : 0 < T) {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    gridPointT T M m ∈ Set.Ioc 0 T := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmM))
  rw [gridPointT_apply, gridStepT_apply, Set.mem_Ioc]
  exact ⟨mul_pos hm_pos (div_pos hT hM_pos), (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmM)
    (div_nonneg hT.le hM_pos.le)).trans_eq (mul_div_cancel₀ T hM_pos.ne')⟩

/-- Normalized implicit finite-difference coefficient matrix $A_N^{(m)}$ at spatial grid size $N$,
temporal partition $M$, and time step $m$ for a `RieszDiffusionPDE`. -/
noncomputable def pdeSystemMatrix (P : RieszDiffusionPDE) (N M m : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  systemMatrix N P.γ₁ P.γ₂ (etaX P.xL P.xR P.T P.γ₁ N M)
    (etaY P.yL P.yR P.T P.γ₂ N M) (benchmarkDiffusionVec P N M m)

/-- Definitional unfolding of `pdeSystemMatrix`. -/
theorem pdeSystemMatrix_def (P : RieszDiffusionPDE) (N M m : ℕ) :
    pdeSystemMatrix P N M m = systemMatrix N P.γ₁ P.γ₂ (etaX P.xL P.xR P.T P.γ₁ N M)
      (etaY P.yL P.yR P.T P.γ₂ N M) (benchmarkDiffusionVec P N M m) := by rfl

@[simp, grind =]
theorem pdeSystemMatrix_apply (P : RieszDiffusionPDE) (N M m : ℕ) (p q : Fin N × Fin N) :
    pdeSystemMatrix P N M m p q = systemMatrix N P.γ₁ P.γ₂ (etaX P.xL P.xR P.T P.γ₁ N M)
      (etaY P.yL P.yR P.T P.γ₂ N M) (benchmarkDiffusionVec P N M m) p q := by rfl

/-- Decomposition $A_N^{(m)} = A_N + \frac{1}{\eta_1} D^{(m)}$ separating `pdeSystemMatrix` into
the time-independent zero-diffusion BTTB matrix and the scaled nonnegative diagonal matrix. -/
theorem pdeSystemMatrix_eq_zeroDiffusion_add_diag (P : RieszDiffusionPDE) (N : ℕ)
    {M : ℕ} (hM : 0 < M) (m : ℕ) :
    pdeSystemMatrix P N M m =
      zeroDiffusionMatrix N P.γ₁ P.γ₂ (etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N) +
        Matrix.diagonal (fun p ↦ benchmarkDiffusionVec P N M m p /
          etaX P.xL P.xR P.T P.γ₁ N M) := by
  rw [pdeSystemMatrix_def, systemMatrix_eq_zeroDiffusionMatrix_add_diag,
    etaY_div_etaX_eq P.hx P.hy P.hT P.hγ₁ P.hγ₂ N hM]
  congr 1; ext p q; by_cases hpq : p = q <;> simp [hpq, div_eq_inv_mul]

private lemma benchmarkDiffusionVec_div_etaX_nonneg {P : RieszDiffusionPDE}
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (p : Fin N × Fin N) :
    0 ≤ benchmarkDiffusionVec P N M m p / etaX P.xL P.xR P.T P.γ₁ N M := by
  refine div_nonneg ?_ (etaX_pos P.hx P.hT P.hγ₁ N
    (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmM))).le
  rw [benchmarkDiffusionVec_apply]
  exact hd.1 _ (gridPointX_succ_mem_Ioo P.hx p.2) _ (gridPointY_succ_mem_Ioo P.hy p.1)
    _ (gridPointT_mem_Ioc P.hT hm1 hmM)

/-- Symmetric positive definiteness of `pdeSystemMatrix P N M m` for every time step
$1 \le m \le M$ under `IsNonnegBoundedDiffusion P`. -/
theorem posDef_pdeSystemMatrix {P : RieszDiffusionPDE} (hd : IsNonnegBoundedDiffusion P)
    (N : ℕ) {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (pdeSystemMatrix P N M m).PosDef := by
  rw [pdeSystemMatrix_eq_zeroDiffusion_add_diag P N
    (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmM)) m]
  exact (posDef_zeroDiffusionMatrix N P.hγ₁ P.hγ₂
    (etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N)).add_posSemidef
    (Matrix.PosSemidef.diagonal (benchmarkDiffusionVec_div_etaX_nonneg hd N hm1 hmM))

private lemma maxEigenvalue_congr {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {M₁ M₂ : Matrix I I ℝ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (heq : M₁ = M₂) :
    h₁.maxEigenvalue = h₂.maxEigenvalue := by subst heq; rfl

/-- Time-uniform upper bound on the diagonally normalized maximum eigenvalue and preconditioned
spectral radius of `pdeSystemMatrix P N M m` across $1 \le m \le M$. -/
theorem pdeSystemMatrix_diagNormalized_maxEigenvalue_le {P : RieszDiffusionPDE}
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    let η_ratio := etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N
    let A₀ := zeroDiffusionMatrix N P.γ₁ P.γ₂ η_ratio
    let A_m := pdeSystemMatrix P N M m
    (posDef_pdeSystemMatrix hd N hm1 hmM).diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
        zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio / zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio ∧
      spectralRadius ℂ (((Matrix.diagonal A_m.diag)⁻¹ * A_m).map Complex.ofReal) ≤
        spectralRadius ℂ (((Matrix.diagonal A₀.diag)⁻¹ * A₀).map Complex.ofReal) := by
  intro η_ratio A₀ A_m
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmM)
  have hη : 0 < η_ratio := etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N
  have hA₀ : A₀.PosDef := posDef_zeroDiffusionMatrix N P.hγ₁ P.hγ₂ hη
  have ha₀ : 0 < zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio :=
    zeroDiffusionDiag_pos (by linarith [P.hγ₁.1]) (by linarith [P.hγ₂.1]) hη.le
  have hmax_A₀ : hA₀.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
      zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio / zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio := by
    rw [zeroDiffusionMatrix_diagNormalized_maxEigenvalue_eq N P.hγ₁ P.hγ₂ hη]
    refine div_le_div_of_nonneg_right ?_ ha₀.le
    rw [zeroDiffusionSymbolSupNorm_eq P.hγ₁ P.hγ₂ hη.le]
    exact (zeroDiffusionMatrix_eigenvalues_mem_Icc N P.hγ₁ P.hγ₂ hη.le).2.2
  obtain ⟨hB, _, hmax_le, hrad_le⟩ := diagPerturbation_spectralRadius_le hA₀
    (benchmarkDiffusionVec_div_etaX_nonneg hd N hm1 hmM)
  have hAm_eq : A_m = A₀ + Matrix.diagonal (fun p ↦ benchmarkDiffusionVec P N M m p /
      etaX P.xL P.xR P.T P.γ₁ N M) := pdeSystemMatrix_eq_zeroDiffusion_add_diag P N hM m
  rw [maxEigenvalue_congr _ hB.diagNormalizedMatrix.isHermitian
    (congrArg Matrix.diagNormalizedMatrix hAm_eq), show A_m = _ from hAm_eq]
  exact ⟨hmax_le.trans hmax_A₀, hrad_le⟩

/-- Time-uniform weighted Jacobi smoothing property for `pdeSystemMatrix P N M m`: for
$0 < \omega < 2 a_0 / \|f_{\gamma_1,\gamma_2}\|_\infty$, there exists a smoothing constant
$\alpha > 0$ independent of $m$ valid across all $1 \le m \le M$. -/
theorem pdeSystemMatrix_time_uniform_smoothing (P : RieszDiffusionPDE)
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ω < 2 * zeroDiffusionDiag P.γ₁ P.γ₂ (etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N) /
      zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ (etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N)) :
    ∃ α > 0, ∀ m, 1 ≤ m → m ≤ M → ∀ e : Fin N × Fin N → ℝ,
      Matrix.energyNorm1 (pdeSystemMatrix P N M m)
        (Matrix.weightedJacobiMatrix (pdeSystemMatrix P N M m) ω *ᵥ e) ^ 2 ≤
      Matrix.energyNorm1 (pdeSystemMatrix P N M m) e ^ 2 -
        α * Matrix.energyNorm2 (pdeSystemMatrix P N M m) e ^ 2 := by
  set η_ratio := etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N
  set a₀ := zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio
  set M_sup := zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio
  have hη : 0 < η_ratio := etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N
  have ha₀ : 0 < a₀ := zeroDiffusionDiag_pos (by linarith [P.hγ₁.1]) (by linarith [P.hγ₂.1]) hη.le
  have hM_sup : 0 < M_sup := zeroDiffusionSymbolSupNorm_pos P.hγ₁ P.hγ₂ hη.le
  have hη₁ : 0 < etaX P.xL P.xR P.T P.γ₁ N M := etaX_pos P.hx P.hT P.hγ₁ N hM
  have hω_prod : ω * (M_sup / a₀) < 2 := by
    have hmul := mul_lt_mul_of_pos_right hω (div_pos hM_sup ha₀)
    rwa [show (2 * a₀ / M_sup) * (M_sup / a₀) = 2 by field_simp [ha₀.ne', hM_sup.ne']] at hmul
  let α : ℝ := ω * (2 - ω * (M_sup / a₀))
  refine ⟨α, mul_pos hω0 (sub_pos.mpr hω_prod), fun m hm1 hmM e ↦ ?_⟩
  have hA_m : (pdeSystemMatrix P N M m).PosDef := by
    rw [pdeSystemMatrix_eq_zeroDiffusion_add_diag P N hM m]
    exact (posDef_zeroDiffusionMatrix N P.hγ₁ P.hγ₂ hη).add_posSemidef
      (Matrix.PosSemidef.diagonal fun p ↦ div_nonneg (by
        rw [benchmarkDiffusionVec_apply]
        exact hd.1 _ (gridPointX_succ_mem_Ioo P.hx p.2) _ (gridPointY_succ_mem_Ioo P.hy p.1)
          _ (gridPointT_mem_Ioc P.hT hm1 hmM)) hη₁.le)
  have hmax_le : hA_m.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤ M_sup / a₀ :=
    (pdeSystemMatrix_diagNormalized_maxEigenvalue_le hd N hm1 hmM).1
  obtain ⟨_, hsm⟩ := Matrix.weightedJacobi_smoothing_property hA_m hω0
    ((mul_le_mul_of_nonneg_left hmax_le hω0.le).trans_lt hω_prod)
  have hα_le : α ≤ ω * (2 - ω * hA_m.diagNormalizedMatrix.isHermitian.maxEigenvalue) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hmax_le hω0.le]) hω0.le
  linarith [hsm e,
    mul_le_mul_of_nonneg_right hα_le (sq_nonneg (Matrix.energyNorm2 (pdeSystemMatrix P N M m) e))]

/-- Explicit time-uniform prolongation approximation constant
$\beta = \beta_0 \left(1 + \frac{\hat{d}}{\eta_1 a_0}\right)$ for `pdeSystemMatrix P N M m` given
a concrete uniform upper bound $\hat{d} \ge 0$ on $P.d$. -/
theorem pdeSystemMatrix_approximation_of_bound (P : RieszDiffusionPDE)
    (hd_nonneg : ∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T,
      0 ≤ P.d x y t)
    {dHat : ℝ} (hdHat0 : 0 ≤ dHat)
    (hdHat : ∀ x ∈ Set.Ioo P.xL P.xR, ∀ y ∈ Set.Ioo P.yL P.yR, ∀ t ∈ Set.Ioc 0 P.T,
      P.d x y t ≤ dHat)
    (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M) :
    let η_ratio := etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N
    let a₀ := zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio
    let β₀ := 4 * a₀ / min (-2 ^ P.γ₁ * Real.cos (P.γ₁ * Real.pi / 2))
      (-η_ratio * 2 ^ P.γ₂ * Real.cos (P.γ₂ * Real.pi / 2))
    let β := β₀ * (1 + dHat / (etaX P.xL P.xR P.T P.γ₁ N M * a₀))
    0 < β ∧ ∀ m, 1 ≤ m → m ≤ M → ∀ e : Fin N × Fin N → ℝ,
      ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
        Matrix.energyNorm0 (pdeSystemMatrix P N M m) (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
          β * Matrix.energyNorm1 (pdeSystemMatrix P N M m) e ^ 2 := by
  intro η_ratio a₀ β₀ β
  have hη : 0 < η_ratio := etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N
  have ha₀ : 0 < a₀ := zeroDiffusionDiag_pos (by linarith [P.hγ₁.1]) (by linarith [P.hγ₂.1]) hη.le
  have hη₁ : 0 < etaX P.xL P.xR P.T P.γ₁ N M := etaX_pos P.hx P.hT P.hγ₁ N hM
  obtain ⟨hβ₀, happ₀⟩ := zeroDiffusionMatrix_approximation_property N P.hγ₁ P.hγ₂ hη
  have hdiag_A₀ : ∀ p : Fin N × Fin N, a₀ ≤ zeroDiffusionMatrix N P.γ₁ P.γ₂ η_ratio p p :=
    fun p ↦ by
      rw [zeroDiffusionMatrix_diag_eq, show a₀ = _ from zeroDiffusionDiag_eq _ _ _]; linarith
  refine ⟨mul_pos hβ₀ (add_pos_of_pos_of_nonneg one_pos (div_nonneg hdHat0 (mul_pos hη₁ ha₀).le)),
    fun m hm1 hmM e ↦ ?_⟩
  have hd_bounds : ∀ p : Fin N × Fin N,
      0 ≤ benchmarkDiffusionVec P N M m p / etaX P.xL P.xR P.T P.γ₁ N M ∧
        benchmarkDiffusionVec P N M m p / etaX P.xL P.xR P.T P.γ₁ N M ≤
          dHat / etaX P.xL P.xR P.T P.γ₁ N M := fun p ↦ by
    rw [benchmarkDiffusionVec_apply]
    have hx := gridPointX_succ_mem_Ioo P.hx p.2; have hy := gridPointY_succ_mem_Ioo P.hy p.1
    have ht := gridPointT_mem_Ioc P.hT hm1 hmM
    exact ⟨div_nonneg (hd_nonneg _ hx _ hy _ ht) hη₁.le,
      div_le_div_of_nonneg_right (hdHat _ hx _ hy _ ht) hη₁.le⟩
  obtain ⟨_, happ_m⟩ := diagPerturbation_approximation_of_bounds
    (posDef_zeroDiffusionMatrix N P.hγ₁ P.hγ₂ hη) ha₀ hdiag_A₀
    (div_nonneg hdHat0 hη₁.le) hd_bounds (twoGridProlongation N) hβ₀ happ₀
  rw [pdeSystemMatrix_eq_zeroDiffusion_add_diag P N hM m]
  obtain ⟨e_H, he_H⟩ := happ_m e
  exact ⟨e_H, he_H.trans_eq (by dsimp [β]; rw [div_div]; rfl)⟩

/-- Time-uniform full-weighting prolongation approximation property for `pdeSystemMatrix P N M m`
under `IsNonnegBoundedDiffusion P`. -/
theorem pdeSystemMatrix_time_uniform_approximation (P : RieszDiffusionPDE)
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M) :
    ∃ β > 0, ∀ m, 1 ≤ m → m ≤ M → ∀ e : Fin N × Fin N → ℝ,
      ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
        Matrix.energyNorm0 (pdeSystemMatrix P N M m) (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
          β * Matrix.energyNorm1 (pdeSystemMatrix P N M m) e ^ 2 := by
  obtain ⟨dHat, hdHat0, hdHat⟩ := hd.2
  obtain ⟨hβ, happ⟩ := pdeSystemMatrix_approximation_of_bound P hd.1 hdHat0 hdHat N hM
  exact ⟨_, hβ, happ⟩

end TimeUniformSmoothingAndApproximation

/-! ### 3. Variable-Diffusion Two-Grid Convergence and Universal $(0, 1]$ Relaxation Window -/

section VariableDiffusionConvergence

/-- Multi-step error propagation for the $(0, 1)$-smoothed Galerkin two-grid cycle: after $k$
cycles, the error is propagated by `Matrix.rugeStubenTwoGridMatrix A P G_ω ^ k`. -/
theorem twoGridIterStep_zero_one_iterate_sub_sol {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    {b u_sol : I → ℝ} (hu : A *ᵥ u_sol = b) (u₀ : I → ℝ) (k : ℕ) :
    (twoGridIterStep A P ω 0 1 b)^[k] u₀ - u_sol =
      (Matrix.rugeStubenTwoGridMatrix A P (Matrix.weightedJacobiMatrix A ω) ^ k) *ᵥ
        (u₀ - u_sol) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', twoGridIterStep_zero_one_sub_sol A P ω hu, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

section GelfandIterationConvergence

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-- Linear iteration convergence from spectral radius strictly below $1$: if
`u k - u_sol = (E ^ k) *ᵥ e₀` and `spectralRadius ℂ (E.map Complex.ofReal) < 1`, then
`u k → u_sol` as `k → ∞`. -/
theorem tendsto_iter_of_spectralRadius_lt_one {I : Type*} [Fintype I] [DecidableEq I]
    {E : Matrix I I ℝ} (hρ : spectralRadius ℂ (E.map Complex.ofReal) < 1)
    {u_sol e₀ : I → ℝ} {u : ℕ → I → ℝ} (hu : ∀ k : ℕ, u k - u_sol = (E ^ k) *ᵥ e₀) :
    Tendsto u atTop (𝓝 u_sol) := by
  have : CompleteSpace (Matrix I I ℂ) := Matrix.linftyOpCompleteSpace
  let M_C : Matrix I I ℂ := E.map Complex.ofReal
  have hg_eq : spectralRadius ℂ M_C = ENNReal.ofReal (gelfandRadius M_C) :=
    spectrum.spectralRadius_eq_gelfandRadius M_C
  have hg_lt : gelfandRadius M_C < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by rwa [ENNReal.ofReal_one, ← hg_eq])
  have hg_nonneg : 0 ≤ gelfandRadius M_C := gelfandRadius_nonneg M_C
  let r : ℝ := (gelfandRadius M_C + 1) / 2
  have hr_gt : gelfandRadius M_C < r := by dsimp [r]; linarith
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M_C hr_gt
  have hmap_pow : ∀ k : ℕ, (E ^ k).map Complex.ofReal = M_C ^ k := fun k ↦
    map_pow (Complex.ofRealHom.mapMatrix) E k
  have hnorm_eq : ∀ B : Matrix I I ℝ, ‖B.map Complex.ofReal‖ = ‖B‖ := fun B ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]; congr 1
    exact Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Complex.nnNorm_real (B i j)
  have hbound : ∀ k : ℕ, ‖u k - u_sol‖ ≤ (C * ‖e₀‖) * r ^ k := fun k ↦ by
    have hEk : ‖E ^ k‖ ≤ C * r ^ k := by rw [← hnorm_eq (E ^ k), hmap_pow k]; exact hC_pow k
    rw [hu k]
    exact (Matrix.linfty_opNorm_mulVec (E ^ k) e₀).trans
      ((mul_le_mul_of_nonneg_right hEk (norm_nonneg e₀)).trans_eq (by ring))
  have htend : Tendsto (fun k : ℕ ↦ (C * ‖e₀‖) * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (C * ‖e₀‖)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun k ↦ norm_nonneg (u k - u_sol)) hbound htend)

end GelfandIterationConvergence

/-- Time-uniform two-grid and one-coarse-level V-cycle convergence for `pdeSystemMatrix`: for
`IsNonnegBoundedDiffusion P`, $N \ge 1$, $M > 0$, and
$\omega \in (0, 2 a_0 / \|f_{\gamma_1,\gamma_2}\|_\infty)$, there exists a time-independent
contraction factor $q \in [0, 1)$ uniformly bounding the energy operator norm and spectral radius,
guaranteeing iterate convergence and finite-step residual stopping across all $1 \le m \le M$. -/
theorem pdeSystemMatrix_twoGrid_convergence (P : RieszDiffusionPDE)
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M) {ω : ℝ}
    (hω : ω ∈ Set.Ioo 0
      (2 * zeroDiffusionDiag P.γ₁ P.γ₂ (etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N) /
        zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ (etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N))) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ M →
      let A_m := pdeSystemMatrix P N M m
      let P_interp := twoGridProlongation N
      let G_m := Matrix.weightedJacobiMatrix A_m ω
      let E_TG := Matrix.rugeStubenTwoGridMatrix A_m P_interp G_m
      (spectralRadius ℂ (E_TG.map Complex.ofReal) ≤ ENNReal.ofReal q ∧
        spectralRadius ℂ (E_TG.map Complex.ofReal) < 1) ∧
      Matrix.energyOpNorm1 A_m E_TG ≤ q ∧
      ((∀ b u₀ : Fin N × Fin N → ℝ,
          Tendsto (fun k : ℕ ↦ (twoGridIterStep A_m P_interp ω 0 1 b)^[k] u₀)
            atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
        (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 → ∀ (u₀ : Fin N × Fin N → ℝ) {tol : ℝ}, 0 < tol →
          ∃ k : ℕ, relInfResidual A_m b ((twoGridIterStep A_m P_interp ω 0 1 b)^[k] u₀) < tol)) ∧
      (Matrix.energyOpNorm1 A_m (vCycleErrorMatrix 1 N A_m ω) ≤ q ∧
        spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω).map Complex.ofReal) ≤ ENNReal.ofReal q ∧
        spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω).map Complex.ofReal) < 1) := by
  obtain ⟨α, hα, hsm⟩ := pdeSystemMatrix_time_uniform_smoothing P hd N hM hω.1 hω.2
  obtain ⟨β, hβ, happ⟩ := pdeSystemMatrix_time_uniform_approximation P hd N hM
  let q : ℝ := Real.sqrt (1 - α / β)
  obtain ⟨_, _, _, hq_lt1, _⟩ := rugeStuben_twoGrid_lemma (posDef_pdeSystemMatrix hd N le_rfl hM)
    (injective_twoGridProlongation N) _ card_coarse_lt_fine hα hβ
    (hsm 1 le_rfl hM) (happ 1 le_rfl hM)
  refine ⟨q, ⟨Real.sqrt_nonneg _, hq_lt1⟩, fun m hm1 hmM ↦ ?_⟩
  intro A_m P_interp G_m E_TG
  have hA_m : A_m.PosDef := posDef_pdeSystemMatrix hd N hm1 hmM
  have hdet : IsUnit A_m.det := A_m.isUnit_iff_isUnit_det.mp hA_m.isUnit
  obtain ⟨_, hspec_le_op, hop_le_q, _, hspec_lt1⟩ := rugeStuben_twoGrid_lemma hA_m
    (injective_twoGridProlongation N) G_m card_coarse_lt_fine hα hβ (hsm m hm1 hmM) (happ m hm1 hmM)
  have hspec_le_q : spectralRadius ℂ (E_TG.map Complex.ofReal) ≤ ENNReal.ofReal q :=
    hspec_le_op.trans (ENNReal.ofReal_le_ofReal hop_le_q)
  have hsol : ∀ b : Fin N × Fin N → ℝ, A_m *ᵥ (A_m⁻¹ *ᵥ b) = b := fun b ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hρ_jac : spectralRadius ℂ (((Matrix.diagonal A_m.diag)⁻¹ * A_m).map Complex.ofReal) <
      ENNReal.ofReal (2 / ω) := by
    obtain ⟨hAm_norm, _, hrad_Am⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA_m
    have heq_eig : hAm_norm.isHermitian.maxEigenvalue =
        hA_m.diagNormalizedMatrix.isHermitian.maxEigenvalue := rfl
    rw [hrad_Am, heq_eig]
    refine (ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos hω.1)).mpr ?_
    set η_ratio := etaRatio P.xL P.xR P.yL P.yR P.γ₁ P.γ₂ N
    have hη : 0 < η_ratio := etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N
    have ha₀ : 0 < zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio :=
      zeroDiffusionDiag_pos (by linarith [P.hγ₁.1]) (by linarith [P.hγ₂.1]) hη.le
    have hM_sup : 0 < zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio :=
      zeroDiffusionSymbolSupNorm_pos P.hγ₁ P.hγ₂ hη.le
    refine (pdeSystemMatrix_diagNormalized_maxEigenvalue_le hd N hm1 hmM).1.trans_lt
      ((lt_div_iff₀ hω.1).mpr ?_)
    have hmul := mul_lt_mul_of_pos_right hω.2 (div_pos hM_sup ha₀)
    rw [show (2 * zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio /
        zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio) *
        (zeroDiffusionSymbolSupNorm P.γ₁ P.γ₂ η_ratio / zeroDiffusionDiag P.γ₁ P.γ₂ η_ratio) = 2
      by field_simp [ha₀.ne', hM_sup.ne']] at hmul
    linarith
  obtain ⟨hv_op, hv_spec⟩ := vCycleErrorMatrix_one_energyOpNorm1_le hA_m hω.1 hρ_jac
  rw [← twoGridProlongation_def] at hv_op hv_spec
  have hv_spec_q : spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω).map Complex.ofReal) ≤
      ENNReal.ofReal q := hv_spec.trans (ENNReal.ofReal_le_ofReal hop_le_q)
  exact ⟨⟨hspec_le_q, hspec_lt1⟩, hop_le_q,
    ⟨fun b u₀ ↦ tendsto_iter_of_spectralRadius_lt_one hspec_lt1
      (twoGridIterStep_zero_one_iterate_sub_sol A_m P_interp ω (hsol b) u₀),
      fun {b} hb u₀ {tol} htol ↦ exists_iter_relInfResidual_lt_tol hA_m hspec_lt1 hb u₀
        (twoGridIterStep_zero_one_iterate_sub_sol A_m P_interp ω (hsol b) u₀) htol⟩,
    ⟨hv_op.trans hop_le_q, hv_spec_q,
      hv_spec_q.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hq_lt1)⟩⟩

/-- Strict exponential-secant inequality $2^\gamma < 2 \gamma$ for all $\gamma \in (1, 2)$. -/
theorem two_rpow_lt_two_mul {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) : (2 : ℝ) ^ γ < 2 * γ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (Real.log 2))
    (Set.mem_univ (2 * Real.log 2)) (by linarith) (sub_pos.mpr hγ.2) (sub_pos.mpr hγ.1) (by ring)
  simp only [smul_eq_mul] at hconv
  have hexp1 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hexp2 : Real.exp (2 * Real.log 2) = 4 := by rw [two_mul, Real.exp_add, hexp1]; norm_num
  rw [show (2 - γ) * Real.log 2 + (γ - 1) * (2 * Real.log 2) = Real.log 2 * γ by ring,
    ← Real.rpow_def_of_pos two_pos γ, hexp1, hexp2] at hconv
  linarith

/-- Closed-form expression $\frac{2 a_0}{\|f_{\gamma_1,\gamma_2}\|_\infty} =
\frac{4 \gamma_1 + 4 \eta_{\mathrm{ratio}} \gamma_2}{2^{\gamma_1 + 1} +
\eta_{\mathrm{ratio}} 2^{\gamma_2 + 1}}$ for $\gamma_1, \gamma_2 \in (1, 2)$ and
$\eta_{\mathrm{ratio}} \ge 0$. -/
theorem two_mul_zeroDiffusionDiag_div_supNorm_eq {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio) :
    2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio =
      (4 * γ₁ + 4 * η_ratio * γ₂) / (2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1)) := by
  rw [zeroDiffusionDiag_eq, zeroDiffusionSymbolSupNorm_eq hγ₁ hγ₂ hη]; ring_nf

/-- Strict lower bound $1 < 2 a_0 / \|f_{\gamma_1,\gamma_2}\|_\infty$ across all fractional orders
$\gamma_1, \gamma_2 \in (1, 2)$ and anisotropy ratios $\eta_{\mathrm{ratio}} > 0$. -/
theorem one_lt_two_mul_zeroDiffusionDiag_div_supNorm {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    1 < 2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio := by
  rw [two_mul_zeroDiffusionDiag_div_supNorm_eq hγ₁ hγ₂ hη.le,
    one_lt_div (add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hη.le (by positivity)))]
  have h1 : (2 : ℝ) ^ (γ₁ + 1) < 4 * γ₁ := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; linarith [two_rpow_lt_two_mul hγ₁]
  have h2 : (2 : ℝ) ^ (γ₂ + 1) < 4 * γ₂ := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; linarith [two_rpow_lt_two_mul hγ₂]
  linarith [mul_lt_mul_of_pos_left h2 hη]

/-- Conservative parameter-free convergence theorem on $(0, 1]$: under `IsNonnegBoundedDiffusion P`,
every relaxation weight $\omega \in (0, 1]$ guarantees time-uniform TGM and one-coarse-level V-cycle
contraction, iterate convergence to the exact discrete solution, and finite-iteration
$\mathrm{RRES} \le 10^{-7}$ stopping across all $1 \le m \le M$. -/
theorem pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc (P : RieszDiffusionPDE)
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M)
    {ω : ℝ} (hω : ω ∈ Set.Ioc 0 1) :
    ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ M →
      let A_m := pdeSystemMatrix P N M m
      let P_interp := twoGridProlongation N
      let G_m := Matrix.weightedJacobiMatrix A_m ω
      let E_TG := Matrix.rugeStubenTwoGridMatrix A_m P_interp G_m
      (spectralRadius ℂ (E_TG.map Complex.ofReal) ≤ ENNReal.ofReal q ∧
        spectralRadius ℂ (E_TG.map Complex.ofReal) < 1 ∧ Matrix.energyOpNorm1 A_m E_TG ≤ q) ∧
      ((∀ b u₀ : Fin N × Fin N → ℝ,
          Tendsto (fun k : ℕ ↦ (twoGridIterStep A_m P_interp ω 0 1 b)^[k] u₀)
            atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
        (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
          ∃ k : ℕ, relInfResidual A_m b ((twoGridIterStep A_m P_interp ω 0 1 b)^[k] 0) ≤
            (10 : ℝ) ^ (-7 : ℤ))) ∧
      (Matrix.energyOpNorm1 A_m (vCycleErrorMatrix 1 N A_m ω) ≤ q ∧
        spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω).map Complex.ofReal) ≤ ENNReal.ofReal q ∧
        spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω).map Complex.ofReal) < 1 ∧
        (∀ b u₀ : Fin N × Fin N → ℝ,
          Tendsto (fun k : ℕ ↦ (vCycleSolve 1 N A_m ω b)^[k] u₀) atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
        (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
          ∃ k : ℕ, relInfResidual A_m b ((vCycleSolve 1 N A_m ω b)^[k] 0) ≤
            (10 : ℝ) ^ (-7 : ℤ))) := by
  have h1_lt := one_lt_two_mul_zeroDiffusionDiag_div_supNorm P.hγ₁ P.hγ₂
    (etaRatio_pos P.hx P.hy P.hγ₁ P.hγ₂ N)
  obtain ⟨q, hq_mem, hconv⟩ := pdeSystemMatrix_twoGrid_convergence P hd N hM
    ⟨hω.1, hω.2.trans_lt h1_lt⟩
  refine ⟨q, hq_mem, fun m hm1 hmM ↦ ?_⟩
  intro A_m P_interp G_m E_TG
  have hA_m : A_m.PosDef := posDef_pdeSystemMatrix hd N hm1 hmM
  have hdet : IsUnit A_m.det := A_m.isUnit_iff_isUnit_det.mp hA_m.isUnit
  have hsol : ∀ b : Fin N × Fin N → ℝ, A_m *ᵥ (A_m⁻¹ *ᵥ b) = b := fun b ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨⟨hspec_le, hspec_lt⟩, hop_le, ⟨htend_tg, htol_tg⟩, ⟨hv_op, hv_spec, hv_lt⟩⟩ :=
    hconv m hm1 hmM
  refine ⟨⟨hspec_le, hspec_lt, hop_le⟩, ⟨htend_tg, fun hb ↦ ?_⟩,
    ⟨hv_op, hv_spec, hv_lt, fun b u₀ ↦ tendsto_iter_of_spectralRadius_lt_one hv_lt
      (vCycleSolve_iterate_sub_sol 1 N hA_m ω (hsol b) u₀),
      fun hb ↦ exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven hA_m hv_lt hb⟩⟩
  obtain ⟨k, hk⟩ := htol_tg hb 0 (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-7 : ℤ))
  exact ⟨k, hk.le⟩

end VariableDiffusionConvergence

/-! ### 4. End-to-End GPR + Multigrid Convergence and Benchmark Instantiations -/

section GPRSynthesisAndBenchmarks

/-- End-to-end data-driven GPR + multigrid convergence guarantee: for any `RieszDiffusionPDE`
satisfying `IsNonnegBoundedDiffusion P`, any $N \ge 1$, $M > 0$, GPR kernel parameters
$\delta_{\mathcal{F}}, \delta_{\mathcal{L}}, \delta$, and training data
$(N_{\mathrm{train}}, \omega_{\mathrm{obs}})$, `gprClampedOmega` lies in
$[1/1000, 1] \subseteq (0, 1]$, matches `gprPosteriorMeanScalar` on $[1/1000, 1]$, and guarantees
time-uniform TGM and one-coarse-level V-cycle convergence across all $1 \le m \le M$. -/
theorem gprClampedOmega_pdeSystemMatrix_convergence (P : RieszDiffusionPDE)
    (hd : IsNonnegBoundedDiffusion P) (N : ℕ) [NeZero N] {M : ℕ} (hM : 0 < M)
    (δF δL δ : ℝ) {d : ℕ} (N_train : Fin d → ℝ) (ω_obs : Fin d → ℝ) :
    let ω_gpr := gprClampedOmega δF δL δ N_train ω_obs (N : ℝ)
    ω_gpr ∈ Set.Icc (1 / 1000 : ℝ) 1 ∧ ω_gpr ∈ Set.Ioc (0 : ℝ) 1 ∧
      (gprPosteriorMeanScalar δF δL δ N_train (N : ℝ) ω_obs ∈ Set.Icc (1 / 1000 : ℝ) 1 →
        ω_gpr = gprPosteriorMeanScalar δF δL δ N_train (N : ℝ) ω_obs) ∧
      ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ M →
        let A_m := pdeSystemMatrix P N M m
        let P_interp := twoGridProlongation N
        let G_m := Matrix.weightedJacobiMatrix A_m ω_gpr
        let E_TG := Matrix.rugeStubenTwoGridMatrix A_m P_interp G_m
        (spectralRadius ℂ (E_TG.map Complex.ofReal) ≤ ENNReal.ofReal q ∧
          spectralRadius ℂ (E_TG.map Complex.ofReal) < 1 ∧ Matrix.energyOpNorm1 A_m E_TG ≤ q) ∧
        ((∀ b u₀ : Fin N × Fin N → ℝ,
            Tendsto (fun k : ℕ ↦ (twoGridIterStep A_m P_interp ω_gpr 0 1 b)^[k] u₀)
              atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
          (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
            ∃ k : ℕ, relInfResidual A_m b
              ((twoGridIterStep A_m P_interp ω_gpr 0 1 b)^[k] 0) ≤ (10 : ℝ) ^ (-7 : ℤ))) ∧
        (Matrix.energyOpNorm1 A_m (vCycleErrorMatrix 1 N A_m ω_gpr) ≤ q ∧
          spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω_gpr).map Complex.ofReal) ≤
            ENNReal.ofReal q ∧
          spectralRadius ℂ ((vCycleErrorMatrix 1 N A_m ω_gpr).map Complex.ofReal) < 1 ∧
          (∀ b u₀ : Fin N × Fin N → ℝ,
            Tendsto (fun k : ℕ ↦ (vCycleSolve 1 N A_m ω_gpr b)^[k] u₀) atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
          (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
            ∃ k : ℕ, relInfResidual A_m b ((vCycleSolve 1 N A_m ω_gpr b)^[k] 0) ≤
              (10 : ℝ) ^ (-7 : ℤ))) :=
  ⟨gprClampedOmega_mem_Icc δF δL δ N_train ω_obs (N : ℝ),
    gprClampedOmega_mem_Ioc δF δL δ N_train ω_obs (N : ℝ),
    gprClampedOmega_eq_posteriorMeanScalar δF δL δ N_train ω_obs (N : ℝ),
    pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc P hd N hM
      (gprClampedOmega_mem_Ioc δF δL δ N_train ω_obs (N : ℝ))⟩

/-- Verification of `IsNonnegBoundedDiffusion` for `example31ZeroPDE` ($d \equiv 0$). -/
theorem isNonnegBoundedDiffusion_example31ZeroPDE :
    IsNonnegBoundedDiffusion example31ZeroPDE := by
  rw [isNonnegBoundedDiffusion_iff, example31ZeroPDE_def]; dsimp
  exact ⟨fun _ _ _ _ _ _ ↦ le_rfl, 0, le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩

/-- Verification of `IsNonnegBoundedDiffusion` for `example31VarPDE`
($0 \le (1 + x)^7 (1 + y)^7 \le 16384$ on $(0, 1)^2 \times (0, 1]$). -/
theorem isNonnegBoundedDiffusion_example31VarPDE :
    IsNonnegBoundedDiffusion example31VarPDE := by
  rw [isNonnegBoundedDiffusion_iff, example31VarPDE_def]; dsimp
  exact ⟨fun x hx y hy t _ ↦
    (example31VarDiff_bounds (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) t).1,
    16384, by norm_num, fun x hx y hy t _ ↦
    (example31VarDiff_bounds (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) t).2.2⟩

/-- Verification of `IsNonnegBoundedDiffusion` for `example51PDE` across all
$\gamma_1, \gamma_2 \in (1, 2)$ ($0 \le \log(1 + x)(y + 1)^2 \le 4 \log 2$). -/
theorem isNonnegBoundedDiffusion_example51PDE {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    IsNonnegBoundedDiffusion (example51PDE γ₁ γ₂ hγ₁ hγ₂) := by
  rw [isNonnegBoundedDiffusion_iff, example51PDE_def]; dsimp
  exact ⟨fun x hx y hy t _ ↦
    (example51Diff_bounds (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) t).1,
    4 * Real.log 2, mul_nonneg (by norm_num) (Real.log_nonneg one_le_two), fun x hx y hy t _ ↦
    (example51Diff_bounds (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) t).2⟩

/-- Verification of `IsNonnegBoundedDiffusion` for `example52PDE` across all
$\gamma_1, \gamma_2 \in (1, 2)$ ($d \equiv 10^{-6}$). -/
theorem isNonnegBoundedDiffusion_example52PDE {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) :
    IsNonnegBoundedDiffusion (example52PDE γ₁ γ₂ hγ₁ hγ₂) := by
  rw [isNonnegBoundedDiffusion_iff, example52PDE_def]; dsimp
  exact ⟨fun x _ y _ t _ ↦ (example52Diff_bounds x y t).1,
    1e-6, by norm_num, fun x _ y _ t _ ↦ (example52Diff_bounds x y t).2⟩

/-- Admissible V-cycle coarsening depth $L_k = k + 2$, coarsest-grid dimension $16 \times 16$
(order $256 \le 1000$), minimality of $L_k$, and linear $O(N_k^2)$ V-cycle work bound across all
four dyadic benchmark test meshes `benchmarkTestGrid k` ($64, 128, 256, 512$). -/
theorem isAdmissibleCoarsestLevel_benchmarkTestGrid (k : Fin 4) :
    0 < benchmarkTestGrid k ∧ vCycleGridSize (benchmarkTestGrid k) (k.1 + 2) = 16 ∧
      vCycleDOF (benchmarkTestGrid k) (k.1 + 2) = 256 ∧
      IsAdmissibleCoarsestLevel (benchmarkTestGrid k) (k.1 + 2) ∧
      (∀ j < k.1 + 2, ¬ IsAdmissibleCoarsestLevel (benchmarkTestGrid k) j) ∧
      (∀ {C_level C_coarse : ℝ}, 0 ≤ C_level → 0 ≤ C_coarse →
        Matrix.vCycleWork (k.1 + 2) (vCycleDOF (benchmarkTestGrid k)) C_level C_coarse ≤
          (4 / 3) * C_level * ((benchmarkTestGrid k : ℝ) ^ 2) + 1000 * C_coarse) := by
  let Q (n L : ℕ) : Prop := 0 < n ∧ vCycleGridSize n L = 16 ∧ vCycleDOF n L = 256 ∧
    IsAdmissibleCoarsestLevel n L ∧ ∀ j < L, ¬ IsAdmissibleCoarsestLevel n j
  have hadm : Q (benchmarkTestGrid k) (k.1 + 2) := by
    obtain ⟨h0, h1, h2, h3⟩ := benchmarkTestGrid_values
    fin_cases k
    · change Q (benchmarkTestGrid 0) 2; rw [h0]; exact ⟨by decide, isAdmissibleCoarsestLevel_64_2⟩
    · change Q (benchmarkTestGrid 1) 3; rw [h1]; exact ⟨by decide, isAdmissibleCoarsestLevel_128_3⟩
    · change Q (benchmarkTestGrid 2) 4; rw [h2]; exact ⟨by decide, isAdmissibleCoarsestLevel_256_4⟩
    · change Q (benchmarkTestGrid 3) 5; rw [h3]; exact ⟨by decide, isAdmissibleCoarsestLevel_512_5⟩
  refine ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1, hadm.2.2.2.2, fun hCl hCc ↦ ?_⟩
  simpa using vCycleWork_vCycleDOF_le_of_admissible hadm.2.2.2.1 hCl hCc

private lemma benchmark_gpr_mesh_convergence {P : RieszDiffusionPDE}
    (hd : IsNonnegBoundedDiffusion P) (δF δL : ℝ) (ω_idx : Fin 10 → Fin 1000)
    {M : ℕ} (hM : 0 < M) (k : Fin 4) :
    let N := benchmarkTestGrid k; let ω_gpr := benchmarkGPRRelaxation δF δL ω_idx k
    ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ M →
      let A_m := pdeSystemMatrix P N M m
      Matrix.energyOpNorm1 A_m (Matrix.rugeStubenTwoGridMatrix A_m (twoGridProlongation N)
          (Matrix.weightedJacobiMatrix A_m ω_gpr)) ≤ q ∧
        (∀ b u₀ : Fin N × Fin N → ℝ,
          Tendsto (fun n : ℕ ↦ (twoGridIterStep A_m (twoGridProlongation N) ω_gpr 0 1 b)^[n] u₀)
            atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
        (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
          ∃ n : ℕ, relInfResidual A_m b ((vCycleSolve 1 N A_m ω_gpr b)^[n] 0) ≤
            (10 : ℝ) ^ (-7 : ℤ)) := by
  have : NeZero (benchmarkTestGrid k) := ⟨(isAdmissibleCoarsestLevel_benchmarkTestGrid k).1.ne'⟩
  obtain ⟨_, _, _, q, hq, hqm⟩ := gprClampedOmega_pdeSystemMatrix_convergence P hd
    (benchmarkTestGrid k) hM δF δL paperNoiseStd paperTrainingGrid
    (fun i ↦ paperOmegaGrid (ω_idx i))
  refine ⟨q, hq, fun m hm1 hmM ↦ ?_⟩
  obtain ⟨⟨_, _, hop⟩, ⟨htend, _⟩, ⟨_, _, _, _, hrres_vc⟩⟩ := hqm m hm1 hmM
  simpa only [benchmarkGPRRelaxation_apply] using ⟨hop, htend, hrres_vc⟩

/-- Joint end-to-end verification across all benchmark problems: GPR covariance positive
definiteness and out-of-sample admissibility, minimal V-cycle coarsening ($\le 1000$ coarsest order
and linear $O(N^2)$ work), classical solutionhood, `IsNonnegBoundedDiffusion`, and uniform
GPR-accelerated TGM / V-cycle convergence across `example31ZeroPDE`, `example31VarPDE`, all three
fractional-order pairs of `example51PDE`, and all three pairs of `example52PDE` on
`benchmarkTestGrid` ($N \in \{64, 128, 256, 512\}$). -/
theorem benchmark_examples_gpr_twoGrid_convergence {δF δL : ℝ} (hδF : 0 < δF) (hδL : 0 < δL)
    (ω_idx : Fin 10 → Fin 1000) {M : ℕ} (hM : 0 < M) :
    ((gprCovMatrix δF δL paperTrainingGrid paperTrainingGrid).PosDef ∧
      (gprNoisyCov δF δL paperNoiseStd paperTrainingGrid).PosDef ∧
      ∀ (i : Fin 10) (k : Fin 4),
        paperTrainingGrid i < (benchmarkTestGrid k : ℝ) ∧
          benchmarkGPRRelaxation δF δL ω_idx k ∈ Set.Icc (1 / 1000 : ℝ) 1) ∧
    (∀ k : Fin 4, IsAdmissibleCoarsestLevel (benchmarkTestGrid k) (k.1 + 2) ∧
      ∀ {C_level C_coarse : ℝ}, 0 ≤ C_level → 0 ≤ C_coarse →
        Matrix.vCycleWork (k.1 + 2) (vCycleDOF (benchmarkTestGrid k)) C_level C_coarse ≤
          (4 / 3) * C_level * ((benchmarkTestGrid k : ℝ) ^ 2) + 1000 * C_coarse) ∧
    (∀ P ∈ ({example31ZeroPDE, example31VarPDE} : Set RieszDiffusionPDE),
      IsClassicalRieszSolution P example31Sol ∧ IsNonnegBoundedDiffusion P ∧
        IsAdmissibleCoarsestLevel 64 2 ∧
        ∀ ω ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ 4 →
          Matrix.energyOpNorm1 (pdeSystemMatrix P 64 4 m)
              (Matrix.rugeStubenTwoGridMatrix (pdeSystemMatrix P 64 4 m) (twoGridProlongation 64)
                (Matrix.weightedJacobiMatrix (pdeSystemMatrix P 64 4 m) ω)) ≤ q ∧
            spectralRadius ℂ ((vCycleErrorMatrix 1 64 (pdeSystemMatrix P 64 4 m) ω).map
              Complex.ofReal) < 1) ∧
    (∀ (P : RieszDiffusionPDE) (u_exact : ℝ → ℝ → ℝ → ℝ),
      ((P ∈ ({example51PDE_pair1, example51PDE_pair2, example51PDE_pair3} :
          Set RieszDiffusionPDE) ∧ u_exact = example51Sol) ∨
        (P ∈ ({example52PDE_pair1, example52PDE_pair2, example52PDE_pair3} :
          Set RieszDiffusionPDE) ∧ u_exact = example52Sol)) →
      IsClassicalRieszSolution P u_exact ∧ IsNonnegBoundedDiffusion P ∧
        ∀ k : Fin 4,
          let N := benchmarkTestGrid k; let ω_gpr := benchmarkGPRRelaxation δF δL ω_idx k
          ∃ q ∈ Set.Ico (0 : ℝ) 1, ∀ m, 1 ≤ m → m ≤ M →
            let A_m := pdeSystemMatrix P N M m
            Matrix.energyOpNorm1 A_m (Matrix.rugeStubenTwoGridMatrix A_m (twoGridProlongation N)
                (Matrix.weightedJacobiMatrix A_m ω_gpr)) ≤ q ∧
              (∀ b u₀ : Fin N × Fin N → ℝ,
                Tendsto (fun n : ℕ ↦
                    (twoGridIterStep A_m (twoGridProlongation N) ω_gpr 0 1 b)^[n] u₀)
                  atTop (𝓝 (A_m⁻¹ *ᵥ b))) ∧
              (∀ {b : Fin N × Fin N → ℝ}, b ≠ 0 →
                ∃ n : ℕ, relInfResidual A_m b ((vCycleSolve 1 N A_m ω_gpr b)^[n] 0) ≤
                  (10 : ℝ) ^ (-7 : ℤ))) := by
  obtain ⟨hK_pd, hK_noisy_pd⟩ := posDef_paperTrainingCov hδF hδL
  obtain ⟨hextrap, _, hIcc, _⟩ := benchmarkGPRRelaxation_admissible δF δL ω_idx
  refine ⟨⟨hK_pd, hK_noisy_pd, fun i k ↦ ⟨hextrap i k, hIcc k⟩⟩,
    fun k ↦ ⟨(isAdmissibleCoarsestLevel_benchmarkTestGrid k).2.2.2.1,
      (isAdmissibleCoarsestLevel_benchmarkTestGrid k).2.2.2.2.2⟩, ?_, ?_⟩
  · intro P hP
    have h31 : IsClassicalRieszSolution P example31Sol ∧ IsNonnegBoundedDiffusion P := by
      rcases Set.mem_insert_iff.mp hP with rfl | hP2
      · exact ⟨isClassicalRieszSolution_example31ZeroPDE,
          isNonnegBoundedDiffusion_example31ZeroPDE⟩
      · rw [Set.mem_singleton_iff.mp hP2]
        exact ⟨isClassicalRieszSolution_example31VarPDE, isNonnegBoundedDiffusion_example31VarPDE⟩
    refine ⟨h31.1, h31.2, isAdmissibleCoarsestLevel_64_2.2.2.1, fun ω hω ↦ ?_⟩
    obtain ⟨q, hq, hqm⟩ := pdeSystemMatrix_twoGrid_convergence_of_omega_mem_Ioc P h31.2 64
      (by decide : 0 < 4) hω
    refine ⟨q, hq, fun m hm1 hm4 ↦ ?_⟩
    obtain ⟨⟨_, _, hop⟩, _, ⟨_, _, hv_lt, _, _⟩⟩ := hqm m hm1 hm4
    exact ⟨hop, hv_lt⟩
  · rintro P u_exact (⟨hP51, rfl⟩ | ⟨hP52, rfl⟩)
    · have h51 : IsClassicalRieszSolution P example51Sol ∧ IsNonnegBoundedDiffusion P := by
        rcases hP51 with rfl | rfl | rfl
        · rw [example51PDE_pair1_def]
          exact ⟨isClassicalRieszSolution_example51PDE _ _,
            isNonnegBoundedDiffusion_example51PDE _ _⟩
        · rw [example51PDE_pair2_def]
          exact ⟨isClassicalRieszSolution_example51PDE _ _,
            isNonnegBoundedDiffusion_example51PDE _ _⟩
        · rw [example51PDE_pair3_def]
          exact ⟨isClassicalRieszSolution_example51PDE _ _,
            isNonnegBoundedDiffusion_example51PDE _ _⟩
      exact ⟨h51.1, h51.2, benchmark_gpr_mesh_convergence h51.2 δF δL ω_idx hM⟩
    · have h52 : IsClassicalRieszSolution P example52Sol ∧ IsNonnegBoundedDiffusion P := by
        rcases hP52 with rfl | rfl | rfl
        · rw [example52PDE_pair1_def]
          exact ⟨isClassicalRieszSolution_example52PDE _ _,
            isNonnegBoundedDiffusion_example52PDE _ _⟩
        · rw [example52PDE_pair2_def]
          exact ⟨isClassicalRieszSolution_example52PDE _ _,
            isNonnegBoundedDiffusion_example52PDE _ _⟩
        · rw [example52PDE_pair3_def]
          exact ⟨isClassicalRieszSolution_example52PDE _ _,
            isNonnegBoundedDiffusion_example52PDE _ _⟩
      exact ⟨h52.1, h52.2, benchmark_gpr_mesh_convergence h52.2 δF δL ω_idx hM⟩

end GPRSynthesisAndBenchmarks

end Papers.arxiv_2610_27017
