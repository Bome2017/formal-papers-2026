module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Haghir Chehreghani, "Persistent
   Gaussian Perturbations Prevent Oversmoothing in Recurrent Graph Neural Networks",
   arXiv:2607.28185 (v1), https://arxiv.org/abs/2607.28185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Mathematical Setting: Zero-Mean Projection, Projected Gaussian Noise, and Dirichlet Energy

This module formalizes Section 2 of *Persistent Gaussian Perturbations Prevent Oversmoothing in
Recurrent Graph Neural Networks* (`arXiv:2607.28185v1`):

1. The orthogonal zero-mean projection
   `P = Matrix.centeringProj V = I_N - (1 / N) \mathbf{1}\mathbf{1}^\top` and the zero-mean
   representation subspace `zeroMeanSubspace V d = \mathrm{Im}(P) \subset \mathbb{R}^{N \times d}`.
2. Statistical properties of projected i.i.d. standard Gaussian noise `\bar\Xi = P \Xi`: zero mean,
   columnwise covariance equal to `P`, and expected squared Frobenius norm `(N - 1) d`.
3. Graph Dirichlet energy `\mathcal{E}(H) = (1 / m) \mathrm{Tr}(H^\top L H)`, invariance under
   `P`, edge-difference sum form, and vanishing iff all node representations coincide on connected
   graphs.
4. Definitions of asymptotic oversmoothing and escape from oversmoothing, together with lower and
   upper spectral Rayleigh bounds and quadratic Lipschitz stability in Frobenius norm.

## Main declarations

- `Papers.arxiv_2607_28185.zeroMeanSubspace` and `Papers.arxiv_2607_28185.projectedRep`:
  the zero-mean subspace `\mathcal{X} = \mathrm{Im}(P)` and projection `H \mapsto P H`.
- `Papers.arxiv_2607_28185.projectedNoise_integral_eq_zero`,
  `Papers.arxiv_2607_28185.projectedNoise_cov_col`,
  `Papers.arxiv_2607_28185.projectedNoise_col_law`, and
  `Papers.arxiv_2607_28185.projectedNoise_integral_norm_sq`: mean, column covariance,
  multivariate Gaussian law, and expected squared Frobenius norm of projected Gaussian noise.
- `Papers.arxiv_2607_28185.dirichletEnergy` and
  `Papers.arxiv_2607_28185.dirichletEnergy_eq_zero_iff`: normalized Dirichlet energy and its
  characterization on connected graphs.
- `Papers.arxiv_2607_28185.ExhibitsOversmoothing` and
  `Papers.arxiv_2607_28185.EscapesOversmoothing`: asymptotic oversmoothing and escape.
- `Papers.arxiv_2607_28185.dirichletEnergy_ge_spectral_gap`,
  `Papers.arxiv_2607_28185.dirichletEnergy_le_maxLapEigenvalue`, and
  `Papers.arxiv_2607_28185.abs_dirichletEnergy_sub_le`: Rayleigh spectral bounds and quadratic
  Lipschitz estimate for the Dirichlet energy.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.28185v1`, Section 2):
- `\label{lem:projected_noise}`: `projectedNoise_integral_eq_zero`, `projectedNoise_cov_col`,
  `projectedNoise_col_law`, `projectedNoise_integral_norm_sq`.
- Definition of Dirichlet energy: `dirichletEnergy`, `dirichletEnergy_def`,
  `dirichletEnergy_eq_inner`, `dirichletEnergy_eq_sum_edges`, `dirichletEnergy_projectedRep`.
- `\label{prop:energy_zero}`: `dirichletEnergy_eq_zero_iff`.
- `\label{def:oversmoothing}`: `ExhibitsOversmoothing`.
- `\label{def:escape}`: `EscapesOversmoothing`, `escapesOversmoothing_iff_eventually`.
- `\label{lem:spectral_gap}`: `dirichletEnergy_ge_spectral_gap`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28185

section ZeroMeanSubspace

variable (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)

/-- The zero-mean representation subspace `\mathcal{X} = \mathrm{Im}(P)` consisting of matrices
`H \in \mathbb{R}^{V \times d}` satisfying `Matrix.centeringProj V * H = H`. -/
def zeroMeanSubspace : Submodule ℝ (Matrix V (Fin d) ℝ) where
  carrier := {H | Matrix.centeringProj V * H = H}
  zero_mem' := Matrix.mul_zero _
  add_mem' {A B} hA hB := by rw [Set.mem_ofPred_eq] at hA hB ⊢; rw [Matrix.mul_add, hA, hB]
  smul_mem' c {A} hA := by rw [Set.mem_ofPred_eq] at hA ⊢; rw [Matrix.mul_smul, hA]

/-- Definitional characterization of membership in `zeroMeanSubspace`. -/
@[simp, grind =]
theorem mem_zeroMeanSubspace_iff (H : Matrix V (Fin d) ℝ) :
    H ∈ zeroMeanSubspace V d ↔ Matrix.centeringProj V * H = H := Iff.rfl

/-- A representation matrix lies in `zeroMeanSubspace` iff every feature column has sum zero. -/
theorem mem_zeroMeanSubspace_iff_sum_col_eq_zero (H : Matrix V (Fin d) ℝ) :
    H ∈ zeroMeanSubspace V d ↔ ∀ k : Fin d, ∑ v : V, H v k = 0 := by
  rw [mem_zeroMeanSubspace_iff]
  constructor
  · intro hH k
    have hcol : (fun v ↦ H v k) = Matrix.centeringProj V *ᵥ (fun v ↦ H v k) := by
      ext v
      exact congr_fun (congr_fun hH.symm v) k
    rw [hcol]
    exact Matrix.sum_centeringProj_mulVec V _
  · intro hsum
    ext v k
    exact congr_fun (Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V (hsum k)) v

/-- Orthogonal projection `H \mapsto P H` onto the zero-mean subspace `zeroMeanSubspace V d`. -/
noncomputable def projectedRep (H : Matrix V (Fin d) ℝ) : zeroMeanSubspace V d :=
  ⟨Matrix.centeringProj V * H, by
    rw [mem_zeroMeanSubspace_iff, ← Matrix.mul_assoc, Matrix.centeringProj_mul_centeringProj]⟩

/-- Underlying matrix of `projectedRep V d H`. -/
@[simp, grind =]
theorem coe_projectedRep (H : Matrix V (Fin d) ℝ) :
    (projectedRep V d H : Matrix V (Fin d) ℝ) = Matrix.centeringProj V * H := rfl

/-- `projectedRep V d` acts as the identity on elements of `zeroMeanSubspace V d`. -/
@[simp]
theorem projectedRep_coe (Hbar : zeroMeanSubspace V d) :
    projectedRep V d (Hbar : Matrix V (Fin d) ℝ) = Hbar := by
  ext v k
  exact congr_fun (congr_fun ((mem_zeroMeanSubspace_iff V d _).mp Hbar.2) v) k

@[simp]
theorem projectedRep_zero : projectedRep V d 0 = 0 := by
  ext v k
  simp [Matrix.mul_zero]

@[simp]
theorem projectedRep_add (A B : Matrix V (Fin d) ℝ) :
    projectedRep V d (A + B) = projectedRep V d A + projectedRep V d B := by
  ext v k
  simp [Matrix.mul_add]

@[simp]
theorem projectedRep_smul (c : ℝ) (A : Matrix V (Fin d) ℝ) :
    projectedRep V d (c • A) = c • projectedRep V d A := by
  ext v k
  simp [Matrix.mul_smul]

/-- Contraction of the Frobenius norm under `projectedRep V d`: `‖\bar H‖_F ≤ ‖H‖_F`. -/
theorem norm_projectedRep_le (H : Matrix V (Fin d) ℝ) :
    ‖projectedRep V d H‖ ≤ ‖H‖ := by
  change ‖Matrix.centeringProj V * H‖ ≤ ‖H‖
  have hsq : ‖Matrix.centeringProj V * H‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (Matrix.centeringProj V * H),
      ← real_inner_self_eq_norm_sq H,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum (N := ℝ) fun k _ ↦ ?_
    have hcol : ∀ u : V, (Matrix.centeringProj V * H) u k =
        (Matrix.centeringProj V *ᵥ fun v ↦ H v k) u := fun _ ↦ rfl
    have hsum_proj :
        (∑ u : V, (Matrix.centeringProj V * H) u k * (Matrix.centeringProj V * H) u k) =
          ∑ u : V, (Matrix.centeringProj V *ᵥ fun v ↦ H v k) u ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hcol u, sq]
    have hsum_orig : (∑ u : V, H u k * H u k) = ∑ v : V, H v k ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ (sq _).symm
    rw [hsum_proj, hsum_orig]
    exact Matrix.sum_sq_centeringProj_mulVec_le V (fun v ↦ H v k)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Decomposition `H = (1 / N) \mathbf{1}\mathbf{1}^\top H + \bar H` into constant and zero-mean
components. -/
theorem matrix_eq_const_add_projectedRep (H : Matrix V (Fin d) ℝ) :
    H = (Matrix.of fun (_ : V) (k : Fin d) ↦ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, H v k) +
      (projectedRep V d H : Matrix V (Fin d) ℝ) := by
  ext u k
  rw [Matrix.add_apply, Matrix.of_apply, coe_projectedRep]
  change H u k = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, H v k +
    (Matrix.centeringProj V *ᵥ fun v ↦ H v k) u
  rw [Matrix.centeringProj_mulVec_apply]
  ring

omit [DecidableEq V] in
/-- Linear isometry equivalence identifying `Matrix V (Fin d) ℝ` equipped with the Frobenius norm
with `EuclideanSpace ℝ (V × Fin d)`. -/
noncomputable def matrixToEuclidean :
    Matrix V (Fin d) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (V × Fin d) where
  toFun H := WithLp.toLp 2 fun p : V × Fin d ↦ H p.1 p.2
  invFun x i j := x (i, j)
  left_inv H := by ext i j; rfl
  right_inv x := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl
  norm_map' H := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← real_inner_self_eq_norm_sq H, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change H i j ^ 2 = H i j * H i j
    exact sq (H i j)

omit [DecidableEq V] in
@[simp]
theorem matrixToEuclidean_apply (H : Matrix V (Fin d) ℝ) (p : V × Fin d) :
    matrixToEuclidean V d H p = H p.1 p.2 := rfl

omit [DecidableEq V] in
@[simp]
theorem matrixToEuclidean_symm_apply (x : EuclideanSpace ℝ (V × Fin d)) (i : V) (j : Fin d) :
    (matrixToEuclidean V d).symm x i j = x (i, j) := rfl

/-- The zero-mean subspace embedded in `EuclideanSpace ℝ (V × Fin d)` as a complete Borel
real Hilbert space. -/
noncomputable def zeroMeanEuclideanSubspace : Submodule ℝ (EuclideanSpace ℝ (V × Fin d)) :=
  (zeroMeanSubspace V d).map (matrixToEuclidean V d).toLinearMap

@[simp, grind =]
theorem mem_zeroMeanEuclideanSubspace_iff (x : EuclideanSpace ℝ (V × Fin d)) :
    x ∈ zeroMeanEuclideanSubspace V d ↔
      (matrixToEuclidean V d).symm x ∈ zeroMeanSubspace V d := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    simpa using hH
  · intro hx
    exact ⟨(matrixToEuclidean V d).symm x, hx, (matrixToEuclidean V d).apply_symm_apply x⟩

/-- Linear isometry equivalence between `zeroMeanSubspace V d` and
`zeroMeanEuclideanSubspace V d`. -/
noncomputable def zeroMeanIsoEuclidean :
    zeroMeanSubspace V d ≃ₗᵢ[ℝ] zeroMeanEuclideanSubspace V d where
  toFun Hbar := ⟨matrixToEuclidean V d (Hbar : Matrix V (Fin d) ℝ),
    (mem_zeroMeanEuclideanSubspace_iff V d _).mpr Hbar.2⟩
  invFun x := ⟨(matrixToEuclidean V d).symm (x : EuclideanSpace ℝ (V × Fin d)),
    (mem_zeroMeanEuclideanSubspace_iff V d _).mp x.2⟩
  left_inv Hbar := by ext i j; rfl
  right_inv x := by ext p; rfl
  map_add' A B := by ext p; rfl
  map_smul' c A := by ext p; rfl
  norm_map' Hbar := (matrixToEuclidean V d).norm_map (Hbar : Matrix V (Fin d) ℝ)

@[simp]
theorem coe_zeroMeanIsoEuclidean_apply (Hbar : zeroMeanSubspace V d) :
    ((zeroMeanIsoEuclidean V d Hbar : zeroMeanEuclideanSubspace V d) :
      EuclideanSpace ℝ (V × Fin d)) =
      matrixToEuclidean V d (Hbar : Matrix V (Fin d) ℝ) := rfl

@[simp]
theorem coe_zeroMeanIsoEuclidean_symm_apply (x : zeroMeanEuclideanSubspace V d) :
    (((zeroMeanIsoEuclidean V d).symm x : zeroMeanSubspace V d) : Matrix V (Fin d) ℝ) =
      (matrixToEuclidean V d).symm (x : EuclideanSpace ℝ (V × Fin d)) := rfl

end ZeroMeanSubspace

section ProjectedNoise

private lemma memLp_entry_of_hasLaw {V : Type*} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (PΩ : Measure Ω) {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (i : V) (j : Fin d) : MemLp (fun ω ↦ Ξ ω i j) 2 PΩ :=
  (hGauss i j).memLp (memLp_id_gaussianReal' 2 (by norm_num))

private lemma integrable_entry_of_hasLaw {V : Type*} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (PΩ : Measure Ω) {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (i : V) (j : Fin d) : Integrable (fun ω ↦ Ξ ω i j) PΩ := by
  have : IsFiniteMeasure PΩ := (hGauss i j).isFiniteMeasure
  exact (memLp_entry_of_hasLaw PΩ hGauss i j).integrable one_le_two

private lemma integral_entry_eq_zero_of_hasLaw {V : Type*} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (PΩ : Measure Ω) {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (i : V) (j : Fin d) : ∫ ω, Ξ ω i j ∂PΩ = 0 := by
  rw [(hGauss i j).integral_eq]
  simp

private lemma integral_entry_mul_entry {V : Type*} [DecidableEq V] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (i₁ : V) (j₁ : Fin d) (i₂ : V) (j₂ : Fin d) :
    ∫ ω, Ξ ω i₁ j₁ * Ξ ω i₂ j₂ ∂PΩ = if (i₁, j₁) = (i₂, j₂) then 1 else 0 := by
  by_cases h : (i₁, j₁) = (i₂, j₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [↓reduceIte]
    have hvar : Var[fun ω ↦ Ξ ω i₁ j₁; PΩ] = 1 := by
      rw [(hGauss i₁ j₁).variance_eq]
      simp
    have hsub : Var[fun ω ↦ Ξ ω i₁ j₁; PΩ] =
        ∫ ω, (Ξ ω i₁ j₁ - ∫ ω', Ξ ω' i₁ j₁ ∂PΩ) ^ 2 ∂PΩ :=
      variance_eq_integral (memLp_entry_of_hasLaw PΩ hGauss i₁ j₁).aemeasurable
    simp only [integral_entry_eq_zero_of_hasLaw PΩ hGauss i₁ j₁, sub_zero, sq] at hsub
    exact hsub.symm.trans hvar
  · simp only [h, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ Ξ ω i₁ j₁) (fun ω ↦ Ξ ω i₂ j₂) PΩ :=
      hIndep.indepFun (i := (i₁, j₁)) (j := (i₂, j₂)) h
    rw [hind.integral_fun_mul_eq_mul_integral
        (integrable_entry_of_hasLaw PΩ hGauss i₁ j₁).aestronglyMeasurable
        (integrable_entry_of_hasLaw PΩ hGauss i₂ j₂).aestronglyMeasurable,
      integral_entry_eq_zero_of_hasLaw PΩ hGauss i₁ j₁, zero_mul]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)

/-- Entrywise expectation of projected i.i.d. standard Gaussian noise `\bar\Xi = P \Xi` vanishes. -/
theorem projectedNoise_entry_integral_eq_zero {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (i : V) (k : Fin d) :
    ∫ ω, (Matrix.centeringProj V * Ξ ω) i k ∂PΩ = 0 := by
  have hmul : ∀ ω : Ω, (Matrix.centeringProj V * Ξ ω) i k =
      ∑ u : V, Matrix.centeringProj V i u * Ξ ω u k := fun ω ↦ by
    simp only [Matrix.mul_apply]
  simp_rw [hmul]
  rw [integral_finsetSum _ fun u _ ↦
    (integrable_entry_of_hasLaw PΩ hGauss u k).const_mul _]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [integral_const_mul, integral_entry_eq_zero_of_hasLaw PΩ hGauss u k, mul_zero]

/-- Projected i.i.d. standard Gaussian noise `\bar\Xi = P \Xi` has mean zero in
`zeroMeanEuclideanSubspace`. -/
theorem projectedNoise_integral_eq_zero {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ) :
    ∫ ω, zeroMeanIsoEuclidean V d (projectedRep V d (Ξ ω)) ∂PΩ = 0 := by
  let φ : Matrix V (Fin d) ℝ →ₗ[ℝ] zeroMeanEuclideanSubspace V d :=
    (zeroMeanIsoEuclidean V d).toLinearMap.comp
      ({ toFun := projectedRep V d
         map_add' := projectedRep_add V d
         map_smul' := projectedRep_smul V d } : Matrix V (Fin d) ℝ →ₗ[ℝ] zeroMeanSubspace V d)
  let e : V → Fin d → zeroMeanEuclideanSubspace V d :=
    fun i j ↦ φ (Matrix.single i j (1 : ℝ))
  have hsingle : ∀ (i : V) (j : Fin d) (c : ℝ),
      Matrix.single i j c = c • Matrix.single i j (1 : ℝ) := fun i j c ↦ by
    ext a b
    simp [Matrix.single]
  have hdecomp : ∀ ω : Ω,
      zeroMeanIsoEuclidean V d (projectedRep V d (Ξ ω)) =
        ∑ i : V, ∑ j : Fin d, Ξ ω i j • e i j := fun ω ↦ by
    change φ (Ξ ω) = ∑ i : V, ∑ j : Fin d, Ξ ω i j • φ (Matrix.single i j (1 : ℝ))
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Ξ ω)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsingle i j (Ξ ω i j), map_smul]
  simp_rw [hdecomp]
  rw [integral_finsetSum Finset.univ
    (f := fun i (ω : Ω) ↦ ∑ j : Fin d, Ξ ω i j • e i j) fun i _ ↦
      integrable_finsetSum Finset.univ (f := fun j (ω : Ω) ↦ Ξ ω i j • e i j) fun j _ ↦
        (integrable_entry_of_hasLaw PΩ hGauss i j).smul_const (e i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun j (ω : Ω) ↦ Ξ ω i j • e i j) fun j _ ↦
    (integrable_entry_of_hasLaw PΩ hGauss i j).smul_const (e i j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_smul_const (fun ω ↦ Ξ ω i j) (e i j),
    integral_entry_eq_zero_of_hasLaw PΩ hGauss i j, zero_smul]

/-- Each feature column `(\bar\Xi)_{:,k}` of projected i.i.d. standard Gaussian noise has
covariance matrix `P = Matrix.centeringProj V`. -/
theorem projectedNoise_cov_col [IsProbabilityMeasure PΩ] {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (k : Fin d) (i j : V) :
    cov[fun ω ↦ (Matrix.centeringProj V * Ξ ω) i k,
        fun ω ↦ (Matrix.centeringProj V * Ξ ω) j k; PΩ] =
      Matrix.centeringProj V i j := by
  have hmem : ∀ r : V, MemLp (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) 2 PΩ := fun r ↦ by
    have hmul : (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) =
        fun ω ↦ ∑ u : V, Matrix.centeringProj V r u * Ξ ω u k :=
      funext fun ω ↦ by simp only [Matrix.mul_apply]
    rw [hmul]
    exact memLp_finsetSum _ fun u _ ↦
      (memLp_entry_of_hasLaw PΩ hGauss u k).const_mul _
  rw [covariance_eq_sub (hmem i) (hmem j)]
  simp only [Pi.mul_apply, projectedNoise_entry_integral_eq_zero PΩ hGauss i k,
    projectedNoise_entry_integral_eq_zero PΩ hGauss j k, mul_zero, sub_zero]
  have hmul_eq : ∀ r : V, ∀ ω : Ω,
      (Matrix.centeringProj V * Ξ ω) r k = ∑ u : V, Matrix.centeringProj V r u * Ξ ω u k :=
    fun r ω ↦ by simp only [Matrix.mul_apply]
  simp_rw [hmul_eq]
  have hexp : ∀ ω : Ω,
      (∑ u : V, Matrix.centeringProj V i u * Ξ ω u k) *
        (∑ v : V, Matrix.centeringProj V j v * Ξ ω v k) =
      ∑ u : V, ∑ v : V,
        (Matrix.centeringProj V i u * Matrix.centeringProj V j v) *
          (Ξ ω u k * Ξ ω v k) := fun ω ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  simp_rw [hexp]
  have hint_prod : ∀ u v : V, Integrable (fun ω ↦ Ξ ω u k * Ξ ω v k) PΩ := fun u v ↦
    (memLp_entry_of_hasLaw PΩ hGauss u k).integrable_mul (memLp_entry_of_hasLaw PΩ hGauss v k)
  rw [integral_finsetSum _ fun u _ ↦
    integrable_finsetSum _ fun v _ ↦ (hint_prod u v).const_mul _]
  have hsum :
      (∑ u : V, ∫ ω, ∑ v : V,
        (Matrix.centeringProj V i u * Matrix.centeringProj V j v) *
          (Ξ ω u k * Ξ ω v k) ∂PΩ) =
      ∑ u : V, Matrix.centeringProj V i u * Matrix.centeringProj V u j := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finsetSum _ fun v _ ↦ (hint_prod u v).const_mul _]
    simp only [integral_const_mul, integral_entry_mul_entry PΩ hIndep hGauss u k _ k, Prod.mk.injEq,
      and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hju : j = u
    · subst hju; rfl
    · simp [Matrix.centeringProj_apply, hju, Ne.symm hju]
  rw [hsum, ← Matrix.mul_apply, Matrix.centeringProj_mul_centeringProj]

/-- Each feature column `(\bar\Xi)_{:,k}` of projected i.i.d. standard Gaussian noise has the
multivariate Gaussian law `\mathcal{N}(0, P)` on `EuclideanSpace ℝ V`. -/
theorem projectedNoise_col_law {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ)
    (k : Fin d) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i : V ↦ (Matrix.centeringProj V * Ξ ω) i k)
      (multivariateGaussian 0 (Matrix.centeringProj V)) PΩ := by
  have hcol_indep : iIndepFun (fun (i : V) ω ↦ Ξ ω i k) PΩ :=
    hIndep.precomp (g := fun i : V ↦ (i, k)) fun _ _ h ↦ (Prod.mk.inj h).1
  have hpi : HasLaw (fun ω (i : V) ↦ Ξ ω i k)
      (Measure.pi fun _ : V ↦ gaussianReal 0 1) PΩ := by
    refine ⟨AEMeasurable.of_eval fun i ↦ (hGauss i k).aemeasurable, ?_⟩
    rw [hcol_indep.map_fun_eq_pi_map fun i ↦ (hGauss i k).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hGauss i k).map_eq)
  have hstd : HasLaw (fun ω ↦ WithLp.toLp 2 fun i : V ↦ Ξ ω i k)
      (stdGaussian (EuclideanSpace ℝ V)) PΩ := by
    have hmap : HasLaw (WithLp.toLp 2 ∘ fun ω (i : V) ↦ Ξ ω i k)
        ((Measure.pi fun _ : V ↦ gaussianReal 0 1).map (WithLp.toLp 2)) PΩ :=
      (hasLaw_map (by fun_prop : Measurable (WithLp.toLp 2 : (V → ℝ) → _)).aemeasurable).comp hpi
    rwa [map_pi_eq_stdGaussian] at hmap
  have hP_pos : (Matrix.centeringProj V).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_centeringProj V)
      fun y ↦ ?_
    simp only [star_trivial]
    have h1 : y ⬝ᵥ (Matrix.centeringProj V *ᵥ y) =
        ∑ v : V, (Matrix.centeringProj V *ᵥ y) v ^ 2 := by
      calc y ⬝ᵥ (Matrix.centeringProj V *ᵥ y)
            = y ⬝ᵥ ((Matrix.centeringProj V * Matrix.centeringProj V) *ᵥ y) := by
              rw [Matrix.centeringProj_mul_centeringProj]
        _ = y ⬝ᵥ ((Matrix.centeringProj V)ᵀ *ᵥ (Matrix.centeringProj V *ᵥ y)) := by
              rw [(Matrix.isSymm_centeringProj V).eq, Matrix.mulVec_mulVec]
        _ = (Matrix.centeringProj V *ᵥ y) ⬝ᵥ (Matrix.centeringProj V *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ v : V, (Matrix.centeringProj V *ᵥ y) v ^ 2 := by
              simp [dotProduct, sq]
    rw [h1]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP_sqrt : CFC.sqrt (Matrix.centeringProj V) = Matrix.centeringProj V :=
    (CFC.sqrt_eq_iff (Matrix.centeringProj V) (Matrix.centeringProj V)
      hP_pos.nonneg hP_pos.nonneg).2 (Matrix.centeringProj_mul_centeringProj V)
  have hlin : (fun ω ↦ WithLp.toLp 2 fun i : V ↦ (Matrix.centeringProj V * Ξ ω) i k) =
      (fun x : EuclideanSpace ℝ V ↦
        (0 : EuclideanSpace ℝ V) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Matrix.centeringProj V)) x) ∘
      (fun ω ↦ WithLp.toLp 2 fun i : V ↦ Ξ ω i k) := by
    ext ω i
    simp only [Function.comp_apply, zero_add, Matrix.ofLp_toEuclideanCLM, hP_sqrt]
    rfl
  rw [hlin, multivariateGaussian]
  exact (hasLaw_map (by fun_prop)).comp hstd

/-- Expected squared Frobenius norm of projected i.i.d. standard Gaussian noise on a nonempty
vertex set: `\mathbb{E}‖\bar\Xi‖_F^2 = (N - 1) d`. -/
theorem projectedNoise_integral_norm_sq [IsProbabilityMeasure PΩ] [Nonempty V]
    {Ξ : Ω → Matrix V (Fin d) ℝ}
    (hIndep : iIndepFun (fun (p : V × Fin d) ω ↦ Ξ ω p.1 p.2) PΩ)
    (hGauss : ∀ (i : V) (j : Fin d), HasLaw (fun ω ↦ Ξ ω i j) (gaussianReal 0 1) PΩ) :
    ∫ ω, ‖projectedRep V d (Ξ ω)‖ ^ 2 ∂PΩ = ((Fintype.card V - 1 : ℕ) * d : ℝ) := by
  have hint_entry_sq : ∀ (r : V) (k : Fin d),
      Integrable (fun ω ↦ ((Matrix.centeringProj V * Ξ ω) r k) ^ 2) PΩ := fun r k ↦ by
    have hmem : MemLp (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) 2 PΩ := by
      have hmul : (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) =
          fun ω ↦ ∑ u : V, Matrix.centeringProj V r u * Ξ ω u k :=
        funext fun ω ↦ by simp only [Matrix.mul_apply]
      rw [hmul]
      exact memLp_finsetSum _ fun u _ ↦
        (memLp_entry_of_hasLaw PΩ hGauss u k).const_mul _
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hnorm_sq : ∀ ω : Ω,
      ‖projectedRep V d (Ξ ω)‖ ^ 2 =
        ∑ k : Fin d, ∑ r : V, ((Matrix.centeringProj V * Ξ ω) r k) ^ 2 := fun ω ↦ by
    change ‖Matrix.centeringProj V * Ξ ω‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq (Matrix.centeringProj V * Ξ ω),
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ (sq _).symm
  simp_rw [hnorm_sq]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun r _ ↦ hint_entry_sq r k]
  have hcol_sum : ∀ k : Fin d,
      (∫ ω, ∑ r : V, ((Matrix.centeringProj V * Ξ ω) r k) ^ 2 ∂PΩ) =
        ((Fintype.card V - 1 : ℕ) : ℝ) := fun k ↦ by
    rw [integral_finsetSum _ fun r _ ↦ hint_entry_sq r k]
    have hdiag : ∀ r : V,
        ∫ ω, ((Matrix.centeringProj V * Ξ ω) r k) ^ 2 ∂PΩ = Matrix.centeringProj V r r := fun r ↦ by
      have hcov := projectedNoise_cov_col PΩ hIndep hGauss k r r
      have hmem : MemLp (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) 2 PΩ := by
        have hmul : (fun ω ↦ (Matrix.centeringProj V * Ξ ω) r k) =
            fun ω ↦ ∑ u : V, Matrix.centeringProj V r u * Ξ ω u k :=
          funext fun ω ↦ by simp only [Matrix.mul_apply]
        rw [hmul]
        exact memLp_finsetSum _ fun u _ ↦
          (memLp_entry_of_hasLaw PΩ hGauss u k).const_mul _
      rw [covariance_self hmem.aemeasurable, variance_eq_integral hmem.aemeasurable] at hcov
      simp only [projectedNoise_entry_integral_eq_zero PΩ hGauss r k, sub_zero] at hcov
      exact hcov
    simp only [hdiag, Matrix.centeringProj_apply, ↓reduceIte]
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne,
      Nat.cast_sub hcard_pos, Nat.cast_one]
  simp_rw [hcol_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ProjectedNoise

section DirichletEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Normalized graph Dirichlet energy `\mathcal{E}(H) = (1 / m) \mathrm{Tr}(H^\top L H)`, where
`m = G.edgeFinset.card` and `L = G.lapMatrix ℝ`. -/
noncomputable def dirichletEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) : ℝ :=
  (G.edgeFinset.card : ℝ)⁻¹ * (Hᵀ * G.lapMatrix ℝ * H).trace

/-- Definitional unfolding of `dirichletEnergy`. -/
lemma dirichletEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H = (G.edgeFinset.card : ℝ)⁻¹ * (Hᵀ * G.lapMatrix ℝ * H).trace := rfl

/-- Inner-product form of `dirichletEnergy`: `\mathcal{E}(H) = (1 / m) \langle H, L H \rangle_F`. -/
theorem dirichletEnergy_eq_inner (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H = (G.edgeFinset.card : ℝ)⁻¹ * inner ℝ H (G.lapMatrix ℝ * H) := by
  rw [dirichletEnergy_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Columnwise Rayleigh-quotient sum form of `dirichletEnergy`. -/
theorem dirichletEnergy_eq_sum_col_dotProduct (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ k : Fin d, (fun v ↦ H v k) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun v ↦ H v k) := by
  rw [dirichletEnergy_eq_inner, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec]

/-- Edge-discrepancy sum form `\mathcal{E}(H) = (1 / m) \sum_{(u, v) \in E} ‖h_u - h_v‖^2`. -/
theorem dirichletEnergy_eq_sum_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e ∈ G.edgeFinset,
          Sym2.lift
            ⟨fun u v ↦ ∑ k : Fin d, (H u k - H v k) ^ 2,
             fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sub_sq_comm _ _⟩ e := by
  rw [dirichletEnergy_eq_sum_col_dotProduct]
  congr 1
  have hcol : ∀ k : Fin d,
      (fun v ↦ H v k) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun v ↦ H v k) =
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ (H u k - H v k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e := fun k ↦ by
    have hquad :
        (fun v ↦ H v k) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun v ↦ H v k) =
          (∑ u : V, ∑ v : V, if G.Adj u v then (H u k - H v k) ^ 2 else 0) / 2 := by
      simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' ℝ (fun v ↦ H v k)
    have hedge :
        2 * ∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦ (H u k - H v k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e =
          ∑ u : V, ∑ v : V, if G.Adj u v then (H u k - H v k) ^ 2 else 0 := by
      have h1 :
          (∑ u : V, ∑ v : V, if G.Adj u v then (H u k - H v k) ^ 2 else 0) =
            ∑ u : V, ∑ v ∈ G.neighborFinset u, (H u k - H v k) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
      have h2 :
          (∑ u : V, ∑ v ∈ G.neighborFinset u, (H u k - H v k) ^ 2) =
            ∑ u : V, ∑ e ∈ G.incidenceFinset u,
              Sym2.lift ⟨fun a b ↦ (H a k - H b k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        refine Finset.sum_bij (fun v _ ↦ s(u, v))
          (fun v hv ↦ by
            rw [SimpleGraph.mem_neighborFinset] at hv
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨G.mem_edgeSet.mpr hv, Sym2.mem_mk_left u v⟩)
          (fun v₁ _ v₂ _ heq ↦ by
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl])
          (fun e he ↦ by
            rw [SimpleGraph.mem_incidenceFinset] at he
            obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp he.2
            exact ⟨v, by simp [SimpleGraph.mem_neighborFinset, G.mem_edgeSet.mp he.1], rfl⟩)
          (fun _ _ ↦ by simp)
      have h3 :
          (∑ u : V, ∑ e ∈ G.incidenceFinset u,
              Sym2.lift ⟨fun a b ↦ (H a k - H b k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e) =
            ∑ e ∈ G.edgeFinset, ∑ _u ∈ Finset.univ.filter (fun u ↦ u ∈ e),
              Sym2.lift ⟨fun a b ↦ (H a k - H b k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e := by
        trans ∑ u : V, ∑ e ∈ G.edgeFinset,
            if u ∈ e then
              Sym2.lift ⟨fun a b ↦ (H a k - H b k) ^ 2, fun _ _ ↦ sub_sq_comm _ _⟩ e
            else 0
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr
            (by ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset,
              SimpleGraph.incidenceSet])
            fun _ _ ↦ rfl
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      rw [h1, h2, h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun u : V ↦ u ∈ e).card = 2 := by
        rcases e with ⟨a, b⟩
        have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp he)
        rw [show (Finset.univ.filter fun u : V ↦ u ∈ s(a, b)) = {a, b} by
          ext u; simp [Sym2.mem_iff], Finset.card_pair hab]
      rw [hcard]
      norm_num
    linarith
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp

/-- Invariance of `dirichletEnergy` under the zero-mean projection:
`\mathcal{E}(\bar H) = \mathcal{E}(H)`. -/
theorem dirichletEnergy_projectedRep (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G (projectedRep V d H : Matrix V (Fin d) ℝ) = dirichletEnergy G H := by
  rw [dirichletEnergy_def, dirichletEnergy_def, coe_projectedRep]
  congr 2
  calc (Matrix.centeringProj V * H)ᵀ * G.lapMatrix ℝ * (Matrix.centeringProj V * H)
        = Hᵀ * (Matrix.centeringProj V)ᵀ * G.lapMatrix ℝ * (Matrix.centeringProj V * H) := by
          rw [Matrix.transpose_mul]
    _ = Hᵀ * (Matrix.centeringProj V * G.lapMatrix ℝ) * (Matrix.centeringProj V * H) := by
          rw [(Matrix.isSymm_centeringProj V).eq]
          simp only [Matrix.mul_assoc]
    _ = Hᵀ * (G.lapMatrix ℝ * Matrix.centeringProj V) * H := by
          rw [SimpleGraph.centeringProj_mul_lapMatrix]
          simp only [Matrix.mul_assoc]
    _ = Hᵀ * G.lapMatrix ℝ * H := by
          rw [SimpleGraph.lapMatrix_mul_centeringProj]

/-- The normalized Dirichlet energy is always nonnegative. -/
theorem dirichletEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    0 ≤ dirichletEnergy G H := by
  rw [dirichletEnergy_eq_sum_col_dotProduct]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (fun v ↦ H v k)

/-- Lower spectral-gap Rayleigh bound:
`(\lambda_2(L) / m) ‖\bar H‖_F^2 ≤ \mathcal{E}(H)`. -/
theorem dirichletEnergy_ge_spectral_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    (G.algebraicConnectivity / (G.edgeFinset.card : ℝ)) * ‖projectedRep V d H‖ ^ 2 ≤
      dirichletEnergy G H := by
  rw [← dirichletEnergy_projectedRep G H, dirichletEnergy_eq_sum_col_dotProduct]
  have hnorm_sq :
      ‖projectedRep V d H‖ ^ 2 =
        ∑ k : Fin d, (fun v ↦ (projectedRep V d H : Matrix V (Fin d) ℝ) v k) ⬝ᵥ
          (fun v ↦ (projectedRep V d H : Matrix V (Fin d) ℝ) v k) := by
    change ‖(projectedRep V d H : Matrix V (Fin d) ℝ)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq (projectedRep V d H : Matrix V (Fin d) ℝ),
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ rfl
  rw [hnorm_sq, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hzero : ∑ v : V, (projectedRep V d H : Matrix V (Fin d) ℝ) v k = 0 := by
    by_cases hne : Nonempty V
    · exact (mem_zeroMeanSubspace_iff_sum_col_eq_zero V d _).mp (projectedRep V d H).2 k
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp
  simpa [dotProduct, sq] using G.algebraicConnectivity_mul_sum_sq_le_lapMatrix hzero

/-- Upper spectral Rayleigh bound on the zero-mean subspace:
`\mathcal{E}(H) ≤ (\lambda_{\max}(L) / m) ‖\bar H‖_F^2`. -/
theorem dirichletEnergy_le_maxLapEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H ≤
      (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * ‖projectedRep V d H‖ ^ 2 := by
  rw [← dirichletEnergy_projectedRep G H, dirichletEnergy_eq_sum_col_dotProduct]
  have hnorm_sq :
      ‖projectedRep V d H‖ ^ 2 =
        ∑ k : Fin d, (fun v ↦ (projectedRep V d H : Matrix V (Fin d) ℝ) v k) ⬝ᵥ
          (fun v ↦ (projectedRep V d H : Matrix V (Fin d) ℝ) v k) := by
    change ‖(projectedRep V d H : Matrix V (Fin d) ℝ)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq (projectedRep V d H : Matrix V (Fin d) ℝ),
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ rfl
  rw [hnorm_sq, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) _))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue _

/-- Upper spectral Rayleigh bound in terms of the full Frobenius norm:
`\mathcal{E}(H) ≤ (\lambda_{\max}(L) / m) ‖H‖_F^2`. -/
theorem dirichletEnergy_le_maxLapEigenvalue_norm_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H ≤ (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * ‖H‖ ^ 2 := by
  refine (dirichletEnergy_le_maxLapEigenvalue G H).trans ?_
  have hcoef : 0 ≤ G.maxLapEigenvalue / (G.edgeFinset.card : ℝ) :=
    div_nonneg G.maxLapEigenvalue_nonneg (Nat.cast_nonneg _)
  have hsq : ‖projectedRep V d H‖ ^ 2 ≤ ‖H‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projectedRep_le V d H) 2
  exact mul_le_mul_of_nonneg_left hsq hcoef

/-- Quadratic Lipschitz bound for the Dirichlet energy:
`|\mathcal{E}(H₁) - \mathcal{E}(H₂)| ≤ (\lambda_{\max}(L) / m) (‖H₁‖_F + ‖H₂‖_F) ‖H₁ - H₂‖_F`. -/
theorem abs_dirichletEnergy_sub_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Matrix V (Fin d) ℝ) :
    |dirichletEnergy G H₁ - dirichletEnergy G H₂| ≤
      (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * (‖H₁‖ + ‖H₂‖) * ‖H₁ - H₂‖ := by
  rw [dirichletEnergy_eq_inner, dirichletEnergy_eq_inner, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hid :
      inner ℝ H₁ (G.lapMatrix ℝ * H₁) - inner ℝ H₂ (G.lapMatrix ℝ * H₂) =
        inner ℝ (H₁ - H₂) (G.lapMatrix ℝ * (H₁ + H₂)) := by
    have hsymm : inner ℝ H₁ (G.lapMatrix ℝ * H₂) = inner ℝ H₂ (G.lapMatrix ℝ * H₁) := by
      simp_rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      have htr : (H₁ᵀ * (G.lapMatrix ℝ * H₂))ᵀ = H₂ᵀ * (G.lapMatrix ℝ * H₁) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, (G.isSymm_lapMatrix ℝ).eq,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.trace_transpose, htr]
    rw [inner_sub_left, Matrix.mul_add, inner_add_right, inner_add_right, hsymm]
    ring
  have hL_norm : ‖G.lapMatrix ℝ * (H₁ + H₂)‖ ≤ G.maxLapEigenvalue * ‖H₁ + H₂‖ := by
    let M : Matrix V (Fin d) ℝ := H₁ + H₂
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg G.maxLapEigenvalue_nonneg (norm_nonneg _))]
    have h1 :
        ‖G.lapMatrix ℝ * M‖ ^ 2 =
          ∑ k : Fin d, ∑ v : V, ((G.lapMatrix ℝ *ᵥ fun u ↦ M u k) v) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (G.lapMatrix ℝ * M),
        Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      change (G.lapMatrix ℝ *ᵥ fun u ↦ M u k) v *
        (G.lapMatrix ℝ *ᵥ fun u ↦ M u k) v = _
      exact (sq _).symm
    have h2 :
        ‖M‖ ^ 2 = ∑ k : Fin d, ∑ v : V, (M v k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq M,
        Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    calc ‖G.lapMatrix ℝ * M‖ ^ 2
          = ∑ k : Fin d, ∑ v : V, ((G.lapMatrix ℝ *ᵥ fun u ↦ M u k) v) ^ 2 := h1
      _ ≤ ∑ k : Fin d, G.maxLapEigenvalue ^ 2 * ∑ v : V, (M v k) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ G.sum_sq_lapMatrix_mulVec_le (fun u ↦ M u k)
      _ = G.maxLapEigenvalue ^ 2 * ∑ k : Fin d, ∑ v : V, (M v k) ^ 2 :=
            (Finset.mul_sum Finset.univ _ _).symm
      _ = (G.maxLapEigenvalue * ‖M‖) ^ 2 := by
            rw [← h2, mul_pow]
  rw [hid]
  have hcs :
      |inner ℝ (H₁ - H₂) (G.lapMatrix ℝ * (H₁ + H₂))| ≤
        G.maxLapEigenvalue * (‖H₁‖ + ‖H₂‖) * ‖H₁ - H₂‖ := by
    calc |inner ℝ (H₁ - H₂) (G.lapMatrix ℝ * (H₁ + H₂))|
          ≤ ‖H₁ - H₂‖ * ‖G.lapMatrix ℝ * (H₁ + H₂)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖H₁ - H₂‖ * (G.maxLapEigenvalue * ‖H₁ + H₂‖) :=
            mul_le_mul_of_nonneg_left hL_norm (norm_nonneg _)
      _ ≤ ‖H₁ - H₂‖ * (G.maxLapEigenvalue * (‖H₁‖ + ‖H₂‖)) := by
            gcongr
            · exact G.maxLapEigenvalue_nonneg
            · exact norm_add_le H₁ H₂
      _ = G.maxLapEigenvalue * (‖H₁‖ + ‖H₂‖) * ‖H₁ - H₂‖ := by ring
  calc (G.edgeFinset.card : ℝ)⁻¹ * |inner ℝ (H₁ - H₂) (G.lapMatrix ℝ * (H₁ + H₂))|
        ≤ (G.edgeFinset.card : ℝ)⁻¹ * (G.maxLapEigenvalue * (‖H₁‖ + ‖H₂‖) * ‖H₁ - H₂‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (G.maxLapEigenvalue / (G.edgeFinset.card : ℝ)) * (‖H₁‖ + ‖H₂‖) * ‖H₁ - H₂‖ := by ring

/-- On a connected graph, `\mathcal{E}(H) = 0` iff all node representations are identical. -/
theorem dirichletEnergy_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (H : Matrix V (Fin d) ℝ) :
    dirichletEnergy G H = 0 ↔ ∀ u v : V, H u = H v := by
  constructor
  · intro hE u v
    by_cases hnt : Nontrivial V
    · obtain ⟨a, b, hab⟩ := exists_pair_ne V
      obtain ⟨w⟩ := hG a b
      have hlen : 0 < w.length := by
        by_contra h0
        have hnil : w.length = 0 := Nat.eq_zero_of_not_pos h0
        exact hab (SimpleGraph.Walk.eq_of_length_eq_zero hnil)
      have hedge_pos : 0 < G.edgeFinset.card := by
        rcases w with rfl | ⟨hadj, _⟩
        · exact False.elim (lt_irrefl 0 hlen)
        · exact Finset.card_pos.mpr ⟨s(_, _), G.mem_edgeFinset.mpr hadj⟩
      have hlam_pos : 0 < G.algebraicConnectivity :=
        (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
      have hgap := dirichletEnergy_ge_spectral_gap G H
      rw [hE] at hgap
      have hcoef : 0 < G.algebraicConnectivity / (G.edgeFinset.card : ℝ) :=
        div_pos hlam_pos (Nat.cast_pos.mpr hedge_pos)
      have hsq0 : ‖projectedRep V d H‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hgap hcoef
      have hnorm0 : ‖projectedRep V d H‖ = 0 := by
        have hsq : ‖projectedRep V d H‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq
      have hproj0 : (projectedRep V d H : Matrix V (Fin d) ℝ) = 0 := by
        change (projectedRep V d H : Matrix V (Fin d) ℝ) = (0 : zeroMeanSubspace V d)
        exact congrArg Subtype.val (norm_eq_zero.mp hnorm0)
      ext k
      have hu := congr_fun (congr_fun hproj0 u) k
      have hv := congr_fun (congr_fun hproj0 v) k
      rw [coe_projectedRep] at hu hv
      change (Matrix.centeringProj V *ᵥ fun x ↦ H x k) u = 0 at hu
      change (Matrix.centeringProj V *ᵥ fun x ↦ H x k) v = 0 at hv
      rw [Matrix.centeringProj_mulVec_apply] at hu hv
      linarith
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim u v]
  · intro hconst
    rw [dirichletEnergy_eq_sum_edges]
    suffices hsum :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift
            ⟨fun u v ↦ ∑ k : Fin d, (H u k - H v k) ^ 2,
             fun u v ↦ Finset.sum_congr rfl fun _ _ ↦ sub_sq_comm _ _⟩ e) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e with
    | h u v =>
      simp only [Sym2.lift_mk]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [congr_fun (hconst u v) k, sub_self, sq, zero_mul]

end DirichletEnergy

section Oversmoothing

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A stochastic sequence of node representations `(H^{(t)})_{t \ge 0}` exhibits asymptotic
oversmoothing when `\lim_{t \to \infty} \mathbb{E}[\mathcal{E}(H^{(t)})] = 0`. -/
def ExhibitsOversmoothing (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    (H : ℕ → Ω → Matrix V (Fin d) ℝ) : Prop :=
  Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ) atTop (nhds 0)

/-- Definitional unfolding of `ExhibitsOversmoothing`. -/
lemma exhibitsOversmoothing_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    (H : ℕ → Ω → Matrix V (Fin d) ℝ) :
    ExhibitsOversmoothing G PΩ H ↔
      Tendsto (fun t : ℕ ↦ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ) atTop (nhds 0) := Iff.rfl

/-- A stochastic sequence of node representations `(H^{(t)})_{t \ge 0}` escapes oversmoothing when
`\liminf_{t \to \infty} \mathbb{E}[\mathcal{E}(H^{(t)})] \ge \delta` for some constant
`\delta > 0`. -/
def EscapesOversmoothing (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    (H : ℕ → Ω → Matrix V (Fin d) ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    (δ : EReal) ≤
      Filter.liminf (fun t : ℕ ↦ ((∫ ω, dirichletEnergy G (H t ω) ∂PΩ : ℝ) : EReal)) atTop

/-- Definitional unfolding of `EscapesOversmoothing`. -/
lemma escapesOversmoothing_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    (H : ℕ → Ω → Matrix V (Fin d) ℝ) :
    EscapesOversmoothing G PΩ H ↔
      ∃ δ : ℝ, 0 < δ ∧
        (δ : EReal) ≤
          Filter.liminf (fun t : ℕ ↦ ((∫ ω, dirichletEnergy G (H t ω) ∂PΩ : ℝ) : EReal)) atTop :=
  Iff.rfl

/-- Eventual lower-bound characterization of `EscapesOversmoothing`. -/
theorem escapesOversmoothing_iff_eventually (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    (H : ℕ → Ω → Matrix V (Fin d) ℝ) :
    EscapesOversmoothing G PΩ H ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop, δ ≤ ∫ ω, dirichletEnergy G (H t ω) ∂PΩ := by
  constructor
  · rintro ⟨δ, hδ, hlim⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hlt : ((δ / 2 : ℝ) : EReal) <
        Filter.liminf (fun t : ℕ ↦ ((∫ ω, dirichletEnergy G (H t ω) ∂PΩ : ℝ) : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (half_lt_self hδ)) hlim
    refine (eventually_lt_of_lt_liminf hlt).mono fun t ht ↦ ?_
    exact (EReal.coe_lt_coe_iff.mp ht).le
  · rintro ⟨δ, hδ, hev⟩
    refine ⟨δ, hδ, le_liminf_of_le (by isBoundedDefault) (hev.mono fun t ht ↦ ?_)⟩
    exact EReal.coe_le_coe_iff.mpr ht

/-- Escaping oversmoothing precludes exhibiting asymptotic oversmoothing. -/
theorem not_exhibitsOversmoothing_of_escapesOversmoothing (G : SimpleGraph V) [DecidableRel G.Adj]
    {Ω : Type*} [MeasurableSpace Ω] (PΩ : Measure Ω)
    {H : ℕ → Ω → Matrix V (Fin d) ℝ} (hesc : EscapesOversmoothing G PΩ H) :
    ¬ ExhibitsOversmoothing G PΩ H := by
  intro hov
  obtain ⟨δ, hδ, hev⟩ := (escapesOversmoothing_iff_eventually G PΩ H).mp hesc
  have hlt := hov.eventually (gt_mem_nhds hδ)
  obtain ⟨t, ht1, ht2⟩ := (hev.and hlt).exists
  linarith

end Oversmoothing

end Papers.arxiv_2607_28185
