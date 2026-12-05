module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.DiscreteGrid
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

/-!
# Periodic 1D Poisson Solver on the Staggered Grid

This module formalizes the periodic 1D finite-difference Poisson operator, central-difference
electric field, Fourier-inversion existence theorem under global neutrality, and field uniqueness
from Section 1–3 (`\eqref{eq:Poisson}`) of Zhang and Hu (2026), *"A Separable and
Asymptotic-Preserving Dynamical Low-Rank Method for the Vlasov--Poisson--Fokker--Planck System"*
(`arXiv:2601.11900v2`, `revised.tex`).

## Main declarations

* `periodicPoissonMatrix`, `periodicPoissonMatrix_mulVec`, `periodicCentralGrad`,
  `exists_periodicPoisson_sol`, `periodicCentralGrad_eq_of_periodicPoisson_eq`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix ZMod Papers.arxiv_2601_11900

section PeriodicPoisson

/-- Discrete 1D periodic negative-Laplacian matrix `(Δx²)⁻¹ L_{Nx}` on `ZMod Nx`. -/
noncomputable def periodicPoissonMatrix (Nx : ℕ) [NeZero Nx] (dx : ℝ) :
    Matrix (ZMod Nx) (ZMod Nx) ℝ :=
  (dx ^ 2)⁻¹ • Matrix.periodicLaplacian Nx

theorem periodicPoissonMatrix_def (Nx : ℕ) [NeZero Nx] (dx : ℝ) :
    periodicPoissonMatrix Nx dx = (dx ^ 2)⁻¹ • Matrix.periodicLaplacian Nx := by
  rw [periodicPoissonMatrix]

/-- Pointwise stencil of `periodicPoissonMatrix Nx dx *ᵥ phi`. -/
theorem periodicPoissonMatrix_mulVec (Nx : ℕ) [NeZero Nx] (dx : ℝ) (phi : ZMod Nx → ℝ)
    (p : ZMod Nx) :
    (periodicPoissonMatrix Nx dx *ᵥ phi) p =
      (2 * phi p - phi (p + 1) - phi (p - 1)) / dx ^ 2 := by
  rw [periodicPoissonMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian_mulVec, inv_mul_eq_div]

/-- Periodic central-difference electric field `E_p = -(phi_{p+1} - phi_{p-1}) / (2 Δx)`. -/
noncomputable def periodicCentralGrad {Nx : ℕ} (dx : ℝ) (phi : ZMod Nx → ℝ) (p : ZMod Nx) : ℝ :=
  -(phi (p + 1) - phi (p - 1)) / (2 * dx)

theorem periodicCentralGrad_def {Nx : ℕ} (dx : ℝ) (phi : ZMod Nx → ℝ) :
    periodicCentralGrad dx phi = fun p : ZMod Nx ↦ -(phi (p + 1) - phi (p - 1)) / (2 * dx) := by
  funext p; rw [periodicCentralGrad]

@[simp, grind =]
theorem periodicCentralGrad_apply {Nx : ℕ} (dx : ℝ) (phi : ZMod Nx → ℝ) (p : ZMod Nx) :
    periodicCentralGrad dx phi p = -(phi (p + 1) - phi (p - 1)) / (2 * dx) := by
  rw [periodicCentralGrad]

/-- **Existence of a periodic Poisson potential**: whenever `dx ≠ 0` and `rhs : ZMod Nx → ℝ`
satisfies the discrete neutrality condition `∑ p, rhs p = 0`, there exists a zero-mean real
potential `phi : ZMod Nx → ℝ` solving `periodicPoissonMatrix Nx dx *ᵥ phi = rhs`. -/
theorem exists_periodicPoisson_sol {Nx : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    {rhs : ZMod Nx → ℝ} (hrhs : ∑ p : ZMod Nx, rhs p = 0) :
    ∃ phi : ZMod Nx → ℝ, periodicPoissonMatrix Nx dx *ᵥ phi = rhs ∧ ∑ p : ZMod Nx, phi p = 0 := by
  let rhsC : ZMod Nx → ℂ := fun p ↦ (rhs p : ℂ)
  let phiHat : ZMod Nx → ℂ := fun k ↦
    if k = 0 then 0
    else ((dx ^ 2 : ℝ) : ℂ) * (Matrix.periodicLaplacianEig Nx k : ℂ)⁻¹ * ZMod.dft rhsC k
  let phiC : ZMod Nx → ℂ := ZMod.dft.symm phiHat
  let phi : ZMod Nx → ℝ := fun p ↦ (phiC p).re
  refine ⟨phi, ?_, ?_⟩
  · have hdft_eq :
        ZMod.dft ((Matrix.periodicLaplacian Nx).map Complex.ofReal *ᵥ phiC) =
          ZMod.dft (fun p ↦ ((dx ^ 2 : ℝ) : ℂ) * rhsC p) := by
      ext k
      rw [Matrix.dft_periodicLaplacian_map_mulVec, show ZMod.dft phiC = phiHat from
        ZMod.dft.apply_symm_apply phiHat]
      have hdft_smul : ZMod.dft (fun p ↦ ((dx ^ 2 : ℝ) : ℂ) * rhsC p) k =
          ((dx ^ 2 : ℝ) : ℂ) * ZMod.dft rhsC k := by
        rw [ZMod.dft_const_mul]
      rw [hdft_smul]
      by_cases hk : k = 0
      · subst hk
        have h0 : ZMod.dft rhsC 0 = 0 := by
          rw [ZMod.dft_apply_zero]
          simp only [rhsC, ← Complex.ofReal_sum, hrhs, Complex.ofReal_zero]
        simp [phiHat, h0]
      · have hne : (Matrix.periodicLaplacianEig Nx k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Matrix.periodicLaplacianEig_pos hk).ne'
        simp only [phiHat, hk, ↓reduceIte]
        field_simp [hne]
    have hC : (Matrix.periodicLaplacian Nx).map Complex.ofReal *ᵥ phiC =
        fun p ↦ ((dx ^ 2 : ℝ) : ℂ) * rhsC p :=
      ZMod.dft.injective hdft_eq
    have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
    ext p
    have hp := congrArg Complex.re (congrFun hC p)
    rw [Matrix.periodicLaplacian_map_ofReal_mulVec] at hp
    have hL : (Matrix.periodicLaplacian Nx *ᵥ phi) p = dx ^ 2 * rhs p := by
      rw [Matrix.periodicLaplacian_mulVec]
      simpa [phi, rhsC, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow] using hp
    rw [periodicPoissonMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hL,
      inv_mul_cancel_left₀ hdx2]
  · have hsumC : ∑ p : ZMod Nx, phiC p = 0 := by
      rw [← ZMod.dft_apply_zero, show ZMod.dft phiC = phiHat from ZMod.dft.apply_symm_apply phiHat]
      simp [phiHat]
    have hre := congrArg Complex.re hsumC
    simpa only [phi, Complex.re_sum, Complex.zero_re] using hre

/-- **Uniqueness of the discrete electric field**: any two potentials `phi₁, phi₂` solving the
periodic Poisson equation with the same right-hand side `rhs` (for `dx ≠ 0`) yield the exact same
central-difference electric field `periodicCentralGrad dx`. -/
theorem periodicCentralGrad_eq_of_periodicPoisson_eq {Nx : ℕ} [NeZero Nx] {dx : ℝ} (hdx : dx ≠ 0)
    {rhs : ZMod Nx → ℝ} {phi₁ phi₂ : ZMod Nx → ℝ}
    (h1 : periodicPoissonMatrix Nx dx *ᵥ phi₁ = rhs)
    (h2 : periodicPoissonMatrix Nx dx *ᵥ phi₂ = rhs) :
    periodicCentralGrad dx phi₁ = periodicCentralGrad dx phi₂ := by
  have hdiff : Matrix.periodicLaplacian Nx *ᵥ (phi₁ - phi₂) = 0 := by
    have hsub : periodicPoissonMatrix Nx dx *ᵥ (phi₁ - phi₂) = 0 := by
      rw [Matrix.mulVec_sub, h1, h2, sub_self]
    have hdx2 : (dx ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hdx)
    rw [periodicPoissonMatrix_def, Matrix.smul_mulVec] at hsub
    exact smul_eq_zero.mp hsub |>.resolve_left hdx2
  have hconst := (Matrix.periodicLaplacian_mulVec_eq_zero_iff Nx (phi₁ - phi₂)).mp hdiff
  ext p
  rw [periodicCentralGrad_apply, periodicCentralGrad_apply]
  have hstep := hconst (p + 1) (p - 1)
  simp only [Pi.sub_apply] at hstep
  rw [show phi₁ (p + 1) - phi₁ (p - 1) = phi₂ (p + 1) - phi₂ (p - 1) by linarith]

end PeriodicPoisson

end Papers.arxiv_2601_11900
