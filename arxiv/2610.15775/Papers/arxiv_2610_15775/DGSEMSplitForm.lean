module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Artiano, Andrés M. Rueda-Ramírez, Oswald Knoth, Hendrik Ranocha, and Gregor Gassner,
"GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods",
arXiv:2610.15775 (2026-10-11), https://arxiv.org/abs/2610.15775. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2610_15775.EulerEquations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Form Curvilinear LGL-DGSEM for the Atmospheric Euler Equations

Formalization of the one-dimensional summation-by-parts (SBP) matrix operators on
Legendre–Gauss–Lobatto (LGL) nodes, the strong-form and entropy-conserving flux-differencing
3D curvilinear DGSEM discretizations of the compressible Euler equations with non-conservative
geopotential forcing, free-stream preservation, discrete conservation of mass and
potential-temperature density, and the entropy-stable, well-balanced LMARS surface numerical flux,
following Section 3.1 of Artiano, Rueda-Ramírez, Knoth, Ranocha, and
Gassner, *GPU-Accelerated Nested Schur-Complement Solvers for Atmospheric Flow Simulations Using
Horizontally-Explicit, Vertically-Implicit Schemes and Discontinuous Galerkin Methods*
(`arXiv:2610.15775`, `main.tex`).

## Main declarations

- **1D SBP operators and GLL specializations**:
  `Papers.arxiv_2610_15775.sbpStrongDiff`, `Papers.arxiv_2610_15775.sbpSkewMatrix`,
  `Papers.arxiv_2610_15775.gllStrongDiff`, `Papers.arxiv_2610_15775.gllSkewMatrix`,
  `sbpSkewMatrix_eq_sub_transpose`, `sbpSkewMatrix_transpose`, `sbpStrongDiff_eq_neg_transpose`,
  `sbpStrongDiff_add_half_boundary`, `sbpStrongDiff_col_sum_eq_zero`,
  `sbpSkewMatrix_mul_arithmeticMean_eq_sbpStrongDiff`, and GLL instances `gllSkewMatrix_transpose`,
  `gllStrongDiff_col_sum_eq_zero`, `gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff`.
- **Contravariant fluxes and standard 3D DGSEM spatial operator**:
  `Papers.arxiv_2610_15775.contravariantEulerFlux`,
  `Papers.arxiv_2610_15775.stdDGSEM3DDivergence`.
- **Entropy-conserving volume flux and non-conservative geopotential term**:
  `Papers.arxiv_2610_15775.twoPointAvg`, `Papers.arxiv_2610_15775.twoPointJump`,
  `Papers.arxiv_2610_15775.ecTwoPointEulerFlux`,
  `Papers.arxiv_2610_15775.nonconsGravityTwoPoint`,
  `ecTwoPointEulerFlux_comm`, `ecTwoPointEulerFlux_isSymmetric`,
  `ecTwoPointEulerFlux_isConsistent`, `nonconsGravityTwoPoint_of_eq`,
  `nonconsGravityTwoPoint_skew`.
- **3D flux-differencing DGSEM divergence, free-stream preservation, and conservation**:
  `Papers.arxiv_2610_15775.splitDGSEM3DDivergence`,
  `Papers.arxiv_2610_15775.splitDGSEM3DContravariantAvg`,
  `splitDGSEM3DContravariantAvg_eq_std`, `splitDGSEM3DDivergence_freeStream`,
  `splitDGSEM3DDivergence_totalSum_eq_boundary`,
  `splitDGSEM3DDivergence_mass_conservation`, `splitDGSEM3DDivergence_potTemp_conservation`.
- **Entropy-stable well-balanced LMARS surface flux**:
  `Papers.arxiv_2610_15775.esLMARSInterfaceVel`,
  `Papers.arxiv_2610_15775.esLMARSInterfacePress`,
  `Papers.arxiv_2610_15775.esLMARSUpwind`,
  `Papers.arxiv_2610_15775.esLMARSSurfaceFlux`, `esLMARSSurfaceFlux_consistent`.

## Source correspondence

- `main.tex`:
  - Section 3.1 (, lines 445–553):
    - 1D SBP operators (`Q + Qᵀ = B`, `D̂ = Q - B`, `S = 2Q - B = Q - Qᵀ`): `sbpStrongDiff`,
      `sbpSkewMatrix`, `gllStrongDiff`, `gllSkewMatrix`, `sbpSkewMatrix_eq_sub_transpose`,
      `sbpSkewMatrix_transpose`, `sbpStrongDiff_add_half_boundary`,
      `sbpStrongDiff_col_sum_eq_zero`, `sbpSkewMatrix_mul_arithmeticMean_eq_sbpStrongDiff`.
    - Contravariant flux & standard strong form:
      `contravariantEulerFlux`, `stdDGSEM3DDivergence`.
    - Flux-differencing form: `ecTwoPointEulerFlux`, `nonconsGravityTwoPoint`,
      `splitDGSEM3DDivergence`, `splitDGSEM3DDivergence_freeStream`,
      `splitDGSEM3DDivergence_mass_conservation`, `splitDGSEM3DDivergence_potTemp_conservation`.
    - Surface flux (lines 531–552): `esLMARSInterfaceVel`, `esLMARSInterfacePress`,
      `esLMARSUpwind`, `esLMARSSurfaceFlux`, `esLMARSSurfaceFlux_consistent`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

open NumericalAnalysis NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2610_15775

/-! ### 1. One-Dimensional SBP Operators and LGL Specializations -/

section SBPOperators

/-- Strong-form SBP differentiation operator `D̂ = Q - B = stiffnessMatrix ω D - sbpBoundaryOp N`
on an `N`-node grid with quadrature weights `ω` and differentiation matrix `D`. -/
def sbpStrongDiff {N : ℕ} (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  stiffnessMatrix ω D - sbpBoundaryOp N

/-- Skew-symmetric SBP operator `S = 2 Q - B = 2 • stiffnessMatrix ω D - sbpBoundaryOp N`
used in flux-differencing (split-form) DGSEM discretizations. -/
def sbpSkewMatrix {N : ℕ} (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • stiffnessMatrix ω D - sbpBoundaryOp N

/-- Strong-form LGL-DGSEM operator `D̂` at polynomial degree `P` (`P + 1` LGL nodes). -/
noncomputable def gllStrongDiff (P : ℕ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  sbpStrongDiff (gllRefWeights P) (gllDiffMatrix P)

/-- Skew-symmetric LGL-DGSEM operator `S` at polynomial degree `P` (`P + 1` LGL nodes). -/
noncomputable def gllSkewMatrix (P : ℕ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ :=
  sbpSkewMatrix (gllRefWeights P) (gllDiffMatrix P)

lemma sbpStrongDiff_def {N : ℕ} (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    sbpStrongDiff ω D = stiffnessMatrix ω D - sbpBoundaryOp N := by rfl

lemma sbpSkewMatrix_def {N : ℕ} (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    sbpSkewMatrix ω D = (2 : ℝ) • stiffnessMatrix ω D - sbpBoundaryOp N := by rfl

lemma gllStrongDiff_def (P : ℕ) :
    gllStrongDiff P = sbpStrongDiff (gllRefWeights P) (gllDiffMatrix P) := by rfl

lemma gllSkewMatrix_def (P : ℕ) :
    gllSkewMatrix P = sbpSkewMatrix (gllRefWeights P) (gllDiffMatrix P) := by rfl

@[simp, grind =] lemma sbpStrongDiff_apply {N : ℕ} (ω : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    sbpStrongDiff ω D i j = stiffnessMatrix ω D i j - sbpBoundaryOp N i j := by rfl

@[simp, grind =] lemma sbpSkewMatrix_apply {N : ℕ} (ω : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    sbpSkewMatrix ω D i j = 2 * stiffnessMatrix ω D i j - sbpBoundaryOp N i j := by
  simp [sbpSkewMatrix_def]

@[simp, grind =] lemma gllStrongDiff_apply (P : ℕ) (i j : Fin (P + 1)) :
    gllStrongDiff P i j = sbpStrongDiff (gllRefWeights P) (gllDiffMatrix P) i j := by rfl

@[simp, grind =] lemma gllSkewMatrix_apply (P : ℕ) (i j : Fin (P + 1)) :
    gllSkewMatrix P i j = sbpSkewMatrix (gllRefWeights P) (gllDiffMatrix P) i j := by rfl

/-- SBP identity `S = Q - Qᵀ` derived from `Q + Qᵀ = B`. -/
theorem sbpSkewMatrix_eq_sub_transpose {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hFSBP : IsFSBPOperator F x ω D) :
    sbpSkewMatrix ω D = stiffnessMatrix ω D - (stiffnessMatrix ω D)ᵀ := by
  rw [sbpSkewMatrix_def, ← hFSBP.sbp_eq, two_smul]
  abel

/-- Skew-symmetry `Sᵀ = -S` of `sbpSkewMatrix ω D`. -/
theorem sbpSkewMatrix_transpose {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hFSBP : IsFSBPOperator F x ω D) :
    (sbpSkewMatrix ω D)ᵀ = -sbpSkewMatrix ω D := by
  rw [sbpSkewMatrix_eq_sub_transpose hFSBP, Matrix.transpose_sub, Matrix.transpose_transpose,
    neg_sub]

/-- Strong-form identity `D̂ = -Qᵀ` from `Q + Qᵀ = B`. -/
theorem sbpStrongDiff_eq_neg_transpose {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hFSBP : IsFSBPOperator F x ω D) :
    sbpStrongDiff ω D = -(stiffnessMatrix ω D)ᵀ := by
  rw [sbpStrongDiff_def, ← hFSBP.sbp_eq]
  abel

/-- Half-boundary relation `D̂ + (1 / 2) • B = (1 / 2) • S` used in the vertical linearization. -/
theorem sbpStrongDiff_add_half_boundary {N : ℕ} (ω : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    sbpStrongDiff ω D + (1 / 2 : ℝ) • sbpBoundaryOp N = (1 / 2 : ℝ) • sbpSkewMatrix ω D := by
  ext i j
  simp [sbpStrongDiff_apply, sbpSkewMatrix_apply]
  ring

/-- Column sums of the strong-form SBP operator vanish (`1ᵀ D̂ = 0ᵀ`) whenever constants lie in
`F`. -/
theorem sbpStrongDiff_col_sum_eq_zero {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (j : Fin N) :
    ∑ i : Fin N, sbpStrongDiff ω D i j = 0 := by
  simp_rw [sbpStrongDiff_eq_neg_transpose hFSBP, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, hFSBP.stiffness_row_sum_eq_zero h1 j, neg_zero]

/-- Row sums of the skew-symmetric matrix satisfy `∑ m, S i m = - sbpBoundaryOp N i i` for
`2 ≤ N` when `(fun _ ↦ 1) ∈ F`. -/
theorem sbpSkewMatrix_row_sum_eq_neg_boundary {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hN : 2 ≤ N)
    (hFSBP : IsFSBPOperator F x ω D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (i : Fin N) :
    ∑ m : Fin N, sbpSkewMatrix ω D i m = -sbpBoundaryOp N i i := by
  simp_rw [sbpSkewMatrix_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hFSBP.stiffness_row_sum_eq_zero h1 i, mul_zero, zero_sub]
  rw [Finset.sum_eq_single i]
  · intro m _ hmi
    exact sbpBoundaryOp_apply_of_ne hN hmi.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Equivalence of arithmetic-mean split-form differencing with the strong-form operator:
`∑ m, S k m • ((f k + f m) / 2) = ∑ m, D̂ k m • f m`. -/
theorem sbpSkewMatrix_mul_arithmeticMean_eq_sbpStrongDiff {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x ω : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} {M : Type*}
    [AddCommGroup M] [Module ℝ M] (hN : 2 ≤ N) (hFSBP : IsFSBPOperator F x ω D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (f : Fin N → M) (k : Fin N) :
    ∑ m : Fin N, sbpSkewMatrix ω D k m • ((1 / 2 : ℝ) • (f k + f m)) =
      ∑ m : Fin N, sbpStrongDiff ω D k m • f m := by
  have hrow_Dhat : ∑ m : Fin N, sbpStrongDiff ω D k m = -sbpBoundaryOp N k k := by
    simp_rw [sbpStrongDiff_apply, Finset.sum_sub_distrib, hFSBP.stiffness_row_sum_eq_zero h1 k,
      zero_sub]
    congr 1
    rw [Finset.sum_eq_single k]
    · intro m _ hmk
      exact sbpBoundaryOp_apply_of_ne hN hmk.symm
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hS_decomp : ∀ m : Fin N,
      sbpSkewMatrix ω D k m • ((1 / 2 : ℝ) • (f k + f m)) =
        sbpStrongDiff ω D k m • f k + sbpStrongDiff ω D k m • f m +
          sbpBoundaryOp N k m • ((1 / 2 : ℝ) • (f k + f m)) := fun m ↦ by
    have hcoeff : sbpSkewMatrix ω D k m =
        2 * sbpStrongDiff ω D k m + sbpBoundaryOp N k m := by
      simp [sbpSkewMatrix_apply, sbpStrongDiff_apply]; ring
    rw [hcoeff, add_smul]
    congr 1
    rw [smul_smul, show (2 * sbpStrongDiff ω D k m) * (1 / 2 : ℝ) =
      sbpStrongDiff ω D k m by ring, smul_add]
  simp_rw [hS_decomp, Finset.sum_add_distrib, ← Finset.sum_smul, hrow_Dhat]
  have hbdy : ∑ m : Fin N, sbpBoundaryOp N k m • ((1 / 2 : ℝ) • (f k + f m)) =
      sbpBoundaryOp N k k • f k := by
    rw [Finset.sum_eq_single k]
    · have hhalf : (1 / 2 : ℝ) • (f k + f k) = f k := by
        rw [← two_smul ℝ (f k), smul_smul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          one_smul]
      rw [hhalf]
    · intro m _ hmk
      rw [sbpBoundaryOp_apply_of_ne hN hmk.symm, zero_smul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hbdy, neg_smul]
  abel

/-- Skew-symmetry `Sᵀ = -S` of the LGL operator `gllSkewMatrix P` for `1 ≤ P`. -/
theorem gllSkewMatrix_transpose {P : ℕ} (hP : 1 ≤ P) :
    (gllSkewMatrix P)ᵀ = -gllSkewMatrix P :=
  sbpSkewMatrix_transpose (isFSBPOperator_gll hP)

/-- Vanishing column sums `∑ i, gllStrongDiff P i j = 0` for `1 ≤ P`. -/
theorem gllStrongDiff_col_sum_eq_zero {P : ℕ} (hP : 1 ≤ P) (j : Fin (P + 1)) :
    ∑ i : Fin (P + 1), gllStrongDiff P i j = 0 :=
  sbpStrongDiff_col_sum_eq_zero (isFSBPOperator_gll hP) (const_mem_polySubmodule P 1) j

/-- Equivalence of arithmetic-mean split-form LGL differencing with `gllStrongDiff P` for
`1 ≤ P`. -/
theorem gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff {P : ℕ} (hP : 1 ≤ P) {M : Type*}
    [AddCommGroup M] [Module ℝ M] (f : Fin (P + 1) → M) (k : Fin (P + 1)) :
    ∑ m : Fin (P + 1), gllSkewMatrix P k m • ((1 / 2 : ℝ) • (f k + f m)) =
      ∑ m : Fin (P + 1), gllStrongDiff P k m • f m :=
  sbpSkewMatrix_mul_arithmeticMean_eq_sbpStrongDiff (by omega) (isFSBPOperator_gll hP)
    (const_mem_polySubmodule P 1) f k

end SBPOperators

/-! ### 2. Contravariant Euler Flux and Standard Strong-Form 3D DGSEM -/

section ContravariantAndStandardDGSEM

/-- Contravariant Euler flux `f̃^m = ∑ l, (J a^m)_l • f_l(u)` along reference axis `m : Fin 3`. -/
noncomputable def contravariantEulerFlux (p₀ R γ : ℝ) (Ja : Fin 3 → Fin 3 → ℝ)
    (u : Fin 5 → ℝ) (m : Fin 3) : Fin 5 → ℝ :=
  ∑ l : Fin 3, Ja m l • eulerFlux p₀ R γ u l

lemma contravariantEulerFlux_def (p₀ R γ : ℝ) (Ja : Fin 3 → Fin 3 → ℝ)
    (u : Fin 5 → ℝ) (m : Fin 3) :
    contravariantEulerFlux p₀ R γ Ja u m = ∑ l : Fin 3, Ja m l • eulerFlux p₀ R γ u l := by rfl

@[simp, grind =] lemma contravariantEulerFlux_apply (p₀ R γ : ℝ) (Ja : Fin 3 → Fin 3 → ℝ)
    (u : Fin 5 → ℝ) (m : Fin 3) (c : Fin 5) :
    contravariantEulerFlux p₀ R γ Ja u m c =
      ∑ l : Fin 3, Ja m l * eulerFlux p₀ R γ u l c := by
  simp [contravariantEulerFlux_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Standard (strong) form 3D LGL-DGSEM element spatial divergence (left-hand side of
`J_{ijk} ω_{ijk} u̇_{ijk} + stdDGSEM3DDivergence = J_{ijk} ω_{ijk} s_{ijk}`) using `D̂ = Q - B`
and face numerical fluxes `fSurf0, fSurfP` in each reference direction `0, 1, 2`. -/
noncomputable def stdDGSEM3DDivergence (P : ℕ)
    (fContra : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) : Fin 5 → ℝ :=
  let ω := gllRefWeights P
  let Dhat := gllStrongDiff P
  let i := idx 0
  let j := idx 1
  let k := idx 2
  (ω j * ω k) •
      (∑ m : Fin (P + 1), Dhat i m • fContra 0 ![m, j, k] -
        (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
        (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
    (ω i * ω k) •
      (∑ m : Fin (P + 1), Dhat j m • fContra 1 ![i, m, k] -
        (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
        (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
    (ω i * ω j) •
      (∑ m : Fin (P + 1), Dhat k m • fContra 2 ![i, j, m] -
        (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
        (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0))

lemma stdDGSEM3DDivergence_def (P : ℕ)
    (fContra : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) :
    stdDGSEM3DDivergence P fContra fSurf0 fSurfP idx =
      let ω := gllRefWeights P
      let Dhat := gllStrongDiff P
      let i := idx 0
      let j := idx 1
      let k := idx 2
      (ω j * ω k) •
          (∑ m : Fin (P + 1), Dhat i m • fContra 0 ![m, j, k] -
            (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
            (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
        (ω i * ω k) •
          (∑ m : Fin (P + 1), Dhat j m • fContra 1 ![i, m, k] -
            (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
            (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
        (ω i * ω j) •
          (∑ m : Fin (P + 1), Dhat k m • fContra 2 ![i, j, m] -
            (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
            (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0)) := by rfl

end ContravariantAndStandardDGSEM

/-! ### 3. Two-Point Entropy-Conserving Volume Flux and Non-Conservative Gravity Term -/

section TwoPointEulerFluxes

/-- Arithmetic average `{{a}} = (a_L + a_R) / 2` of two nodal values. -/
noncomputable def twoPointAvg (a b : ℝ) : ℝ := (a + b) / 2

/-- Jump `[[a]] = a_R - a_L` from left to right nodal state. -/
def twoPointJump (a b : ℝ) : ℝ := b - a

lemma twoPointAvg_def (a b : ℝ) : twoPointAvg a b = (a + b) / 2 := by rfl
lemma twoPointJump_def (a b : ℝ) : twoPointJump a b = b - a := by rfl

@[simp, grind =] lemma twoPointAvg_self (a : ℝ) : twoPointAvg a a = a := by
  rw [twoPointAvg_def]; ring

@[simp, grind =] lemma twoPointJump_self (a : ℝ) : twoPointJump a a = 0 := by
  rw [twoPointJump_def]; ring

lemma twoPointAvg_comm (a b : ℝ) : twoPointAvg a b = twoPointAvg b a := by
  rw [twoPointAvg_def, twoPointAvg_def, add_comm]

lemma twoPointJump_skew (a b : ℝ) : twoPointJump a b = -twoPointJump b a := by
  rw [twoPointJump_def, twoPointJump_def]; ring

/-- Entropy-conserving two-point Euler volume flux `f*_{EC}(u_L, u_R)` of Artiano et al. (2025)
in Cartesian coordinate direction `l : Fin 3`:
- mass flux: `{{ρ}}^{ln} {{v}}_l`,
- momentum flux: `{{ρ}}^{ln} {{v}}_l {{v}} + {{p}} e_l`,
- potential-temperature flux: `{{ρ}}^{ln} {{v}}_l / {{1/θ}}^{ln}`. -/
noncomputable def ecTwoPointEulerFlux (p₀ R γ : ℝ) (l : Fin 3) (uL uR : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  let ρMean := Real.logarithmicMean (stateDensity uL) (stateDensity uR)
  let vAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (stateVelocity uL i) (stateVelocity uR i)
  let pAvg := twoPointAvg (statePressure p₀ R γ uL) (statePressure p₀ R γ uR)
  let invθMean := Real.logarithmicMean (statePotTemp uL)⁻¹ (statePotTemp uR)⁻¹
  let e : Fin 3 → ℝ := Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1
  mkEulerState (ρMean * vAvg l)
    (fun i ↦ ρMean * vAvg l * vAvg i + pAvg * e i)
    (ρMean * vAvg l / invθMean)

lemma ecTwoPointEulerFlux_def (p₀ R γ : ℝ) (l : Fin 3) (uL uR : Fin 5 → ℝ) :
    ecTwoPointEulerFlux p₀ R γ l uL uR =
      let ρMean := Real.logarithmicMean (stateDensity uL) (stateDensity uR)
      let vAvg : Fin 3 → ℝ := fun i ↦ twoPointAvg (stateVelocity uL i) (stateVelocity uR i)
      let pAvg := twoPointAvg (statePressure p₀ R γ uL) (statePressure p₀ R γ uR)
      let invθMean := Real.logarithmicMean (statePotTemp uL)⁻¹ (statePotTemp uR)⁻¹
      mkEulerState (ρMean * vAvg l)
        (fun i ↦ ρMean * vAvg l * vAvg i + pAvg * Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1 i)
        (ρMean * vAvg l / invθMean) := by rfl

/-- Non-conservative two-point geopotential product `Υ⋆_l(u_L, u_R) = (1/2) {{ρ}}^{ln} [[φ]] e_l`
in Cartesian direction `l : Fin 3` (mass and potential-temperature density entries vanish). -/
noncomputable def nonconsGravityTwoPoint (l : Fin 3) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ) :
    Fin 5 → ℝ :=
  let ρMean := Real.logarithmicMean (stateDensity uL) (stateDensity uR)
  ((1 / 2 : ℝ) * ρMean * twoPointJump ϕL ϕR) •
    mkEulerState 0 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1) 0

lemma nonconsGravityTwoPoint_def (l : Fin 3) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ) :
    nonconsGravityTwoPoint l uL uR ϕL ϕR =
      ((1 / 2 : ℝ) * Real.logarithmicMean (stateDensity uL) (stateDensity uR) *
          twoPointJump ϕL ϕR) •
        mkEulerState 0 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) l 1) 0 := by rfl

@[simp, grind =] lemma nonconsGravityTwoPoint_density (l : Fin 3) (uL uR : Fin 5 → ℝ)
    (ϕL ϕR : ℝ) : stateDensity (nonconsGravityTwoPoint l uL uR ϕL ϕR) = 0 := by
  simp [nonconsGravityTwoPoint_def, stateDensity_def]

@[simp, grind =] lemma nonconsGravityTwoPoint_potTempDensity (l : Fin 3) (uL uR : Fin 5 → ℝ)
    (ϕL ϕR : ℝ) : statePotTempDensity (nonconsGravityTwoPoint l uL uR ϕL ϕR) = 0 := by
  simp [nonconsGravityTwoPoint_def, statePotTempDensity_def]

/-- Component `0` (mass) of `nonconsGravityTwoPoint` vanishes identically. -/
@[simp, grind =] lemma nonconsGravityTwoPoint_zero (l : Fin 3) (uL uR : Fin 5 → ℝ)
    (ϕL ϕR : ℝ) : nonconsGravityTwoPoint l uL uR ϕL ϕR 0 = 0 := by
  simp [nonconsGravityTwoPoint_def]

/-- Component `4` (potential-temperature density) of `nonconsGravityTwoPoint` vanishes identically.
-/
@[simp, grind =] lemma nonconsGravityTwoPoint_four (l : Fin 3) (uL uR : Fin 5 → ℝ)
    (ϕL ϕR : ℝ) : nonconsGravityTwoPoint l uL uR ϕL ϕR 4 = 0 := by
  simp [nonconsGravityTwoPoint_def]

/-- The non-conservative geopotential two-point term vanishes whenever the geopotential is
continuous across an interface (`ϕL = ϕR`). -/
theorem nonconsGravityTwoPoint_of_eq (l : Fin 3) (uL uR : Fin 5 → ℝ) {ϕL ϕR : ℝ}
    (hϕ : ϕL = ϕR) : nonconsGravityTwoPoint l uL uR ϕL ϕR = 0 := by
  subst hϕ
  simp [nonconsGravityTwoPoint_def]

/-- Skew-symmetry of `nonconsGravityTwoPoint` under exchanging `(uL, ϕL)` and `(uR, ϕR)`. -/
theorem nonconsGravityTwoPoint_skew (l : Fin 3) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ) :
    nonconsGravityTwoPoint l uL uR ϕL ϕR = -nonconsGravityTwoPoint l uR uL ϕR ϕL := by
  rw [nonconsGravityTwoPoint_def, nonconsGravityTwoPoint_def, Real.logarithmicMean_comm,
    twoPointJump_skew ϕR ϕL]
  ext c
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `ecTwoPointEulerFlux` in its left and right state arguments. -/
theorem ecTwoPointEulerFlux_comm (p₀ R γ : ℝ) (l : Fin 3) (uL uR : Fin 5 → ℝ) :
    ecTwoPointEulerFlux p₀ R γ l uL uR = ecTwoPointEulerFlux p₀ R γ l uR uL := by
  simp only [ecTwoPointEulerFlux_def, Real.logarithmicMean_comm, twoPointAvg_comm]

/-- `ecTwoPointEulerFlux` is symmetric on the admissible state set. -/
theorem ecTwoPointEulerFlux_isSymmetric (p₀ R γ : ℝ) (l : Fin 3) :
    IsSymmetricFlux {u : Fin 5 → ℝ | IsAdmissibleState u} (ecTwoPointEulerFlux p₀ R γ l) :=
  fun uL _ uR _ ↦ ecTwoPointEulerFlux_comm p₀ R γ l uL uR

/-- Consistency of `ecTwoPointEulerFlux p₀ R γ l` with the physical Euler flux on admissible
states `IsAdmissibleState u`. -/
theorem ecTwoPointEulerFlux_isConsistent (p₀ R γ : ℝ) (l : Fin 3) :
    IsConsistentFlux {u : Fin 5 → ℝ | IsAdmissibleState u}
      (fun u ↦ eulerFlux p₀ R γ u l) (ecTwoPointEulerFlux p₀ R γ l) := by
  intro u hu
  rw [Set.mem_ofPred_eq] at hu
  have hρ_pos : 0 < stateDensity u := hu.density_pos
  have hθ_pos : 0 < statePotTemp u := statePotTemp_pos hu
  have hinvθ_nonneg : 0 ≤ (statePotTemp u)⁻¹ := (inv_pos.mpr hθ_pos).le
  dsimp only
  rw [ecTwoPointEulerFlux_def, eulerFlux_def, Real.logarithmicMean_self hρ_pos.le,
    Real.logarithmicMean_self hinvθ_nonneg]
  simp only [twoPointAvg_self, div_inv_eq_mul]
  ext c
  fin_cases c
  · simp [stateVelocity_apply, mul_div_cancel₀ _ hρ_pos.ne']
  · simp [stateMomentum_def, stateVelocity_apply, mul_div_cancel₀ _ hρ_pos.ne']
  · simp [stateMomentum_def, stateVelocity_apply, mul_div_cancel₀ _ hρ_pos.ne']
  · simp [stateMomentum_def, stateVelocity_apply, mul_div_cancel₀ _ hρ_pos.ne']
  · simp only [mkEulerState_def, statePotTemp_def, stateVelocity_apply]
    field_simp [hρ_pos.ne']

end TwoPointEulerFluxes

/-! ### 4. Split-Form 3D DGSEM, Free-Stream Preservation, and Conservation -/

section SplitFormDGSEM3D

/-- Split-form (flux-differencing) 3D LGL-DGSEM element spatial divergence using skew-symmetric
matrix `S`, metric-averaged two-point volume flux `fVol`, non-conservative two-point term
`phiStar`, contravariant metric terms `Ja m l idx`, geopotential `ϕ`, and face fluxes `fSurf0`,
`fSurfP`. -/
noncomputable def splitDGSEM3DDivergence (P : ℕ)
    (fVol : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ)
    (phiStar : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ)
    (u : (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (ϕ : (Fin 3 → Fin (P + 1)) → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) : Fin 5 → ℝ :=
  let ω := gllRefWeights P
  let S := gllSkewMatrix P
  let i := idx 0
  let j := idx 1
  let k := idx 2
  (ω j * ω k) •
      (∑ m : Fin (P + 1), S i m •
        ∑ l : Fin 3, twoPointAvg (Ja 0 l ![i, j, k]) (Ja 0 l ![m, j, k]) •
          (fVol l (u ![i, j, k]) (u ![m, j, k]) +
            phiStar l (u ![i, j, k]) (u ![m, j, k]) (ϕ ![i, j, k]) (ϕ ![m, j, k])) -
        (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
        (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
    (ω i * ω k) •
      (∑ m : Fin (P + 1), S j m •
        ∑ l : Fin 3, twoPointAvg (Ja 1 l ![i, j, k]) (Ja 1 l ![i, m, k]) •
          (fVol l (u ![i, j, k]) (u ![i, m, k]) +
            phiStar l (u ![i, j, k]) (u ![i, m, k]) (ϕ ![i, j, k]) (ϕ ![i, m, k])) -
        (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
        (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
    (ω i * ω j) •
      (∑ m : Fin (P + 1), S k m •
        ∑ l : Fin 3, twoPointAvg (Ja 2 l ![i, j, k]) (Ja 2 l ![i, j, m]) •
          (fVol l (u ![i, j, k]) (u ![i, j, m]) +
            phiStar l (u ![i, j, k]) (u ![i, j, m]) (ϕ ![i, j, k]) (ϕ ![i, j, m])) -
        (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
        (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0))

lemma splitDGSEM3DDivergence_def (P : ℕ)
    (fVol : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ)
    (phiStar : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ)
    (u : (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (ϕ : (Fin 3 → Fin (P + 1)) → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) :
    splitDGSEM3DDivergence P fVol phiStar Ja u ϕ fSurf0 fSurfP idx =
      let ω := gllRefWeights P
      let S := gllSkewMatrix P
      let i := idx 0
      let j := idx 1
      let k := idx 2
      (ω j * ω k) •
          (∑ m : Fin (P + 1), S i m •
            ∑ l : Fin 3, twoPointAvg (Ja 0 l ![i, j, k]) (Ja 0 l ![m, j, k]) •
              (fVol l (u ![i, j, k]) (u ![m, j, k]) +
                phiStar l (u ![i, j, k]) (u ![m, j, k]) (ϕ ![i, j, k]) (ϕ ![m, j, k])) -
            (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
            (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
        (ω i * ω k) •
          (∑ m : Fin (P + 1), S j m •
            ∑ l : Fin 3, twoPointAvg (Ja 1 l ![i, j, k]) (Ja 1 l ![i, m, k]) •
              (fVol l (u ![i, j, k]) (u ![i, m, k]) +
                phiStar l (u ![i, j, k]) (u ![i, m, k]) (ϕ ![i, j, k]) (ϕ ![i, m, k])) -
            (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
            (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
        (ω i * ω j) •
          (∑ m : Fin (P + 1), S k m •
            ∑ l : Fin 3, twoPointAvg (Ja 2 l ![i, j, k]) (Ja 2 l ![i, j, m]) •
              (fVol l (u ![i, j, k]) (u ![i, j, m]) +
                phiStar l (u ![i, j, k]) (u ![i, j, m]) (ϕ ![i, j, k]) (ϕ ![i, j, m])) -
            (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
            (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0)) := by rfl

/-- Split-form 3D divergence using arithmetic averages of the contravariant fluxes `fContra`. -/
noncomputable def splitDGSEM3DContravariantAvg (P : ℕ)
    (fContra : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) : Fin 5 → ℝ :=
  let ω := gllRefWeights P
  let S := gllSkewMatrix P
  let i := idx 0
  let j := idx 1
  let k := idx 2
  (ω j * ω k) •
      (∑ m : Fin (P + 1), S i m • ((1 / 2 : ℝ) • (fContra 0 ![i, j, k] + fContra 0 ![m, j, k])) -
        (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
        (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
    (ω i * ω k) •
      (∑ m : Fin (P + 1), S j m • ((1 / 2 : ℝ) • (fContra 1 ![i, j, k] + fContra 1 ![i, m, k])) -
        (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
        (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
    (ω i * ω j) •
      (∑ m : Fin (P + 1), S k m • ((1 / 2 : ℝ) • (fContra 2 ![i, j, k] + fContra 2 ![i, j, m])) -
        (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
        (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0))

lemma splitDGSEM3DContravariantAvg_def (P : ℕ)
    (fContra : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) :
    splitDGSEM3DContravariantAvg P fContra fSurf0 fSurfP idx =
      let ω := gllRefWeights P
      let S := gllSkewMatrix P
      let i := idx 0
      let j := idx 1
      let k := idx 2
      (ω j * ω k) •
          (∑ m : Fin (P + 1), S i m •
              ((1 / 2 : ℝ) • (fContra 0 ![i, j, k] + fContra 0 ![m, j, k])) -
            (if i = 0 then fSurf0 0 ![0, j, k] else 0) +
            (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0)) +
        (ω i * ω k) •
          (∑ m : Fin (P + 1), S j m •
              ((1 / 2 : ℝ) • (fContra 1 ![i, j, k] + fContra 1 ![i, m, k])) -
            (if j = 0 then fSurf0 1 ![i, 0, k] else 0) +
            (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0)) +
        (ω i * ω j) •
          (∑ m : Fin (P + 1), S k m •
              ((1 / 2 : ℝ) • (fContra 2 ![i, j, k] + fContra 2 ![i, j, m])) -
            (if k = 0 then fSurf0 2 ![i, j, 0] else 0) +
            (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0)) := by rfl

/-- Exact equivalence between arithmetic-mean contravariant split-form DGSEM and standard strong
form DGSEM (`stdDGSEM3DDivergence`) for `1 ≤ P`. -/
theorem splitDGSEM3DContravariantAvg_eq_std {P : ℕ} (hP : 1 ≤ P)
    (fContra : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (idx : Fin 3 → Fin (P + 1)) :
    splitDGSEM3DContravariantAvg P fContra fSurf0 fSurfP idx =
      stdDGSEM3DDivergence P fContra fSurf0 fSurfP idx := by
  rw [splitDGSEM3DContravariantAvg_def, stdDGSEM3DDivergence_def]
  have h0 := gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff hP
    (fun m ↦ fContra 0 ![m, idx 1, idx 2]) (idx 0)
  have h1 := gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff hP
    (fun m ↦ fContra 1 ![idx 0, m, idx 2]) (idx 1)
  have h2 := gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff hP
    (fun m ↦ fContra 2 ![idx 0, idx 1, m]) (idx 2)
  dsimp only
  rw [← h0, ← h1, ← h2]

private lemma fin3_update_zero {α : Type*} (idx : Fin 3 → α) (m : α) :
    Function.update idx 0 m = ![m, idx 1, idx 2] := by
  ext a; fin_cases a <;> rfl

private lemma fin3_update_one {α : Type*} (idx : Fin 3 → α) (m : α) :
    Function.update idx 1 m = ![idx 0, m, idx 2] := by
  ext a; fin_cases a <;> rfl

private lemma fin3_update_two {α : Type*} (idx : Fin 3 → α) (m : α) :
    Function.update idx 2 m = ![idx 0, idx 1, m] := by
  ext a; fin_cases a <;> rfl

private lemma fin3_eta {α : Type*} (idx : Fin 3 → α) :
    ![idx 0, idx 1, idx 2] = idx := by
  ext a; fin_cases a <;> rfl

private lemma gllStrongDiff_sum_mul_sub_boundary {P : ℕ} (hP : 1 ≤ P)
    (g : Fin (P + 1) → ℝ) (i : Fin (P + 1)) :
    (∑ m : Fin (P + 1), gllStrongDiff P i m * g m) -
        (if i = 0 then g 0 else 0) + (if i = Fin.last P then g (Fin.last P) else 0) =
      gllRefWeights P i * ∑ m : Fin (P + 1), gllDiffMatrix P i m * g m := by
  have hP0 : P ≠ 0 := by omega
  have hB : ∑ m : Fin (P + 1), sbpBoundaryOp (P + 1) i m * g m =
      -(if i = 0 then g 0 else 0) + (if i = Fin.last P then g (Fin.last P) else 0) := by
    rw [Finset.sum_eq_single i]
    · rw [sbpBoundaryOp_apply_of_two_le (by omega) i i]
      by_cases hi0 : i = 0
      · subst hi0
        have h0_ne : (0 : Fin (P + 1)) ≠ Fin.last P := fun h ↦
          hP0 (by simpa using congrArg Fin.val h.symm)
        simp [h0_ne]
      · by_cases hiP : i = Fin.last P
        · subst hiP
          have hlast_ne : Fin.last P ≠ (0 : Fin (P + 1)) := fun h ↦
            hP0 (by simpa using congrArg Fin.val h)
          simp [hlast_ne, hP0]
        · have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have hiP' : i.1 ≠ P := fun h ↦ hiP (Fin.ext (by simpa using h))
          simp [hi0, hiP, hi0', hiP']
    · intro m _ hmi
      rw [sbpBoundaryOp_apply_of_two_le (by omega) i m]
      simp [hmi.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hS_eq : ∑ m : Fin (P + 1), gllStrongDiff P i m * g m =
      gllRefWeights P i * (∑ m : Fin (P + 1), gllDiffMatrix P i m * g m) -
        ∑ m : Fin (P + 1), sbpBoundaryOp (P + 1) i m * g m := by
    simp only [gllStrongDiff_apply, sbpStrongDiff_apply, stiffnessMatrix_apply, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hS_eq, hB]
  ring

private lemma gllSkewMatrix_avg_flux_sub_bdy {P : ℕ} (hP : 1 ≤ P)
    (Jslice : Fin 3 → Fin (P + 1) → ℝ) (F : Fin 3 → Fin 5 → ℝ) (i : Fin (P + 1)) :
    (∑ m : Fin (P + 1), gllSkewMatrix P i m •
        ∑ l : Fin 3, twoPointAvg (Jslice l i) (Jslice l m) • F l) -
      (if i = 0 then ∑ l : Fin 3, Jslice l 0 • F l else 0) +
      (if i = Fin.last P then ∑ l : Fin 3, Jslice l (Fin.last P) • F l else 0) =
    gllRefWeights P i •
      ∑ l : Fin 3, (∑ m : Fin (P + 1), gllDiffMatrix P i m * Jslice l m) • F l := by
  have hvol :
      ∑ m : Fin (P + 1), gllSkewMatrix P i m •
          ∑ l : Fin 3, twoPointAvg (Jslice l i) (Jslice l m) • F l =
        ∑ l : Fin 3,
          (∑ m : Fin (P + 1), gllStrongDiff P i m * Jslice l m) • F l := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have havg := gllSkewMatrix_mul_arithmeticMean_eq_gllStrongDiff hP
      (fun m ↦ Jslice l m • F l) i
    have hlhs :
        (∑ m : Fin (P + 1), gllSkewMatrix P i m • (twoPointAvg (Jslice l i) (Jslice l m) • F l)) =
          ∑ m : Fin (P + 1), gllSkewMatrix P i m •
            ((1 / 2 : ℝ) • (Jslice l i • F l + Jslice l m • F l)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      ext c
      simp [twoPointAvg_def]
      ring
    have hrhs :
        (∑ m : Fin (P + 1), gllStrongDiff P i m • (Jslice l m • F l)) =
          (∑ m : Fin (P + 1), gllStrongDiff P i m * Jslice l m) • F l := by
      simp_rw [smul_smul, ← Finset.sum_smul]
    rw [hlhs, havg, hrhs]
  rw [hvol]
  ext c
  have h0 : (if i = 0 then ∑ l : Fin 3, Jslice l 0 * F l c else 0) =
      ∑ l : Fin 3, (if i = 0 then Jslice l 0 else 0) * F l c := by
    split_ifs <;> simp
  have hlast : (if i = Fin.last P then ∑ l : Fin 3, Jslice l (Fin.last P) * F l c else 0) =
      ∑ l : Fin 3, (if i = Fin.last P then Jslice l (Fin.last P) else 0) * F l c := by
    split_ifs <;> simp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, Finset.mul_sum]
  rw [h0, hlast, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hline := gllStrongDiff_sum_mul_sub_boundary hP (Jslice l) i
  linear_combination F l c * hline

/-- **Free-stream preservation of the 3D split-form DGSEM**: when `1 ≤ P`, the volume fluxes
`fVol l` are consistent with `eulerFlux`, `phiStar l u₀ u₀ ϕ₀ ϕ₀ = 0`, the discrete metric
identities hold (`SatisfiesMetricIdentities (gllDiffMatrix P) Ja`), and interface fluxes match
the contravariant physical flux at `(u₀, Ja)`, then `splitDGSEM3DDivergence` vanishes identically
for constant `(u₀, ϕ₀)`. -/
theorem splitDGSEM3DDivergence_freeStream {P : ℕ} (hP : 1 ≤ P)
    {Ω : Set (Fin 5 → ℝ)} {p₀ R γ : ℝ}
    {fVol : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ}
    {phiStar : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ}
    {Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ}
    {u₀ : Fin 5 → ℝ} (hu₀ : u₀ ∈ Ω) (ϕ₀ : ℝ)
    (hcons : ∀ l, IsConsistentFlux Ω (fun u ↦ eulerFlux p₀ R γ u l) (fVol l))
    (hphi : ∀ l, phiStar l u₀ u₀ ϕ₀ ϕ₀ = 0)
    (hmetric : SatisfiesMetricIdentities (gllDiffMatrix P) Ja)
    (idx : Fin 3 → Fin (P + 1)) :
    let fSurf : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ := fun dir pt ↦
      contravariantEulerFlux p₀ R γ (fun a l ↦ Ja a l pt) u₀ dir
    splitDGSEM3DDivergence P fVol phiStar Ja (fun _ ↦ u₀) (fun _ ↦ ϕ₀) fSurf fSurf idx = 0 := by
  intro fSurf
  rw [splitDGSEM3DDivergence_def]
  dsimp only
  have hflux : ∀ l : Fin 3,
      fVol l u₀ u₀ + phiStar l u₀ u₀ ϕ₀ ϕ₀ = eulerFlux p₀ R γ u₀ l := fun l ↦ by
    rw [(hcons l).apply hu₀, hphi l, add_zero]
  simp_rw [hflux, fSurf, contravariantEulerFlux_def]
  have hdir0 := gllSkewMatrix_avg_flux_sub_bdy hP
    (fun l m ↦ Ja 0 l ![m, idx 1, idx 2]) (fun l ↦ eulerFlux p₀ R γ u₀ l) (idx 0)
  have hdir1 := gllSkewMatrix_avg_flux_sub_bdy hP
    (fun l m ↦ Ja 1 l ![idx 0, m, idx 2]) (fun l ↦ eulerFlux p₀ R γ u₀ l) (idx 1)
  have hdir2 := gllSkewMatrix_avg_flux_sub_bdy hP
    (fun l m ↦ Ja 2 l ![idx 0, idx 1, m]) (fun l ↦ eulerFlux p₀ R γ u₀ l) (idx 2)
  rw [hdir0, hdir1, hdir2]
  have htd0 : ∀ l : Fin 3,
      (∑ m : Fin (P + 1), gllDiffMatrix P (idx 0) m * Ja 0 l ![m, idx 1, idx 2]) =
        tensorDiff (gllDiffMatrix P) 0 (Ja 0 l) idx := fun l ↦ by
    rw [tensorDiff_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fin3_update_zero]
  have htd1 : ∀ l : Fin 3,
      (∑ m : Fin (P + 1), gllDiffMatrix P (idx 1) m * Ja 1 l ![idx 0, m, idx 2]) =
        tensorDiff (gllDiffMatrix P) 1 (Ja 1 l) idx := fun l ↦ by
    rw [tensorDiff_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fin3_update_one]
  have htd2 : ∀ l : Fin 3,
      (∑ m : Fin (P + 1), gllDiffMatrix P (idx 2) m * Ja 2 l ![idx 0, idx 1, m]) =
        tensorDiff (gllDiffMatrix P) 2 (Ja 2 l) idx := fun l ↦ by
    rw [tensorDiff_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fin3_update_two]
  simp_rw [htd0, htd1, htd2]
  ext c
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hm := hmetric l idx
  rw [Fin.sum_univ_three] at hm
  linear_combination
    gllRefWeights P (idx 0) * gllRefWeights P (idx 1) * gllRefWeights P (idx 2) *
      eulerFlux p₀ R γ u₀ l c * hm

private lemma sum_skew_symm_eq_zero {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : Sᵀ = -S)
    {Φ : Fin N → Fin N → ℝ} (hΦ : ∀ i m, Φ i m = Φ m i) :
    ∑ i : Fin N, ∑ m : Fin N, S i m * Φ i m = 0 := by
  have hneg : ∑ i : Fin N, ∑ m : Fin N, S i m * Φ i m =
      -(∑ i : Fin N, ∑ m : Fin N, S i m * Φ i m) := by
    calc
      ∑ i : Fin N, ∑ m : Fin N, S i m * Φ i m
          = ∑ m : Fin N, ∑ i : Fin N, S i m * Φ i m := Finset.sum_comm
      _ = ∑ m : Fin N, ∑ i : Fin N, (-S m i) * Φ m i := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hs := congrFun (congrFun hS m) i
            rw [Matrix.transpose_apply, Matrix.neg_apply] at hs
            rw [hs, hΦ i m]
      _ = -(∑ m : Fin N, ∑ i : Fin N, S m i * Φ m i) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
  linarith

private lemma sum_fin3_nodes_eq {P : ℕ} (g : (Fin 3 → Fin (P + 1)) → ℝ) :
    ∑ idx : Fin 3 → Fin (P + 1), g idx =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1), g ![i, j, k] := by
  let e : (Fin (P + 1) × Fin (P + 1) × Fin (P + 1)) ≃ (Fin 3 → Fin (P + 1)) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun idx ↦ (idx 0, idx 1, idx 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun idx ↦ fin3_eta idx }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma sum_fin3_ite_fst {P : ℕ} (k₀ : Fin (P + 1))
    (g : Fin (P + 1) → Fin (P + 1) → ℝ) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (if i = k₀ then g j k else 0)) =
      ∑ j : Fin (P + 1), ∑ k : Fin (P + 1), g j k := by
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk₀
    exact absurd (Finset.mem_univ k₀) hk₀

private lemma sum_fin3_ite_snd {P : ℕ} (k₀ : Fin (P + 1))
    (g : Fin (P + 1) → Fin (P + 1) → ℝ) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (if j = k₀ then g i k else 0)) =
      ∑ i : Fin (P + 1), ∑ k : Fin (P + 1), g i k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk₀
    exact absurd (Finset.mem_univ k₀) hk₀

private lemma sum_fin3_ite_trd {P : ℕ} (k₀ : Fin (P + 1))
    (g : Fin (P + 1) → Fin (P + 1) → ℝ) :
    (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        (if k = k₀ then g i j else 0)) =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), g i j := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hkk
    simp [hkk]
  · intro hk₀
    exact absurd (Finset.mem_univ k₀) hk₀

/-- **Discrete element conservation of component `c`**: whenever the two-point volume fluxes and
non-conservative terms are symmetric in component `c`, all volume terms in `splitDGSEM3DDivergence`
telescope away by skew-symmetry of `gllSkewMatrix P`, leaving only the six face surface fluxes. -/
theorem splitDGSEM3DDivergence_totalSum_eq_boundary {P : ℕ} (hP : 1 ≤ P)
    (fVol : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → Fin 5 → ℝ)
    (phiStar : Fin 3 → (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ → ℝ → Fin 5 → ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ)
    (u : (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    (ϕ : (Fin 3 → Fin (P + 1)) → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ)
    {c : Fin 5}
    (hfSym : ∀ l u₁ u₂, fVol l u₁ u₂ c = fVol l u₂ u₁ c)
    (hpSym : ∀ l u₁ u₂ ϕ₁ ϕ₂, phiStar l u₁ u₂ ϕ₁ ϕ₂ c = phiStar l u₂ u₁ ϕ₂ ϕ₁ c) :
    ∑ idx : Fin 3 → Fin (P + 1),
        splitDGSEM3DDivergence P fVol phiStar Ja u ϕ fSurf0 fSurfP idx c =
      (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P j * gllRefWeights P k *
            (fSurfP 0 ![Fin.last P, j, k] c - fSurf0 0 ![0, j, k] c)) +
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P k *
            (fSurfP 1 ![i, Fin.last P, k] c - fSurf0 1 ![i, 0, k] c)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P j *
            (fSurfP 2 ![i, j, Fin.last P] c - fSurf0 2 ![i, j, 0] c)) := by
  have hmul3 : ∀ w a b c' : ℝ, w * (a - b + c') = w * a - w * b + w * c' := fun _ _ _ _ ↦ by ring
  have h0 (a b d : Fin (P + 1)) : ![a, b, d] 0 = a := rfl
  have h1 (a b d : Fin (P + 1)) : ![a, b, d] 1 = b := rfl
  have h2 (a b d : Fin (P + 1)) : ![a, b, d] 2 = d := rfl
  rw [sum_fin3_nodes_eq]
  simp only [splitDGSEM3DDivergence_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, h0, h1, h2, hmul3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS := gllSkewMatrix_transpose hP
  have hvol0 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P j * gllRefWeights P k *
          ∑ m : Fin (P + 1), gllSkewMatrix P i m *
            ∑ l : Fin 3, twoPointAvg (Ja 0 l ![i, j, k]) (Ja 0 l ![m, j, k]) *
              (fVol l (u ![i, j, k]) (u ![m, j, k]) c +
                phiStar l (u ![i, j, k]) (u ![m, j, k]) (ϕ ![i, j, k]) (ϕ ![m, j, k]) c)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [mul_eq_zero]
    right
    refine sum_skew_symm_eq_zero hS fun a b ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [twoPointAvg_comm, hfSym, hpSym]
  have hvol1 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P k *
          ∑ m : Fin (P + 1), gllSkewMatrix P j m *
            ∑ l : Fin 3, twoPointAvg (Ja 1 l ![i, j, k]) (Ja 1 l ![i, m, k]) *
              (fVol l (u ![i, j, k]) (u ![i, m, k]) c +
                phiStar l (u ![i, j, k]) (u ![i, m, k]) (ϕ ![i, j, k]) (ϕ ![i, m, k]) c)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [mul_eq_zero]
    right
    refine sum_skew_symm_eq_zero hS fun a b ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [twoPointAvg_comm, hfSym, hpSym]
  have hvol2 :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P j *
          ∑ m : Fin (P + 1), gllSkewMatrix P k m *
            ∑ l : Fin 3, twoPointAvg (Ja 2 l ![i, j, k]) (Ja 2 l ![i, j, m]) *
              (fVol l (u ![i, j, k]) (u ![i, j, m]) c +
                phiStar l (u ![i, j, k]) (u ![i, j, m]) (ϕ ![i, j, k]) (ϕ ![i, j, m]) c)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    rw [mul_eq_zero]
    right
    refine sum_skew_symm_eq_zero hS fun a b ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [twoPointAvg_comm, hfSym, hpSym]
  have hb0_L :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P j * gllRefWeights P k *
          (if i = 0 then fSurf0 0 ![0, j, k] else 0) c) =
        ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P j * gllRefWeights P k * fSurf0 0 ![0, j, k] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_fst (0 : Fin (P + 1))
      (fun j k ↦ gllRefWeights P j * gllRefWeights P k * fSurf0 0 ![0, j, k] c)
  have hb0_R :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P j * gllRefWeights P k *
          (if i = Fin.last P then fSurfP 0 ![Fin.last P, j, k] else 0) c) =
        ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P j * gllRefWeights P k * fSurfP 0 ![Fin.last P, j, k] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_fst (Fin.last P)
      (fun j k ↦ gllRefWeights P j * gllRefWeights P k * fSurfP 0 ![Fin.last P, j, k] c)
  have hb1_L :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P k *
          (if j = 0 then fSurf0 1 ![i, 0, k] else 0) c) =
        ∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P k * fSurf0 1 ![i, 0, k] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_snd (0 : Fin (P + 1))
      (fun i k ↦ gllRefWeights P i * gllRefWeights P k * fSurf0 1 ![i, 0, k] c)
  have hb1_R :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P k *
          (if j = Fin.last P then fSurfP 1 ![i, Fin.last P, k] else 0) c) =
        ∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P k * fSurfP 1 ![i, Fin.last P, k] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_snd (Fin.last P)
      (fun i k ↦ gllRefWeights P i * gllRefWeights P k * fSurfP 1 ![i, Fin.last P, k] c)
  have hb2_L :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P j *
          (if k = 0 then fSurf0 2 ![i, j, 0] else 0) c) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P j * fSurf0 2 ![i, j, 0] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_trd (0 : Fin (P + 1))
      (fun i j ↦ gllRefWeights P i * gllRefWeights P j * fSurf0 2 ![i, j, 0] c)
  have hb2_R :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
        gllRefWeights P i * gllRefWeights P j *
          (if k = Fin.last P then fSurfP 2 ![i, j, Fin.last P] else 0) c) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P j * fSurfP 2 ![i, j, Fin.last P] c := by
    simp only [apply_ite (fun v : Fin 5 → ℝ ↦ v c), Pi.zero_apply, mul_ite, mul_zero]
    exact sum_fin3_ite_trd (Fin.last P)
      (fun i j ↦ gllRefWeights P i * gllRefWeights P j * fSurfP 2 ![i, j, Fin.last P] c)
  rw [hvol0, hvol1, hvol2, hb0_L, hb0_R, hb1_L, hb1_R, hb2_L, hb2_R]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Element mass conservation** for the split-form DGSEM with `ecTwoPointEulerFlux` and
`nonconsGravityTwoPoint` (even for arbitrary non-constant geopotential `ϕ`). -/
theorem splitDGSEM3DDivergence_mass_conservation {P : ℕ} (hP : 1 ≤ P) (p₀ R γ : ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ)
    (u : (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ) (ϕ : (Fin 3 → Fin (P + 1)) → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ) :
    ∑ idx : Fin 3 → Fin (P + 1),
        splitDGSEM3DDivergence P (ecTwoPointEulerFlux p₀ R γ) nonconsGravityTwoPoint
          Ja u ϕ fSurf0 fSurfP idx 0 =
      (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P j * gllRefWeights P k *
            (fSurfP 0 ![Fin.last P, j, k] 0 - fSurf0 0 ![0, j, k] 0)) +
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P k *
            (fSurfP 1 ![i, Fin.last P, k] 0 - fSurf0 1 ![i, 0, k] 0)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P j *
            (fSurfP 2 ![i, j, Fin.last P] 0 - fSurf0 2 ![i, j, 0] 0)) := by
  refine splitDGSEM3DDivergence_totalSum_eq_boundary hP _ _ Ja u ϕ fSurf0 fSurfP
    (fun l u₁ u₂ ↦ congrFun (ecTwoPointEulerFlux_comm p₀ R γ l u₁ u₂) 0)
    (fun l u₁ u₂ ϕ₁ ϕ₂ ↦ by simp)

/-- **Element potential-temperature density conservation** for the split-form DGSEM with
`ecTwoPointEulerFlux` and `nonconsGravityTwoPoint`. -/
theorem splitDGSEM3DDivergence_potTemp_conservation {P : ℕ} (hP : 1 ≤ P) (p₀ R γ : ℝ)
    (Ja : Fin 3 → Fin 3 → (Fin 3 → Fin (P + 1)) → ℝ)
    (u : (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ) (ϕ : (Fin 3 → Fin (P + 1)) → ℝ)
    (fSurf0 fSurfP : Fin 3 → (Fin 3 → Fin (P + 1)) → Fin 5 → ℝ) :
    ∑ idx : Fin 3 → Fin (P + 1),
        splitDGSEM3DDivergence P (ecTwoPointEulerFlux p₀ R γ) nonconsGravityTwoPoint
          Ja u ϕ fSurf0 fSurfP idx 4 =
      (∑ j : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P j * gllRefWeights P k *
            (fSurfP 0 ![Fin.last P, j, k] 4 - fSurf0 0 ![0, j, k] 4)) +
        (∑ i : Fin (P + 1), ∑ k : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P k *
            (fSurfP 1 ![i, Fin.last P, k] 4 - fSurf0 1 ![i, 0, k] 4)) +
        (∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
          gllRefWeights P i * gllRefWeights P j *
            (fSurfP 2 ![i, j, Fin.last P] 4 - fSurf0 2 ![i, j, 0] 4)) := by
  refine splitDGSEM3DDivergence_totalSum_eq_boundary hP _ _ Ja u ϕ fSurf0 fSurfP
    (fun l u₁ u₂ ↦ congrFun (ecTwoPointEulerFlux_comm p₀ R γ l u₁ u₂) 4)
    (fun l u₁ u₂ ϕ₁ ϕ₂ ↦ by simp)

end SplitFormDGSEM3D

/-! ### 5. Entropy-Stable Well-Balanced LMARS Surface Numerical Flux -/

section ESLMARSSurfaceFlux

/-- Interface normal velocity `V^{num}` of the entropy-stable, well-balanced LMARS flux of
Artiano et al. (2026) along unit normal `n : Fin 3 → ℝ`. -/
noncomputable def esLMARSInterfaceVel (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ)
    (n : Fin 3 → ℝ) : ℝ :=
  let vLn := stateVelocity uL ⬝ᵥ n
  let vRn := stateVelocity uR ⬝ᵥ n
  let pL := statePressure p₀ R γ uL
  let pR := statePressure p₀ R γ uR
  let cL := eosSoundSpeed γ (stateDensity uL) pL
  let cR := eosSoundSpeed γ (stateDensity uR) pR
  let ρMean := Real.logarithmicMean (stateDensity uL) (stateDensity uR)
  twoPointAvg vLn vRn -
    (1 / (2 * twoPointAvg cL cR)) * (twoPointJump pL pR / ρMean + twoPointJump ϕL ϕR)

/-- Interface pressure `P^{num}` of the entropy-stable, well-balanced LMARS flux along `n`. -/
noncomputable def esLMARSInterfacePress (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ)
    (n : Fin 3 → ℝ) : ℝ :=
  let vLn := stateVelocity uL ⬝ᵥ n
  let vRn := stateVelocity uR ⬝ᵥ n
  let pL := statePressure p₀ R γ uL
  let pR := statePressure p₀ R γ uR
  let cL := eosSoundSpeed γ (stateDensity uL) pL
  let cR := eosSoundSpeed γ (stateDensity uR) pR
  let ρAvg := twoPointAvg (stateDensity uL) (stateDensity uR)
  twoPointAvg pL pR - (twoPointAvg cL cR * ρAvg / 2) * twoPointJump vLn vRn

/-- Upwind scalar trace `a^{up} = {{a}} - (1 / 2) [[a]] sign(V^{num})`. -/
noncomputable def esLMARSUpwind (aL aR Vnum : ℝ) : ℝ :=
  twoPointAvg aL aR - (1 / 2 : ℝ) * twoPointJump aL aR * Real.sign Vnum

/-- Entropy-stable, well-balanced LMARS surface numerical flux `f̂(u_L, u_R; n)` of Artiano et al.
(2026) for the compressible Euler equations in potential-temperature form. -/
noncomputable def esLMARSSurfaceFlux (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ)
    (n : Fin 3 → ℝ) : Fin 5 → ℝ :=
  let Vnum := esLMARSInterfaceVel p₀ R γ uL uR ϕL ϕR n
  let Pnum := esLMARSInterfacePress p₀ R γ uL uR n
  let ρUp := esLMARSUpwind (stateDensity uL) (stateDensity uR) Vnum
  let mUp : Fin 3 → ℝ := fun i ↦ esLMARSUpwind (stateMomentum uL i) (stateMomentum uR i) Vnum
  let θL := statePotTemp uL
  let θR := statePotTemp uR
  let invθMean := Real.logarithmicMean θL⁻¹ θR⁻¹
  let θCorr := 1 / invθMean -
    (min θL θR / (2 * twoPointAvg θL θR)) * twoPointJump θL θR * Real.sign Vnum
  mkEulerState (ρUp * Vnum) (fun i ↦ mUp i * Vnum + Pnum * n i) (ρUp * Vnum * θCorr)

lemma esLMARSInterfaceVel_def (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ)
    (n : Fin 3 → ℝ) :
    esLMARSInterfaceVel p₀ R γ uL uR ϕL ϕR n =
      twoPointAvg (stateVelocity uL ⬝ᵥ n) (stateVelocity uR ⬝ᵥ n) -
        (1 / (2 * twoPointAvg (eosSoundSpeed γ (stateDensity uL) (statePressure p₀ R γ uL))
            (eosSoundSpeed γ (stateDensity uR) (statePressure p₀ R γ uR)))) *
          (twoPointJump (statePressure p₀ R γ uL) (statePressure p₀ R γ uR) /
              Real.logarithmicMean (stateDensity uL) (stateDensity uR) +
            twoPointJump ϕL ϕR) := by rfl

lemma esLMARSInterfacePress_def (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 3 → ℝ) :
    esLMARSInterfacePress p₀ R γ uL uR n =
      twoPointAvg (statePressure p₀ R γ uL) (statePressure p₀ R γ uR) -
        (twoPointAvg (eosSoundSpeed γ (stateDensity uL) (statePressure p₀ R γ uL))
              (eosSoundSpeed γ (stateDensity uR) (statePressure p₀ R γ uR)) *
            twoPointAvg (stateDensity uL) (stateDensity uR) / 2) *
          twoPointJump (stateVelocity uL ⬝ᵥ n) (stateVelocity uR ⬝ᵥ n) := by rfl

lemma esLMARSUpwind_def (aL aR Vnum : ℝ) :
    esLMARSUpwind aL aR Vnum =
      twoPointAvg aL aR - (1 / 2 : ℝ) * twoPointJump aL aR * Real.sign Vnum := by rfl

lemma esLMARSSurfaceFlux_def (p₀ R γ : ℝ) (uL uR : Fin 5 → ℝ) (ϕL ϕR : ℝ)
    (n : Fin 3 → ℝ) :
    esLMARSSurfaceFlux p₀ R γ uL uR ϕL ϕR n =
      let Vnum := esLMARSInterfaceVel p₀ R γ uL uR ϕL ϕR n
      let Pnum := esLMARSInterfacePress p₀ R γ uL uR n
      let ρUp := esLMARSUpwind (stateDensity uL) (stateDensity uR) Vnum
      let mUp : Fin 3 → ℝ := fun i ↦ esLMARSUpwind (stateMomentum uL i) (stateMomentum uR i) Vnum
      let θL := statePotTemp uL
      let θR := statePotTemp uR
      let invθMean := Real.logarithmicMean θL⁻¹ θR⁻¹
      let θCorr := 1 / invθMean -
        (min θL θR / (2 * twoPointAvg θL θR)) * twoPointJump θL θR * Real.sign Vnum
      mkEulerState (ρUp * Vnum) (fun i ↦ mUp i * Vnum + Pnum * n i) (ρUp * Vnum * θCorr) := by
  rfl

@[simp, grind =] lemma esLMARSUpwind_self (a Vnum : ℝ) : esLMARSUpwind a a Vnum = a := by
  simp [esLMARSUpwind_def]

/-- **Consistency of `esLMARSSurfaceFlux`**: on an admissible state `u` with continuous
geopotential (`ϕL = ϕR`), `esLMARSSurfaceFlux p₀ R γ u u ϕ ϕ n` equals the normal physical
flux `∑ l, n l • eulerFlux p₀ R γ u l`. -/
theorem esLMARSSurfaceFlux_consistent {p₀ R γ : ℝ} {u : Fin 5 → ℝ} (hu : IsAdmissibleState u)
    (ϕ : ℝ) (n : Fin 3 → ℝ) :
    esLMARSSurfaceFlux p₀ R γ u u ϕ ϕ n = ∑ l : Fin 3, n l • eulerFlux p₀ R γ u l := by
  have hρ_pos : 0 < stateDensity u := hu.density_pos
  have hθ_pos : 0 < statePotTemp u := statePotTemp_pos hu
  have hinvθ_nonneg : 0 ≤ (statePotTemp u)⁻¹ := (inv_pos.mpr hθ_pos).le
  have hV : esLMARSInterfaceVel p₀ R γ u u ϕ ϕ n = stateVelocity u ⬝ᵥ n := by
    simp [esLMARSInterfaceVel_def]
  have hP : esLMARSInterfacePress p₀ R γ u u n = statePressure p₀ R γ u := by
    simp [esLMARSInterfacePress_def]
  rw [esLMARSSurfaceFlux_def]
  dsimp only
  rw [hV, hP, Real.logarithmicMean_self hinvθ_nonneg]
  simp only [esLMARSUpwind_self, twoPointJump_self, mul_zero, zero_mul, sub_zero, one_div,
    inv_inv]
  ext c
  fin_cases c
  · simp [mkEulerState_def, eulerFlux_def, dotProduct, Fin.sum_univ_three]
    field_simp [hρ_pos.ne']
  · simp [mkEulerState_def, eulerFlux_def, stateMomentum_def, stateVelocity_apply,
      stateDensity_def, dotProduct, Fin.sum_univ_three]
    ring
  · simp [mkEulerState_def, eulerFlux_def, stateMomentum_def, stateVelocity_apply,
      stateDensity_def, dotProduct, Fin.sum_univ_three]
    ring
  · simp [mkEulerState_def, eulerFlux_def, stateMomentum_def, stateVelocity_apply,
      stateDensity_def, dotProduct, Fin.sum_univ_three]
    ring
  · simp [mkEulerState_def, eulerFlux_def, statePotTemp_def, stateVelocity_apply,
      stateDensity_def, dotProduct, Fin.sum_univ_three]
    field_simp [hρ_pos.ne']

end ESLMARSSurfaceFlux

end Papers.arxiv_2610_15775
