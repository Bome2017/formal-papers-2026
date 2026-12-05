module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Papers.arxiv_2608_22903.EdgeSymbolBranches

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shifted Auxiliary Symbol, Jacobi Smoother Symbols, and Shift Perturbation

This module formalizes Sections 4.2 (Jacobi smoother symbol), 4.3 (Proposition 4.3), and 4.4
(shift perturbation monotonicity) of `arXiv:2608.22903v1` under standard Lean axioms:

1. The scalar isotropic diagonal
   $d_\ell^{\sigma_\ell} = 4 a_\tau h_\ell - (1 + \mathrm{i}\sigma_\ell) k_0^2 h_\ell^3 a_\tau^2$
   (`isotropicJacobiDiag`), its exact equality with every diagonal entry of the assembled
   periodic operator `periodicShiftedMatrix` when $N_1, N_2, N_3 \ge 2$
   (`periodicShiftedMatrix_diag_eq`), the Jacobi sweep and $\nu$-sweep approximate inverse symbols
   `jacobiSweepSymbol` and `jacobiApproxInvSymbol`, the polynomial map `jacobiSmootherPoly`
   ($g_{\omega_\ell^{\mathrm{J}},\nu_\ell}(\lambda_J) =
     1 - (1 - \omega_\ell^{\mathrm{J}}\lambda_J)^{\nu_\ell}$),
   and the exact Fourier action of `dampedJacobiApproxInv` on `edgeFourierMode`.
2. Proposition 4.3 (`prop_lfa_shift_circle`): invertibility of $\widehat B_\ell(\bm\theta)$ for
   $\sigma > 0$, the denominator bound $|\lambda - (1 + \mathrm{i}\sigma)k_0^2| \ge \sigma k_0^2$,
   the exact eigenvalue
   $\mathfrak{z}_\sigma(\lambda) = (\lambda - k_0^2)/(\lambda - (1 + \mathrm{i}\sigma)k_0^2)$
   of $\widehat A_\ell\widehat B_\ell^{-1}$ on $\bm w = \widehat M_\ell\bm v$, the circle identity
   $(\mathrm{Re}\,\mathfrak{z}_\sigma - 1/2)^2 + (\mathrm{Im}\,\mathfrak{z}_\sigma)^2 = 1/4$,
   nonnegative real part and norm $\le 1$, and exact gradient/transverse specialization.
3. Shift perturbation identity $|1 - \mathfrak{z}_\sigma(\lambda)| = \sigma k_0^2 /
   \sqrt{(\lambda - k_0^2)^2 + (\sigma k_0^2)^2}$ and strict monotonicity in $\sigma \ge 0$ for
   every off-resonant $\lambda \ne k_0^2$.

## Source correspondence

* `maxwell3g.tex` (`arXiv:2608.22903v1`), Sections 4.2--4.4
  (`\label{eq:lfa-jacobi-diagonal}`--`\label{eq:lfa-jacobi-inverse}`, Proposition 4.3
  `\label{prop:lfa-shift-circle}`,
  `\label{eq:lfa-shift-circle}`--`\label{eq:lfa-shift-denominator-bound}`, lines 776--966,
  1015--1028).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped ComplexOrder Matrix

/-! ### 1. Isotropic Jacobi Diagonal and Stationary Smoother Fourier Symbols -/

section JacobiSymbol

/-- Isotropic diagonal entry $d_\ell^{\sigma} = 4 a_\tau h - (1 + \mathrm{i}\sigma) k_0^2 h^3
a_\tau^2$ of the periodic blended Maxwell operator on a uniform cubic mesh. -/
noncomputable def isotropicJacobiDiag (τ h k₀ σ : ℝ) : ℂ :=
  4 * (blendCoeffA τ : ℂ) * (h : ℂ) -
    (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ) * (h ^ 3 : ℂ) * ((blendCoeffA τ : ℂ) ^ 2)

lemma isotropicJacobiDiag_def (τ h k₀ σ : ℝ) :
    isotropicJacobiDiag τ h k₀ σ =
      4 * (blendCoeffA τ : ℂ) * (h : ℂ) -
        (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ) * (h ^ 3 : ℂ) *
          ((blendCoeffA τ : ℂ) ^ 2) := by rfl

lemma isotropicJacobiDiag_im (τ h k₀ σ : ℝ) :
    (isotropicJacobiDiag τ h k₀ σ).im = -(σ * k₀ ^ 2 * h ^ 3 * blendCoeffA τ ^ 2) := by
  rw [isotropicJacobiDiag_def, ← Complex.ofReal_pow k₀ 2, ← Complex.ofReal_pow h 3,
    ← Complex.ofReal_pow (blendCoeffA τ) 2]
  simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- For $\sigma > 0$, $k_0 \ne 0$, $h > 0$, and $\tau > -2$, the shifted Jacobi diagonal
$d_\ell^\sigma$ has strictly nonzero imaginary part and is therefore nonzero. -/
theorem isotropicJacobiDiag_ne_zero {τ h k₀ σ : ℝ} (hτ : -2 < τ) (hh : h ≠ 0) (hk₀ : k₀ ≠ 0)
    (hσ : σ ≠ 0) : isotropicJacobiDiag τ h k₀ σ ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  rw [isotropicJacobiDiag_im, Complex.zero_im, neg_eq_zero] at him
  have ha : blendCoeffA τ ≠ 0 := by simp [blendCoeffA_def]; linarith
  have hprod : σ * k₀ ^ 2 * h ^ 3 * blendCoeffA τ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hσ (pow_ne_zero 2 hk₀)) (pow_ne_zero 3 hh))
      (pow_ne_zero 2 ha)
  exact hprod him

private lemma periodicElemAssemble_diag_eq {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃) (Kmat : Matrix CubeEdge CubeEdge ℂ)
    (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    periodicElemAssemble N₁ N₂ N₃ Kmat p p =
      ∑ α : Fin 2, ∑ β : Fin 2, Kmat (p.1, α, β) (p.1, α, β) := by
  rcases p with ⟨r, m₁, m₂, m₃⟩
  have hdiag : ∀ (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃) (ei ej : CubeEdge),
      (if cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) ∧
          cellEdgeToGlobal j₁ j₂ j₃ ej = (r, m₁, m₂, m₃) then Kmat ei ej else 0) =
        if ei = ej ∧ cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) then Kmat ei ei else 0 := by
    intro j₁ j₂ j₃ ei ej
    by_cases hei : cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃)
    · by_cases hej : cellEdgeToGlobal j₁ j₂ j₃ ej = (r, m₁, m₂, m₃)
      · have hij : ei = ej :=
          cellEdgeToGlobal_injective hN₁ hN₂ hN₃ j₁ j₂ j₃ (hei.trans hej.symm)
        simp [hej, hij]
      · simp only [hei, hej, and_false, ↓reduceIte, and_true, right_eq_ite_iff]
        intro hij; subst hij; exact absurd hei hej
    · simp [hei]
  rw [periodicElemAssemble_def]
  simp only [Matrix.sum_apply, Matrix.of_apply, hdiag]
  have hcollapse : ∀ (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃) (ei : CubeEdge),
      (∑ ej : CubeEdge,
        if ei = ej ∧ cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) then Kmat ei ei else 0) =
      if cellEdgeToGlobal j₁ j₂ j₃ ei = (r, m₁, m₂, m₃) then Kmat ei ei else 0 := by
    intro j₁ j₂ j₃ ei
    rw [Finset.sum_eq_single ei]
    · simp
    · intro ej _ hne; simp [hne.symm]
    · intro hm; exact (hm (Finset.mem_univ ei)).elim
  simp_rw [hcollapse]
  have hswap1 : ∀ f : ZMod N₁ → ZMod N₂ → ZMod N₃ → CubeEdge → ℂ,
      (∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃, ∑ ei : CubeEdge, f j₁ j₂ j₃ ei) =
      ∑ ei : CubeEdge, ∑ j₁ : ZMod N₁, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃, f j₁ j₂ j₃ ei := by
    intro f
    have s3 : ∀ j₁ j₂, (∑ j₃ : ZMod N₃, ∑ ei : CubeEdge, f j₁ j₂ j₃ ei) =
        ∑ ei : CubeEdge, ∑ j₃ : ZMod N₃, f j₁ j₂ j₃ ei := fun _ _ ↦ Finset.sum_comm
    have s2 : ∀ j₁, (∑ j₂ : ZMod N₂, ∑ ei : CubeEdge, ∑ j₃ : ZMod N₃, f j₁ j₂ j₃ ei) =
        ∑ ei : CubeEdge, ∑ j₂ : ZMod N₂, ∑ j₃ : ZMod N₃, f j₁ j₂ j₃ ei :=
      fun _ ↦ Finset.sum_comm
    simp_rw [s3, s2]
    exact Finset.sum_comm
  rw [hswap1, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    have huniq : ∀ j₁ j₂ j₃,
        cellEdgeToGlobal j₁ j₂ j₃ (r, α, β) = (r, m₁, m₂, m₃) ↔
          j₁ = m₁ - ((cellOffset (r, α, β)).1 : ZMod N₁) ∧
          j₂ = m₂ - ((cellOffset (r, α, β)).2.1 : ZMod N₂) ∧
          j₃ = m₃ - ((cellOffset (r, α, β)).2.2 : ZMod N₃) := by
      intro j₁ j₂ j₃
      rcases hr_cases with rfl | rfl | rfl
      · simp [cellEdgeToGlobal_zero, cellOffset_zero, eq_sub_iff_add_eq]
      · simp [cellEdgeToGlobal_one, cellOffset_one, eq_sub_iff_add_eq]
      · simp [cellEdgeToGlobal_two, cellOffset_two, eq_sub_iff_add_eq]
    simp_rw [huniq]
    rw [Finset.sum_eq_single (m₁ - ((cellOffset (r, α, β)).1 : ZMod N₁))]
    · rw [Finset.sum_eq_single (m₂ - ((cellOffset (r, α, β)).2.1 : ZMod N₂))]
      · rw [Finset.sum_eq_single (m₃ - ((cellOffset (r, α, β)).2.2 : ZMod N₃))]
        · simp
        · intro j₃ _ hj₃; simp [hj₃]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro j₂ _ hj₂
        exact Finset.sum_eq_zero fun j₃ _ ↦ by simp [hj₂]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro j₁ _ hj₁
      exact Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₃ _ ↦ by simp [hj₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r₀ _ hr₀
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦
      Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun j₃ _ ↦ ?_
    have hfst : cellEdgeToGlobal j₁ j₂ j₃ (r₀, α, β) ≠ (r, m₁, m₂, m₃) := fun h ↦
      hr₀ (by simpa using congrArg Prod.fst h)
    simp [hfst]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- On every periodic cubic mesh with $N_1, N_2, N_3 \ge 2$, every diagonal entry of the
assembled periodic curl--curl matrix $C_h$ equals $4 a_\tau h$. -/
theorem periodicCurlCurlMatrix_diag_eq {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃) {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    periodicCurlCurlMatrix N₁ N₂ N₃ τ h p p = 4 * (blendCoeffA τ : ℂ) * (h : ℂ) := by
  rcases p with ⟨r, m₁, m₂, m₃⟩
  rw [periodicCurlCurlMatrix_def, periodicElemAssemble_diag_eq hN₁ hN₂ hN₃]
  have hdiag_e : ∀ α β : Fin 2,
      elemCurlCurlMatrix τ h (r, α, β) (r, α, β) = (h : ℂ) * (blendCoeffA τ : ℂ) := by
    intro α β
    rw [elemCurlCurlMatrix_apply hτ hh]
    congr 1
    have hsq_sign : ∀ g : Fin 2, (signNode g : ℂ) * (signNode g : ℂ) = 1 := fun g ↦ by
      fin_cases g <;> simp [signNode_def]
    have h00 : faceSign (0, α, β) 0 = 0 := rfl
    have h01 : faceSign (0, α, β) 1 = signNode β := rfl
    have h02 : faceSign (0, α, β) 2 = -signNode α := rfl
    have h10 : faceSign (1, α, β) 0 = -signNode β := rfl
    have h11 : faceSign (1, α, β) 1 = 0 := rfl
    have h12 : faceSign (1, α, β) 2 = signNode α := rfl
    have h20 : faceSign (2, α, β) 0 = signNode β := rfl
    have h21 : faceSign (2, α, β) 1 = -signNode α := rfl
    have h22 : faceSign (2, α, β) 2 = 0 := rfl
    fin_cases r <;>
      simp [Fin.sum_univ_three, h00, h01, h02, h10, h11, h12, h20, h21, h22,
        unitBlendMassEntry_def, hsq_sign]
  simp_rw [hdiag_e, Fin.sum_univ_two]
  ring

/-- On every periodic cubic mesh with $N_1, N_2, N_3 \ge 2$, every diagonal entry of the
assembled periodic mass matrix $M_h$ equals $h^3 a_\tau^2$. -/
theorem periodicMassMatrix_diag_eq {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃) {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    periodicMassMatrix N₁ N₂ N₃ τ h p p = (h ^ 3 : ℂ) * ((blendCoeffA τ : ℂ) ^ 2) := by
  rw [periodicMassMatrix_def, periodicElemAssemble_diag_eq hN₁ hN₂ hN₃]
  have hdiag_e : ∀ α β : Fin 2,
      elemMassMatrix τ h (p.1, α, β) (p.1, α, β) =
        (h ^ 3 : ℂ) * ((blendCoeffA τ : ℂ) / 2) * ((blendCoeffA τ : ℂ) / 2) := by
    intro α β
    rw [elemMassMatrix_apply hτ hh]
    simp [Complex.ofReal_pow]
  simp_rw [hdiag_e, Fin.sum_univ_two]
  ring

/-- Exact isotropic diagonal identity: every diagonal entry of the assembled periodic shifted
Maxwell operator $B_h^\sigma$ equals $d_h^\sigma$. -/
theorem periodicShiftedMatrix_diag_eq {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃) {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (k₀ σ : ℝ) (p : PeriodicEdgeIdx N₁ N₂ N₃) :
    periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ p p = isotropicJacobiDiag τ h k₀ σ := by
  rw [periodicShiftedMatrix_def, shiftedLevelMatrix_apply,
    periodicCurlCurlMatrix_diag_eq hN₁ hN₂ hN₃ hτ hh p,
    periodicMassMatrix_diag_eq hN₁ hN₂ hN₃ hτ hh p, isotropicJacobiDiag_def]
  push_cast
  ring

/-- Symbol of one damped Jacobi sweep $\widehat J_h^\sigma(\bm\theta; \omega^{\mathrm{J}})
= I_3 - \omega^{\mathrm{J}} (d_h^\sigma)^{-1} \widehat A_h^\sigma(\bm\theta)$. -/
noncomputable def jacobiSweepSymbol (τ h k₀ σ ωJ : ℝ) (θ : Fin 3 → ℝ) : Mat3C :=
  1 - ((ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹) • edgeMaxwellSymbol τ h k₀ σ θ

lemma jacobiSweepSymbol_def (τ h k₀ σ ωJ : ℝ) (θ : Fin 3 → ℝ) :
    jacobiSweepSymbol τ h k₀ σ ωJ θ =
      1 - ((ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹) •
        edgeMaxwellSymbol τ h k₀ σ θ := by rfl

/-- $\nu$-sweep Jacobi approximate inverse symbol:
$\widehat{\mathcal{J}}_{h,\nu}^{-1}(\bm\theta; \omega^{\mathrm{J}}, \sigma)
= \sum_{r=0}^{\nu-1} \widehat J_h^\sigma(\bm\theta; \omega^{\mathrm{J}})^r
  (\omega^{\mathrm{J}} (d_h^\sigma)^{-1} I_3)$. -/
noncomputable def jacobiApproxInvSymbol (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) : Mat3C :=
  ∑ r ∈ Finset.range ν,
    jacobiSweepSymbol τ h k₀ σ ωJ θ ^ r *
      (((ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹) • (1 : Mat3C))

lemma jacobiApproxInvSymbol_def (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    jacobiApproxInvSymbol τ h k₀ σ ωJ ν θ =
      ∑ r ∈ Finset.range ν,
        jacobiSweepSymbol τ h k₀ σ ωJ θ ^ r *
          (((ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹) • (1 : Mat3C)) := by rfl

/-- Stationary Jacobi polynomial eigenvalue map:
$g_{\omega^{\mathrm{J}}, \nu}(\lambda_J) = 1 - (1 - \omega^{\mathrm{J}} \lambda_J)^\nu$. -/
def jacobiSmootherPoly (ωJ : ℝ) (ν : ℕ) (lamJ : ℂ) : ℂ :=
  1 - (1 - (ωJ : ℂ) * lamJ) ^ ν

lemma jacobiSmootherPoly_def (ωJ : ℝ) (ν : ℕ) (lamJ : ℂ) :
    jacobiSmootherPoly ωJ ν lamJ = 1 - (1 - (ωJ : ℂ) * lamJ) ^ ν := by rfl

private lemma sum_pow_mul_one_sub_mat {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℂ) (ν : ℕ) :
    (∑ r ∈ Finset.range ν, J ^ r * (1 - J)) = 1 - J ^ ν := by
  induction ν with
  | zero => simp
  | succ ν ih => rw [Finset.sum_range_succ, ih, mul_sub, mul_one, ← pow_succ]; abel

/-- Symbol-level preconditioned operator identity:
$\widehat A_h^\sigma \widehat{\mathcal{J}}_{h,\nu}^{-1} = I_3 - \widehat J_h^\sigma{}^\nu$. -/
theorem edgeMaxwellSymbol_mul_jacobiApproxInvSymbol (τ h k₀ σ ωJ : ℝ) (ν : ℕ) (θ : Fin 3 → ℝ) :
    edgeMaxwellSymbol τ h k₀ σ θ * jacobiApproxInvSymbol τ h k₀ σ ωJ ν θ =
      1 - jacobiSweepSymbol τ h k₀ σ ωJ θ ^ ν := by
  set A := edgeMaxwellSymbol τ h k₀ σ θ
  set J := jacobiSweepSymbol τ h k₀ σ ωJ θ
  set c : ℂ := (ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹
  have hAJ : A * (c • (1 : Mat3C)) = 1 - J := by
    dsimp only [A, J, c]
    simp only [jacobiSweepSymbol_def, Matrix.mul_smul, Matrix.mul_one, sub_sub_cancel]
  have hcomm : ∀ r : ℕ, A * J ^ r = J ^ r * A := fun r ↦ by
    have h1 : A * J = J * A := by
      dsimp only [A, J]
      simp only [jacobiSweepSymbol_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Commute.pow_right h1 r
  rw [jacobiApproxInvSymbol_def, Finset.mul_sum]
  have hterm : ∀ r : ℕ, A * (J ^ r * (c • (1 : Mat3C))) = J ^ r * (1 - J) := fun r ↦ by
    dsimp only [A, c] at hAJ ⊢
    rw [← Matrix.mul_assoc, hcomm r, Matrix.mul_assoc, hAJ]
  dsimp only [J, c] at hterm
  simp_rw [hterm]
  exact sum_pow_mul_one_sub_mat J ν

/-- Eigenvalue transformation under $\nu$ Jacobi sweeps: if $\lambda_J$ is an eigenvalue of
$(d_\ell^{\sigma_\ell})^{-1} \widehat A_\ell^{\sigma_\ell}(\bm\theta)$ with eigenvector $\bm v$,
then $g_{\omega^{\mathrm{J}},\nu}(\lambda_J)$ is the corresponding eigenvalue of
$\widehat A_\ell^{\sigma_\ell} \widehat{\mathcal{J}}_{\ell,\nu}^{-1}$. -/
theorem edgeMaxwellSymbol_mul_jacobiApproxInvSymbol_mulVec {τ h k₀ σ ωJ : ℝ} (ν : ℕ)
    (θ : Fin 3 → ℝ) {v : Vec3C} {lamJ : ℂ}
    (hv : ((isotropicJacobiDiag τ h k₀ σ)⁻¹ • edgeMaxwellSymbol τ h k₀ σ θ) *ᵥ v = lamJ • v) :
    (edgeMaxwellSymbol τ h k₀ σ θ * jacobiApproxInvSymbol τ h k₀ σ ωJ ν θ) *ᵥ v =
      jacobiSmootherPoly ωJ ν lamJ • v := by
  have hJ : jacobiSweepSymbol τ h k₀ σ ωJ θ *ᵥ v = (1 - (ωJ : ℂ) * lamJ) • v := by
    rw [jacobiSweepSymbol_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      show ((ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹) • edgeMaxwellSymbol τ h k₀ σ θ =
        (ωJ : ℂ) • ((isotropicJacobiDiag τ h k₀ σ)⁻¹ • edgeMaxwellSymbol τ h k₀ σ θ) by
        rw [smul_smul],
      Matrix.smul_mulVec, hv, smul_smul, sub_smul, one_smul]
  have hpow : ∀ r : ℕ, jacobiSweepSymbol τ h k₀ σ ωJ θ ^ r *ᵥ v =
      (1 - (ωJ : ℂ) * lamJ) ^ r • v := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hJ, smul_smul, ← pow_succ]
  rw [edgeMaxwellSymbol_mul_jacobiApproxInvSymbol, Matrix.sub_mulVec, Matrix.one_mulVec, hpow ν,
    jacobiSmootherPoly_def, sub_smul, one_smul]

private lemma jacobiDiagInv_periodicShiftedMatrix_eq_smul {N₁ N₂ N₃ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ σ : ℝ) :
    jacobiDiagInv (periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ) =
      (isotropicJacobiDiag τ h k₀ σ)⁻¹ •
        (1 : Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ) := by
  ext p q
  rw [jacobiDiagInv_def, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one,
      periodicShiftedMatrix_diag_eq hN₁ hN₂ hN₃ hτ hh]
  · rw [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq, mul_zero]

/-- Exact global-to-symbol bridge for the $\nu$-sweep Jacobi approximate inverse on
`edgeFourierMode`. -/
theorem dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode {N₁ N₂ N₃ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ σ ωJ : ℝ) (ν : ℕ)
    {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ θ) (Uhat : Fin 3 → ℂ) :
    dampedJacobiApproxInv (periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ) ωJ ν *ᵥ
        edgeFourierMode θ Uhat =
      edgeFourierMode θ (jacobiApproxInvSymbol τ h k₀ σ ωJ ν θ *ᵥ Uhat) := by
  let B := periodicShiftedMatrix N₁ N₂ N₃ τ h k₀ σ
  let c : ℂ := (ωJ : ℂ) * (isotropicJacobiDiag τ h k₀ σ)⁻¹
  have hDinv : (ωJ : ℂ) • jacobiDiagInv B = c • (1 : Matrix _ _ ℂ) := by
    rw [jacobiDiagInv_periodicShiftedMatrix_eq_smul hN₁ hN₂ hN₃ hτ hh k₀ σ, smul_smul]
  have hiter_step : ∀ V : Fin 3 → ℂ,
      dampedJacobiIterMatrix B ωJ *ᵥ edgeFourierMode θ V =
        edgeFourierMode θ (jacobiSweepSymbol τ h k₀ σ ωJ θ *ᵥ V) := fun V ↦ by
    rw [dampedJacobiIterMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec,
      show jacobiDiagInv B *ᵥ (B *ᵥ edgeFourierMode θ V) =
          (isotropicJacobiDiag τ h k₀ σ)⁻¹ • (B *ᵥ edgeFourierMode θ V) by
        rw [jacobiDiagInv_periodicShiftedMatrix_eq_smul hN₁ hN₂ hN₃ hτ hh k₀ σ,
          Matrix.smul_mulVec, Matrix.one_mulVec],
      periodicShiftedMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ hh k₀ σ hθ V]
    ext ⟨r, m₁, m₂, m₃⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, edgeFourierMode_def,
      jacobiSweepSymbol_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ring
  have hiter_pow : ∀ r : ℕ,
      dampedJacobiIterMatrix B ωJ ^ r *ᵥ edgeFourierMode θ Uhat =
        edgeFourierMode θ (jacobiSweepSymbol τ h k₀ σ ωJ θ ^ r *ᵥ Uhat) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hiter_step, Matrix.mulVec_mulVec, ← pow_succ']
  have hterm : ∀ r : ℕ,
      (dampedJacobiIterMatrix B ωJ ^ r * ((ωJ : ℂ) • jacobiDiagInv B)) *ᵥ
          edgeFourierMode θ Uhat =
        edgeFourierMode θ
          ((jacobiSweepSymbol τ h k₀ σ ωJ θ ^ r * (c • (1 : Mat3C))) *ᵥ Uhat) := fun r ↦ by
    rw [← Matrix.mulVec_mulVec, hDinv, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      hiter_pow r, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul]
    ext ⟨s, m₁, m₂, m₃⟩
    simp [edgeFourierMode_def, mul_assoc]
  rw [dampedJacobiApproxInv_def, jacobiApproxInvSymbol_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  ext p
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun r _ ↦ congr_fun (hterm r) p]
  dsimp only [c]
  simp only [edgeFourierMode_def, Finset.sum_apply, Finset.sum_mul]

end JacobiSymbol


/-! ### 2. Proposition 4.3: Exact Shifted Maxwell Map and Spectral Circle -/

section ShiftedCircle

/-- Complex shifted auxiliary eigenvalue
$\mathfrak{z}_\sigma(\lambda) = (\lambda - k_0^2) / (\lambda - (1 + \mathrm{i}\sigma)k_0^2)$. -/
noncomputable def shiftedEigVal (k₀ σ lam : ℝ) : ℂ :=
  ((lam - k₀ ^ 2 : ℝ) : ℂ) / ((lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ))

lemma shiftedEigVal_def (k₀ σ lam : ℝ) :
    shiftedEigVal k₀ σ lam =
      ((lam - k₀ ^ 2 : ℝ) : ℂ) / ((lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) := by
  rfl

lemma shiftedDenom_eq (k₀ σ lam : ℝ) :
    (lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ) =
      ((lam - k₀ ^ 2 : ℝ) : ℂ) - Complex.I * ((σ * k₀ ^ 2 : ℝ) : ℂ) := by
  push_cast; ring

/-- Exact squared modulus of the shifted denominator:
$|\lambda - (1 + \mathrm{i}\sigma)k_0^2|^2 = (\lambda - k_0^2)^2 + \sigma^2 k_0^4$. -/
theorem norm_shiftedDenom_sq (k₀ σ lam : ℝ) :
    ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ ^ 2 =
      (lam - k₀ ^ 2) ^ 2 + (σ * k₀ ^ 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, shiftedDenom_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Shifted denominator lower bound:
$|\lambda - (1 + \mathrm{i}\sigma)k_0^2| \ge \sigma k_0^2$ for $\sigma \ge 0$. -/
theorem shiftedDenom_norm_ge (k₀ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (lam : ℝ) :
    σ * k₀ ^ 2 ≤ ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ := by
  have hsq : (σ * k₀ ^ 2) ^ 2 ≤ ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ ^ 2 := by
    rw [norm_shiftedDenom_sq]; linarith [sq_nonneg (lam - k₀ ^ 2)]
  have hnn : 0 ≤ σ * k₀ ^ 2 := mul_nonneg hσ (sq_nonneg k₀)
  calc σ * k₀ ^ 2
      = Real.sqrt ((σ * k₀ ^ 2) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ :=
        Real.sqrt_sq (norm_nonneg _)

theorem shiftedDenom_ne_zero {k₀ σ : ℝ} (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (lam : ℝ) :
    (lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  rw [shiftedDenom_eq] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_mul, zero_sub, neg_eq_zero, Complex.zero_im] at him
  rw [zero_add] at him
  exact (mul_ne_zero hσ (pow_ne_zero 2 hk₀)) him

private lemma re_ofReal_div_sub_I_mul (t β : ℝ) :
    ((t : ℂ) / ((t : ℂ) - Complex.I * (β : ℂ))).re = t ^ 2 / (t ^ 2 + β ^ 2) := by
  by_cases h : t ^ 2 + β ^ 2 = 0
  · have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg t, sq_nonneg β]
    simp [ht, hb]
  · rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul, zero_add, zero_sub, mul_neg, neg_mul, neg_neg]
    rw [show t * t + β * β = t ^ 2 + β ^ 2 by ring]
    field_simp [h]
    ring

private lemma im_ofReal_div_sub_I_mul (t β : ℝ) :
    ((t : ℂ) / ((t : ℂ) - Complex.I * (β : ℂ))).im = β * t / (t ^ 2 + β ^ 2) := by
  by_cases h : t ^ 2 + β ^ 2 = 0
  · have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg β]
    have hb : β = 0 := by nlinarith [sq_nonneg t, sq_nonneg β]
    simp [ht, hb]
  · rw [Complex.div_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      one_mul, zero_add, zero_sub, mul_neg, neg_mul, neg_neg]
    rw [show t * t + β * β = t ^ 2 + β ^ 2 by ring]
    field_simp [h]
    ring

lemma shiftedEigVal_re (k₀ σ lam : ℝ) :
    (shiftedEigVal k₀ σ lam).re =
      (lam - k₀ ^ 2) ^ 2 / ((lam - k₀ ^ 2) ^ 2 + (σ * k₀ ^ 2) ^ 2) := by
  rw [shiftedEigVal_def, shiftedDenom_eq, re_ofReal_div_sub_I_mul]

lemma shiftedEigVal_im (k₀ σ lam : ℝ) :
    (shiftedEigVal k₀ σ lam).im =
      (σ * k₀ ^ 2) * (lam - k₀ ^ 2) / ((lam - k₀ ^ 2) ^ 2 + (σ * k₀ ^ 2) ^ 2) := by
  rw [shiftedEigVal_def, shiftedDenom_eq, im_ofReal_div_sub_I_mul]

/-- Shifted Maxwell spectral circle identity:
$(\mathrm{Re}\,\mathfrak{z}_\sigma(\lambda) - 1/2)^2 +
 (\mathrm{Im}\,\mathfrak{z}_\sigma(\lambda))^2 = 1/4$. -/
theorem shiftedEigVal_mem_circle (k₀ σ lam : ℝ) :
    ((shiftedEigVal k₀ σ lam).re - 1 / 2) ^ 2 + (shiftedEigVal k₀ σ lam).im ^ 2 = 1 / 4 := by
  rw [shiftedEigVal_re, shiftedEigVal_im]
  set t := lam - k₀ ^ 2
  set β := σ * k₀ ^ 2
  by_cases hden : t ^ 2 + β ^ 2 = 0
  · rw [hden, div_zero, div_zero]; norm_num
  · field_simp [hden]; ring

theorem shiftedEigVal_re_nonneg (k₀ σ lam : ℝ) : 0 ≤ (shiftedEigVal k₀ σ lam).re := by
  rw [shiftedEigVal_re]
  exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem shiftedEigVal_norm_le_one (k₀ σ lam : ℝ) : ‖shiftedEigVal k₀ σ lam‖ ≤ 1 := by
  have hsq : ‖shiftedEigVal k₀ σ lam‖ ^ 2 ≤ 1 := by
    have hc := shiftedEigVal_mem_circle k₀ σ lam
    have hre := shiftedEigVal_re_nonneg k₀ σ lam
    have hns : ‖shiftedEigVal k₀ σ lam‖ ^ 2 =
        (shiftedEigVal k₀ σ lam).re ^ 2 + (shiftedEigVal k₀ σ lam).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg (shiftedEigVal k₀ σ lam).re, hc]
  nlinarith [norm_nonneg (shiftedEigVal k₀ σ lam)]

@[simp] theorem shiftedEigVal_gradient {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (σ : ℝ) :
    shiftedEigVal k₀ σ 0 = (1 + Complex.I * (σ : ℂ))⁻¹ := by
  rw [shiftedEigVal_def]
  have hk2 : (k₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk₀)
  push_cast
  calc ((0 : ℂ) - (k₀ : ℂ) ^ 2) / ((0 : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ : ℂ) ^ 2)
      = (-((k₀ : ℂ) ^ 2)) / (-(((1 + Complex.I * (σ : ℂ)) * (k₀ : ℂ) ^ 2))) := by ring
    _ = (k₀ : ℂ) ^ 2 / ((1 + Complex.I * (σ : ℂ)) * (k₀ : ℂ) ^ 2) :=
        neg_div_neg_eq ((k₀ : ℂ) ^ 2) ((1 + Complex.I * (σ : ℂ)) * (k₀ : ℂ) ^ 2)
    _ = (1 + Complex.I * (σ : ℂ))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, mul_left_comm, mul_inv_cancel₀ hk2, mul_one]

private lemma im_star_dotProduct_mulVec_of_isHermitian {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  exact Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm x x)

/-- Unconditional invertibility of the shifted symbol $\widehat B_\ell(\bm\theta) =
\widehat A_\ell^\sigma(\bm\theta)$ for every real frequency $\bm\theta \in \mathbb{R}^3$ when
$\sigma \ne 0$, $k_0 \ne 0$, $h > 0$, and $-1/2 < \tau \le 1$. -/
theorem isUnit_edgeMaxwellSymbol_of_shift_pos {τ h k₀ σ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (hh : 0 < h) (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (θ : Fin 3 → ℝ) :
    IsUnit (edgeMaxwellSymbol τ h k₀ σ θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨x, hx_ne, hBx⟩
  have hzero : star x ⬝ᵥ (edgeMaxwellSymbol τ h k₀ σ θ *ᵥ x) = 0 := by rw [hBx, dotProduct_zero]
  rw [edgeMaxwellSymbol_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hzero
  have him := congrArg Complex.im hzero
  have himC : (star x ⬝ᵥ (edgeCurlCurlSymbol τ h θ *ᵥ x)).im = 0 :=
    im_star_dotProduct_mulVec_of_isHermitian (isHermitian_edgeCurlCurlSymbol τ h θ) x
  have himM : (star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x)).im = 0 :=
    im_star_dotProduct_mulVec_of_isHermitian (isHermitian_edgeMassSymbol τ h θ) x
  have hreM : 0 < (star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x)).re :=
    (Complex.pos_iff.mp ((isPosDef_edgeMassSymbol hτ hτ1 hh θ).dotProduct_mulVec_pos hx_ne)).1
  have him_eq : -((σ * k₀ ^ 2 : ℝ) * (star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x)).re) = 0 := by
    have him' : (star x ⬝ᵥ (edgeCurlCurlSymbol τ h θ *ᵥ x)).im -
        (((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) *
          (star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x))).im = 0 := by
      simpa [Complex.sub_im] using him
    rw [himC, zero_sub, ← Complex.ofReal_pow k₀ 2] at him'
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, himM, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add] at him'
    simpa [mul_assoc] using him'
  have hprod : (σ * k₀ ^ 2) * (star x ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ x)).re ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ (pow_ne_zero 2 hk₀)) hreM.ne'
  exact hprod (neg_eq_zero.mp him_eq)

/-- **Exact shifted Maxwell spectral map**: for any generalized eigenpair
$\widehat C_\ell \bm v = \lambda \widehat M_\ell \bm v$, $\bm w = \widehat M_\ell \bm v$ is an
eigenvector of the right-preconditioned physical symbol $\widehat A_\ell \widehat B_\ell^{-1}$
with eigenvalue $\mathfrak{z}_\sigma(\lambda)$ satisfying the denominator bound, circle identity,
nonnegative real part, and norm bound $\le 1$. -/
theorem prop_lfa_shift_circle {τ h k₀ σ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h)
    (hk₀ : k₀ ≠ 0) (hσ : 0 < σ) (θ : Fin 3 → ℝ) (lam : ℝ) (v : Vec3C)
    (hCv : edgeCurlCurlSymbol τ h θ *ᵥ v = (lam : ℂ) • (edgeMassSymbol τ h θ *ᵥ v)) :
    let w := edgeMassSymbol τ h θ *ᵥ v
    let A := edgeMaxwellSymbol τ h k₀ 0 θ
    let B := edgeMaxwellSymbol τ h k₀ σ θ
    IsUnit B ∧
      σ * k₀ ^ 2 ≤ ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ ∧
      (A * B⁻¹) *ᵥ w = shiftedEigVal k₀ σ lam • w ∧
      ((shiftedEigVal k₀ σ lam).re - 1 / 2) ^ 2 + (shiftedEigVal k₀ σ lam).im ^ 2 = 1 / 4 ∧
      0 ≤ (shiftedEigVal k₀ σ lam).re ∧
      ‖shiftedEigVal k₀ σ lam‖ ≤ 1 := by
  intro w A B
  have hB : IsUnit B := isUnit_edgeMaxwellSymbol_of_shift_pos hτ hτ1 hh hk₀ hσ.ne' θ
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  set denom : ℂ := (lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)
  have hden_ne : denom ≠ 0 := shiftedDenom_ne_zero hk₀ hσ.ne' lam
  have hAv : A *ᵥ v = ((lam - k₀ ^ 2 : ℝ) : ℂ) • w := by
    rw [show A = edgeMaxwellSymbol τ h k₀ 0 θ from rfl, edgeMaxwellSymbol_zero_shift,
      Matrix.sub_mulVec, hCv, Matrix.smul_mulVec, ← sub_smul, Complex.ofReal_sub,
      Complex.ofReal_pow]
  have hBv : B *ᵥ v = denom • w := by
    rw [show B = edgeMaxwellSymbol τ h k₀ σ θ from rfl, edgeMaxwellSymbol_def,
      Matrix.sub_mulVec, hCv, Matrix.smul_mulVec, ← sub_smul]
  have hBinv_w : B⁻¹ *ᵥ w = denom⁻¹ • v := by
    have hmul : denom • (B⁻¹ *ᵥ w) = v := by
      rw [← Matrix.mulVec_smul, ← hBv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet,
        Matrix.one_mulVec]
    calc B⁻¹ *ᵥ w
        = (denom⁻¹ * denom) • (B⁻¹ *ᵥ w) := by rw [inv_mul_cancel₀ hden_ne, one_smul]
      _ = denom⁻¹ • (denom • (B⁻¹ *ᵥ w)) := by rw [smul_smul]
      _ = denom⁻¹ • v := by rw [hmul]
  have hABw : (A * B⁻¹) *ᵥ w = shiftedEigVal k₀ σ lam • w := by
    rw [← Matrix.mulVec_mulVec, hBinv_w, Matrix.mulVec_smul, hAv, smul_smul,
      shiftedEigVal_def, div_eq_inv_mul]
  exact ⟨hB, shiftedDenom_norm_ge k₀ hσ.le lam, hABw, shiftedEigVal_mem_circle k₀ σ lam,
    shiftedEigVal_re_nonneg k₀ σ lam, shiftedEigVal_norm_le_one k₀ σ lam⟩

/-- Specialization of the shifted Maxwell spectral map to the discrete gradient branch
(`v = curlSymbolVec θ`, `λ = 0`) and transverse branches (`λ = λ_h(θ)`). -/
theorem prop_lfa_shift_circle_branches {τ h k₀ σ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1)
    (hh : 0 < h) (hk₀ : k₀ ≠ 0) (hσ : 0 < σ) (θ : Fin 3 → ℝ) :
    (edgeMaxwellSymbol τ h k₀ 0 θ * (edgeMaxwellSymbol τ h k₀ σ θ)⁻¹) *ᵥ
        (edgeMassSymbol τ h θ *ᵥ curlSymbolVec θ) =
      (1 + Complex.I * (σ : ℂ))⁻¹ • (edgeMassSymbol τ h θ *ᵥ curlSymbolVec θ) ∧
      ∀ v : Vec3C, star (curlSymbolVec θ) ⬝ᵥ (edgeMassSymbol τ h θ *ᵥ v) = 0 →
        (edgeMaxwellSymbol τ h k₀ 0 θ * (edgeMaxwellSymbol τ h k₀ σ θ)⁻¹) *ᵥ
            (edgeMassSymbol τ h θ *ᵥ v) =
          shiftedEigVal k₀ σ (edgeSymbolBranchLambda τ h θ) • (edgeMassSymbol τ h θ *ᵥ v) := by
  refine ⟨?_, ?_⟩
  · have hg := prop_lfa_shift_circle hτ hτ1 hh hk₀ hσ θ 0 (curlSymbolVec θ) (by
      simpa using edgeCurlCurlSymbol_mulVec_gradient τ h θ)
    simpa [shiftedEigVal_gradient hk₀ σ] using hg.2.2.1
  · intro v hv
    exact (prop_lfa_shift_circle hτ hτ1 hh hk₀ hσ θ (edgeSymbolBranchLambda τ h θ) v
      (edgeCurlCurlSymbol_mulVec_transverse hτ hτ1 hh θ hv)).2.2.1

end ShiftedCircle

/-! ### 3. Shift Perturbation Formula and Strict Monotonicity -/

section ShiftPerturbation

/-- Shift perturbation difference:
$1 - \mathfrak{z}_\sigma(\lambda) =
  -\mathrm{i}\sigma k_0^2 / (\lambda - (1 + \mathrm{i}\sigma)k_0^2)$
whenever $\sigma \ne 0$ and $k_0 \ne 0$. -/
theorem one_sub_shiftedEigVal {k₀ σ : ℝ} (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (lam : ℝ) :
    1 - shiftedEigVal k₀ σ lam =
      -(Complex.I * ((σ * k₀ ^ 2 : ℝ) : ℂ)) /
        ((lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) := by
  have hden := shiftedDenom_ne_zero hk₀ hσ lam
  rw [shiftedEigVal_def, one_sub_div hden, shiftedDenom_eq]
  congr 1
  push_cast; ring

/-- Exact shift perturbation modulus:
$|1 - \mathfrak{z}_\sigma(\lambda)| = |\sigma| k_0^2 /
\sqrt{(\lambda - k_0^2)^2 + \sigma^2 k_0^4}$. -/
theorem norm_one_sub_shiftedEigVal {k₀ σ : ℝ} (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (lam : ℝ) :
    ‖1 - shiftedEigVal k₀ σ lam‖ =
      |σ| * k₀ ^ 2 / Real.sqrt ((lam - k₀ ^ 2) ^ 2 + (σ * k₀ ^ 2) ^ 2) := by
  rw [one_sub_shiftedEigVal hk₀ hσ lam, norm_div, norm_neg]
  have hnum : ‖Complex.I * ((σ * k₀ ^ 2 : ℝ) : ℂ)‖ = |σ| * k₀ ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg k₀)]
  have hden : ‖(lam : ℂ) - (1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)‖ =
      Real.sqrt ((lam - k₀ ^ 2) ^ 2 + (σ * k₀ ^ 2) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_shiftedDenom_sq]
  rw [hnum, hden]

/-- For every fixed off-resonant branch value $\lambda \ne k_0^2$ and $k_0 \ne 0$, the shift
perturbation $|1 - \mathfrak{z}_\sigma(\lambda)|$ is strictly increasing in $\sigma \ge 0$. -/
theorem strictMonoOn_norm_one_sub_shiftedEigVal {k₀ lam : ℝ} (hk₀ : k₀ ≠ 0) (hres : lam ≠ k₀ ^ 2) :
    StrictMonoOn (fun σ : ℝ ↦ ‖1 - shiftedEigVal k₀ σ lam‖) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hk2_pos : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
  have hc_pos : 0 < (lam - k₀ ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hres)
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hσ₁) with rfl | hσ₁_pos
  · have hσ₂_pos : 0 < σ₂ := hlt
    have h0 : ‖1 - shiftedEigVal k₀ 0 lam‖ = 0 := by
      simp only [shiftedEigVal_def, Complex.ofReal_zero, mul_zero, add_zero, one_mul,
        ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        div_self (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hres)), sub_self, norm_zero]
    dsimp only
    rw [h0, norm_one_sub_shiftedEigVal hk₀ hσ₂_pos.ne' lam, abs_of_pos hσ₂_pos]
    positivity
  · have hσ₂_pos : 0 < σ₂ := hσ₁_pos.trans hlt
    dsimp only
    rw [norm_one_sub_shiftedEigVal hk₀ hσ₁_pos.ne' lam,
      norm_one_sub_shiftedEigVal hk₀ hσ₂_pos.ne' lam,
      abs_of_pos hσ₁_pos, abs_of_pos hσ₂_pos]
    set s₁ := σ₁ * k₀ ^ 2
    set s₂ := σ₂ * k₀ ^ 2
    have hs₁_pos : 0 < s₁ := mul_pos hσ₁_pos hk2_pos
    have hs₂_pos : 0 < s₂ := mul_pos hσ₂_pos hk2_pos
    have hs_lt : s₁ < s₂ := mul_lt_mul_of_pos_right hlt hk2_pos
    have hd₁ : 0 < Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₁ ^ 2) := by positivity
    have hd₂ : 0 < Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₂ ^ 2) := by positivity
    rw [div_lt_div_iff₀ hd₁ hd₂]
    have hsq_lt : (s₁ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₂ ^ 2)) ^ 2 <
        (s₂ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₁ ^ 2)) ^ 2 := by
      have hL : (s₁ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₂ ^ 2)) ^ 2 =
          s₁ ^ 2 * ((lam - k₀ ^ 2) ^ 2 + s₂ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hR : (s₂ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₁ ^ 2)) ^ 2 =
          s₂ ^ 2 * ((lam - k₀ ^ 2) ^ 2 + s₁ ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hL, hR]
      have hs_sq_lt : s₁ ^ 2 < s₂ ^ 2 := by nlinarith
      nlinarith [hc_pos]
    have hp₁ : 0 ≤ s₁ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₂ ^ 2) := by positivity
    have hp₂ : 0 ≤ s₂ * Real.sqrt ((lam - k₀ ^ 2) ^ 2 + s₁ ^ 2) := by positivity
    nlinarith [sq_lt_sq.mp hsq_lt]

end ShiftPerturbation

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Intended-domain witness for Sections 4.2--4.4 ($\tau = 1/2$, $h = 1$, $\sigma = 0.4$,
$k_0 = 2\pi / 8$, $N = 8$, $\bm\theta = (\pi/2, 0, 0)$): exact diagonal equality on
`periodicShiftedMatrix`, invertibility of $\widehat B_h$, shifted circle membership and strict
perturbation monotonicity of the transverse eigenvalue, and global Fourier Jacobi action. -/
theorem exists_shiftedSymbolLFA_witness :
    let τ : ℝ := 1 / 2
    let h : ℝ := 1
    let σ : ℝ := 0.4
    let k₀ : ℝ := 2 * Real.pi / 8
    let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
    periodicShiftedMatrix 8 8 8 τ h k₀ σ (0, 0, 0, 0) (0, 0, 0, 0) =
        isotropicJacobiDiag τ h k₀ σ ∧
      IsUnit (edgeMaxwellSymbol τ h k₀ σ θ) ∧
      ((shiftedEigVal k₀ σ (edgeSymbolBranchLambda τ h θ)).re - 1 / 2) ^ 2 +
          (shiftedEigVal k₀ σ (edgeSymbolBranchLambda τ h θ)).im ^ 2 = 1 / 4 ∧
      ‖1 - shiftedEigVal k₀ σ (edgeSymbolBranchLambda τ h θ)‖ <
        ‖1 - shiftedEigVal k₀ (2 * σ) (edgeSymbolBranchLambda τ h θ)‖ ∧
      dampedJacobiApproxInv (periodicShiftedMatrix 8 8 8 τ h k₀ σ) 0.55 2 *ᵥ
          edgeFourierMode θ (realToComplexVec (stdBasisR 1)) =
        edgeFourierMode θ
          (jacobiApproxInvSymbol τ h k₀ σ 0.55 2 θ *ᵥ realToComplexVec (stdBasisR 1)) := by
  let τ : ℝ := 1 / 2
  let h : ℝ := 1
  let σ : ℝ := 0.4
  let k₀ : ℝ := 2 * Real.pi / 8
  let θ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  have hτ1 : (-1 / 2 : ℝ) < τ := by norm_num [τ]
  have hτ2 : τ ≤ 1 := by norm_num [τ]
  have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [τ], hτ2⟩
  have hh : 0 < h := by norm_num [h]
  have hk₀ : k₀ ≠ 0 := by positivity
  have hσ : 0 < σ := by norm_num [σ]
  have hθ_fn : θ = fun k ↦ match k with
      | 0 => 2 * Real.pi * ((2 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)
      | 1 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((8 : ℕ) : ℝ)
      | 2 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) := by
    ext k; fin_cases k <;> simp [θ]; ring
  have hθ_grid : IsPeriodicGridFreq 8 8 8 θ := by
    rw [hθ_fn]; exact isPeriodicGridFreq_of_int_mul 2 0 0
  have hres : edgeSymbolBranchLambda τ h θ ≠ k₀ ^ 2 := by
    have hlam_gt : 1 < edgeSymbolBranchLambda τ h θ := by
      have hq0 : oneDimMassSymbol τ (θ 0) = 5 / 6 := by
        rw [show τ = 1 / 2 from rfl, show θ 0 = Real.pi / 2 from rfl, oneDimMassSymbol_half,
          Real.cos_pi_div_two]
        norm_num
      have hsin2 : Real.sin (θ 0 / 2) ^ 2 = 1 / 2 := by
        rw [show θ 0 / 2 = Real.pi / 4 by simp [θ]; ring, Real.sin_pi_div_four, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hterm0 : 1 < 4 * Real.sin (θ 0 / 2) ^ 2 / oneDimMassSymbol τ (θ 0) := by
        rw [hsin2, hq0]; norm_num
      have ht1 : 0 ≤ 4 * Real.sin (θ 1 / 2) ^ 2 / oneDimMassSymbol τ (θ 1) :=
        div_nonneg (by positivity) (oneDimMassSymbol_pos hτ1 hτ2 (θ 1)).le
      have ht2 : 0 ≤ 4 * Real.sin (θ 2 / 2) ^ 2 / oneDimMassSymbol τ (θ 2) :=
        div_nonneg (by positivity) (oneDimMassSymbol_pos hτ1 hτ2 (θ 2)).le
      rw [edgeSymbolBranchLambda_def, show h = 1 from rfl, one_pow, inv_one, one_mul,
        Fin.sum_univ_three]
      linarith
    have hk_lt : k₀ ^ 2 < 1 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hk_lt1 : k₀ < 1 := by simp only [k₀]; linarith
      have hk_nn : 0 ≤ k₀ := by positivity
      nlinarith
    linarith
  refine ⟨periodicShiftedMatrix_diag_eq (N₁ := 8) (N₂ := 8) (N₃ := 8)
      (by decide) (by decide) (by decide) hτ_icc hh k₀ σ _,
    isUnit_edgeMaxwellSymbol_of_shift_pos hτ1 hτ2 hh hk₀ hσ.ne' θ,
    shiftedEigVal_mem_circle k₀ σ (edgeSymbolBranchLambda τ h θ),
    strictMonoOn_norm_one_sub_shiftedEigVal hk₀ hres (Set.mem_Ici.mpr hσ.le)
      (Set.mem_Ici.mpr (by linarith)) (by linarith),
    dampedJacobiApproxInv_periodicShiftedMatrix_mulVec_edgeFourierMode
      (N₁ := 8) (N₂ := 8) (N₃ := 8) (by decide) (by decide) (by decide)
      hτ_icc hh k₀ σ 0.55 2 hθ_grid _⟩

end NonVacuity

end Papers.arxiv_2608_22903
