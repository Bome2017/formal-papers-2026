module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Hicken, "A collocation scheme that is
   equivalent to discontinuous Galerkin discretizations", arXiv:2605.27327v1,
   https://arxiv.org/abs/2605.27327v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27327.Operators
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Equivalence and Spectral Partitioning of Modal-Collocation and Modal DG Schemes

Proofs of the main semi-discrete equivalence and spectral partitioning results from Section 3.1,
Section 3.2, and Section 3.4 of Hicken (`arXiv:2605.27327`):

1. **Modal DG and MC semi-discretizations and weak-form equivalence** (`\label{eq:dg}`,
   `\label{eq:dg_ic}`, `\label{eq:mc}`, `\label{eq:fn}`, `\label{eq:mc_ic}`,
   `\label{eq:mc_weak}`): `modalDGRhs`, `IsModalDGSolution`, `mcNormalFlux`, `mcStrongRhs`,
   `IsMCSolution`, `mcWeakRhs`, and `weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs`.
2. **Generalized nonorthogonal / $2P-1$ / indefinite-weight semi-discretizations**
   (`\label{sec:generalizations}`): `genModalDGRhs`, `IsGenModalDGSolution`, `genMcStrongRhs`,
   `IsGenMCSolution`, `genMcWeakRhs`, `genMc_eq_genDg_of_unique`,
   `genDg_lifted_isGenMCSolution`, and `existsUnique_genMcSolution_of_existsUnique_genDg`.
3. **Theorem 3 (`\label{thm:equivalence}`): MC-DG equivalence**: `mc_eq_dg_of_unique`,
   `dg_lifted_isMCSolution`, and `existsUnique_mcSolution_of_existsUnique_dg`.
4. **Corollary 1 (`\label{cor:spectrum}`): Spectral equivalence and zero-eigenvalue
   partitioning**: `genMc_linear_charpoly_eq`, `mc_linear_charpoly_eq`,
   `mc_linear_spectrum_complex_eq`.

## Main declarations

- `Papers.arxiv_2605_27327`: `modalDGRhs`, `IsModalDGSolution`, `isModalDGSolution_of_eigenmode`,
  `mcNormalFlux`, `mcStrongRhs`, `IsMCSolution`, `mcWeakRhs`,
  `weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs`, `genModalDGRhs`, `IsGenModalDGSolution`,
  `genMcStrongRhs`, `IsGenMCSolution`, `genMcWeakRhs`, `genMc_eq_genDg_of_unique`,
  `genDg_lifted_isGenMCSolution`, `existsUnique_genMcSolution_of_existsUnique_genDg`,
  `mc_eq_dg_of_unique`, `dg_lifted_isMCSolution`, `existsUnique_mcSolution_of_existsUnique_dg`,
  `genMc_linear_charpoly_eq`, `mc_linear_charpoly_eq`, `mc_linear_spectrum_complex_eq`.

## Source correspondence

- `mc-sbp.tex` (`arXiv:2605.27327`):
  - `\label{eq:dg}` & `\label{eq:dg_ic}`: `modalDGRhs`, `IsModalDGSolution`,
    `isModalDGSolution_of_eigenmode`.
  - `\label{eq:mc}`, `\label{eq:fn}` & `\label{eq:mc_ic}`: `mcNormalFlux`, `mcStrongRhs`,
    `IsMCSolution`.
  - `\label{eq:mc_weak}`: `mcWeakRhs`, `weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs`.
  - `\label{thm:equivalence}`: `mc_eq_dg_of_unique`, `dg_lifted_isMCSolution`,
    `existsUnique_mcSolution_of_existsUnique_dg`.
  - `\label{cor:spectrum}` (`\label{eq:dg_linear}`, `\label{eq:mc_linear}`, `\label{eq:B}`):
    `genMc_linear_charpoly_eq`, `mc_linear_charpoly_eq`, `mc_linear_spectrum_complex_eq`.
  - `\label{sec:generalizations}`: `genModalDGRhs`, `IsGenModalDGSolution`, `genMcStrongRhs`,
    `IsGenMCSolution`, `genMcWeakRhs`, `genMc_eq_genDg_of_unique`,
    `genDg_lifted_isGenMCSolution`, `existsUnique_genMcSolution_of_existsUnique_genDg`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27327

open scoped Matrix

/-! ### 1. Matrix-Vector Differentiation and Symmetry Helpers -/

section MatrixDeriv

/-- Left-multiplying a differentiable vector-valued trajectory $u : \mathbb{R} \to \mathbb{R}^N$
within a set $s$ by a constant matrix $L \in \mathbb{R}^{K \times N}$ differentiates to
$L *ᵥ u'(t)$. -/
theorem hasDerivWithinAt_mulVec {K N : ℕ} (L : Matrix (Fin K) (Fin N) ℝ)
    {u u' : ℝ → Fin N → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (u' t) s t) :
    HasDerivWithinAt (fun τ ↦ L *ᵥ u τ) (L *ᵥ u' t) s t := by
  have hf : ∀ i : Fin N, HasFDerivWithinAt (fun τ ↦ u τ i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.toSpanSingleton ℝ (u' t))) s t :=
    hasFDerivWithinAt_pi.mp hu.hasFDerivWithinAt
  have hi : ∀ i : Fin N, HasDerivWithinAt (fun τ ↦ u τ i) (u' t i) s t := fun i ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using (hf i).hasDerivWithinAt
  have hk : ∀ k : Fin K, HasDerivWithinAt (fun τ ↦ ∑ i : Fin N, L k i * u τ i)
      (∑ i : Fin N, L k i * u' t i) s t := fun k ↦
    HasDerivWithinAt.fun_sum fun i _ ↦ (hi i).const_mul (L k i)
  have hpi : HasFDerivWithinAt (fun τ k ↦ ∑ i : Fin N, L k i * u τ i)
      (ContinuousLinearMap.pi fun k ↦
        ContinuousLinearMap.toSpanSingleton ℝ (∑ i : Fin N, L k i * u' t i)) s t :=
    hasFDerivWithinAt_pi.mpr fun k ↦ (hk k).hasFDerivWithinAt
  have heq : (fun τ ↦ L *ᵥ u τ) = (fun τ k ↦ ∑ i : Fin N, L k i * u τ i) :=
    funext fun τ ↦ funext fun k ↦ by simp [Matrix.mulVec, dotProduct]
  have heq' : L *ᵥ u' t =
      (ContinuousLinearMap.pi fun k ↦
        ContinuousLinearMap.toSpanSingleton ℝ (∑ i : Fin N, L k i * u' t i)) 1 :=
    funext fun k ↦ by simp [Matrix.mulVec, dotProduct]
  rw [heq, heq']
  exact hpi.hasDerivWithinAt

private theorem transpose_massMatrix_weightDiag_inv {N NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (w : Fin N → ℝ) :
    ((massMatrix Vhat (weightDiag w))⁻¹)ᵀ = (massMatrix Vhat (weightDiag w))⁻¹ := by
  have hWT : (weightDiag w)ᵀ = weightDiag w := Matrix.diagonal_transpose w
  have hMT : (massMatrix Vhat (weightDiag w))ᵀ = massMatrix Vhat (weightDiag w) := by
    simp only [massMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, hWT,
      Matrix.mul_assoc]
  rw [Matrix.transpose_nonsing_inv, hMT]

private theorem isUnit_det_weightDiag {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i : Fin N, w i ≠ 0) :
    IsUnit (weightDiag w).det := by
  rw [weightDiag_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i

end MatrixDeriv

/-! ### 2. Modal DG and Modal-Collocation Semi-Discretizations (`\label{sec:analysis}`) -/

section SemiDiscretizations

/-- Right-hand side of the modal discontinuous Galerkin (DG) semi-discretization
`\label{eq:dg}`:
$\sum_{d=1}^D \mat{V}_{x_d}^T \mat{W} \bm{f}_d(\mat{V}\tilde{\bm{u}})
- \mat{V}_\Gamma^T \mat{W}_\Gamma \bm{f}_n^*(\mat{V}_\Gamma \tilde{\bm{u}}, \bm{g}_\Gamma(t))
+ \mat{V}^T \mat{W} \bm{s}(\mat{V}\tilde{\bm{u}}, t)$. -/
def modalDGRhs {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u_tilde : Fin NP → ℝ) (t : ℝ) : Fin NP → ℝ :=
  (∑ d : Fin D, ((V_x d)ᵀ * W) *ᵥ f d (V *ᵥ u_tilde)) -
    (V_Γᵀ * W_Γ) *ᵥ f_star (V_Γ *ᵥ u_tilde) (g_Γ t) +
    (Vᵀ * W) *ᵥ s (V *ᵥ u_tilde) t

/-- Solution predicate for the modal DG initial-value problem `\label{eq:dg}` and
`\label{eq:dg_ic}` on $[0, T]$:
$\frac{d\tilde{\bm{u}}}{dt} = \mathrm{modalDGRhs}(\tilde{\bm{u}}, t)$ for $t \in [0, T]$ and
$\tilde{\bm{u}}(0) = \mat{V}^T \mat{W} \bm{u}_0$. -/
def IsModalDGSolution {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (T : ℝ) (u_tilde : ℝ → Fin NP → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt u_tilde
      (modalDGRhs V V_x W V_Γ W_Γ f f_star g_Γ s (u_tilde t) t) (Set.Icc (0 : ℝ) T) t) ∧
  u_tilde 0 = (Vᵀ * W) *ᵥ u₀

/-- Concrete producer for `IsModalDGSolution`: for a linear conservation law
$\bm{f}_d(\bm{u}) = \mat{C}_d \bm{u}$ with homogeneous linear boundary flux
$\bm{f}_n^*(\bm{u}_-, \bm{0}) = \mat{F}_n^* \bm{u}_-$ and zero source, if the projected
initial condition $\bm{c} = \mat{V}^T \mat{W} \bm{u}_0$ is an eigenvector of the modal DG
system matrix with eigenvalue $\lambda$, then $\tilde{\bm{u}}(t) = e^{\lambda t} \bm{c}$
satisfies `IsModalDGSolution`. -/
theorem isModalDGSolution_of_eigenmode {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ)
    (u₀ : Fin N → ℝ) (T lam : ℝ)
    (heig : ((∑ d : Fin D, (V_x d)ᵀ * W * C_flux d * V) - V_Γᵀ * W_Γ * F_star * V_Γ) *ᵥ
        ((Vᵀ * W) *ᵥ u₀) = lam • ((Vᵀ * W) *ᵥ u₀)) :
    IsModalDGSolution V V_x W V_Γ W_Γ
      (fun d y ↦ C_flux d *ᵥ y) (fun y_ _ ↦ F_star *ᵥ y_) (fun _ ↦ 0) (fun _ _ ↦ 0)
      u₀ T (fun t ↦ Real.exp (lam * t) • ((Vᵀ * W) *ᵥ u₀)) := by
  set c : Fin NP → ℝ := (Vᵀ * W) *ᵥ u₀
  set A_tilde : Matrix (Fin NP) (Fin NP) ℝ :=
    (∑ d : Fin D, (V_x d)ᵀ * W * C_flux d * V) - V_Γᵀ * W_Γ * F_star * V_Γ
  refine ⟨?_, ?_⟩
  · intro t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (lam * τ)) (Real.exp (lam * t) * lam) t :=
      hlin.exp
    have hsmul : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (lam * τ) • c)
        ((Real.exp (lam * t) * lam) • c) (Set.Icc (0 : ℝ) T) t :=
      (hexp.smul_const c).hasDerivWithinAt
    have hrhs : modalDGRhs V V_x W V_Γ W_Γ
        (fun d y ↦ C_flux d *ᵥ y) (fun y_ _ ↦ F_star *ᵥ y_) (fun _ ↦ 0) (fun _ _ ↦ 0)
        (Real.exp (lam * t) • c) t = (Real.exp (lam * t) * lam) • c := by
      simp only [modalDGRhs, Matrix.mulVec_zero, add_zero]
      have hsum : (∑ d : Fin D, ((V_x d)ᵀ * W) *ᵥ (C_flux d *ᵥ (V *ᵥ (Real.exp (lam * t) • c)))) =
          (∑ d : Fin D, (V_x d)ᵀ * W * C_flux d * V) *ᵥ (Real.exp (lam * t) • c) := by
        rw [Matrix.sum_mulVec]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hbdry : (V_Γᵀ * W_Γ) *ᵥ (F_star *ᵥ (V_Γ *ᵥ (Real.exp (lam * t) • c))) =
          (V_Γᵀ * W_Γ * F_star * V_Γ) *ᵥ (Real.exp (lam * t) • c) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hsum, hbdry, ← Matrix.sub_mulVec]
      change A_tilde *ᵥ (Real.exp (lam * t) • c) = (Real.exp (lam * t) * lam) • c
      rw [Matrix.mulVec_smul, heig, smul_smul]
    simpa only [hrhs] using hsmul
  · simp [c]

/-- Normal boundary flux vector $\bm{f}_n(\bm{u}) = \sum_{d=1}^D \mat{N}_{x_d} \mat{R}_\Gamma
\bm{f}_d(\bm{u})$ (`\label{eq:fn}`). -/
def mcNormalFlux {D N M : ℕ}
    (R_Γ : Matrix (Fin M) (Fin N) ℝ) (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)) (u : Fin N → ℝ) : Fin M → ℝ :=
  ∑ d : Fin D, (N_x d * R_Γ) *ᵥ f d u

@[simp] theorem mcNormalFlux_def {D N M : ℕ}
    (R_Γ : Matrix (Fin M) (Fin N) ℝ) (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)) (u : Fin N → ℝ) :
    mcNormalFlux R_Γ N_x f u = ∑ d : Fin D, (N_x d * R_Γ) *ᵥ f d u := rfl

/-- Strong-form right-hand side of the modal-collocation (MC) semi-discretization
`\label{eq:mc}`:
$-\sum_{d=1}^D \mat{D}_{x_d} \bm{f}_d(\bm{u})
- \mat{W}^{-1} \mat{R}_\Gamma^T \mat{W}_\Gamma (\bm{f}_n^*(\mat{R}_\Gamma \bm{u}, \bm{g}_\Gamma(t))
  - \bm{f}_n(\bm{u}))
+ \mat{V} \mat{V}^T \mat{W} \bm{s}(\bm{u}, t)$. -/
noncomputable def mcStrongRhs {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let R_Γ := mcBoundaryProj V_Γ V W;
  -(∑ d : Fin D, mcOperator V (V_x d) W *ᵥ f d u) -
    (W⁻¹ * R_Γᵀ * W_Γ) *ᵥ (f_star (R_Γ *ᵥ u) (g_Γ t) - mcNormalFlux R_Γ N_x f u) +
    (V * Vᵀ * W) *ᵥ s u t

@[simp] theorem mcStrongRhs_def {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) :
    mcStrongRhs V V_x W V_Γ W_Γ N_x f f_star g_Γ s u t =
      let R_Γ := mcBoundaryProj V_Γ V W;
      -(∑ d : Fin D, mcOperator V (V_x d) W *ᵥ f d u) -
        (W⁻¹ * R_Γᵀ * W_Γ) *ᵥ (f_star (R_Γ *ᵥ u) (g_Γ t) - mcNormalFlux R_Γ N_x f u) +
        (V * Vᵀ * W) *ᵥ s u t := rfl

/-- Solution predicate for the modal-collocation initial-value problem `\label{eq:mc}` and
`\label{eq:mc_ic}` on $[0, T]$:
$\frac{d\bm{u}}{dt} = \mathrm{mcStrongRhs}(\bm{u}, t)$ for $t \in [0, T]$ and
$\bm{u}(0) = \mat{V} \mat{V}^T \mat{W} \bm{u}_0$. -/
def IsMCSolution {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt u
      (mcStrongRhs V V_x W V_Γ W_Γ N_x f f_star g_Γ s (u t) t) (Set.Icc (0 : ℝ) T) t) ∧
  u 0 = (V * Vᵀ * W) *ᵥ u₀

/-- Weak-form right-hand side of the modal-collocation semi-discretization
`\label{eq:mc_weak}`:
$\sum_{d=1}^D \mat{W} \mat{V} \mat{V}_{x_d}^T \mat{W} \bm{f}_d(\bm{u})
- \mat{R}_\Gamma^T \mat{W}_\Gamma \bm{f}_n^*(\mat{R}_\Gamma \bm{u}, \bm{g}_\Gamma(t))
+ \mat{W} \mat{V} \mat{V}^T \mat{W} \bm{s}(\bm{u}, t)$. -/
def mcWeakRhs {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let R_Γ := mcBoundaryProj V_Γ V W;
  (∑ d : Fin D, (W * V * (V_x d)ᵀ * W) *ᵥ f d u) -
    (R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) +
    (W * V * Vᵀ * W) *ᵥ s u t

@[simp] theorem mcWeakRhs_def {D N M NP : ℕ}
    (V : Matrix (Fin N) (Fin NP) ℝ) (V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (V_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) :
    mcWeakRhs V V_x W V_Γ W_Γ f f_star g_Γ s u t =
      let R_Γ := mcBoundaryProj V_Γ V W;
      (∑ d : Fin D, (W * V * (V_x d)ᵀ * W) *ᵥ f d u) -
        (R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) +
        (W * V * Vᵀ * W) *ᵥ s u t := rfl

/-- Generalized nonorthogonal modal DG right-hand side (`\label{sec:generalizations}`):
$\mat{M}^{-1}\!\left(\sum_{d=1}^D \hat{\mat{V}}_{x_d}^T \mat{W}
\bm{f}_d(\hat{\mat{V}}\tilde{\bm{u}})
- \hat{\mat{V}}_\Gamma^T \mat{W}_\Gamma \bm{f}_n^*(\hat{\mat{V}}_\Gamma \tilde{\bm{u}},
  \bm{g}_\Gamma(t))
+ \hat{\mat{V}}^T \mat{W} \bm{s}(\hat{\mat{V}}\tilde{\bm{u}}, t)\right)$. -/
noncomputable def genModalDGRhs {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u_tilde : Fin NP → ℝ) (t : ℝ) : Fin NP → ℝ :=
  (massMatrix Vhat W)⁻¹ *ᵥ modalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s u_tilde t

/-- Generalized nonorthogonal modal DG IVP solution predicate with initial projection
$\tilde{\bm{u}}(0) = \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \bm{u}_0$
(`\label{sec:generalizations}`). -/
noncomputable def IsGenModalDGSolution {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (T : ℝ) (u_tilde : ℝ → Fin NP → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt u_tilde
      (genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t)
      (Set.Icc (0 : ℝ) T) t) ∧
  u_tilde 0 = ((massMatrix Vhat W)⁻¹ * Vhatᵀ * W) *ᵥ u₀

/-- Generalized nonorthogonal strong-form MC right-hand side (`\label{sec:generalizations}`):
$-\sum_{d=1}^D \hat{\mat{D}}_{x_d} \bm{f}_d(\bm{u})
- \mat{W}^{-1} \hat{\mat{R}}_\Gamma^T \mat{W}_\Gamma (\bm{f}_n^*(\hat{\mat{R}}_\Gamma \bm{u},
  \bm{g}_\Gamma(t)) - \bm{f}_n(\bm{u}))
+ \hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \bm{s}(\bm{u}, t)$. -/
noncomputable def genMcStrongRhs {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let R_Γ := genMcBoundaryProj Vhat_Γ Vhat W;
  -(∑ d : Fin D, genMcOperator Vhat (Vhat_x d) W *ᵥ f d u) -
    (W⁻¹ * R_Γᵀ * W_Γ) *ᵥ (f_star (R_Γ *ᵥ u) (g_Γ t) - mcNormalFlux R_Γ N_x f u) +
    (Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W) *ᵥ s u t

/-- Generalized nonorthogonal MC IVP solution predicate with projected initial condition
$\bm{u}(0) = \hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \bm{u}_0$
(`\label{sec:generalizations}`). -/
noncomputable def IsGenMCSolution {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u₀ : Fin N → ℝ) (T : ℝ) (u : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt u
      (genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t)
      (Set.Icc (0 : ℝ) T) t) ∧
  u 0 = (Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W) *ᵥ u₀

/-- Generalized nonorthogonal weak-form MC right-hand side:
$\sum_{d=1}^D \mat{W} \hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}_{x_d}^T \mat{W} \bm{f}_d(\bm{u})
- \hat{\mat{R}}_\Gamma^T \mat{W}_\Gamma \bm{f}_n^*(\hat{\mat{R}}_\Gamma \bm{u}, \bm{g}_\Gamma(t))
+ \mat{W} \hat{\mat{V}} \mat{M}^{-1} \hat{\mat{V}}^T \mat{W} \bm{s}(\bm{u}, t)$. -/
noncomputable def genMcWeakRhs {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let R_Γ := genMcBoundaryProj Vhat_Γ Vhat W;
  (∑ d : Fin D, (W * Vhat * (massMatrix Vhat W)⁻¹ * (Vhat_x d)ᵀ * W) *ᵥ f d u) -
    (R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) +
    (W * Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W) *ᵥ s u t

/-- Left-multiplying the generalized strong-form MC residual by an invertible diagonal weight
matrix $\mat{W} = \mathrm{diag}(w)$ ($w_i \neq 0$, allowing negative weights) yields the
weak-form MC residual `\label{eq:mc_weak}`. -/
theorem weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs {D N M NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x d = Vhat * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures Vhat (Vhat_x d) (weightDiag w) Vhat_Γ W_Γ (N_x d))
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) :
    weightDiag w *ᵥ
        genMcStrongRhs Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x f f_star g_Γ s u t =
      genMcWeakRhs Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u t := by
  set W := weightDiag w
  set MatM := massMatrix Vhat W
  set R_Γ := genMcBoundaryProj Vhat_Γ Vhat W
  have hW : Wᵀ = W := Matrix.diagonal_transpose w
  have hMinvT : (MatM⁻¹)ᵀ = MatM⁻¹ := transpose_massMatrix_weightDiag_inv Vhat w
  have hW_det : IsUnit W.det := isUnit_det_weightDiag hw
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
  have h_dir : ∀ d : Fin D,
      -((W * genMcOperator Vhat (Vhat_x d) W) *ᵥ f d u) +
        (R_Γᵀ * W_Γ * (N_x d * R_Γ)) *ᵥ f d u =
      (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) *ᵥ f d u := by
    intro d
    have hE := genMcBoundaryOp_eq_proj_mul hW hM (hsub d) (hcompat d)
    rw [mcBoundaryOp_def, mcStiffness_def] at hE
    have hmat : -(W * genMcOperator Vhat (Vhat_x d) W) + R_Γᵀ * W_Γ * (N_x d * R_Γ) =
        W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W := by
      have hassoc : R_Γᵀ * W_Γ * (N_x d * R_Γ) = R_Γᵀ * W_Γ * N_x d * R_Γ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, ← hE]
      have hQT : (W * genMcOperator Vhat (Vhat_x d) W)ᵀ =
          W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W := by
        simp only [genMcOperator_def, MatM, Matrix.transpose_mul, Matrix.transpose_transpose,
          hW, hMinvT, Matrix.mul_assoc]
      rw [hQT]
      abel
    rw [← Matrix.neg_mulVec, ← Matrix.add_mulVec, hmat]
  simp only [genMcStrongRhs, genMcWeakRhs]
  rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_sum,
    Matrix.mulVec_sub, Matrix.mulVec_sub]
  simp only [Matrix.mulVec_mulVec]
  have hbnd : W * (W⁻¹ * R_Γᵀ * W_Γ) = R_Γᵀ * W_Γ := by
    calc W * (W⁻¹ * R_Γᵀ * W_Γ)
        = (W * W⁻¹) * (R_Γᵀ * W_Γ) := by simp only [Matrix.mul_assoc]
      _ = R_Γᵀ * W_Γ := by rw [hWW, Matrix.one_mul]
  simp only [R_Γ] at hbnd
  rw [hbnd]
  simp only [mcNormalFlux, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  have hsum_dir :
      -(∑ d : Fin D, (W * genMcOperator Vhat (Vhat_x d) W) *ᵥ f d u) +
        ∑ d : Fin D, (R_Γᵀ * W_Γ * (N_x d * R_Γ)) *ᵥ f d u =
      ∑ d : Fin D, (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) *ᵥ f d u := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ h_dir d
  calc -(∑ d : Fin D, (W * genMcOperator Vhat (Vhat_x d) W) *ᵥ f d u) -
        ((R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) -
          ∑ d : Fin D, (R_Γᵀ * W_Γ * (N_x d * R_Γ)) *ᵥ f d u) +
        (W * (Vhat * MatM⁻¹ * Vhatᵀ * W)) *ᵥ s u t
      = (-(∑ d : Fin D, (W * genMcOperator Vhat (Vhat_x d) W) *ᵥ f d u) +
          ∑ d : Fin D, (R_Γᵀ * W_Γ * (N_x d * R_Γ)) *ᵥ f d u) -
        (R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) +
        (W * Vhat * MatM⁻¹ * Vhatᵀ * W) *ᵥ s u t := by
        simp only [Matrix.mul_assoc]
        abel
    _ = (∑ d : Fin D, (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) *ᵥ f d u) -
        (R_Γᵀ * W_Γ) *ᵥ f_star (R_Γ *ᵥ u) (g_Γ t) +
        (W * Vhat * MatM⁻¹ * Vhatᵀ * W) *ᵥ s u t := by rw [hsum_dir]

/-- Orthonormal-basis specialization `\label{eq:mc_weak}`:
$\mat{W} \frac{d\bm{u}}{dt} = \mathrm{mcWeakRhs}(\bm{u}, t)$ whenever $\mat{V}^T \mat{W} \mat{V} =
\mat{I}_{N_P}$ and diagonal weights $w_i \neq 0$ are nonzero. -/
theorem weightDiag_mulVec_mcStrongRhs_eq_mcWeakRhs {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    (f : Fin D → (Fin N → ℝ) → (Fin N → ℝ))
    (f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (g_Γ : ℝ → (Fin M → ℝ))
    (s : (Fin N → ℝ) → ℝ → (Fin N → ℝ))
    (u : Fin N → ℝ) (t : ℝ) :
    weightDiag w *ᵥ mcStrongRhs V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u t =
      mcWeakRhs V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u t := by
  have hM : IsUnit (massMatrix V (weightDiag w)).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  have hgen :=
    weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs hw hM hsub hcompat f f_star g_Γ s u t
  simpa only [mcStrongRhs, genMcStrongRhs, mcWeakRhs, genMcWeakRhs, mcBoundaryProj_def,
    genMcBoundaryProj_def, mcOperator_def, genMcOperator_def, horth, inv_one,
    Matrix.mul_one] using hgen

end SemiDiscretizations

/-! ### 3. Main Equivalence Theorem (`\label{thm:equivalence}` & `\label{sec:generalizations}`) -/

section EquivalenceTheorem

private lemma nonsing_inv_massMatrix_mul {N NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit (massMatrix Vhat W).det) :
    (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat = 1 := by
  calc (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat
      = (massMatrix Vhat W)⁻¹ * (Vhatᵀ * W * Vhat) := by simp only [Matrix.mul_assoc]
    _ = (massMatrix Vhat W)⁻¹ * massMatrix Vhat W := by simp only [massMatrix_def]
    _ = 1 := Matrix.nonsing_inv_mul (massMatrix Vhat W) hM

/-- **Generalized Theorem 3 (`\label{thm:equivalence}` & `\label{sec:generalizations}`)**:
Assume invertible diagonal quadrature weights $w_i \neq 0$ (allowing negative weights), invertible
discrete mass matrix $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$, polynomial derivative
closure $\hat{\mat{V}}_{x_d} = \hat{\mat{V}} \mat{C}_d$, and compatible volume/boundary
quadratures. If the generalized modal DG initial-value problem has a unique solution
$\tilde{\bm{u}}$ on $[0, T]$ (`0 ≤ T`), then every solution $\bm{u}$ of the generalized MC
initial-value problem satisfies $\bm{u}_Z(t) = \bm{0}$ and
$\bm{u}(t) = \hat{\mat{V}} \tilde{\bm{u}}(t)$ for all $t \in [0, T]$. -/
theorem genMc_eq_genDg_of_unique {D N M NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ i : Fin N, w i ≠ 0)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x d = Vhat * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures Vhat (Vhat_x d) (weightDiag w) Vhat_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (_hdg : IsGenModalDGSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u₀ T u_tilde)
    (hdg_uniq : ∀ v : ℝ → Fin NP → ℝ,
      IsGenModalDGSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u₀ T v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t)
    {u : ℝ → Fin N → ℝ}
    (hmc : IsGenMCSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x f f_star g_Γ s u₀ T u) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = Vhat *ᵥ u_tilde t := by
  set W := weightDiag w
  set MatM := massMatrix Vhat W
  obtain ⟨_, Z, L_Z, _, hLZ_V, _, hdecomp⟩ := exists_nullspace_complement_of_isUnit_mass hM
  let u_V : ℝ → Fin NP → ℝ := fun t ↦ (MatM⁻¹ * Vhatᵀ * W) *ᵥ u t
  let u_Z : ℝ → Fin (N - NP) → ℝ := fun t ↦ L_Z *ᵥ u t
  have hu_split : ∀ t : ℝ, u t = Vhat *ᵥ u_V t + Z *ᵥ u_Z t := by
    intro t
    calc u t = 1 *ᵥ u t := (Matrix.one_mulVec (u t)).symm
      _ = (Vhat * MatM⁻¹ * Vhatᵀ * W + Z * L_Z) *ᵥ u t := by rw [hdecomp]
      _ = Vhat *ᵥ u_V t + Z *ᵥ u_Z t := by
          rw [Matrix.add_mulVec]
          simp only [u_V, u_Z, ← Matrix.mulVec_mulVec]
  have hW_det : IsUnit W.det := isUnit_det_weightDiag hw
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hMinvT : (MatM⁻¹)ᵀ = MatM⁻¹ := transpose_massMatrix_weightDiag_inv Vhat w
  have hLZ_W : L_Z * W⁻¹ * W = L_Z := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one]
  have hLZ_weak : ∀ y : Fin N → ℝ, ∀ t : ℝ,
      (L_Z * W⁻¹) *ᵥ genMcWeakRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s y t = 0 := by
    intro y t
    have hLZ_WV : (L_Z * W⁻¹) * (W * Vhat) = 0 := by
      calc (L_Z * W⁻¹) * (W * Vhat)
          = (L_Z * W⁻¹ * W) * Vhat := by simp only [Matrix.mul_assoc]
        _ = L_Z * Vhat := by rw [hLZ_W]
        _ = 0 := hLZ_V
    have hLZ_R : (L_Z * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ = 0 := by
      calc (L_Z * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ
          = ((L_Z * W⁻¹) * (W * Vhat)) * MatM⁻¹ * Vhat_Γᵀ := by
            simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul,
              Matrix.transpose_transpose, hWT, hMinvT, Matrix.mul_assoc]
        _ = 0 := by rw [hLZ_WV, Matrix.zero_mul, Matrix.zero_mul]
    simp only [genMcWeakRhs]
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum]
    have hsum0 : ∑ d : Fin D,
        (L_Z * W⁻¹) *ᵥ ((W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) *ᵥ f d y) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hterm : (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) = 0 := by
        calc (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W)
            = ((L_Z * W⁻¹) * (W * Vhat)) * MatM⁻¹ * (Vhat_x d)ᵀ * W := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hLZ_WV, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      simp only [Matrix.mulVec_mulVec, hterm, Matrix.zero_mulVec]
    have hsrc0 : (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * Vhatᵀ * W) = 0 := by
      calc (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * Vhatᵀ * W)
          = ((L_Z * W⁻¹) * (W * Vhat)) * MatM⁻¹ * Vhatᵀ * W := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hLZ_WV, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hbdry0 : (L_Z * W⁻¹) *ᵥ (((genMcBoundaryProj Vhat_Γ Vhat W)ᵀ * W_Γ) *ᵥ
        f_star (genMcBoundaryProj Vhat_Γ Vhat W *ᵥ y) (g_Γ t)) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLZ_R, Matrix.zero_mul, Matrix.zero_mulVec]
    have hsrc0' : (L_Z * W⁻¹) *ᵥ ((W * Vhat * MatM⁻¹ * Vhatᵀ * W) *ᵥ s y t) = 0 := by
      rw [Matrix.mulVec_mulVec, hsrc0, Matrix.zero_mulVec]
    rw [hsum0, hbdry0, hsrc0', sub_zero, add_zero]
  have huZ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u_Z 0 (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    have hd := hasDerivWithinAt_mulVec L_Z (hmc.1 t ht)
    have hrhs0 : L_Z *ᵥ genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t = 0 := by
      calc L_Z *ᵥ genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t
          = (L_Z * W⁻¹) *ᵥ (W *ᵥ
              genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t) := by
            rw [Matrix.mulVec_mulVec, hLZ_W]
        _ = (L_Z * W⁻¹) *ᵥ genMcWeakRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u t) t := by
            rw [weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs hw hM hsub hcompat]
        _ = 0 := hLZ_weak (u t) t
    simpa only [u_Z, hrhs0] using hd
  have huZ_zero_init : u_Z 0 = 0 := by
    simp only [u_Z, hmc.2, Matrix.mulVec_mulVec]
    have hzero : L_Z * (Vhat * MatM⁻¹ * Vhatᵀ * W) = 0 := by
      calc L_Z * (Vhat * MatM⁻¹ * Vhatᵀ * W)
          = (L_Z * Vhat) * MatM⁻¹ * Vhatᵀ * W := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hLZ_V, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hzero, Matrix.zero_mulVec]
  have huZ_eq_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, u_Z t = 0 := by
    intro t ht
    have hnorm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
      (fun τ hτ ↦ (huZ_deriv τ hτ).hasFDerivWithinAt)
      (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    rw [hnorm, huZ_zero_init]
  have hu_eq_V : ∀ t ∈ Set.Icc (0 : ℝ) T, u t = Vhat *ᵥ u_V t := by
    intro t ht
    rw [hu_split t, huZ_eq_zero t ht, Matrix.mulVec_zero, add_zero]
  have huV_dg : IsGenModalDGSolution Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s u₀ T u_V := by
    refine ⟨?_, ?_⟩
    · intro t ht
      have hd := hasDerivWithinAt_mulVec (MatM⁻¹ * Vhatᵀ * W) (hmc.1 t ht)
      have hMinv_W : (MatM⁻¹ * Vhatᵀ * W) * W⁻¹ * W = MatM⁻¹ * Vhatᵀ * W := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one]
      have hproj_id : MatM⁻¹ * Vhatᵀ * W * Vhat = 1 := nonsing_inv_massMatrix_mul hM
      have hpref : (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat) = 1 := by
        calc (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat)
            = (MatM⁻¹ * Vhatᵀ * W * W⁻¹ * W) * Vhat := by simp only [Matrix.mul_assoc]
          _ = MatM⁻¹ * Vhatᵀ * W * Vhat := by rw [hMinv_W]
          _ = 1 := hproj_id
      have hR_pref : (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ =
          MatM⁻¹ * Vhat_Γᵀ := by
        calc (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ
            = ((MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat)) * (MatM⁻¹ * Vhat_Γᵀ) := by
              simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul,
                Matrix.transpose_transpose, hWT, hMinvT, Matrix.mul_assoc]
          _ = (1 : Matrix (Fin NP) (Fin NP) ℝ) * (MatM⁻¹ * Vhat_Γᵀ) := by rw [hpref]
          _ = MatM⁻¹ * Vhat_Γᵀ := Matrix.one_mul (MatM⁻¹ * Vhat_Γᵀ)
      have hvol_pref : ∀ d : Fin D,
          (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) =
            MatM⁻¹ * ((Vhat_x d)ᵀ * W) := by
        intro d
        calc (MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W)
            = ((MatM⁻¹ * Vhatᵀ * W * W⁻¹) * (W * Vhat)) * (MatM⁻¹ * ((Vhat_x d)ᵀ * W)) := by
              simp only [Matrix.mul_assoc]
          _ = (1 : Matrix (Fin NP) (Fin NP) ℝ) * (MatM⁻¹ * ((Vhat_x d)ᵀ * W)) := by rw [hpref]
          _ = MatM⁻¹ * ((Vhat_x d)ᵀ * W) := Matrix.one_mul (MatM⁻¹ * ((Vhat_x d)ᵀ * W))
      have hR_u : genMcBoundaryProj Vhat_Γ Vhat W *ᵥ u t = Vhat_Γ *ᵥ u_V t := by
        rw [hu_eq_V t ht, genMcBoundaryProj_def, Matrix.mulVec_mulVec]
        have hmat : Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat = Vhat_Γ := by
          calc Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat
              = Vhat_Γ * (MatM⁻¹ * Vhatᵀ * W * Vhat) := by simp only [MatM, Matrix.mul_assoc]
            _ = Vhat_Γ * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [hproj_id]
            _ = Vhat_Γ := Matrix.mul_one Vhat_Γ
        rw [hmat]
      have hrhs_eq :
          (MatM⁻¹ * Vhatᵀ * W) *ᵥ
            genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t =
          genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_V t) t := by
        calc (MatM⁻¹ * Vhatᵀ * W) *ᵥ
              genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t
            = (MatM⁻¹ * Vhatᵀ * W * W⁻¹) *ᵥ (W *ᵥ
                genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (u t) t) := by
              rw [Matrix.mulVec_mulVec, hMinv_W]
          _ = (MatM⁻¹ * Vhatᵀ * W * W⁻¹) *ᵥ
                genMcWeakRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u t) t := by
              rw [weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs hw hM hsub hcompat]
          _ = genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_V t) t := by
              simp only [genMcWeakRhs, genModalDGRhs, modalDGRhs]
              rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
                Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
                Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
              simp only [← Matrix.mul_assoc]
              rw [hR_pref, hMinv_W, hproj_id, Matrix.one_mul, hR_u]
              have hsum_eq :
                  ∑ d : Fin D, ((MatM⁻¹ * Vhatᵀ * W * W⁻¹) *
                    (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W)) *ᵥ f d (u t) =
                  ∑ d : Fin D, (MatM⁻¹ * ((Vhat_x d)ᵀ * W)) *ᵥ f d (u t) := by
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                rw [hvol_pref d]
              have hu_proj : (Vhat * MatM⁻¹ * Vhatᵀ * W) *ᵥ u t = Vhat *ᵥ u_V t := by
                rw [hu_eq_V t ht, Matrix.mulVec_mulVec]
                have hproj2 : Vhat * MatM⁻¹ * Vhatᵀ * W * Vhat = Vhat := by
                  calc Vhat * MatM⁻¹ * Vhatᵀ * W * Vhat
                      = Vhat * (MatM⁻¹ * Vhatᵀ * W * Vhat) := by simp only [Matrix.mul_assoc]
                    _ = Vhat * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [hproj_id]
                    _ = Vhat := Matrix.mul_one Vhat
                rw [hproj2]
              simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hsum_eq hu_proj ⊢
              rw [hsum_eq, hu_proj, hu_eq_V t ht]
      simpa only [u_V, hrhs_eq] using hd
    · simp only [u_V, hmc.2, Matrix.mulVec_mulVec]
      have hidem : (MatM⁻¹ * Vhatᵀ * W) * (Vhat * MatM⁻¹ * Vhatᵀ * W) = MatM⁻¹ * Vhatᵀ * W := by
        calc (MatM⁻¹ * Vhatᵀ * W) * (Vhat * MatM⁻¹ * Vhatᵀ * W)
            = (MatM⁻¹ * (Vhatᵀ * W * Vhat)) * MatM⁻¹ * Vhatᵀ * W := by simp only [Matrix.mul_assoc]
          _ = (MatM⁻¹ * MatM) * MatM⁻¹ * Vhatᵀ * W := by simp only [MatM, massMatrix_def]
          _ = 1 * MatM⁻¹ * Vhatᵀ * W := by rw [Matrix.nonsing_inv_mul MatM hM]
          _ = MatM⁻¹ * Vhatᵀ * W := by rw [Matrix.one_mul]
      rw [hidem]
  intro t ht
  rw [hu_eq_V t ht, hdg_uniq u_V huV_dg t ht]

/-- **Converse lifting of generalized modal DG solutions (`\label{thm:equivalence}` &
`\label{sec:generalizations}`)**: Any solution $\tilde{\bm{u}}$ of the generalized modal DG
initial-value problem lifts via $\bm{u}(t) = \hat{\mat{V}} \tilde{\bm{u}}(t)$ to a solution of
the generalized MC initial-value problem. -/
theorem genDg_lifted_isGenMCSolution {D N M NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x d = Vhat * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures Vhat (Vhat_x d) (weightDiag w) Vhat_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (hdg : IsGenModalDGSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u₀ T u_tilde) :
    IsGenMCSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x f f_star g_Γ s u₀ T
      (fun t ↦ Vhat *ᵥ u_tilde t) := by
  set W := weightDiag w
  set MatM := massMatrix Vhat W
  have hW_det : IsUnit W.det := isUnit_det_weightDiag hw
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hMinvT : (MatM⁻¹)ᵀ = MatM⁻¹ := transpose_massMatrix_weightDiag_inv Vhat w
  have hproj_id : MatM⁻¹ * Vhatᵀ * W * Vhat = 1 := nonsing_inv_massMatrix_mul hM
  refine ⟨?_, ?_⟩
  · intro t ht
    have hd := hasDerivWithinAt_mulVec Vhat (hdg.1 t ht)
    have hrhs_eq :
        Vhat *ᵥ genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t =
          genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (Vhat *ᵥ u_tilde t) t := by
      have hw_eq :
          W *ᵥ (Vhat *ᵥ genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t) =
            W *ᵥ genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s
              (Vhat *ᵥ u_tilde t) t := by
        rw [weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs hw hM hsub hcompat]
        have hR_u :
            genMcBoundaryProj Vhat_Γ Vhat W *ᵥ (Vhat *ᵥ u_tilde t) = Vhat_Γ *ᵥ u_tilde t := by
          rw [genMcBoundaryProj_def, Matrix.mulVec_mulVec]
          have hmat : Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat = Vhat_Γ := by
            calc Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat
                = Vhat_Γ * (MatM⁻¹ * Vhatᵀ * W * Vhat) := by simp only [MatM, Matrix.mul_assoc]
              _ = Vhat_Γ * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [hproj_id]
              _ = Vhat_Γ := Matrix.mul_one _
          rw [hmat]
        have hRT : (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ = W * Vhat * MatM⁻¹ * Vhat_Γᵀ := by
          simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul,
            Matrix.transpose_transpose, hWT, hMinvT, Matrix.mul_assoc]
        simp only [genModalDGRhs, genMcWeakRhs, modalDGRhs, W]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
          Matrix.mulVec_sum, hR_u, hRT]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, W, MatM]
      calc Vhat *ᵥ genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t
          = (W⁻¹ * W) *ᵥ
              (Vhat *ᵥ genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t) := by
            rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mulVec]
        _ = W⁻¹ *ᵥ (W *ᵥ
              (Vhat *ᵥ genModalDGRhs Vhat Vhat_x W Vhat_Γ W_Γ f f_star g_Γ s (u_tilde t) t)) := by
            rw [← Matrix.mulVec_mulVec]
        _ = W⁻¹ *ᵥ (W *ᵥ genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s
              (Vhat *ᵥ u_tilde t) t) := by
            rw [hw_eq]
        _ = (W⁻¹ * W) *ᵥ
              genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (Vhat *ᵥ u_tilde t) t := by
            rw [Matrix.mulVec_mulVec]
        _ = genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x f f_star g_Γ s (Vhat *ᵥ u_tilde t) t := by
            rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mulVec]
    simpa only [hrhs_eq] using hd
  · simp only [hdg.2, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Existence and uniqueness equivalence for generalized MC and modal DG**:
If the generalized modal DG IVP has a unique solution $\tilde{\bm{u}}$ on $[0, T]$, then
$\bm{u}(t) = \hat{\mat{V}} \tilde{\bm{u}}(t)$ is the unique solution of the generalized MC IVP
on $[0, T]$. -/
theorem existsUnique_genMcSolution_of_existsUnique_genDg {D N M NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ i : Fin N, w i ≠ 0)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x d = Vhat * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures Vhat (Vhat_x d) (weightDiag w) Vhat_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (hdg : IsGenModalDGSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u₀ T u_tilde)
    (hdg_uniq : ∀ v : ℝ → Fin NP → ℝ,
      IsGenModalDGSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ f f_star g_Γ s u₀ T v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t) :
    IsGenMCSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x f f_star g_Γ s u₀ T
        (fun t ↦ Vhat *ᵥ u_tilde t) ∧
      ∀ u : ℝ → Fin N → ℝ,
        IsGenMCSolution Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x f f_star g_Γ s u₀ T u →
          ∀ t ∈ Set.Icc (0 : ℝ) T, u t = Vhat *ᵥ u_tilde t :=
  ⟨genDg_lifted_isGenMCSolution hw hM hsub hcompat hdg,
   fun _ hu ↦ genMc_eq_genDg_of_unique hT hw hM hsub hcompat hdg hdg_uniq hu⟩

/-- **Theorem 3 (`\label{thm:equivalence}`)**: Let $\{X_\Omega, W_\Omega\}$ and
$\{X_\Gamma, W_\Gamma\}$ be positive-interior degree-$2P$ exact compatible quadratures (`w i > 0`),
let $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$, and assume the modal DG IVP
`\label{eq:dg}`–`\label{eq:dg_ic}` has a unique solution $\tilde{\bm{u}}$ on $[0, T]$. Then
every solution $\bm{u}$ of the MC IVP `\label{eq:mc}`–`\label{eq:mc_ic}` satisfies
$\bm{u}(t) = \mat{V} \tilde{\bm{u}}(t)$ for all $t \in [0, T]$. -/
theorem mc_eq_dg_of_unique {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (hdg : IsModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T u_tilde)
    (hdg_uniq : ∀ v : ℝ → Fin NP → ℝ,
      IsModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t)
    {u : ℝ → Fin N → ℝ}
    (hmc : IsMCSolution V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u₀ T u) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = V *ᵥ u_tilde t := by
  have hw0 : ∀ i : Fin N, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hM : IsUnit (massMatrix V (weightDiag w)).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  have hdg' : IsGenModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T u_tilde := by
    simpa only [IsGenModalDGSolution, IsModalDGSolution, genModalDGRhs, horth, inv_one,
      Matrix.one_mulVec, Matrix.one_mul] using hdg
  have hdg_uniq' : ∀ v : ℝ → Fin NP → ℝ,
      IsGenModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t := by
    intro v hv
    apply hdg_uniq v
    simpa only [IsGenModalDGSolution, IsModalDGSolution, genModalDGRhs, horth, inv_one,
      Matrix.one_mulVec, Matrix.one_mul] using hv
  have hmc' : IsGenMCSolution V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u₀ T u := by
    simpa only [IsGenMCSolution, IsMCSolution, genMcStrongRhs, mcStrongRhs, genMcBoundaryProj_def,
      mcBoundaryProj_def, genMcOperator_def, mcOperator_def, horth, inv_one,
      Matrix.mul_one] using hmc
  exact genMc_eq_genDg_of_unique hT hw0 hM hsub hcompat hdg' hdg_uniq' hmc'

/-- **Converse lifting for Theorem 3 (`\label{thm:equivalence}`)**: Any modal DG solution
$\tilde{\bm{u}}$ lifts via $\bm{u}(t) = \mat{V} \tilde{\bm{u}}(t)$ to a modal-collocation
solution. -/
theorem dg_lifted_isMCSolution {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (hdg : IsModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T u_tilde) :
    IsMCSolution V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u₀ T
      (fun t ↦ V *ᵥ u_tilde t) := by
  have hw0 : ∀ i : Fin N, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hM : IsUnit (massMatrix V (weightDiag w)).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  have hdg' : IsGenModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T u_tilde := by
    simpa only [IsGenModalDGSolution, IsModalDGSolution, genModalDGRhs, horth, inv_one,
      Matrix.one_mulVec, Matrix.one_mul] using hdg
  have hmc' := genDg_lifted_isGenMCSolution hw0 hM hsub hcompat hdg'
  simpa only [IsGenMCSolution, IsMCSolution, genMcStrongRhs, mcStrongRhs, genMcBoundaryProj_def,
    mcBoundaryProj_def, genMcOperator_def, mcOperator_def, horth, inv_one,
    Matrix.mul_one] using hmc'

/-- **Existence and uniqueness equivalence for Theorem 3 (`\label{thm:equivalence}`)**:
If the modal DG IVP has a unique solution $\tilde{\bm{u}}$ on $[0, T]$, then
$\bm{u}(t) = \mat{V} \tilde{\bm{u}}(t)$ is the unique solution of the MC IVP on $[0, T]$. -/
theorem existsUnique_mcSolution_of_existsUnique_dg {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    {f : Fin D → (Fin N → ℝ) → (Fin N → ℝ)}
    {f_star : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)}
    {g_Γ : ℝ → (Fin M → ℝ)}
    {s : (Fin N → ℝ) → ℝ → (Fin N → ℝ)}
    {u₀ : Fin N → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    {u_tilde : ℝ → Fin NP → ℝ}
    (hdg : IsModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T u_tilde)
    (hdg_uniq : ∀ v : ℝ → Fin NP → ℝ,
      IsModalDGSolution V V_x (weightDiag w) V_Γ W_Γ f f_star g_Γ s u₀ T v →
        ∀ t ∈ Set.Icc (0 : ℝ) T, v t = u_tilde t) :
    IsMCSolution V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u₀ T
        (fun t ↦ V *ᵥ u_tilde t) ∧
      ∀ u : ℝ → Fin N → ℝ,
        IsMCSolution V V_x (weightDiag w) V_Γ W_Γ N_x f f_star g_Γ s u₀ T u →
          ∀ t ∈ Set.Icc (0 : ℝ) T, u t = V *ᵥ u_tilde t :=
  ⟨dg_lifted_isMCSolution hw horth hsub hcompat hdg,
   fun _ hu ↦ mc_eq_dg_of_unique hT hw horth hsub hcompat hdg hdg_uniq hu⟩

end EquivalenceTheorem

/-! ### 4. Spectral Partitioning of Linear MC Operators (`\label{cor:spectrum}`) -/

section SpectralPartitioning

/-- Linear modal DG system matrix $\tilde{\mat{A}}$ (`\label{eq:dg_linear}`) for a linear
conservation law $\bm{f}_d(\bm{u}) = \mat{C}_d \bm{u}$ with homogeneous linear numerical boundary
flux $\bm{f}_n^*(\bm{u}_-, \bm{0}) = \mat{F}_n^* \bm{u}_-$ and zero volumetric source. -/
noncomputable def genLinearDgMatrix {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin NP) (Fin NP) ℝ :=
  (massMatrix Vhat W)⁻¹ *
    ((∑ d : Fin D, (Vhat_x d)ᵀ * W * C_flux d * Vhat) - Vhat_Γᵀ * W_Γ * F_star * Vhat_Γ)

/-- Linear MC system matrix $\mat{A}$ (`\label{eq:mc_linear}`) for a linear conservation law
$\bm{f}_d(\bm{u}) = \mat{C}_d \bm{u}$ with homogeneous linear numerical boundary flux
$\bm{f}_n^*(\bm{u}_-, \bm{0}) = \mat{F}_n^* \bm{u}_-$. -/
noncomputable def genLinearMcMatrix {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let R_Γ := genMcBoundaryProj Vhat_Γ Vhat W;
  -(∑ d : Fin D, genMcOperator Vhat (Vhat_x d) W * C_flux d) -
    W⁻¹ * R_Γᵀ * W_Γ * (F_star * R_Γ - ∑ d : Fin D, N_x d * R_Γ * C_flux d)

@[simp] theorem genLinearMcMatrix_def {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) :
    genLinearMcMatrix Vhat Vhat_x W Vhat_Γ W_Γ N_x C_flux F_star =
      let R_Γ := genMcBoundaryProj Vhat_Γ Vhat W;
      -(∑ d : Fin D, genMcOperator Vhat (Vhat_x d) W * C_flux d) -
        W⁻¹ * R_Γᵀ * W_Γ * (F_star * R_Γ - ∑ d : Fin D, N_x d * R_Γ * C_flux d) := rfl

/-- Evaluation of `genLinearMcMatrix` on $\bm{u}$ equals `genMcStrongRhs` for linear fluxes. -/
theorem genLinearMcMatrix_mulVec_eq_genMcStrongRhs {D N M NP : ℕ}
    (Vhat : Matrix (Fin N) (Fin NP) ℝ) (Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ)
    (Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ) (W_Γ : Matrix (Fin M) (Fin M) ℝ)
    (N_x : Fin D → Matrix (Fin M) (Fin M) ℝ)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ)
    (u : Fin N → ℝ) (t : ℝ) :
    genLinearMcMatrix Vhat Vhat_x W Vhat_Γ W_Γ N_x C_flux F_star *ᵥ u =
      genMcStrongRhs Vhat Vhat_x W Vhat_Γ W_Γ N_x
        (fun d y ↦ C_flux d *ᵥ y) (fun y_ _ ↦ F_star *ᵥ y_) (fun _ ↦ 0) (fun _ _ ↦ 0) u t := by
  simp only [genLinearMcMatrix, genMcStrongRhs, mcNormalFlux]
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.sum_mulVec, Matrix.mul_sub, Matrix.mul_sum,
    Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sum,
    Matrix.mulVec_zero, add_zero]
  simp only [Matrix.mulVec_mulVec]

/-- Intertwining and nullspace annihilation for `genLinearMcMatrix` and `genLinearDgMatrix`:
$\mat{A} \hat{\mat{V}} = \hat{\mat{V}} \tilde{\mat{A}}$ and $\mat{L}_Z \mat{A} = \mat{0}$. -/
theorem genLinearMcMatrix_intertwines {D N M NP : ℕ}
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {Vhat_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {Vhat_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, w i ≠ 0)
    (hM : IsUnit (massMatrix Vhat (weightDiag w)).det)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, Vhat_x d = Vhat * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures Vhat (Vhat_x d) (weightDiag w) Vhat_Γ W_Γ (N_x d))
    {L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ} (hLZ_V : L_Z * Vhat = 0)
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) :
    genLinearMcMatrix Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x C_flux F_star * Vhat =
        Vhat * genLinearDgMatrix Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ C_flux F_star ∧
      L_Z * genLinearMcMatrix Vhat Vhat_x (weightDiag w) Vhat_Γ W_Γ N_x C_flux F_star = 0 := by
  set W := weightDiag w
  set MatM := massMatrix Vhat W
  set A := genLinearMcMatrix Vhat Vhat_x W Vhat_Γ W_Γ N_x C_flux F_star
  set A_tilde := genLinearDgMatrix Vhat Vhat_x W Vhat_Γ W_Γ C_flux F_star
  have hW_det : IsUnit W.det := isUnit_det_weightDiag hw
  have hWT : Wᵀ = W := Matrix.diagonal_transpose w
  have hMinvT : (MatM⁻¹)ᵀ = MatM⁻¹ := transpose_massMatrix_weightDiag_inv Vhat w
  have hproj_id : MatM⁻¹ * Vhatᵀ * W * Vhat = 1 := nonsing_inv_massMatrix_mul hM
  have hWA : ∀ u : Fin N → ℝ,
      W *ᵥ (A *ᵥ u) = genMcWeakRhs Vhat Vhat_x W Vhat_Γ W_Γ
        (fun d y ↦ C_flux d *ᵥ y) (fun y_ _ ↦ F_star *ᵥ y_) (fun _ ↦ 0) (fun _ _ ↦ 0) u 0 := by
    intro u
    rw [genLinearMcMatrix_mulVec_eq_genMcStrongRhs,
      weightDiag_mulVec_genMcStrongRhs_eq_genMcWeakRhs hw hM hsub hcompat]
  refine ⟨?_, ?_⟩
  · ext i j
    have hvec : A *ᵥ (Vhat *ᵥ Pi.single j 1) = Vhat *ᵥ (A_tilde *ᵥ Pi.single j 1) := by
      have hw_col :
          W *ᵥ (A *ᵥ (Vhat *ᵥ Pi.single j 1)) = W *ᵥ (Vhat *ᵥ (A_tilde *ᵥ Pi.single j 1)) := by
        rw [hWA]
        have hR_u : genMcBoundaryProj Vhat_Γ Vhat W *ᵥ (Vhat *ᵥ Pi.single j 1) =
            Vhat_Γ *ᵥ Pi.single j 1 := by
          rw [genMcBoundaryProj_def, Matrix.mulVec_mulVec]
          have hmat : Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat = Vhat_Γ := by
            calc Vhat_Γ * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W * Vhat
                = Vhat_Γ * (MatM⁻¹ * Vhatᵀ * W * Vhat) := by simp only [MatM, Matrix.mul_assoc]
              _ = Vhat_Γ * (1 : Matrix (Fin NP) (Fin NP) ℝ) := by rw [hproj_id]
              _ = Vhat_Γ := Matrix.mul_one Vhat_Γ
          rw [hmat]
        have hRT : (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ = W * Vhat * MatM⁻¹ * Vhat_Γᵀ := by
          simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul,
            Matrix.transpose_transpose, hWT, hMinvT, Matrix.mul_assoc]
        simp only [genMcWeakRhs, A_tilde, genLinearDgMatrix, W]
        rw [Matrix.mulVec_zero, add_zero, hR_u, hRT, Matrix.mul_sub, Matrix.mul_sum,
          Matrix.sub_mulVec, Matrix.sum_mulVec]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          W, MatM]
      calc A *ᵥ (Vhat *ᵥ Pi.single j 1)
          = (W⁻¹ * W) *ᵥ (A *ᵥ (Vhat *ᵥ Pi.single j 1)) := by
            rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mulVec]
        _ = W⁻¹ *ᵥ (W *ᵥ (A *ᵥ (Vhat *ᵥ Pi.single j 1))) := by rw [← Matrix.mulVec_mulVec]
        _ = W⁻¹ *ᵥ (W *ᵥ (Vhat *ᵥ (A_tilde *ᵥ Pi.single j 1))) := by rw [hw_col]
        _ = (W⁻¹ * W) *ᵥ (Vhat *ᵥ (A_tilde *ᵥ Pi.single j 1)) := by rw [Matrix.mulVec_mulVec]
        _ = Vhat *ᵥ (A_tilde *ᵥ Pi.single j 1) := by
            rw [Matrix.nonsing_inv_mul W hW_det, Matrix.one_mulVec]
    have hmul : (A * Vhat) *ᵥ Pi.single j 1 = (Vhat * A_tilde) *ᵥ Pi.single j 1 := by
      simpa only [Matrix.mulVec_mulVec] using hvec
    have hi := congrFun hmul i
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hi
  · ext k j
    have hvec : (L_Z * A) *ᵥ Pi.single j 1 = 0 := by
      have hLZ_W : L_Z * W⁻¹ * W = L_Z := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hW_det, Matrix.mul_one]
      have hLZ_WV : (L_Z * W⁻¹) * (W * Vhat) = 0 := by
        calc (L_Z * W⁻¹) * (W * Vhat)
            = (L_Z * W⁻¹ * W) * Vhat := by simp only [Matrix.mul_assoc]
          _ = L_Z * Vhat := by rw [hLZ_W]
          _ = 0 := hLZ_V
      have hLZ_R : (L_Z * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ = 0 := by
        calc (L_Z * W⁻¹) * (genMcBoundaryProj Vhat_Γ Vhat W)ᵀ
            = ((L_Z * W⁻¹) * (W * Vhat)) * MatM⁻¹ * Vhat_Γᵀ := by
              simp only [genMcBoundaryProj_def, MatM, Matrix.transpose_mul,
                Matrix.transpose_transpose, hWT, hMinvT, Matrix.mul_assoc]
          _ = 0 := by rw [hLZ_WV, Matrix.zero_mul, Matrix.zero_mul]
      calc (L_Z * A) *ᵥ Pi.single j 1
          = L_Z *ᵥ (A *ᵥ Pi.single j 1) := by simp only [Matrix.mulVec_mulVec]
        _ = (L_Z * W⁻¹ * W) *ᵥ (A *ᵥ Pi.single j 1) := by rw [hLZ_W]
        _ = (L_Z * W⁻¹) *ᵥ (W *ᵥ (A *ᵥ Pi.single j 1)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (L_Z * W⁻¹) *ᵥ genMcWeakRhs Vhat Vhat_x W Vhat_Γ W_Γ
              (fun d y ↦ C_flux d *ᵥ y) (fun y_ _ ↦ F_star *ᵥ y_) (fun _ ↦ 0)
              (fun _ _ ↦ 0) (Pi.single j 1) 0 := by rw [hWA]
        _ = 0 := by
            simp only [genMcWeakRhs]
            rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_sub, Matrix.mulVec_sum]
            have hbdry0 : (L_Z * W⁻¹) *ᵥ (((genMcBoundaryProj Vhat_Γ Vhat W)ᵀ * W_Γ) *ᵥ
                F_star *ᵥ genMcBoundaryProj Vhat_Γ Vhat W *ᵥ Pi.single j 1) = 0 := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hLZ_R, Matrix.zero_mul,
                Matrix.zero_mulVec]
            rw [hbdry0, sub_zero]
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            have hterm : (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W) = 0 := by
              calc (L_Z * W⁻¹) * (W * Vhat * MatM⁻¹ * (Vhat_x d)ᵀ * W)
                  = ((L_Z * W⁻¹) * (W * Vhat)) * MatM⁻¹ * (Vhat_x d)ᵀ * W := by
                    simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hLZ_WV, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
            simp only [MatM, ← Matrix.mul_assoc] at hterm
            simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hterm, Matrix.zero_mul,
              Matrix.zero_mulVec]
    have hk := congrFun hvec k
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply, Pi.zero_apply] using hk

/-- **Generalized Corollary 1 (`\label{cor:spectrum}`, `\label{eq:B}`)**:
Whenever $\mat{M} = \hat{\mat{V}}^T \mat{W} \hat{\mat{V}}$ is invertible (`NP ≤ N`),
$\mat{A} \hat{\mat{V}} = \hat{\mat{V}} \tilde{\mat{A}}$, and $\mat{L}_Z \mat{A} = \mat{0}$ on
the nullspace complement (`\label{eq:B}`), the similarity transform
$\mat{B} = \begin{bmatrix} \mat{M}^{-1}\hat{\mat{V}}^T\mat{W} \\ \mat{L}_Z \end{bmatrix} \mat{A}
\begin{bmatrix} \hat{\mat{V}} & \mat{Z} \end{bmatrix}$ is block upper-triangular with diagonal
blocks $\tilde{\mat{A}}$ and $\mat{0}_{(N-N_P)\times(N-N_P)}$, so
$\chi_{\mat{A}}(X) = \chi_{\tilde{\mat{A}}}(X) \cdot X^{N - N_P}$. -/
theorem genMc_linear_charpoly_eq {N NP : ℕ} (hNP : NP ≤ N)
    {Vhat : Matrix (Fin N) (Fin NP) ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit (massMatrix Vhat W).det)
    {A : Matrix (Fin N) (Fin N) ℝ} {A_tilde : Matrix (Fin NP) (Fin NP) ℝ}
    (hintertwine : A * Vhat = Vhat * A_tilde)
    {Z : Matrix (Fin N) (Fin (N - NP)) ℝ}
    {L_Z : Matrix (Fin (N - NP)) (Fin N) ℝ}
    (hVZ : Vhatᵀ * W * Z = 0)
    (hdecomp : Vhat * (massMatrix Vhat W)⁻¹ * Vhatᵀ * W + Z * L_Z = 1)
    (hLZ_A : L_Z * A = 0) :
    A.charpoly = A_tilde.charpoly * Polynomial.X ^ (N - NP) := by
  set MatM := massMatrix Vhat W
  let L_V : Matrix (Fin NP) (Fin N) ℝ := MatM⁻¹ * Vhatᵀ * W
  have hLV_V : L_V * Vhat = 1 := by
    calc L_V * Vhat = MatM⁻¹ * (Vhatᵀ * W * Vhat) := by simp only [L_V, Matrix.mul_assoc]
      _ = MatM⁻¹ * MatM := by simp only [MatM, massMatrix_def]
      _ = 1 := Matrix.nonsing_inv_mul MatM hM
  have hLV_Z : L_V * Z = 0 := by
    simp only [L_V, Matrix.mul_assoc, hVZ, Matrix.mul_zero]
  let P_cols : Matrix (Fin N) (Fin NP ⊕ Fin (N - NP)) ℝ :=
    Matrix.of fun i s ↦ Sum.elim (Vhat i) (Z i) s
  let P_inv : Matrix (Fin NP ⊕ Fin (N - NP)) (Fin N) ℝ :=
    Matrix.of fun s j ↦ Sum.elim (fun k ↦ L_V k j) (fun l ↦ L_Z l j) s
  have hP_right : P_cols * P_inv = 1 := by
    have hd : Vhat * L_V + Z * L_Z = 1 := by
      simpa only [L_V, MatM, Matrix.mul_assoc] using hdecomp
    ext i j
    have h := congrFun (congrFun hd i) j
    simpa [P_cols, P_inv, Matrix.mul_apply, Fintype.sum_sum_type] using h
  have hB : P_inv * A * P_cols =
      Matrix.fromBlocks A_tilde (L_V * A * Z)
        (0 : Matrix (Fin (N - NP)) (Fin NP) ℝ) (0 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ) := by
    have h11 : L_V * A * Vhat = A_tilde := by
      calc L_V * A * Vhat = L_V * (A * Vhat) := by simp only [Matrix.mul_assoc]
        _ = (L_V * Vhat) * A_tilde := by rw [hintertwine]; simp only [Matrix.mul_assoc]
        _ = A_tilde := by rw [hLV_V, Matrix.one_mul]
    have h21 : L_Z * A * Vhat = 0 := by rw [hLZ_A, Matrix.zero_mul]
    have h22 : L_Z * A * Z = 0 := by rw [hLZ_A, Matrix.zero_mul]
    ext (k | l) (k' | l')
    · have h := congrFun (congrFun h11 k) k'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
    · simp only [P_inv, P_cols, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, mul_assoc]
    · have h := congrFun (congrFun h21 l) k'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
    · have h := congrFun (congrFun h22 l) l'
      simpa [P_inv, P_cols, Matrix.fromBlocks, Matrix.mul_apply] using h
  have hcomm : (A * P_cols * P_inv).charpoly = (P_inv * (A * P_cols)).charpoly := by
    have hc := Matrix.charpoly_mul_comm' (A * P_cols) P_inv
    have hcard : Fintype.card (Fin NP ⊕ Fin (N - NP)) = Fintype.card (Fin N) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hcard] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hc
  calc A.charpoly
      = (A * (1 : Matrix (Fin N) (Fin N) ℝ)).charpoly := by rw [Matrix.mul_one]
    _ = (A * P_cols * P_inv).charpoly := by rw [← hP_right, Matrix.mul_assoc]
    _ = (P_inv * (A * P_cols)).charpoly := hcomm
    _ = (P_inv * A * P_cols).charpoly := by simp only [Matrix.mul_assoc]
    _ = (Matrix.fromBlocks A_tilde (L_V * A * Z)
          (0 : Matrix (Fin (N - NP)) (Fin NP) ℝ)
          (0 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ)).charpoly := by rw [hB]
    _ = A_tilde.charpoly * (0 : Matrix (Fin (N - NP)) (Fin (N - NP)) ℝ).charpoly :=
          Matrix.charpoly_fromBlocks_zero₂₁ A_tilde (L_V * A * Z) 0
    _ = A_tilde.charpoly * Polynomial.X ^ (N - NP) := by
          rw [Matrix.charpoly_zero, Fintype.card_fin]

/-- **Corollary 1 (`\label{cor:spectrum}`) for orthonormal bases and positive-interior
quadratures**: For the linear MC matrix $\mat{A}$ (`genLinearMcMatrix`) and linear modal DG
matrix $\tilde{\mat{A}}$ (`genLinearDgMatrix`) with $\mat{V}^T \mat{W} \mat{V} = \mat{I}_{N_P}$
and $w_i > 0$, $\chi_{\mat{A}}(X) = \chi_{\tilde{\mat{A}}}(X) \cdot X^{N - N_P}$. -/
theorem mc_linear_charpoly_eq {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) :
    (genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ N_x C_flux F_star).charpoly =
      (genLinearDgMatrix V V_x (weightDiag w) V_Γ W_Γ C_flux F_star).charpoly *
        Polynomial.X ^ (N - NP) := by
  have hw0 : ∀ i : Fin N, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hM : IsUnit (massMatrix V (weightDiag w)).det := by
    rw [horth, Matrix.det_one]
    exact isUnit_one
  obtain ⟨hNP_le, Z, hVZ, _, hdecomp⟩ := exists_weighted_orthonormal_nullspace_basis hw horth
  have hLZ_V : (Zᵀ * weightDiag w) * V = 0 := by
    have ht := congrArg Matrix.transpose hVZ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
      Matrix.mul_assoc] at ht
    simpa only [weightDiag_def, Matrix.diagonal_transpose, Matrix.mul_assoc] using ht
  obtain ⟨hintertwine, hLZ_A⟩ :=
    genLinearMcMatrix_intertwines hw0 hM hsub hcompat hLZ_V C_flux F_star
  have hdecomp' : V * (massMatrix V (weightDiag w))⁻¹ * Vᵀ * weightDiag w +
      Z * (Zᵀ * weightDiag w) = 1 := by
    simpa only [horth, inv_one, Matrix.mul_one, Matrix.mul_assoc] using hdecomp
  exact genMc_linear_charpoly_eq hNP_le hM hintertwine hVZ hdecomp' hLZ_A

/-- **Complex eigenvalue set partitioning (`\label{cor:spectrum}`)**: Over $\mathbb{C}$, the
spectrum of the linear MC matrix $\mat{A}$ equals the spectrum of $\tilde{\mat{A}}$ union $\{0\}$
whenever $N_P < N$ (and equals $\sigma(\tilde{\mat{A}})$ when $N_P = N$). -/
theorem mc_linear_spectrum_complex_eq {D N M NP : ℕ}
    {V : Matrix (Fin N) (Fin NP) ℝ} {V_x : Fin D → Matrix (Fin N) (Fin NP) ℝ}
    {w : Fin N → ℝ} {V_Γ : Matrix (Fin M) (Fin NP) ℝ} {W_Γ : Matrix (Fin M) (Fin M) ℝ}
    {N_x : Fin D → Matrix (Fin M) (Fin M) ℝ}
    (hw : ∀ i : Fin N, 0 < w i)
    (horth : massMatrix V (weightDiag w) = 1)
    (hsub : ∀ d : Fin D, ∃ C : Matrix (Fin NP) (Fin NP) ℝ, V_x d = V * C)
    (hcompat : ∀ d : Fin D,
      AreCompatibleQuadratures V (V_x d) (weightDiag w) V_Γ W_Γ (N_x d))
    (C_flux : Fin D → Matrix (Fin N) (Fin N) ℝ)
    (F_star : Matrix (Fin M) (Fin M) ℝ) :
    spectrum ℂ
        ((genLinearMcMatrix V V_x (weightDiag w) V_Γ W_Γ N_x C_flux F_star).map
          (algebraMap ℝ ℂ)) =
      spectrum ℂ
          ((genLinearDgMatrix V V_x (weightDiag w) V_Γ W_Γ C_flux F_star).map
            (algebraMap ℝ ℂ)) ∪
        (if NP < N then {0} else ∅) := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Set.mem_union,
    Matrix.mem_spectrum_iff_isRoot_charpoly]
  simp only [Polynomial.IsRoot, Matrix.charpoly_map,
    mc_linear_charpoly_eq hw horth hsub hcompat C_flux F_star,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    mul_eq_zero, pow_eq_zero_iff']
  constructor
  · rintro (h | ⟨h0, hne⟩)
    · exact Or.inl h
    · refine Or.inr ?_
      have hpos : 0 < N - NP := Nat.pos_of_ne_zero hne
      simp only [Set.mem_ite_empty_right, Set.mem_singleton_iff]
      exact ⟨by omega, h0⟩
  · rintro (h | h)
    · exact Or.inl h
    · split_ifs at h with hlt
      · simp only [Set.mem_singleton_iff] at h
        exact Or.inr ⟨h, by omega⟩
      · exact False.elim h

end SpectralPartitioning

end Papers.arxiv_2605_27327
