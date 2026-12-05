module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.AdaptiveStrategies
public import PaperLib.Analysis.SpecialFunctions.Airy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Time-Dependent Diffusion PDE and Non-Autonomous Airy System Models

Formalization of Sections 6.2 and 6.3 of `GPI_Scheme.tex`:
- Section 6.2: time-dependent diffusion PDE `u_t = exp(t) u_{xx}`
  exact analytical solution, Dirichlet boundary and initial conditions, semidiscrete operator
  spectrum scaling `exp(t) * μ`, concrete 4th-order interior / 2nd-order boundary-adjacent
  finite-difference matrix `diffFDMatrix` (eigenvalue negativity `μ.re < 0` and spectral bound
  `‖μ‖ < 2500` for `Δx = π/20`), exponential cancellation in `diffBurstLength`, relaxation-time
  stability (`β = 1` counterexamples and `1 < β` / `β = 2` sufficient theorem), and adaptive
  micro-step Euler stability.
- Section 6.3: non-autonomous Airy ODE companion matrix eigenvalues
  (`±i√t` for `t > 0`, `±√(-t)` for `t < 0`), exact analytical solution in `Real.airyAi` and
  `Real.airyBi`, global uniqueness, and single-step (`l = 1`, `M = 0`) GPI Forward Euler reduction.

## Main declarations

  - `diffExactSol`, `hasDerivAt_diffExactSol_t`, `diffSemidiscreteOp`, `diffSemidiscreteMatrix`,
    `diffSemidiscreteOp_eigenvector`, `diffSemidiscreteMatrix_mulVec`, `diffFDEntry`,
    `diffFDMatrix`, `diffFDMatrix_eigenvalue_norm_le`, `diffFDMatrix_paper_eigenvalue_norm_lt_2500`,
    `diffFDMatrix_eigenvalue_re_neg`, `diffFDMatrix_real_eigenvalue_neg`, `diffMacroStep`,
    `diffSpectralBound`, `diffBurstLength`, `diffMacroStep_mul_diffSpectralBound`,
    `diff_paper_params_prod_gt_one`, `diffBurstLength_beta_one_not_relaxStability`,
    `diffBurstLength_relaxStability`, `diff_paper_params_relaxStability`,
    `diffAdaptiveMicroSteps_euler_stable`: diffusion benchmark solutions, concrete finite-difference
    spectrum, and adaptive burst/micro-step bounds.
  - `airySystemMatrix`, `airySystemField`, `airySystemMatrix_complex_eigs_of_pos`,
    `airySystemMatrix_real_eigs_of_neg`, `airyPaperSol`, `deriv_deriv_airyPaperSol`,
    `existsUnique_airyPaperSol`, `airy_gpiMacroStep_one_zero_euler`: Airy ODE system eigenvalues,
    analytical solution, uniqueness, and zero-inner-step GPI rollout.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Diff_PDE}`--`\label{eqn:Diff_IC}`,
    `\label{table:Airy_Accuracy}`--`\label{table:GPI_Airy_Relaxed}`.

## Formalization Notes

- Section 6.2 inherits the Section 4 relaxation-time discrepancy when `β = 1`: using
  `τ = (1 / λ_*(T)) log(ΔT λ_*(T))` for `λ_*(t) = lamTilde * exp t` does not guarantee
  `relaxStability` evaluated at `T + τ` (`diffBurstLength_beta_one_not_relaxStability`,
  including the paper's `lamTilde = 2500, ω = 1/20, dx = π/20` parameters at `β = 1`), whereas the
  paper's choice `β = 2` (more generally `1 < β` with `β / (β - 1) ≤ lamTilde * exp T`) guarantees
  `relaxStability` (`diffBurstLength_relaxStability`, `diff_paper_params_relaxStability`).
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

open scoped Matrix

section DiffusionPDE

/-- Exact analytical solution `exp(1 - exp(t)) * sin(x)` of `u_t = exp(t) u_{xx}` with
`u(0, t) = u(π, t) = 0` and `u(x, 0) = sin(x)`. -/
noncomputable def diffExactSol (x t : ℝ) : ℝ := Real.exp (1 - Real.exp t) * Real.sin x

lemma diffExactSol_def (x t : ℝ) :
    diffExactSol x t = Real.exp (1 - Real.exp t) * Real.sin x := rfl

@[simp, grind =] lemma diffExactSol_apply (x t : ℝ) :
    diffExactSol x t = Real.exp (1 - Real.exp t) * Real.sin x := rfl

/-- Left Dirichlet boundary condition `u(0, t) = 0`. -/
@[grind =] theorem diffExactSol_zero_left (t : ℝ) : diffExactSol 0 t = 0 := by
  simp [diffExactSol_apply]

/-- Right Dirichlet boundary condition `u(π, t) = 0`. -/
@[grind =] theorem diffExactSol_pi_left (t : ℝ) : diffExactSol Real.pi t = 0 := by
  simp [diffExactSol_apply]

/-- Initial condition `u(x, 0) = sin(x)`. -/
@[grind =] theorem diffExactSol_zero_right (x : ℝ) : diffExactSol x 0 = Real.sin x := by
  simp [diffExactSol_apply]

/-- Second spatial derivative of `diffExactSol`: `u_{xx}(x, t) = -u(x, t)`. -/
theorem deriv_deriv_diffExactSol_x (x t : ℝ) :
    deriv (deriv (fun ξ ↦ diffExactSol ξ t)) x = -diffExactSol x t := by
  have h1 : deriv (fun ξ ↦ diffExactSol ξ t) = fun ξ ↦ Real.exp (1 - Real.exp t) * Real.cos ξ := by
    funext ξ
    exact ((Real.hasDerivAt_sin ξ).const_mul (Real.exp (1 - Real.exp t))).deriv
  rw [h1]
  have h2 := ((Real.hasDerivAt_cos x).const_mul (Real.exp (1 - Real.exp t))).deriv
  rw [h2, diffExactSol_apply]
  ring

/-- `diffExactSol` satisfies the time-dependent diffusion PDE `u_t = exp(t) * u_{xx}` on
`ℝ × ℝ`. -/
theorem hasDerivAt_diffExactSol_t (x t : ℝ) :
    HasDerivAt (fun τ ↦ diffExactSol x τ)
      (Real.exp t * deriv (deriv (fun ξ ↦ diffExactSol ξ t)) x) t := by
  have hτ : HasDerivAt (fun τ ↦ Real.exp (1 - Real.exp τ) * Real.sin x)
      ((-Real.exp t * Real.exp (1 - Real.exp t)) * Real.sin x) t := by
    have h1 := ((Real.hasDerivAt_exp t).const_sub 1).exp
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1.mul_const (Real.sin x)
  refine hτ.congr_deriv ?_
  rw [deriv_deriv_diffExactSol_x, diffExactSol_apply]
  ring

/-- Time-dependent semidiscrete linear operator `exp(t) • A`. -/
noncomputable def diffSemidiscreteOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (t : ℝ) : E →ₗ[ℝ] E :=
  Real.exp t • A

lemma diffSemidiscreteOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (t : ℝ) :
    diffSemidiscreteOp A t = Real.exp t • A := rfl

@[simp, grind =] lemma diffSemidiscreteOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (t : ℝ) (v : E) :
    diffSemidiscreteOp A t v = Real.exp t • A v := rfl

/-- Time-dependent semidiscrete matrix `exp(t) • A`. -/
noncomputable def diffSemidiscreteMatrix {n : Type*} (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  Real.exp t • A

lemma diffSemidiscreteMatrix_def {n : Type*} (A : Matrix n n ℝ) (t : ℝ) :
    diffSemidiscreteMatrix A t = Real.exp t • A := rfl

/-- Semidiscrete spectrum scaling: an eigenvector `v` of `A` with eigenvalue `μ` is an eigenvector
of `diffSemidiscreteOp A t` with eigenvalue `exp(t) * μ`. -/
theorem diffSemidiscreteOp_eigenvector {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (t μ : ℝ) (v : E) (hv : A v = μ • v) :
    diffSemidiscreteOp A t v = (Real.exp t * μ) • v := by
  rw [diffSemidiscreteOp_apply, hv, smul_smul]

/-- Matrix specialization of semidiscrete spectrum scaling. -/
theorem diffSemidiscreteMatrix_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (t μ : ℝ) (v : n → ℝ) (hv : A.mulVec v = μ • v) :
    (diffSemidiscreteMatrix A t).mulVec v = (Real.exp t * μ) • v := by
  rw [diffSemidiscreteMatrix_def, Matrix.smul_mulVec, hv, smul_smul]

/-- Adaptive macro step `ΔT = ω exp(-T) Δx^2` for the diffusion benchmark. -/
noncomputable def diffMacroStep (ω dx T : ℝ) : ℝ := ω * Real.exp (-T) * dx ^ 2

/-- Spectral bound `λ_*(t) = lamTilde * exp(t)` for the diffusion benchmark. -/
noncomputable def diffSpectralBound (lamTilde t : ℝ) : ℝ := lamTilde * Real.exp t

/-- Adaptive micro-burst length `(β / λ_*(T)) * log (ΔT * λ_*(T))`. -/
noncomputable def diffBurstLength (β ω dx lamTilde T : ℝ) : ℝ :=
  (β / diffSpectralBound lamTilde T) *
    Real.log (diffMacroStep ω dx T * diffSpectralBound lamTilde T)

/-- Cancellation of exponential time dependence in `ΔT * λ_*(T) = ω * dx^2 * lamTilde`. -/
theorem diffMacroStep_mul_diffSpectralBound (ω dx lamTilde T : ℝ) :
    diffMacroStep ω dx T * diffSpectralBound lamTilde T = ω * dx ^ 2 * lamTilde := by
  simp only [diffMacroStep, diffSpectralBound]
  calc
    (ω * Real.exp (-T) * dx ^ 2) * (lamTilde * Real.exp T)
      = ω * dx ^ 2 * lamTilde * (Real.exp (-T) * Real.exp T) := by ring
    _ = ω * dx ^ 2 * lamTilde := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Simplified form of the adaptive diffusion micro-burst length. -/
theorem diffBurstLength_eq (β ω dx lamTilde T : ℝ) :
    diffBurstLength β ω dx lamTilde T =
      (β / (lamTilde * Real.exp T)) * Real.log (ω * dx ^ 2 * lamTilde) := by
  rw [diffBurstLength, diffMacroStep_mul_diffSpectralBound, diffSpectralBound]

/-- For the diffusion benchmark parameters `ω = 0.05`, `Δx = π / 20`, and `λ̃ = 2500`, the
dimensionless step-stiffness product `ω * Δx^2 * λ̃` strictly exceeds `1`. -/
theorem diff_paper_params_prod_gt_one :
    1 < (1 / 20 : ℝ) * (Real.pi / 20) ^ 2 * 2500 := by
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

/-- Unscaled entry `(i, j)` of the `N × N` (`N = N_x - 1`) hybrid finite-difference second
derivative matrix with Dirichlet boundary conditions (`u(-1) = u(N) = 0`), using a 2nd-order
central stencil at the two boundary-adjacent interior nodes (`i = 0` and `i = N - 1`) and a
4th-order central stencil at all remaining interior nodes. -/
noncomputable def diffFDEntry (N i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then -2 else if j = 1 then 1 else 0
  else if i + 1 = N then
    if j + 1 = N then -2 else if j + 2 = N then 1 else 0
  else
    if j = i then -30 / 12
    else if j + 1 = i ∨ i + 1 = j then 16 / 12
    else if j + 2 = i ∨ i + 2 = j then -1 / 12
    else 0

/-- Semidiscrete spatial finite-difference Laplacian matrix for `u_t = u_{xx}` on `[0, π]` with
grid spacing `dx` and `N = N_x - 1` interior grid points (`N = 19` for `dx = π / 20`). -/
noncomputable def diffFDMatrix (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ diffFDEntry N i.1 j.1 / dx ^ 2

@[simp, grind =] lemma diffFDMatrix_apply (N : ℕ) (dx : ℝ) (i j : Fin N) :
    diffFDMatrix N dx i j = diffFDEntry N i.1 j.1 / dx ^ 2 := rfl

private lemma ite_nonneg_of_nonneg {P : Prop} [Decidable P] {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ if P then c else 0 := by
  split_ifs <;> [exact hc; exact le_rfl]

private lemma ite_le_of_eq {P : Prop} [Decidable P] {a b : ℝ} (hp : P) (hab : a ≤ b) :
    a ≤ if P then b else 0 := by
  simp only [hp, ↓reduceIte]
  exact hab

private lemma abs_diffFDEntry_le (N i j : ℕ) :
    |diffFDEntry N i j| ≤
      (if j = i then (30 / 12 : ℝ) else 0) +
      (if j + 1 = i then (16 / 12 : ℝ) else 0) +
      (if i + 1 = j then (16 / 12 : ℝ) else 0) +
      (if j + 2 = i then (1 / 12 : ℝ) else 0) +
      (if i + 2 = j then (1 / 12 : ℝ) else 0) := by
  have h0 : 0 ≤ if j = i then (30 / 12 : ℝ) else 0 := ite_nonneg_of_nonneg (by norm_num)
  have h1 : 0 ≤ if j + 1 = i then (16 / 12 : ℝ) else 0 := ite_nonneg_of_nonneg (by norm_num)
  have h2 : 0 ≤ if i + 1 = j then (16 / 12 : ℝ) else 0 := ite_nonneg_of_nonneg (by norm_num)
  have h3 : 0 ≤ if j + 2 = i then (1 / 12 : ℝ) else 0 := ite_nonneg_of_nonneg (by norm_num)
  have h4 : 0 ≤ if i + 2 = j then (1 / 12 : ℝ) else 0 := ite_nonneg_of_nonneg (by norm_num)
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; dsimp [diffFDEntry]; norm_num
    · by_cases hj1 : j = 1
      · subst hj1; dsimp [diffFDEntry]; norm_num
      · have hlhs : diffFDEntry N 0 j = 0 := by simp [diffFDEntry, hj0, hj1]
        rw [hlhs, abs_zero]; linarith
  · by_cases hiN : i + 1 = N
    · by_cases hj1 : j + 1 = N
      · have hji : j = i := by omega
        have hlhs : diffFDEntry N i j = -2 := by simp [diffFDEntry, hi0, hiN, hj1]
        have hle := ite_le_of_eq hji (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 30 / 12)
        linarith
      · by_cases hj2 : j + 2 = N
        · have hji : j + 1 = i := by omega
          have hlhs : diffFDEntry N i j = 1 := by simp [diffFDEntry, hi0, hiN, hj1, hj2]
          have hle := ite_le_of_eq hji (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 16 / 12)
          linarith
        · have hlhs : diffFDEntry N i j = 0 := by simp [diffFDEntry, hi0, hiN, hj1, hj2]
          rw [hlhs, abs_zero]; linarith
    · by_cases hji : j = i
      · have hlhs : diffFDEntry N i j = -30 / 12 := by simp [diffFDEntry, hi0, hiN, hji]
        have hle := ite_le_of_eq hji (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 30 / 12)
        linarith
      · by_cases ha : j + 1 = i
        · have hlhs : diffFDEntry N i j = 16 / 12 := by simp [diffFDEntry, hi0, hiN, hji, ha]
          have hle := ite_le_of_eq ha (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 16 / 12)
          linarith
        · by_cases hb : i + 1 = j
          · have hlhs : diffFDEntry N i j = 16 / 12 := by
              dsimp [diffFDEntry]
              simp only [hi0, hiN, ↓reduceIte]
              simp [hji, ha, hb]
            have hle := ite_le_of_eq hb (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 16 / 12)
            linarith
          · by_cases hc : j + 2 = i
            · have hlhs : diffFDEntry N i j = -1 / 12 := by
                simp [diffFDEntry, hi0, hiN, hji, ha, hb, hc]
              have hle := ite_le_of_eq hc (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 1 / 12)
              linarith
            · by_cases hd : i + 2 = j
              · have hlhs : diffFDEntry N i j = -1 / 12 := by
                  simp [diffFDEntry, hi0, hiN, hji, ha, hb, hc, hd]
                have hle := ite_le_of_eq hd (by rw [hlhs]; norm_num : |diffFDEntry N i j| ≤ 1 / 12)
                linarith
              · have hlhs : diffFDEntry N i j = 0 := by
                  simp [diffFDEntry, hi0, hiN, hji, ha, hb, hc, hd]
                rw [hlhs, abs_zero]; linarith

private lemma sum_fin_ite_eq_nat_le {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (huniq : ∀ a b : Fin N, P a → P b → a = b) {c : ℝ} (hc : 0 ≤ c) :
    (∑ j : Fin N, if P j then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter P).card : ℝ) ≤ 1 := by
    exact_mod_cast Finset.card_le_one.mpr fun a ha b hb ↦
      huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  nlinarith

/-- Uniform `ℓ¹` row-sum bound `∑ j, |diffFDMatrix N dx i j| ≤ 16 / (3 * dx ^ 2)` for `dx ≠ 0`. -/
theorem diffFDMatrix_rowAbsSum_le {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (i : Fin N) :
    ∑ j : Fin N, |diffFDMatrix N dx i j| ≤ 16 / (3 * dx ^ 2) := by
  have hpow : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
  have h1 : (∑ j : Fin N, |diffFDEntry N i.1 j.1|) ≤ 16 / 3 := by
    calc
      ∑ j : Fin N, |diffFDEntry N i.1 j.1|
        ≤ ∑ j : Fin N, ((if j.1 = i.1 then (30 / 12 : ℝ) else 0) +
            (if j.1 + 1 = i.1 then (16 / 12 : ℝ) else 0) +
            (if i.1 + 1 = j.1 then (16 / 12 : ℝ) else 0) +
            (if j.1 + 2 = i.1 then (1 / 12 : ℝ) else 0) +
            (if i.1 + 2 = j.1 then (1 / 12 : ℝ) else 0)) :=
          Finset.sum_le_sum fun j _ ↦ abs_diffFDEntry_le N i.1 j.1
      _ = (∑ j : Fin N, if j.1 = i.1 then (30 / 12 : ℝ) else 0) +
          (∑ j : Fin N, if j.1 + 1 = i.1 then (16 / 12 : ℝ) else 0) +
          (∑ j : Fin N, if i.1 + 1 = j.1 then (16 / 12 : ℝ) else 0) +
          (∑ j : Fin N, if j.1 + 2 = i.1 then (1 / 12 : ℝ) else 0) +
          (∑ j : Fin N, if i.1 + 2 = j.1 then (1 / 12 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 30 / 12 + 16 / 12 + 16 / 12 + 1 / 12 + 1 / 12 := by
          gcongr
          · exact sum_fin_ite_eq_nat_le (fun j : Fin N ↦ j.1 = i.1)
              (fun _ _ ha hb ↦ Fin.ext (ha.trans hb.symm)) (by norm_num)
          · exact sum_fin_ite_eq_nat_le (fun j : Fin N ↦ j.1 + 1 = i.1)
              (fun _ _ ha hb ↦ Fin.ext (by omega)) (by norm_num)
          · exact sum_fin_ite_eq_nat_le (fun j : Fin N ↦ i.1 + 1 = j.1)
              (fun _ _ ha hb ↦ Fin.ext (by omega)) (by norm_num)
          · exact sum_fin_ite_eq_nat_le (fun j : Fin N ↦ j.1 + 2 = i.1)
              (fun _ _ ha hb ↦ Fin.ext (by omega)) (by norm_num)
          · exact sum_fin_ite_eq_nat_le (fun j : Fin N ↦ i.1 + 2 = j.1)
              (fun _ _ ha hb ↦ Fin.ext (by omega)) (by norm_num)
      _ = 16 / 3 := by norm_num
  have hsum : ∑ j : Fin N, |diffFDMatrix N dx i j| =
      (∑ j : Fin N, |diffFDEntry N i.1 j.1|) / dx ^ 2 := by
    simp only [diffFDMatrix_apply, abs_div, abs_of_pos hpow, Finset.sum_div]
  rw [hsum, div_le_iff₀ hpow]
  calc
    ∑ j : Fin N, |diffFDEntry N i.1 j.1| ≤ 16 / 3 := h1
    _ = 16 / (3 * dx ^ 2) * dx ^ 2 := by field_simp [hdx]

/-- Gershgorin / `ℓ^∞` spectral radius bound for `diffFDMatrix N dx`: every complex (or real)
eigenvalue `μ` satisfies `‖μ‖ ≤ 16 / (3 * dx ^ 2)`. -/
theorem diffFDMatrix_eigenvalue_norm_le {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {μ : ℂ}
    {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (diffFDMatrix N dx).map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ 16 / (3 * dx ^ 2) := by
  have hne_fin : (Finset.univ : Finset (Fin N)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv; ext i
    exact False.elim (Finset.notMem_empty i (h ▸ Finset.mem_univ i))
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun i ↦ ‖v i‖) hne_fin
  have hvi₀ : 0 < ‖v i₀‖ := by
    by_contra hle
    have hz : ‖v i₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv; ext i
    exact norm_eq_zero.mp (le_antisymm ((hi₀ i (Finset.mem_univ i)).trans hz.le) (norm_nonneg _))
  have hrow := congrFun heig i₀
  have hnorm_eq : ‖μ‖ * ‖v i₀‖ = ‖∑ j : Fin N, (diffFDMatrix N dx i₀ j : ℂ) * v j‖ := by
    have h1 : ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [h1, ← hrow]; rfl
  have hbound : ‖∑ j : Fin N, (diffFDMatrix N dx i₀ j : ℂ) * v j‖ ≤
      (∑ j : Fin N, |diffFDMatrix N dx i₀ j|) * ‖v i₀‖ := by
    calc
      ‖∑ j : Fin N, (diffFDMatrix N dx i₀ j : ℂ) * v j‖
        ≤ ∑ j : Fin N, ‖(diffFDMatrix N dx i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, |diffFDMatrix N dx i₀ j| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin N, |diffFDMatrix N dx i₀ j| * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin N, |diffFDMatrix N dx i₀ j|) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
  have hfinal : ‖μ‖ * ‖v i₀‖ ≤ (16 / (3 * dx ^ 2)) * ‖v i₀‖ :=
    hnorm_eq.symm ▸ hbound.trans (mul_le_mul_of_nonneg_right (diffFDMatrix_rowAbsSum_le hdx i₀)
      hvi₀.le)
  exact le_of_mul_le_mul_right hfinal hvi₀

/-- For `Δx = π / 20`, every eigenvalue `μ` of `diffFDMatrix N (π / 20)` satisfies `‖μ‖ < 2500`,
justifying the Section 6.2 spectral envelope `λ̃ = 2500`
(`exp t * ‖μ‖ < diffSpectralBound 2500 t`). -/
theorem diffFDMatrix_paper_eigenvalue_norm_lt_2500 {N : ℕ} {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (diffFDMatrix N (Real.pi / 20)).map Complex.ofReal *ᵥ v = μ • v) (t : ℝ) :
    ‖μ‖ < 2500 ∧ Real.exp t * ‖μ‖ < diffSpectralBound 2500 t := by
  have hdx : Real.pi / 20 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have hle := diffFDMatrix_eigenvalue_norm_le hdx hv heig
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlt : 16 / (3 * (Real.pi / 20) ^ 2) < (2500 : ℝ) := by
    have hpos : 0 < 3 * (Real.pi / 20) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    nlinarith
  have hlt2500 : ‖μ‖ < 2500 := hle.trans_lt hlt
  exact ⟨hlt2500, by rw [diffSpectralBound]; nlinarith [Real.exp_pos t]⟩

private def extFinVec {N : ℕ} (v : Fin N → ℝ) (k : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < N then v ⟨k.toNat, by omega⟩ else 0

private lemma extFinVec_coe {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    extFinVec v i.1 = v i := by
  dsimp [extFinVec]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨Int.natCast_nonneg i.1, by exact_mod_cast i.2⟩)

private lemma extFinVec_zero_of_out {N : ℕ} (v : Fin N → ℝ) {k : ℤ}
    (hk : k < 0 ∨ (N : ℤ) ≤ k) : extFinVec v k = 0 := by
  dsimp [extFinVec]
  split_ifs with h
  · omega
  · rfl

private noncomputable def fdStencilSum (w : ℤ → ℝ) (k : ℤ) : ℝ :=
  (-w (k - 2) + 16 * w (k - 1) - 30 * w k + 16 * w (k + 1) - w (k + 2)) / 12

private lemma sum_fin_ite_unique {N : ℕ} (i₀ : Fin N) (P : Fin N → Prop) [DecidablePred P]
    (hspec : ∀ j : Fin N, P j ↔ j = i₀) (f : Fin N → ℝ) :
    (∑ j : Fin N, if P j then f j else 0) = f i₀ := by
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp only [(hspec j).not.mpr hj, ↓reduceIte])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [(hspec i₀).mpr rfl, ↓reduceIte]

private lemma diffFDMatrix_mulVec_zero {N : ℕ} (hN : 6 ≤ N) (v : Fin N → ℝ) :
    (diffFDMatrix N 1 *ᵥ v) ⟨0, by omega⟩ =
      -2 * v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
  have hmul : (diffFDMatrix N 1 *ᵥ v) ⟨0, by omega⟩ =
      ∑ j : Fin N, diffFDEntry N 0 j.1 * v j := by
    simp [Matrix.mulVec, dotProduct, diffFDMatrix_apply]
  rw [hmul]
  have hsplit : (∑ j : Fin N, diffFDEntry N 0 j.1 * v j) =
      ∑ j : Fin N, ((if j.1 = 0 then -2 * v j else 0) + (if j.1 = 1 then v j else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [diffFDEntry]
    split_ifs <;> try omega
    all_goals ring
  rw [hsplit, Finset.sum_add_distrib]
  have h0 : (∑ j : Fin N, if j.1 = 0 then -2 * v j else 0) = -2 * v ⟨0, by omega⟩ :=
    sum_fin_ite_unique ⟨0, by omega⟩ (fun j ↦ j.1 = 0)
      (fun _ ↦ by simp only [Fin.ext_iff]) _
  have h1 : (∑ j : Fin N, if j.1 = 1 then v j else 0) = v ⟨1, by omega⟩ :=
    sum_fin_ite_unique ⟨1, by omega⟩ (fun j ↦ j.1 = 1)
      (fun _ ↦ by simp only [Fin.ext_iff]) _
  rw [h0, h1]

private lemma diffFDMatrix_mulVec_last {N : ℕ} (hN : 6 ≤ N) (v : Fin N → ℝ) :
    (diffFDMatrix N 1 *ᵥ v) ⟨N - 1, by omega⟩ =
      v ⟨N - 2, by omega⟩ - 2 * v ⟨N - 1, by omega⟩ := by
  have hmul : (diffFDMatrix N 1 *ᵥ v) ⟨N - 1, by omega⟩ =
      ∑ j : Fin N, diffFDEntry N (N - 1) j.1 * v j := by
    simp [Matrix.mulVec, dotProduct, diffFDMatrix_apply]
  rw [hmul]
  have hsplit : (∑ j : Fin N, diffFDEntry N (N - 1) j.1 * v j) =
      ∑ j : Fin N, ((if j.1 = N - 1 then -2 * v j else 0) +
        (if j.1 = N - 2 then v j else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [diffFDEntry]
    have hi0 : N - 1 ≠ 0 := by omega
    have hiN : N - 1 + 1 = N := by omega
    simp only [hi0, ↓reduceIte, hiN]
    split_ifs <;> try omega
    all_goals ring
  rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin N, if j.1 = N - 1 then -2 * v j else 0) = -2 * v ⟨N - 1, by omega⟩ :=
    sum_fin_ite_unique ⟨N - 1, by omega⟩ (fun j ↦ j.1 = N - 1)
      (fun _ ↦ by simp only [Fin.ext_iff]) _
  have h2 : (∑ j : Fin N, if j.1 = N - 2 then v j else 0) = v ⟨N - 2, by omega⟩ :=
    sum_fin_ite_unique ⟨N - 2, by omega⟩ (fun j ↦ j.1 = N - 2)
      (fun _ ↦ by simp only [Fin.ext_iff]) _
  rw [h1, h2]; ring

private lemma diffFDMatrix_mulVec_interior {N : ℕ} (v : Fin N → ℝ) {i : Fin N}
    (hi0 : 1 ≤ i.1) (hiN : i.1 + 1 < N) :
    (diffFDMatrix N 1 *ᵥ v) i = fdStencilSum (extFinVec v) i.1 := by
  have hmul : (diffFDMatrix N 1 *ᵥ v) i = ∑ j : Fin N, diffFDEntry N i.1 j.1 * v j := by
    simp [Matrix.mulVec, dotProduct, diffFDMatrix_apply]
  rw [hmul]
  have hsplit : (∑ j : Fin N, diffFDEntry N i.1 j.1 * v j) =
      ∑ j : Fin N, ((if j.1 = i.1 then (-30 / 12 : ℝ) * v j else 0) +
        (if j.1 + 1 = i.1 then (16 / 12 : ℝ) * v j else 0) +
        (if i.1 + 1 = j.1 then (16 / 12 : ℝ) * v j else 0) +
        (if j.1 + 2 = i.1 then (-1 / 12 : ℝ) * v j else 0) +
        (if i.1 + 2 = j.1 then (-1 / 12 : ℝ) * v j else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [diffFDEntry]
    have h0 : i.1 ≠ 0 := by omega
    have hN' : i.1 + 1 ≠ N := by omega
    simp only [h0, ↓reduceIte, hN']
    split_ifs <;> try omega
    all_goals ring
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  have s0 : (∑ j : Fin N, if j.1 = i.1 then (-30 / 12 : ℝ) * v j else 0) =
      (-30 / 12) * extFinVec v i.1 := by
    rw [sum_fin_ite_unique i (fun j ↦ j.1 = i.1) (fun _ ↦ Fin.ext_iff.symm) _, extFinVec_coe]
  have sm1 : (∑ j : Fin N, if j.1 + 1 = i.1 then (16 / 12 : ℝ) * v j else 0) =
      (16 / 12) * extFinVec v (i.1 - 1 : ℤ) := by
    rw [sum_fin_ite_unique ⟨i.1 - 1, by omega⟩ (fun j ↦ j.1 + 1 = i.1)
      (fun j ↦ by simp only [Fin.ext_iff]; omega) _,
      show (i.1 : ℤ) - 1 = ((⟨i.1 - 1, by omega⟩ : Fin N).1 : ℤ) by dsimp; omega, extFinVec_coe]
  have sp1 : (∑ j : Fin N, if i.1 + 1 = j.1 then (16 / 12 : ℝ) * v j else 0) =
      (16 / 12) * extFinVec v (i.1 + 1 : ℤ) := by
    rw [sum_fin_ite_unique ⟨i.1 + 1, hiN⟩ (fun j ↦ i.1 + 1 = j.1)
      (fun j ↦ by simp only [Fin.ext_iff]; omega) _,
      show (i.1 : ℤ) + 1 = ((⟨i.1 + 1, hiN⟩ : Fin N).1 : ℤ) by
        simp only [Nat.cast_add, Nat.cast_one],
      extFinVec_coe]
  have sm2 : (∑ j : Fin N, if j.1 + 2 = i.1 then (-1 / 12 : ℝ) * v j else 0) =
      (-1 / 12) * extFinVec v (i.1 - 2 : ℤ) := by
    by_cases hi2 : 2 ≤ i.1
    · rw [sum_fin_ite_unique ⟨i.1 - 2, by omega⟩ (fun j ↦ j.1 + 2 = i.1)
        (fun j ↦ by simp only [Fin.ext_iff]; omega) _,
        show (i.1 : ℤ) - 2 = ((⟨i.1 - 2, by omega⟩ : Fin N).1 : ℤ) by dsimp; omega, extFinVec_coe]
    · rw [Finset.sum_eq_zero (fun j _ ↦ by simp only [show ¬ j.1 + 2 = i.1 by omega, ↓reduceIte]),
        extFinVec_zero_of_out v (Or.inl (by omega)), mul_zero]
  have sp2 : (∑ j : Fin N, if i.1 + 2 = j.1 then (-1 / 12 : ℝ) * v j else 0) =
      (-1 / 12) * extFinVec v (i.1 + 2 : ℤ) := by
    by_cases hi2 : i.1 + 2 < N
    · rw [sum_fin_ite_unique ⟨i.1 + 2, hi2⟩ (fun j ↦ i.1 + 2 = j.1)
        (fun j ↦ by simp only [Fin.ext_iff]; omega) _,
        show (i.1 : ℤ) + 2 = ((⟨i.1 + 2, hi2⟩ : Fin N).1 : ℤ) by
          simp only [Nat.cast_add, Nat.cast_ofNat],
        extFinVec_coe]
    · rw [Finset.sum_eq_zero (fun j _ ↦ by
          have := j.2
          simp only [show ¬ i.1 + 2 = j.1 by omega, ↓reduceIte]),
        extFinVec_zero_of_out v (Or.inr (by omega)), mul_zero]
  rw [s0, sm1, sp1, sm2, sp2]
  dsimp [fdStencilSum]; ring

private lemma sum_Icc_shift_of_supp {a b d : ℤ} {f : ℤ → ℝ}
    (hsupp : ∀ k, f k ≠ 0 → a + |d| ≤ k ∧ k ≤ b - |d|) :
    ∑ k ∈ Finset.Icc a b, f (k + d) = ∑ k ∈ Finset.Icc a b, f k := by
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hd1 : -|d| ≤ d := (abs_le.mp le_rfl).1
  have hd2 : d ≤ |d| := (abs_le.mp le_rfl).2
  have hsub1 : Finset.Icc (a + |d|) (b - |d|) ⊆ Finset.Icc a b := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega⟩
  have hsub2 : Finset.Icc (a + |d| - d) (b - |d| - d) ⊆ Finset.Icc a b := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  have hs1 : ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ Finset.Icc (a + |d|) (b - |d|), f k := by
    refine (Finset.sum_subset_zero_on_sdiff hsub1 ?_ fun _ _ ↦ rfl).symm
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
    by_contra hnz
    exact hk.2 (hsupp k hnz)
  have hs2 : ∑ k ∈ Finset.Icc a b, f (k + d) =
      ∑ k ∈ Finset.Icc (a + |d| - d) (b - |d| - d), f (k + d) := by
    refine (Finset.sum_subset_zero_on_sdiff hsub2 ?_ fun _ _ ↦ rfl).symm
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
    by_contra hnz
    have := hsupp (k + d) hnz
    exact hk.2 ⟨by omega, by omega⟩
  rw [hs1, hs2]
  refine Finset.sum_bij (fun k _ ↦ k + d) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro x _ y _ h; omega
  · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by omega⟩
  · intro _ _; rfl

private lemma sum_extFinVec_mul_shift {N : ℕ} (v : Fin N → ℝ) {a : ℤ} (b : ℤ) (ha : |a| ≤ 2) :
    ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v (k + a) * extFinVec v (k + b) =
      ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v k * extFinVec v (k + (b - a)) := by
  have ha0 : 0 ≤ |a| := abs_nonneg a
  have hsupp : ∀ k, extFinVec v k * extFinVec v (k + (b - a)) ≠ 0 →
      (-4 : ℤ) + |a| ≤ k ∧ k ≤ (N : ℤ) + 3 - |a| := by
    intro k hnz
    have h0 : extFinVec v k ≠ 0 := left_ne_zero_of_mul hnz
    have hmem : 0 ≤ k ∧ k < N := by
      by_contra hbad
      exact h0 (extFinVec_zero_of_out v (by omega))
    omega
  have h1 := sum_Icc_shift_of_supp (a := -4) (b := (N : ℤ) + 3) (d := a) hsupp
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show k + a + (b - a) = k + b by omega]

private lemma sum_extFinVec_mul_sym {N : ℕ} (v : Fin N → ℝ) {d : ℤ} (hd : |d| ≤ 2) :
    ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v k * extFinVec v (k - d) =
      ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v k * extFinVec v (k + d) := by
  have h := sum_extFinVec_mul_shift v (a := -d) 0 (by simpa [abs_neg] using hd)
  calc
    ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v k * extFinVec v (k - d)
      = ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v (k + -d) * extFinVec v (k + 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sub_eq_add_neg, add_zero, mul_comm]
    _ = ∑ k ∈ Finset.Icc (-4 : ℤ) (N + 3), extFinVec v k * extFinVec v (k + d) := by
          simpa using h

private lemma sum_Icc_stencil_eq {N : ℕ} (v : Fin N → ℝ) :
    let w := extFinVec v
    let S := Finset.Icc (-4 : ℤ) (N + 3)
    ∑ k ∈ S, w k * fdStencilSum w k =
      -∑ k ∈ S, (w (k + 1) - w k) ^ 2 -
        (1 / 12 : ℝ) * ∑ k ∈ S, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 := by
  intro w S
  have hLHS : ∑ k ∈ S, w k * fdStencilSum w k =
      (-30 / 12 : ℝ) * (∑ k ∈ S, w k * w k) +
        (32 / 12 : ℝ) * (∑ k ∈ S, w k * w (k + 1)) -
        (2 / 12 : ℝ) * (∑ k ∈ S, w k * w (k + 2)) := by
    have hpt : ∀ k ∈ S, w k * fdStencilSum w k =
        (-1 / 12 : ℝ) * (w k * w (k - 2)) + (16 / 12 : ℝ) * (w k * w (k - 1)) +
          (-30 / 12 : ℝ) * (w k * w k) + (16 / 12 : ℝ) * (w k * w (k + 1)) +
          (-1 / 12 : ℝ) * (w k * w (k + 2)) := fun k _ ↦ by
      dsimp [fdStencilSum]; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm1 := sum_extFinVec_mul_sym v (d := 1) (by norm_num)
    have hm2 := sum_extFinVec_mul_sym v (d := 2) (by norm_num)
    dsimp [w, S] at hm1 hm2 ⊢
    linarith
  have hs1 : ∑ k ∈ S, w (k + 1) * w (k + 1) = ∑ k ∈ S, w k * w k := by
    simpa using sum_extFinVec_mul_shift v (a := 1) 1 (by norm_num)
  have hT1 : ∑ k ∈ S, (w (k + 1) - w k) ^ 2 =
      2 * (∑ k ∈ S, w k * w k) - 2 * (∑ k ∈ S, w k * w (k + 1)) := by
    have hpt : ∀ k ∈ S, (w (k + 1) - w k) ^ 2 =
        w (k + 1) * w (k + 1) - 2 * (w k * w (k + 1)) + w k * w k := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hs1]; ring
  have hT2 : ∑ k ∈ S, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 =
      6 * (∑ k ∈ S, w k * w k) - 8 * (∑ k ∈ S, w k * w (k + 1)) +
        2 * (∑ k ∈ S, w k * w (k + 2)) := by
    have hpt : ∀ k ∈ S, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 =
        w (k - 1) * w (k - 1) + 4 * (w k * w k) + w (k + 1) * w (k + 1) -
          4 * (w k * w (k - 1)) - 4 * (w k * w (k + 1)) + 2 * (w (k - 1) * w (k + 1)) :=
      fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha : ∑ k ∈ S, w (k - 1) * w (k - 1) = ∑ k ∈ S, w k * w k := by
      simpa [sub_eq_add_neg] using sum_extFinVec_mul_shift v (a := -1) (-1) (by norm_num)
    have hc := sum_extFinVec_mul_sym v (d := 1) (by norm_num)
    have hd : ∑ k ∈ S, w (k - 1) * w (k + 1) = ∑ k ∈ S, w k * w (k + 2) := by
      simpa [sub_eq_add_neg] using sum_extFinVec_mul_shift v (a := -1) 1 (by norm_num)
    dsimp [w, S] at ha hc hd ⊢
    rw [ha, hs1, hc, hd]; ring
  linarith

private lemma sum_Icc_int_split_subset {a b : ℤ} (T : Finset ℤ) (hsub : T ⊆ Finset.Icc a b)
    (f : ℤ → ℝ) (hzero : ∀ k ∈ Finset.Icc a b, k ∉ T → f k = 0) :
    ∑ k ∈ Finset.Icc a b, f k = ∑ k ∈ T, f k := by
  refine (Finset.sum_subset_zero_on_sdiff hsub ?_ fun _ _ ↦ rfl).symm
  intro k hk; rw [Finset.mem_sdiff] at hk; exact hzero k hk.1 hk.2

private noncomputable def diffBoundaryQuad (a b c : ℝ) : ℝ :=
  (c - b - a / 24) ^ 2 + (13 / 12 : ℝ) * (b - 25 / 26 * a) ^ 2 + (6839 / 7488 : ℝ) * a ^ 2

private lemma diffBoundaryQuad_nonneg (a b c : ℝ) : 0 ≤ diffBoundaryQuad a b c := by
  dsimp [diffBoundaryQuad]; positivity

private lemma diffBoundaryQuad_eq_zero_iff (a b c : ℝ) :
    diffBoundaryQuad a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    dsimp [diffBoundaryQuad] at h
    have h1 : 0 ≤ (c - b - a / 24) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (13 / 12 : ℝ) * (b - 25 / 26 * a) ^ 2 := by positivity
    have h3 : 0 ≤ (6839 / 7488 : ℝ) * a ^ 2 := by positivity
    have ha : a = 0 := by nlinarith
    subst ha
    have hb : b = 0 := by nlinarith
    subst hb
    have hc : c = 0 := by nlinarith
    exact ⟨rfl, rfl, hc⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [diffBoundaryQuad]

private lemma diffFDMatrix_one_quad_eq {N : ℕ} (hN : 6 ≤ N) (v : Fin N → ℝ) :
    let w := extFinVec v;
    -(dotProduct v (diffFDMatrix N 1 *ᵥ v)) =
      (∑ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), (w (k + 1) - w k) ^ 2) +
        (1 / 12 : ℝ) * (∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 2),
          (w (k - 1) - 2 * w k + w (k + 1)) ^ 2) +
        diffBoundaryQuad (w 0) (w 1) (w 2) +
        diffBoundaryQuad (w ((N : ℤ) - 1)) (w ((N : ℤ) - 2)) (w ((N : ℤ) - 3)) := by
  intro w
  let S := Finset.Icc (-4 : ℤ) ((N : ℤ) + 3)
  have hIcc0 : Finset.Icc (0 : ℤ) ((N : ℤ) - 1) ⊆ S := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega⟩
  have hfin_eq : dotProduct v (diffFDMatrix N 1 *ᵥ v) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        w k * (if k = 0 then -2 * w 0 + w 1 else if k = (N : ℤ) - 1 then
          w ((N : ℤ) - 2) - 2 * w ((N : ℤ) - 1) else fdStencilSum w k) := by
    rw [dotProduct]
    refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i.1 : ℤ)) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Icc]; exact ⟨Int.natCast_nonneg i.1, by omega⟩
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨⟨k.toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have hi_eq : extFinVec v i.1 = v i := extFinVec_coe v i
      dsimp only [w]
      rw [hi_eq]
      by_cases hi0 : i.1 = 0
      · have hi0' : (i.1 : ℤ) = 0 := by omega
        simp only [hi0', ↓reduceIte]
        rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, diffFDMatrix_mulVec_zero hN v]
        have he0 : extFinVec v 0 = v ⟨0, by omega⟩ := by
          simpa using extFinVec_coe v ⟨0, by omega⟩
        have he1 : extFinVec v 1 = v ⟨1, by omega⟩ := by
          simpa using extFinVec_coe v ⟨1, by omega⟩
        rw [he0, he1]
      · by_cases hiN : i.1 + 1 = N
        · have hiN0 : (N : ℤ) - 1 ≠ 0 := by omega
          have hiN' : (i.1 : ℤ) = (N : ℤ) - 1 := by omega
          simp only [hiN', hiN0, ↓reduceIte]
          rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega),
            diffFDMatrix_mulVec_last hN v]
          have hm2 : extFinVec v ((N : ℤ) - 2) = v ⟨N - 2, by omega⟩ := by
            simpa [show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega] using
              extFinVec_coe v ⟨N - 2, by omega⟩
          have hm1 : extFinVec v ((N : ℤ) - 1) = v ⟨N - 1, by omega⟩ := by
            simpa [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega] using
              extFinVec_coe v ⟨N - 1, by omega⟩
          rw [hm2, hm1]
        · have hi0' : (i.1 : ℤ) ≠ 0 := by omega
          have hiN' : (i.1 : ℤ) ≠ (N : ℤ) - 1 := by omega
          have hi_lt : i.1 < N := i.2
          simp only [hi0', hiN', ↓reduceIte]
          rw [diffFDMatrix_mulVec_interior v (i := i) (by omega) (by omega)]
  have hS_stencil : ∑ k ∈ S, w k * fdStencilSum w k =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), w k * fdStencilSum w k := by
    refine sum_Icc_int_split_subset (Finset.Icc (0 : ℤ) ((N : ℤ) - 1)) hIcc0 _ fun k _ hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    dsimp only [w]
    rw [extFinVec_zero_of_out v (by omega), zero_mul]
  have hdot_diff : dotProduct v (diffFDMatrix N 1 *ᵥ v) =
      (∑ k ∈ S, w k * fdStencilSum w k) +
        w 0 * ((6 * w 0 - 4 * w 1 + w 2) / 12) +
        w ((N : ℤ) - 1) * ((6 * w ((N : ℤ) - 1) - 4 * w ((N : ℤ) - 2) + w ((N : ℤ) - 3)) / 12) := by
    rw [hfin_eq, hS_stencil]
    have hsplit_inner : ∀ f g : ℤ → ℝ,
        ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), f k =
          (∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), g k) +
            ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (f k - g k) := fun f g ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit_inner _ (fun k ↦ w k * fdStencilSum w k)]
    conv_rhs => rw [add_assoc]
    congr 1
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hN_mem : (N : ℤ) - 1 ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have h0N : (0 : ℤ) ≠ (N : ℤ) - 1 := by omega
    have hsub : ({(0 : ℤ), (N : ℤ) - 1} : Finset ℤ) ⊆ Finset.Icc (0 : ℤ) ((N : ℤ) - 1) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    let fdiff : ℤ → ℝ := fun k ↦
      w k * (if k = 0 then -2 * w 0 + w 1 else if k = (N : ℤ) - 1 then
        w ((N : ℤ) - 2) - 2 * w ((N : ℤ) - 1) else fdStencilSum w k) -
        w k * fdStencilSum w k
    have hsum2 : ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), fdiff k =
        ∑ k ∈ ({(0 : ℤ), (N : ℤ) - 1} : Finset ℤ), fdiff k := by
      refine sum_Icc_int_split_subset _ hsub fdiff fun k _ hnt ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
      simp only [fdiff, hnt.1, hnt.2, ↓reduceIte, sub_self]
    change ∑ k ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), fdiff k = _
    rw [hsum2, Finset.sum_pair h0N]
    dsimp only [fdiff]
    simp only [↓reduceIte, show (N : ℤ) - 1 ≠ 0 by omega]
    have hw_m2 : w (-2) = 0 := extFinVec_zero_of_out v (Or.inl (by omega))
    have hw_m1 : w (-1) = 0 := extFinVec_zero_of_out v (Or.inl (by omega))
    have hw_p1 : w ((N : ℤ) - 1 + 1) = 0 := extFinVec_zero_of_out v (Or.inr (by omega))
    have hw_p2 : w ((N : ℤ) - 1 + 2) = 0 := extFinVec_zero_of_out v (Or.inr (by omega))
    dsimp [fdStencilSum] at *
    rw [hw_m2, hw_m1,
      show ((N : ℤ) - 1) - 2 = (N : ℤ) - 3 by omega,
      show ((N : ℤ) - 1) - 1 = (N : ℤ) - 2 by omega, hw_p1, hw_p2]
    ring
  have hT1_split : ∑ k ∈ S, (w (k + 1) - w k) ^ 2 =
      w 0 ^ 2 + (w 1 - w 0) ^ 2 + (w 2 - w 1) ^ 2 +
        (∑ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), (w (k + 1) - w k) ^ 2) +
        (w ((N : ℤ) - 2) - w ((N : ℤ) - 3)) ^ 2 +
        (w ((N : ℤ) - 1) - w ((N : ℤ) - 2)) ^ 2 + w ((N : ℤ) - 1) ^ 2 := by
    let T1 : Finset ℤ :=
      insert (-1 : ℤ) (insert (0 : ℤ) (insert (1 : ℤ)
        (insert ((N : ℤ) - 3) (insert ((N : ℤ) - 2) (insert ((N : ℤ) - 1)
          (Finset.Icc (2 : ℤ) ((N : ℤ) - 4)))))))
    have hsub1 : T1 ⊆ S := by
      intro k hk
      simp only [T1, Finset.mem_insert, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | h <;> omega
    have hred1 : ∑ k ∈ S, (w (k + 1) - w k) ^ 2 = ∑ k ∈ T1, (w (k + 1) - w k) ^ 2 := by
      refine sum_Icc_int_split_subset T1 hsub1 _ fun k _ hk ↦ ?_
      simp only [T1, Finset.mem_insert, Finset.mem_Icc, not_or] at hk
      have hk_out : (k < 0 ∨ (N : ℤ) ≤ k) ∧ (k + 1 < 0 ∨ (N : ℤ) ≤ k + 1) := by omega
      dsimp only [w]
      rw [extFinVec_zero_of_out v hk_out.2, extFinVec_zero_of_out v hk_out.1]; ring
    rw [hred1]
    dsimp only [T1]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hwm1 : w ((-1 : ℤ) + 1) - w (-1) = w 0 := by
      dsimp only [w]
      rw [show (-1 : ℤ) + 1 = 0 by norm_num,
        extFinVec_zero_of_out v (k := -1) (Or.inl (by norm_num))]; ring
    have hwN : w (((N : ℤ) - 1) + 1) - w ((N : ℤ) - 1) = -w ((N : ℤ) - 1) := by
      dsimp only [w]
      rw [show ((N : ℤ) - 1) + 1 = (N : ℤ) by omega,
        extFinVec_zero_of_out v (k := (N : ℤ)) (Or.inr le_rfl)]; ring
    rw [hwm1, hwN, show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      show ((N : ℤ) - 3) + 1 = (N : ℤ) - 2 by omega,
      show ((N : ℤ) - 2) + 1 = (N : ℤ) - 1 by omega]
    ring
  have hT2_split : ∑ k ∈ S, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 =
      w 0 ^ 2 + (-2 * w 0 + w 1) ^ 2 +
        (∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 2), (w (k - 1) - 2 * w k + w (k + 1)) ^ 2) +
        (w ((N : ℤ) - 2) - 2 * w ((N : ℤ) - 1)) ^ 2 + w ((N : ℤ) - 1) ^ 2 := by
    let T2 : Finset ℤ :=
      insert (-1 : ℤ) (insert (0 : ℤ) (insert ((N : ℤ) - 1) (insert (N : ℤ)
        (Finset.Icc (1 : ℤ) ((N : ℤ) - 2)))))
    have hsub2 : T2 ⊆ S := by
      intro k hk
      simp only [T2, Finset.mem_insert, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl | rfl | rfl | rfl | h <;> omega
    have hred2 : ∑ k ∈ S, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 =
        ∑ k ∈ T2, (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 := by
      refine sum_Icc_int_split_subset T2 hsub2 _ fun k _ hk ↦ ?_
      simp only [T2, Finset.mem_insert, Finset.mem_Icc, not_or] at hk
      have hk1 : k - 1 < 0 ∨ (N : ℤ) ≤ k - 1 := by omega
      have hk2 : k < 0 ∨ (N : ℤ) ≤ k := by omega
      have hk3 : k + 1 < 0 ∨ (N : ℤ) ≤ k + 1 := by omega
      dsimp only [w]
      rw [extFinVec_zero_of_out v hk1, extFinVec_zero_of_out v hk2,
        extFinVec_zero_of_out v hk3]; ring
    rw [hred2]
    dsimp only [T2]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm1 : w ((-1 : ℤ) - 1) - 2 * w (-1) + w ((-1 : ℤ) + 1) = w 0 := by
      dsimp only [w]
      rw [show (-1 : ℤ) - 1 = -2 by norm_num, show (-1 : ℤ) + 1 = 0 by norm_num,
        extFinVec_zero_of_out v (k := -2) (Or.inl (by norm_num)),
        extFinVec_zero_of_out v (k := -1) (Or.inl (by norm_num))]
      ring
    have h0 : w ((0 : ℤ) - 1) - 2 * w 0 + w ((0 : ℤ) + 1) = -2 * w 0 + w 1 := by
      dsimp only [w]
      rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
        extFinVec_zero_of_out v (k := -1) (Or.inl (by norm_num))]; ring
    have hNm1 : w (((N : ℤ) - 1) - 1) - 2 * w ((N : ℤ) - 1) + w (((N : ℤ) - 1) + 1) =
        w ((N : ℤ) - 2) - 2 * w ((N : ℤ) - 1) := by
      dsimp only [w]
      rw [show ((N : ℤ) - 1) - 1 = (N : ℤ) - 2 by omega,
        show ((N : ℤ) - 1) + 1 = (N : ℤ) by omega,
        extFinVec_zero_of_out v (k := (N : ℤ)) (Or.inr le_rfl)]; ring
    have hN' : w ((N : ℤ) - 1) - 2 * w (N : ℤ) + w ((N : ℤ) + 1) = w ((N : ℤ) - 1) := by
      dsimp only [w]
      rw [extFinVec_zero_of_out v (k := (N : ℤ)) (Or.inr le_rfl),
        extFinVec_zero_of_out v (k := (N : ℤ) + 1) (Or.inr (by omega))]; ring
    rw [hm1, h0, hNm1, hN']
    ring
  have hst := sum_Icc_stencil_eq v
  dsimp only [w, S] at hst
  rw [hdot_diff, hst, hT1_split, hT2_split]
  dsimp [diffBoundaryQuad]
  ring

/-- Negativity of the real quadratic energy `v ⬝ᵥ (diffFDMatrix N dx *ᵥ v) < 0` for all `6 ≤ N`,
`dx ≠ 0`, and `v ≠ 0`. -/
theorem diffFDMatrix_quad_neg {N : ℕ} (hN : 6 ≤ N) {dx : ℝ} (hdx : dx ≠ 0)
    {v : Fin N → ℝ} (hv : v ≠ 0) :
    dotProduct v (diffFDMatrix N dx *ᵥ v) < 0 := by
  have hscale : diffFDMatrix N dx = (1 / dx ^ 2) • diffFDMatrix N 1 := by
    ext i j; simp [diffFDMatrix_apply, div_eq_mul_inv, mul_comm]
  have hdot : dotProduct v (diffFDMatrix N dx *ᵥ v) =
      (1 / dx ^ 2) * dotProduct v (diffFDMatrix N 1 *ᵥ v) := by
    rw [hscale, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hdot]
  refine mul_neg_of_pos_of_neg (one_div_pos.mpr (sq_pos_of_ne_zero hdx)) ?_
  have hquad := diffFDMatrix_one_quad_eq hN v
  set w := extFinVec v
  have hnonneg : 0 ≤ -(dotProduct v (diffFDMatrix N 1 *ᵥ v)) := by
    rw [hquad]
    have hs1 : 0 ≤ ∑ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), (w (k + 1) - w k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 2),
        (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hq1 := diffBoundaryQuad_nonneg (w 0) (w 1) (w 2)
    have hq2 := diffBoundaryQuad_nonneg (w ((N : ℤ) - 1)) (w ((N : ℤ) - 2)) (w ((N : ℤ) - 3))
    linarith
  have hne : -(dotProduct v (diffFDMatrix N 1 *ᵥ v)) ≠ 0 := by
    intro hzero
    rw [hquad] at hzero
    have hs1 : 0 ≤ ∑ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), (w (k + 1) - w k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 2),
        (w (k - 1) - 2 * w k + w (k + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hq1_nonneg := diffBoundaryQuad_nonneg (w 0) (w 1) (w 2)
    have hq2_nonneg := diffBoundaryQuad_nonneg (w ((N : ℤ) - 1)) (w ((N : ℤ) - 2)) (w ((N : ℤ) - 3))
    have hq1_0 : diffBoundaryQuad (w 0) (w 1) (w 2) = 0 := by linarith
    have hq2_0 : diffBoundaryQuad (w ((N : ℤ) - 1)) (w ((N : ℤ) - 2)) (w ((N : ℤ) - 3)) = 0 := by
      linarith
    have hs1_0 : ∑ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), (w (k + 1) - w k) ^ 2 = 0 := by linarith
    obtain ⟨hw0, hw1, hw2⟩ := (diffBoundaryQuad_eq_zero_iff _ _ _).mp hq1_0
    obtain ⟨hwN1, hwN2, hwN3⟩ := (diffBoundaryQuad_eq_zero_iff _ _ _).mp hq2_0
    have hstep : ∀ k ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4), w (k + 1) - w k = 0 := fun k hk ↦ by
      have hsq : (w (k + 1) - w k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hs1_0 k hk
      exact sq_eq_zero_iff.mp hsq
    have hmid : ∀ m : ℕ, 2 ≤ m → m ≤ N - 3 → w m = 0 := by
      intro m hm2 hmN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
      induction d with
      | zero => exact hw2
      | succ d ih =>
        have hkm : (2 + d : ℤ) ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - 4) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hdiff := hstep _ hkm
        have hprev : w (2 + d : ℤ) = 0 := by
          simpa [Nat.cast_add] using ih (by omega) (by omega)
        have heq : ((2 + (d + 1) : ℕ) : ℤ) = (2 + d : ℤ) + 1 := by omega
        rw [heq]; linarith
    apply hv; ext i
    rw [← extFinVec_coe v i]
    change w i.1 = 0
    have hi := i.2
    by_cases h0 : i.1 = 0
    · rw [h0]; exact hw0
    · by_cases h1 : i.1 = 1
      · rw [h1]; exact hw1
      · by_cases hN3 : i.1 ≤ N - 3
        · exact hmid i.1 (by omega) hN3
        · by_cases hN2 : i.1 = N - 2
          · rw [hN2, show ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 by omega]; exact hwN2
          · have hN1 : i.1 = N - 1 := by omega
            rw [hN1, show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]; exact hwN1
  linarith [lt_of_le_of_ne hnonneg hne.symm]

/-- Every complex eigenvalue `μ` of `diffFDMatrix N dx` (`6 ≤ N`, `dx ≠ 0`) has strictly negative
real part `μ.re < 0`. -/
theorem diffFDMatrix_eigenvalue_re_neg {N : ℕ} (hN : 6 ≤ N) {dx : ℝ} (hdx : dx ≠ 0)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (diffFDMatrix N dx).map Complex.ofReal *ᵥ v = μ • v) :
    μ.re < 0 := by
  let vR : Fin N → ℝ := fun i ↦ (v i).re
  let vI : Fin N → ℝ := fun i ↦ (v i).im
  have hv_norm : 0 < ∑ i : Fin N, ‖v i‖ ^ 2 := by
    have hnonneg : ∀ i : Fin N, 0 ≤ ‖v i‖ ^ 2 := fun i ↦ sq_nonneg _
    by_contra hle
    have hz : ∑ i : Fin N, ‖v i‖ ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ hnonneg i)
    apply hv; ext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hz i (Finset.mem_univ i)))
  have hre_dot : (star v ⬝ᵥ ((diffFDMatrix N dx).map Complex.ofReal *ᵥ v)).re =
      dotProduct vR (diffFDMatrix N dx *ᵥ vR) + dotProduct vI (diffFDMatrix N dx *ᵥ vI) := by
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.map_apply, diffFDMatrix_apply,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum, vR, vI]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hre_eig : (star v ⬝ᵥ (μ • v)).re = μ.re * ∑ i : Fin N, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hquad_neg : dotProduct vR (diffFDMatrix N dx *ᵥ vR) +
      dotProduct vI (diffFDMatrix N dx *ᵥ vI) < 0 := by
    by_cases hvR : vR = 0
    · have hvI : vI ≠ 0 := by
        intro h0; apply hv; funext i
        exact Complex.ext (congrFun hvR i) (congrFun h0 i)
      have hz : dotProduct vR (diffFDMatrix N dx *ᵥ vR) = 0 := by simp [hvR, dotProduct]
      linarith [diffFDMatrix_quad_neg hN hdx hvI]
    · by_cases hvI : vI = 0
      · have hz : dotProduct vI (diffFDMatrix N dx *ᵥ vI) = 0 := by simp [hvI, dotProduct]
        linarith [diffFDMatrix_quad_neg hN hdx hvR]
      · linarith [diffFDMatrix_quad_neg hN hdx hvR, diffFDMatrix_quad_neg hN hdx hvI]
  have heq : μ.re * ∑ i : Fin N, ‖v i‖ ^ 2 =
      dotProduct vR (diffFDMatrix N dx *ᵥ vR) + dotProduct vI (diffFDMatrix N dx *ᵥ vI) := by
    rw [← hre_eig, ← hre_dot, heig]
  have hneg : μ.re * ∑ i : Fin N, ‖v i‖ ^ 2 < 0 := heq.symm ▸ hquad_neg
  exact (mul_neg_iff.mp hneg).elim (fun h ↦ absurd hv_norm (not_lt.mpr h.2.le)) And.left

/-- Every real eigenvalue `μ` of `diffFDMatrix N dx` (`6 ≤ N`, `dx ≠ 0`) is strictly negative. -/
theorem diffFDMatrix_real_eigenvalue_neg {N : ℕ} (hN : 6 ≤ N) {dx : ℝ} (hdx : dx ≠ 0)
    {μ : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0) (heig : diffFDMatrix N dx *ᵥ v = μ • v) :
    μ < 0 := by
  have hq : dotProduct v (diffFDMatrix N dx *ᵥ v) = μ * dotProduct v v := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hvv : 0 < dotProduct v v := by
    have hnonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hne : dotProduct v v ≠ 0 := by
      intro hz; apply hv; ext i
      have hsq : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hz i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hsq
    exact lt_of_le_of_ne hnonneg hne.symm
  have hneg : μ * dotProduct v v < 0 := hq ▸ diffFDMatrix_quad_neg hN hdx hv
  exact (mul_neg_iff.mp hneg).elim (fun h ↦ absurd hvv (not_lt.mpr h.2.le)) And.left

/-- Section 6.2 spatial discretization validation (`N_x = 20`, `N = 19`, `Δx = π / 20`): every
eigenvalue `μ : ℂ` of `diffFDMatrix 19 (π / 20)` satisfies `μ.re < 0` and `‖μ‖ < 2500`, so every
eigenvalue `exp t * μ` of `diffSemidiscreteMatrix (diffFDMatrix 19 (π / 20)) t` lies in the open
left half-plane with modulus strictly bounded by `diffSpectralBound 2500 t`. -/
theorem diffFDMatrix_paper_19_spectrum {μ : ℂ} {v : Fin 19 → ℂ} (hv : v ≠ 0)
    (heig : (diffFDMatrix 19 (Real.pi / 20)).map Complex.ofReal *ᵥ v = μ • v) (t : ℝ) :
    μ.re < 0 ∧ ‖μ‖ < 2500 ∧ (Real.exp t * μ).re < 0 ∧
      ‖Real.exp t * μ‖ < diffSpectralBound 2500 t := by
  have hdx : Real.pi / 20 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have hre : μ.re < 0 := diffFDMatrix_eigenvalue_re_neg (by decide) hdx hv heig
  obtain ⟨hnorm, hbound⟩ := diffFDMatrix_paper_eigenvalue_norm_lt_2500 hv heig t
  have hre_scaled : ((Real.exp t : ℂ) * μ).re < 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simpa using mul_neg_of_pos_of_neg (Real.exp_pos t) hre
  have hnorm_scaled : ‖Real.exp t * μ‖ < diffSpectralBound 2500 t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact hbound
  exact ⟨hre, hnorm, hre_scaled, hnorm_scaled⟩

/-- Counterexamples showing `β = 1` in `diffBurstLength` fails `relaxStability` evaluated at
`T + τ`: (1) at the paper's exact diffusion parameters
`(ω = 1/20, dx = π/20, lamTilde = 2500, T = 0)` with `dT_bar = diffMacroStep`, and (2) even
with remainder `dT_bar = dT - τ` at `(ω = 101, dx = 1, lamTilde = 1/100, T = 0)`. -/
theorem diffBurstLength_beta_one_not_relaxStability :
    ¬ relaxStability (diffMacroStep (1 / 20) (Real.pi / 20) 0) (diffSpectralBound 2500) 0
        (diffBurstLength 1 (1 / 20) (Real.pi / 20) 2500 0) ∧
      ¬ relaxStability
        (diffMacroStep 101 1 0 - diffBurstLength 1 101 1 (1 / 100) 0)
        (diffSpectralBound (1 / 100)) 0 (diffBurstLength 1 101 1 (1 / 100) 0) := by
  have hint_exp : ∀ (c τ : ℝ),
      ∫ s in (0 : ℝ)..τ, diffSpectralBound c s = c * (Real.exp τ - 1) := by
    intro c τ
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun s : ℝ ↦ c * Real.exp s) (diffSpectralBound c x) x :=
      fun x _ ↦ (Real.hasDerivAt_exp x).const_mul c
    have hint_int : IntervalIntegrable (diffSpectralBound c) MeasureTheory.volume 0 τ :=
      (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 τ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
    simp; ring
  constructor
  · set p : ℝ := (1 / 20 : ℝ) * (Real.pi / 20) ^ 2 * 2500
    set τ : ℝ := diffBurstLength 1 (1 / 20) (Real.pi / 20) 2500 0
    have hτ_eq : τ = Real.log p / 2500 := by
      dsimp [τ]; rw [diffBurstLength_eq, Real.exp_zero, mul_one, one_div]; ring
    have hp_gt : Real.exp 1 < p := by
      have h1 : (45 / 16 : ℝ) < p := by dsimp [p]; nlinarith [Real.pi_gt_three]
      linarith [Real.exp_one_lt_d9]
    have hp_lt : p < Real.exp (6 / 5 : ℝ) := by
      have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
      have h1 : p < (311 / 100 : ℝ) := by dsimp [p]; nlinarith
      have h2 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
      have h3 : (315 / 100 : ℝ) < Real.exp 1 * Real.exp (1 / 5 : ℝ) := by
        nlinarith [Real.exp_one_gt_d9]
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.exp_add]
      linarith
    have hlog_gt : 1 < Real.log p := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hp_gt
    have hlog_lt : Real.log p < 6 / 5 := by
      rw [← Real.log_exp (6 / 5 : ℝ)]; exact Real.log_lt_log (by linarith [Real.exp_pos 1]) hp_lt
    have hτ_pos : 0 < τ := by rw [hτ_eq]; linarith
    have hτ_le1 : τ ≤ 1 := by rw [hτ_eq]; linarith
    have hexp_bnd : Real.exp τ ≤ 1 + τ + τ ^ 2 * 3 / 4 := by
      have hb := Real.exp_bound' hτ_pos.le hτ_le1 (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      linarith
    have h2500 : 2500 * (Real.exp τ - 1) ≤ Real.log p + 1875 * τ ^ 2 := by
      have hmul : 2500 * (Real.exp τ - 1) ≤ 2500 * τ + 1875 * τ ^ 2 := by linarith
      have hlog_eq : 2500 * τ = Real.log p := by rw [hτ_eq]; ring
      linarith
    have h1875 : 1875 * τ < 1 := by rw [hτ_eq]; linarith
    have hsq_lt : 1875 * τ ^ 2 < τ := by
      nlinarith
    have hpos_exp : 0 < τ + Real.log p - 2500 * (Real.exp τ - 1) := by linarith
    rw [relaxStability_iff, zero_add, hint_exp, diffSpectralBound]
    have hprod_eq : 2500 * Real.exp τ * diffMacroStep (1 / 20) (Real.pi / 20) 0 *
        Real.exp (-(2500 * (Real.exp τ - 1))) =
        Real.exp (τ + Real.log p - 2500 * (Real.exp τ - 1)) := by
      have hdT : diffMacroStep (1 / 20) (Real.pi / 20) 0 = p / 2500 := by
        dsimp [diffMacroStep, p]; rw [neg_zero, Real.exp_zero, mul_one]; ring
      have hp_exp : Real.exp (Real.log p) = p := Real.exp_log (lt_trans (Real.exp_pos 1) hp_gt)
      calc
        2500 * Real.exp τ * diffMacroStep (1 / 20) (Real.pi / 20) 0 *
            Real.exp (-(2500 * (Real.exp τ - 1)))
          = p * Real.exp τ * Real.exp (-(2500 * (Real.exp τ - 1))) := by
            rw [hdT]; ring
        _ = Real.exp (Real.log p) * Real.exp τ * Real.exp (-(2500 * (Real.exp τ - 1))) := by
            rw [hp_exp]
        _ = Real.exp (τ + Real.log p - 2500 * (Real.exp τ - 1)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hprod_eq]
    linarith [Real.one_lt_exp_iff.mpr hpos_exp]
  · set τ : ℝ := diffBurstLength 1 101 1 (1 / 100) 0
    have hτ_eq : τ = 100 * Real.log (101 / 100 : ℝ) := by
      dsimp [τ]; rw [diffBurstLength_eq, Real.exp_zero, mul_one]; norm_num
    have hlog_lt : Real.log (101 / 100 : ℝ) < 1 / 100 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100) (by norm_num)
      linarith
    have hlog_gt : (1 / 101 : ℝ) < Real.log (101 / 100 : ℝ) := by
      have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 101) (by norm_num)
      have hinv : Real.log (100 / 101 : ℝ) = -Real.log (101 / 100 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hτ_gt : (99 / 100 : ℝ) < τ := by rw [hτ_eq]; linarith
    have hτ_lt : τ < 1 := by rw [hτ_eq]; linarith
    have hτ_pos : 0 < τ := by linarith
    have hexp_ub : Real.exp τ ≤ 11 / 4 := by
      have hb := Real.exp_bound' hτ_pos.le hτ_lt.le (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      nlinarith
    have hexp_lb : (199 / 100 : ℝ) < Real.exp τ := by linarith [Real.add_one_le_exp τ]
    have hdT_eq : diffMacroStep 101 1 0 = 101 := by
      dsimp [diffMacroStep]; norm_num
    have hdTbar_gt : (100 : ℝ) < diffMacroStep 101 1 0 - τ := by rw [hdT_eq]; linarith
    have hexp_int : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 100 * (Real.exp τ - 1))) := by
      have hle : -(1 / 50 : ℝ) ≤ -(1 / 100 * (Real.exp τ - 1)) := by linarith
      exact le_trans (by linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]) (Real.exp_le_exp.mpr hle)
    rw [relaxStability_iff, zero_add, hint_exp, diffSpectralBound]
    have h1 : (199 / 100 : ℝ) < (1 / 100 : ℝ) * Real.exp τ * (diffMacroStep 101 1 0 - τ) := by
      nlinarith
    have h2 : 1 < ((1 / 100 : ℝ) * Real.exp τ * (diffMacroStep 101 1 0 - τ)) *
        Real.exp (-(1 / 100 * (Real.exp τ - 1))) := by
      have := mul_le_mul_of_nonneg_left hexp_int (by linarith : 0 ≤ (1 / 100 : ℝ) * Real.exp τ *
        (diffMacroStep 101 1 0 - τ))
      linarith
    linarith

/-- Repaired sufficient diffusion relaxation-time bound: for `1 < β`, `1 ≤ ω * dx^2 * lamTilde`,
positive `ω, dx^2, lamTilde`, and `β / (β - 1) ≤ lamTilde * exp T`, `τ = diffBurstLength β ω dx
lamTilde T` is nonnegative and satisfies `relaxStability dT_bar (diffSpectralBound lamTilde) T τ`
(evaluated at `T + τ`) for every remainder `dT_bar ≤ diffMacroStep ω dx T`. -/
theorem diffBurstLength_relaxStability {β ω dx lamTilde T dT_bar : ℝ}
    (hβ : 1 < β) (hω : 0 < ω) (hdx : dx ≠ 0) (hlam : 0 < lamTilde)
    (hprod : 1 ≤ ω * dx ^ 2 * lamTilde)
    (hreg : β / (β - 1) ≤ lamTilde * Real.exp T)
    (hle : dT_bar ≤ diffMacroStep ω dx T) :
    0 ≤ diffBurstLength β ω dx lamTilde T ∧
      relaxStability dT_bar (diffSpectralBound lamTilde) T
        (diffBurstLength β ω dx lamTilde T) := by
  set τ := diffBurstLength β ω dx lamTilde T
  set p := ω * dx ^ 2 * lamTilde
  have hlamT : 0 < diffSpectralBound lamTilde T := mul_pos hlam (Real.exp_pos T)
  have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg hprod
  have hτ_eq : τ = (β / diffSpectralBound lamTilde T) * Real.log p := by
    rw [show τ = diffBurstLength β ω dx lamTilde T from rfl, diffBurstLength_eq, diffSpectralBound]
  have hτ0 : 0 ≤ τ := by
    rw [hτ_eq]; exact mul_nonneg (div_nonneg (by linarith) hlamT.le) hlog_nonneg
  have hint : ∫ s in T..T + τ, diffSpectralBound lamTilde s =
      diffSpectralBound lamTilde T * (Real.exp τ - 1) := by
    have hderiv : ∀ x ∈ Set.uIcc T (T + τ),
        HasDerivAt (fun s : ℝ ↦ diffSpectralBound lamTilde s) (diffSpectralBound lamTilde x) x :=
      fun x _ ↦ (Real.hasDerivAt_exp x).const_mul lamTilde
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _), diffSpectralBound,
      diffSpectralBound, Real.exp_add]
    ring
  have hexp_ge : τ ≤ Real.exp τ - 1 := by linarith [Real.add_one_le_exp τ]
  have hint_ge : β * Real.log p ≤ ∫ s in T..T + τ, diffSpectralBound lamTilde s := by
    rw [hint]
    calc
      β * Real.log p = diffSpectralBound lamTilde T * τ := by
        rw [hτ_eq]; field_simp [hlamT.ne']
      _ ≤ diffSpectralBound lamTilde T * (Real.exp τ - 1) :=
        mul_le_mul_of_nonneg_left hexp_ge hlamT.le
  have hτ_le : τ ≤ (β - 1) * Real.log p := by
    have hdiv : β / diffSpectralBound lamTilde T ≤ β - 1 := by
      rw [div_le_iff₀ hlamT]
      have hmul := (div_le_iff₀ (sub_pos.mpr hβ)).mp hreg
      rw [diffSpectralBound]; linarith
    rw [hτ_eq]
    exact mul_le_mul_of_nonneg_right hdiv hlog_nonneg
  refine ⟨hτ0, ?_⟩
  rw [relaxStability_iff]
  have hp_pos : 0 < p := by positivity
  have hbound : diffSpectralBound lamTilde (T + τ) * diffMacroStep ω dx T *
      Real.exp (-∫ s in T..T + τ, diffSpectralBound lamTilde s) ≤ 1 := by
    have hprod_eq : diffSpectralBound lamTilde (T + τ) * diffMacroStep ω dx T =
        p * Real.exp τ := by
      calc
        diffSpectralBound lamTilde (T + τ) * diffMacroStep ω dx T
          = (diffMacroStep ω dx T * diffSpectralBound lamTilde T) * Real.exp τ := by
            rw [diffSpectralBound, diffSpectralBound, Real.exp_add]; ring
        _ = p * Real.exp τ := by rw [diffMacroStep_mul_diffSpectralBound]
    rw [hprod_eq, ← Real.exp_log hp_pos, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hnonneg : 0 ≤ diffSpectralBound lamTilde (T + τ) := mul_pos hlam (Real.exp_pos _) |>.le
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hnonneg)
    (Real.exp_pos _).le) hbound

/-- Section 6.2 benchmark specialization: at `β = 2`, `ω = 1/20`, `dx = π/20`, `lamTilde = 2500`,
and any `0 ≤ T`, the adaptive diffusion burst length satisfies `relaxStability` for every
extrapolation remainder `dT_bar ≤ diffMacroStep (1/20) (π/20) T`. -/
theorem diff_paper_params_relaxStability {T dT_bar : ℝ} (hT : 0 ≤ T)
    (hle : dT_bar ≤ diffMacroStep (1 / 20) (Real.pi / 20) T) :
    0 ≤ diffBurstLength 2 (1 / 20) (Real.pi / 20) 2500 T ∧
      relaxStability dT_bar (diffSpectralBound 2500) T
        (diffBurstLength 2 (1 / 20) (Real.pi / 20) 2500 T) := by
  have hdx : Real.pi / 20 ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
  have hexp : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hreg : (2 : ℝ) / (2 - 1) ≤ 2500 * Real.exp T := by linarith
  exact diffBurstLength_relaxStability (by norm_num) (by norm_num) hdx (by norm_num)
    diff_paper_params_prod_gt_one.le hreg hle

/-- For `0 < lamTilde`, the adaptive micro steps selected from `diffSpectralBound lamTilde` satisfy
the Forward Euler stability condition and are monotone non-increasing. -/
theorem diffAdaptiveMicroSteps_euler_stable {lamTilde T₀ : ℝ} (hlam : 0 < lamTilde) (j : ℕ) :
    |1 - diffSpectralBound lamTilde (adaptiveMicroTimes (diffSpectralBound lamTilde) T₀ j) *
        adaptiveMicroSteps (diffSpectralBound lamTilde) T₀ j| ≤ 1 ∧
      Antitone (adaptiveMicroSteps (diffSpectralBound lamTilde) T₀) := by
  have hpos : ∀ t ≥ T₀, 0 < diffSpectralBound lamTilde t := fun t _ ↦
    mul_pos hlam (Real.exp_pos t)
  have hmono : MonotoneOn (diffSpectralBound lamTilde) (Set.Ici T₀) := fun a _ b _ hab ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hlam.le
  exact ⟨adaptiveMicroSteps_euler_stable hpos hmono j, antitone_adaptiveMicroSteps hpos hmono⟩

end DiffusionPDE

section AirySystem

/-- First-order companion matrix `[[0, 1], [-t, 0]]` of the Airy system `u₁' = u₂, u₂' = -t u₁`. -/
noncomputable def airySystemMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-t, 0]]

/-- Right-hand side vector field `(u₂, -t * u₁)` of the first-order Airy ODE system. -/
def airySystemField (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (u.2, -t * u.1)

@[simp, grind =] lemma airySystemMatrix_apply (t : ℝ) (i j : Fin 2) :
    airySystemMatrix t i j = ![![0, 1], ![-t, 0]] i j := rfl

@[simp, grind =] lemma airySystemField_apply (t : ℝ) (u : ℝ × ℝ) :
    airySystemField t u = (u.2, -t * u.1) := rfl

/-- Matrix-vector action of `airySystemMatrix t` coincides with `airySystemField t`. -/
theorem airySystemMatrix_mulVec (t : ℝ) (u : ℝ × ℝ) :
    ((airySystemMatrix t).mulVec ![u.1, u.2] 0,
     (airySystemMatrix t).mulVec ![u.1, u.2] 1) = airySystemField t u := by
  simp [Matrix.mulVec]

/-- Real characteristic polynomial `det (λ I - airySystemMatrix t) = λ^2 + t`. -/
theorem det_airySystemMatrix_char (t lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - airySystemMatrix t) = lam ^ 2 + t := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Complex characteristic polynomial `det (μ I - airySystemMatrix t) = μ^2 + t`. -/
theorem det_airySystemMatrix_complex_char (t : ℝ) (μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (airySystemMatrix t).map Complex.ofReal) =
      μ ^ 2 + (t : ℂ) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- For `t > 0`, the complex instantaneous eigenvalues of `airySystemMatrix t` are `±i√t`. -/
theorem airySystemMatrix_complex_eigs_of_pos {t : ℝ} (ht : 0 < t) (μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (airySystemMatrix t).map Complex.ofReal) = 0 ↔
      μ = Complex.I * ↑(Real.sqrt t) ∨ μ = -Complex.I * ↑(Real.sqrt t) := by
  rw [det_airySystemMatrix_complex_char]
  have hsq : (Complex.I * ↑(Real.sqrt t)) ^ 2 = -(t : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt ht.le]; ring
  have hfac : μ ^ 2 + (t : ℂ) =
      (μ - Complex.I * ↑(Real.sqrt t)) * (μ + Complex.I * ↑(Real.sqrt t)) := by
    linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  simp [neg_mul]

/-- For `t > 0`, `airySystemMatrix t` has no real eigenvalues. -/
theorem airySystemMatrix_no_real_eig_of_pos {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - airySystemMatrix t) ≠ 0 := by
  rw [det_airySystemMatrix_char]
  nlinarith [sq_nonneg lam]

/-- For `t < 0`, the real instantaneous eigenvalues of `airySystemMatrix t` are `±√(-t)`. -/
theorem airySystemMatrix_real_eigs_of_neg {t : ℝ} (ht : t < 0) (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - airySystemMatrix t) = 0 ↔
      lam = Real.sqrt (-t) ∨ lam = -Real.sqrt (-t) := by
  rw [det_airySystemMatrix_char]
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (by linarith)
  have hfac : lam ^ 2 + t = (lam - Real.sqrt (-t)) * (lam + Real.sqrt (-t)) := by
    linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Exact analytical solution `π * (Bi'(0) Ai(-t) - Ai'(0) Bi(-t))` of `u'' + t u = 0` with
`u(0) = 1` and `u'(0) = 0`. -/
noncomputable def airyPaperSol (t : ℝ) : ℝ :=
  Real.pi * (deriv Real.airyBi 0 * Real.airyAi (-t) - deriv Real.airyAi 0 * Real.airyBi (-t))

lemma airyPaperSol_def (t : ℝ) :
    airyPaperSol t =
      Real.pi * (deriv Real.airyBi 0 * Real.airyAi (-t) - deriv Real.airyAi 0 * Real.airyBi (-t)) :=
  rfl

@[simp, grind =] lemma airyPaperSol_apply (t : ℝ) :
    airyPaperSol t =
      Real.pi * (deriv Real.airyBi 0 * Real.airyAi (-t) - deriv Real.airyAi 0 * Real.airyBi (-t)) :=
  rfl

/-- `airyPaperSol` is differentiable on `ℝ`. -/
theorem differentiable_airyPaperSol : Differentiable ℝ airyPaperSol := by
  have hAi : Differentiable ℝ (fun t : ℝ ↦ Real.airyAi (-t)) :=
    Real.differentiable_airyAi.comp differentiable_neg
  have hBi : Differentiable ℝ (fun t : ℝ ↦ Real.airyBi (-t)) :=
    Real.differentiable_airyBi.comp differentiable_neg
  exact ((hAi.const_mul _).sub (hBi.const_mul _)).const_mul Real.pi

/-- First derivative formula for `airyPaperSol`. -/
theorem deriv_airyPaperSol (t : ℝ) :
    deriv airyPaperSol t =
      Real.pi * (deriv Real.airyAi 0 * deriv Real.airyBi (-t) -
        deriv Real.airyBi 0 * deriv Real.airyAi (-t)) := by
  have hAi : HasDerivAt (fun τ : ℝ ↦ Real.airyAi (-τ)) (deriv Real.airyAi (-t) * (-1)) t :=
    (Real.differentiable_airyAi (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hBi : HasDerivAt (fun τ : ℝ ↦ Real.airyBi (-τ)) (deriv Real.airyBi (-t) * (-1)) t :=
    (Real.differentiable_airyBi (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hd : HasDerivAt airyPaperSol
      (Real.pi * (deriv Real.airyBi 0 * (deriv Real.airyAi (-t) * (-1)) -
        deriv Real.airyAi 0 * (deriv Real.airyBi (-t) * (-1)))) t :=
    ((hAi.const_mul (deriv Real.airyBi 0)).sub
      (hBi.const_mul (deriv Real.airyAi 0))).const_mul Real.pi
  rw [hd.deriv]
  ring

private lemma differentiable_deriv_airyAi_real : Differentiable ℝ (deriv Real.airyAi) :=
  ContDiff.differentiable_deriv_two (Real.contDiff_airyAi.of_le (by simp))

private lemma differentiable_deriv_airyBi_real : Differentiable ℝ (deriv Real.airyBi) :=
  ContDiff.differentiable_deriv_two (Real.contDiff_airyBi.of_le (by simp))

/-- `deriv airyPaperSol` is differentiable on `ℝ`. -/
theorem differentiable_deriv_airyPaperSol : Differentiable ℝ (deriv airyPaperSol) := by
  rw [funext deriv_airyPaperSol]
  have hAi : Differentiable ℝ (fun t : ℝ ↦ deriv Real.airyAi (-t)) :=
    differentiable_deriv_airyAi_real.comp differentiable_neg
  have hBi : Differentiable ℝ (fun t : ℝ ↦ deriv Real.airyBi (-t)) :=
    differentiable_deriv_airyBi_real.comp differentiable_neg
  exact ((hBi.const_mul _).sub (hAi.const_mul _)).const_mul Real.pi

/-- Initial value `airyPaperSol 0 = 1`, via `Real.wronskian_airyAi_airyBi 0`. -/
@[grind =] theorem airyPaperSol_zero : airyPaperSol 0 = 1 := by
  have hW := Real.wronskian_airyAi_airyBi 0
  rw [airyPaperSol_apply, neg_zero]
  calc
    Real.pi * (deriv Real.airyBi 0 * Real.airyAi 0 - deriv Real.airyAi 0 * Real.airyBi 0)
      = Real.pi * (Real.airyAi 0 * deriv Real.airyBi 0 - deriv Real.airyAi 0 * Real.airyBi 0) := by
        ring
    _ = Real.pi * (Real.pi)⁻¹ := by rw [hW]
    _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero

/-- Initial slope `deriv airyPaperSol 0 = 0`. -/
@[grind =] theorem deriv_airyPaperSol_zero : deriv airyPaperSol 0 = 0 := by
  rw [deriv_airyPaperSol, neg_zero, mul_comm (deriv Real.airyBi 0) (deriv Real.airyAi 0), sub_self,
    mul_zero]

/-- `airyPaperSol` solves the second-order Airy equation `u''(t) = -t * u(t)` on all of `ℝ`. -/
theorem deriv_deriv_airyPaperSol (t : ℝ) :
    deriv (deriv airyPaperSol) t = -t * airyPaperSol t := by
  have hAi : HasDerivAt (fun τ : ℝ ↦ deriv Real.airyAi (-τ))
      (deriv (deriv Real.airyAi) (-t) * (-1)) t :=
    (differentiable_deriv_airyAi_real (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hBi : HasDerivAt (fun τ : ℝ ↦ deriv Real.airyBi (-τ))
      (deriv (deriv Real.airyBi) (-t) * (-1)) t :=
    (differentiable_deriv_airyBi_real (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hd : HasDerivAt (deriv airyPaperSol)
      (Real.pi * (deriv Real.airyAi 0 * (deriv (deriv Real.airyBi) (-t) * (-1)) -
        deriv Real.airyBi 0 * (deriv (deriv Real.airyAi) (-t) * (-1)))) t := by
    rw [funext deriv_airyPaperSol]
    exact ((hBi.const_mul (deriv Real.airyAi 0)).sub
      (hAi.const_mul (deriv Real.airyBi 0))).const_mul Real.pi
  rw [hd.deriv, Real.deriv_deriv_airyAi, Real.deriv_deriv_airyBi, airyPaperSol_apply]
  ring

/-- `(airyPaperSol t, deriv airyPaperSol t)` solves the first-order Airy ODE system. -/
theorem hasDerivAt_airyPaperSol_system (t : ℝ) :
    HasDerivAt (fun τ ↦ (airyPaperSol τ, deriv airyPaperSol τ))
      (airySystemField t (airyPaperSol t, deriv airyPaperSol t)) t := by
  have h1 := (differentiable_airyPaperSol t).hasDerivAt
  have h2 := (differentiable_deriv_airyPaperSol t).hasDerivAt
  rw [deriv_deriv_airyPaperSol t] at h2
  exact h1.prodMk h2

/-- Any twice-differentiable solution of `u''(t) = -t * u(t)` with `u(0) = 1` and `u'(0) = 0`
coincides globally with `airyPaperSol`. -/
theorem eq_airyPaperSol_of_deriv_deriv_eq {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hode : ∀ t : ℝ, deriv (deriv u) t = -t * u t)
    (hu0 : u 0 = 1) (hu'0 : deriv u 0 = 0) (t : ℝ) :
    u t = airyPaperSol t := by
  let y : ℝ → ℝ := fun x ↦ u (-x)
  have hy : Differentiable ℝ y := hu.comp differentiable_neg
  have hdy : deriv y = fun x ↦ -deriv u (-x) := funext fun x ↦ by
    have hd : HasDerivAt y (deriv u (-x) * (-1)) x :=
      (hu (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    linarith [hd.deriv]
  have hy' : Differentiable ℝ (deriv y) := by
    rw [hdy]; exact (hu'.comp differentiable_neg).neg
  have hy_ode : ∀ x : ℝ, deriv (deriv y) x = x * y x := fun x ↦ by
    rw [hdy]
    have hd : HasDerivAt (fun ξ ↦ -deriv u (-ξ)) (-(deriv (deriv u) (-x) * (-1))) x :=
      ((hu' (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    rw [hd.deriv, hode (-x)]
    change -(-(-x) * u (-x) * -1) = x * u (-x)
    ring
  obtain ⟨⟨c₁, c₂⟩, hc, _⟩ := Real.existsUnique_airyAi_airyBi_of_deriv_deriv_eq hy hy' hy_ode
  have hy0 : y 0 = 1 := by simp [y, hu0]
  have hdy0 : deriv y 0 = 0 := by simp [hdy, hu'0]
  have h0 : c₁ * Real.airyAi 0 + c₂ * Real.airyBi 0 = 1 := by simpa [hy0] using (hc 0).symm
  have hder0 : c₁ * deriv Real.airyAi 0 + c₂ * deriv Real.airyBi 0 = 0 := by
    have hd := (((Real.differentiable_airyAi 0).hasDerivAt.const_mul c₁).add
      ((Real.differentiable_airyBi 0).hasDerivAt.const_mul c₂)).deriv
    have hfun : ((fun x ↦ c₁ * Real.airyAi x) + (fun x ↦ c₂ * Real.airyBi x)) = y :=
      funext fun x ↦ (hc x).symm
    rw [hfun, hdy0] at hd
    exact hd.symm
  have hW := Real.wronskian_airyAi_airyBi 0
  have hpi : Real.pi * (Real.pi)⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hc₁ : c₁ = Real.pi * deriv Real.airyBi 0 := by
    linear_combination
      Real.pi * deriv Real.airyBi 0 * h0 - Real.pi * Real.airyBi 0 * hder0 -
        c₁ * Real.pi * hW - c₁ * hpi
  have hc₂ : c₂ = -Real.pi * deriv Real.airyAi 0 := by
    linear_combination
      Real.pi * Real.airyAi 0 * hder0 - Real.pi * deriv Real.airyAi 0 * h0 -
        c₂ * Real.pi * hW - c₂ * hpi
  calc
    u t = y (-t) := by simp [y]
    _ = c₁ * Real.airyAi (-t) + c₂ * Real.airyBi (-t) := hc (-t)
    _ = airyPaperSol t := by rw [hc₁, hc₂, airyPaperSol_apply]; ring

/-- Global existence and uniqueness of the twice-differentiable solution of `u'' + t u = 0` with
`u(0) = 1` and `u'(0) = 0` on `ℝ`. -/
theorem existsUnique_airyPaperSol :
    ∃! u : ℝ → ℝ, Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
      (∀ t : ℝ, deriv (deriv u) t = -t * u t) ∧ u 0 = 1 ∧ deriv u 0 = 0 :=
  ⟨airyPaperSol,
    ⟨differentiable_airyPaperSol, differentiable_deriv_airyPaperSol,
      deriv_deriv_airyPaperSol, airyPaperSol_zero, deriv_airyPaperSol_zero⟩,
    fun _ ⟨hu, hu', hode, hu0, hu'0⟩ ↦
      funext (eq_airyPaperSol_of_deriv_deriv_eq hu hu' hode hu0 hu'0)⟩

/-- With `l = 1` and `M₀ = 0` (single Forward Euler micro step per macro step), a GPI macro step
applied to `airySystemField` reduces directly to `forwardEulerStep (airySystemField t₀) ΔT u₀`.
-/
theorem airy_gpiMacroStep_one_zero_euler (t₀ ΔT : ℝ) (δ : Fin 1 → ℝ) (u₀ : ℝ × ℝ)
    (hlast : δ 0 ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep airySystemField) 1 t₀ (fun _ ↦ ΔT) (fun _ ↦ 0)
        (fun _ ↦ δ) u₀ =
      forwardEulerStep (airySystemField t₀) ΔT u₀ :=
  gpiMacroStep_one_zero_euler airySystemField t₀ (fun _ ↦ ΔT) δ u₀ hlast

end AirySystem

end Papers.arxiv_2608_02419
