module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailun Jian, Xun Li, Weigang Sun, Gaohang
   Yu, "Explicit Convergence Regions of PID-Damped Accelerated Gradient Methods in Nonconvex
   Optimization", arXiv:2606.07340 (v1), https://arxiv.org/abs/2606.07340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07340.Defs
public import PaperLib.Optimization.Control.DiscreteKYP
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Linear Convergence via the Discrete-Time KYP Lemma

Formalization of Section 2.2 ("Linear Convergence via the KYP Lemma",
`\label{sec:lyapunov_stability}`) and its relaxed-system counterpart from `arXiv:2606.07340v1`:

1. **Kronecker-decoupled LTI state-space model** (`flattenState`, `kronecker_one_mulVec`,
   `pidStateTraj`, `unrelaxedEquil`, `relaxedEquil`, `pidStateTraj_kronecker_step`,
   `relaxedTraj_kronecker_step`): block-vector action of $\mathbf{A} \otimes \mathbf{I}_d$ and
   verification of `\eqref{eq:LTI_model}` for both the unrelaxed and relaxed trajectories.
2. **Regularity Condition quadratic constraints** (`lemma1_quad_constraint_of_rc_ineq`,
   `lemma1_quad_constraint`, `relaxed_quad_constraint_of_rc_ineq`, `relaxed_quad_constraint`):
   sector quadratic constraints `\eqref{eq:wrc}` and `\eqref{eq:relaxed_qc}` around a stationary
   point $\boldsymbol{x}_*$.
3. **Lyapunov quadratic form and condition number** (`lyapVal`, `lyapVal_eq_kronecker`,
   `minEig`, `maxEig`, `condNum`, `one_le_condNum`, `pos_condNum`,
   `minEig_mul_norm_sq_le_lyapVal`, `lyapVal_le_maxEig_mul_norm_sq`): spectral Rayleigh-quotient
   bounds `\eqref{eq:Ray}` via the orthonormal eigenbasis of $\mathbf{P} \succ 0$.
4. **LMI stability certificate** (`lmiSupplyMat`, `decayLMI`, `UnrelaxedLMIHolds`,
   `RelaxedLMIHolds`, `lemma2_stability`, `lemma2_relaxed_stability`): one-step Lyapunov
   contraction $V(\boldsymbol{\phi}_{k+1}) \le \rho^2 V(\boldsymbol{\phi}_k)$ and state-norm
   decay $\|\boldsymbol{\phi}_k - \boldsymbol{\phi}_*\|^2 \le \kappa(\mathbf{P})\rho^{2k}
   \|\boldsymbol{\phi}_0 - \boldsymbol{\phi}_*\|^2$ for $\rho \in (0, 1]$.
5. **Discrete-time KYP lemma and KYPC corollary** (`lemma3_kyp`, `SatisfiesKYPC`, `coro1_kypc`,
   `exists_rho_lt_one_of_strict_LMI`): frequency-domain to LMI equivalence and strict
   contraction-rate perturbation $\rho \in (0, 1)$.

## Main declarations

- `flattenState`, `kronecker_one_mulVec`, `pidStateTraj`, `unrelaxedEquil`, `relaxedEquil`,
  `pidStateTraj_kronecker_step`, `relaxedTraj_kronecker_step`.
- `lemma1_quad_constraint_of_rc_ineq`, `lemma1_quad_constraint`,
  `relaxed_quad_constraint_of_rc_ineq`, `relaxed_quad_constraint`.
- `lyapVal`, `lyapVal_eq_kronecker`, `minEig`, `maxEig`, `condNum`, `one_le_condNum`,
  `pos_condNum`, `minEig_mul_norm_sq_le_lyapVal`, `lyapVal_le_maxEig_mul_norm_sq`.
- `lmiSupplyMat`, `decayLMI`, `UnrelaxedLMIHolds`, `RelaxedLMIHolds`, `lemma2_stability`,
  `lemma2_relaxed_stability`.
- `lemma3_kyp`, `SatisfiesKYPC`, `coro1_kypc`, `exists_rho_lt_one_of_strict_LMI`.

## Source correspondence

Anchored to `autosam.tex` (`arXiv:2606.07340v1`):
- `\eqref{eq:LTI_model}`–`\eqref{eq:matrix}`: `flattenState`, `kronecker_one_mulVec`,
  `pidStateTraj`, `unrelaxedEquil`, `relaxedEquil`, `pidStateTraj_kronecker_step`,
  `relaxedTraj_kronecker_step`.
- `\label{lem:quad_constraint}`, `\eqref{eq:wrc}`: `lemma1_quad_constraint_of_rc_ineq`,
  `lemma1_quad_constraint`.
- `\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`: `relaxed_quad_constraint_of_rc_ineq`,
  `relaxed_quad_constraint`.
- `\label{lem:stability}`, `\eqref{eq:LMI}`, `\eqref{eq:Ray}`: `lyapVal`, `lyapVal_eq_kronecker`,
  `minEig`, `maxEig`, `condNum`, `UnrelaxedLMIHolds`, `RelaxedLMIHolds`, `lemma2_stability`,
  `lemma2_relaxed_stability`.
- `\label{lem:kyp}`, `\eqref{eq:FDI}`, `\eqref{eq:LMI_generic}`: `lemma3_kyp`.
- `\label{coro:kypc}`: `SatisfiesKYPC`, `coro1_kypc`, `exists_rho_lt_one_of_strict_LMI`.
-/

public section

open scoped RealInnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2606_07340

section KroneckerDynamics

/-- Flattens a tuple of $m$ vectors in $\mathbb{R}^d$ into a single block vector in
$\mathbb{R}^{md}$ indexed by $\mathrm{Fin}\,m \times \mathrm{Fin}\,d$. -/
def flattenState {m d : ℕ} (phi : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m × Fin d → ℝ :=
  fun p ↦ phi p.1 p.2

@[simp]
theorem flattenState_apply {m d : ℕ} (phi : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (j : Fin d) :
    flattenState phi (i, j) = phi i j := by
  unfold flattenState
  rfl

private theorem kronecker_one_mulVec_aux {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (phi : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin m) (j : Fin d) :
    (Matrix.kronecker A (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState phi) (i, j) =
      ∑ k : Fin n, A i k * phi k j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply, flattenState_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Ne.symm hlj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Coordinate-wise block action of $\mathbf{A} \otimes \mathbf{I}_d$ on a flattened state
vector: $((\mathbf{A} \otimes \mathbf{I}_d)\boldsymbol{\phi})_{i, j} =
\sum_k A_{ik}\boldsymbol{\phi}_{k, j}$. -/
theorem kronecker_one_mulVec {m d : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (phi : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) (j : Fin d) :
    (Matrix.kronecker A (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState phi) (i, j) =
      ∑ k : Fin m, A i k * phi k j :=
  kronecker_one_mulVec_aux A phi i j

/-- Augmented three-dimensional state trajectory
$\boldsymbol{\phi}_k = [\boldsymbol{x}_k^\top, \boldsymbol{x}_{k-1}^\top,
\boldsymbol{u}_{k-1}^\top]^\top$ of the unified PID-damped system (`\eqref{eq:unified_sys}`). -/
noncomputable def pidStateTraj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PIDParams)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) : Fin 3 → EuclideanSpace ℝ (Fin d) :=
  let st := pidTraj f p x0 xm1 k
  ![st.1, st.2.1, st.2.2]

@[simp]
theorem pidStateTraj_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PIDParams)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    pidStateTraj f p x0 xm1 k =
      let st := pidTraj f p x0 xm1 k
      ![st.1, st.2.1, st.2.2] := by
  unfold pidStateTraj
  rfl

/-- Equilibrium state $\boldsymbol{\phi}_* = [\boldsymbol{x}_*^\top, \boldsymbol{x}_*^\top,
\mathbf{0}^\top]^\top \in (\mathbb{R}^d)^3$ of the unrelaxed LTI model (`\eqref{eq:LTI_model}`).
-/
def unrelaxedEquil {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → EuclideanSpace ℝ (Fin d) :=
  ![xStar, xStar, 0]

@[simp]
theorem unrelaxedEquil_apply {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    unrelaxedEquil xStar = ![xStar, xStar, 0] := by
  unfold unrelaxedEquil
  rfl

/-- Equilibrium state $\boldsymbol{\phi}_* = [\boldsymbol{x}_*^\top, \boldsymbol{x}_*^\top,
(-\delta\boldsymbol{x}_*)^\top]^\top \in (\mathbb{R}^d)^3$ of the relaxed LTI model
(`\eqref{eq:relaxed_matrices}`). -/
def relaxedEquil {d : ℕ} (δ : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    Fin 3 → EuclideanSpace ℝ (Fin d) :=
  ![xStar, xStar, (-δ) • xStar]

@[simp]
theorem relaxedEquil_apply {d : ℕ} (δ : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    relaxedEquil δ xStar = ![xStar, xStar, (-δ) • xStar] := by
  unfold relaxedEquil
  rfl

private theorem unrelaxed_coord_step {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PIDParams)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := pidStateTraj f p x0 xm1
    let yk := pidQuery p (phi k 0) (phi k 1)
    let uk := gradient f yk
    (∀ i : Fin 3, phi (k + 1) i = ∑ r : Fin 3, sysA p i r • phi k r + sysB p i 0 • uk) ∧
      yk = ∑ r : Fin 3, sysC p 0 r • phi k r + sysD 0 0 • uk := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · ext j
      rw [pidStateTraj_apply, pidStateTraj_apply]
      simp only [Fin.zero_eta, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      change ((1 + p.β) * (pidTraj f p x0 xm1 k).1.ofLp j -
          p.β * (pidTraj f p x0 xm1 k).2.1.ofLp j -
          (p.α + p.γ) * (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
            (pidTraj f p x0 xm1 k).2.1)).ofLp j) + p.γ * (pidTraj f p x0 xm1 k).2.2.ofLp j =
        (1 + p.β) * (pidTraj f p x0 xm1 k).1.ofLp j + -p.β * (pidTraj f p x0 xm1 k).2.1.ofLp j +
          p.γ * (pidTraj f p x0 xm1 k).2.2.ofLp j +
          -(p.α + p.γ) * (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
            (pidTraj f p x0 xm1 k).2.1)).ofLp j
      ring
    · ext j
      rw [pidStateTraj_apply, pidStateTraj_apply]
      simp only [Fin.mk_one, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      change (pidTraj f p x0 xm1 k).1.ofLp j =
        1 * (pidTraj f p x0 xm1 k).1.ofLp j + 0 * (pidTraj f p x0 xm1 k).2.1.ofLp j +
          0 * (pidTraj f p x0 xm1 k).2.2.ofLp j +
          0 * (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
            (pidTraj f p x0 xm1 k).2.1)).ofLp j
      ring
    · ext j
      rw [pidStateTraj_apply, pidStateTraj_apply]
      simp only [Fin.reduceFinMk, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      change (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
          (pidTraj f p x0 xm1 k).2.1)).ofLp j =
        0 * (pidTraj f p x0 xm1 k).1.ofLp j + 0 * (pidTraj f p x0 xm1 k).2.1.ofLp j +
          0 * (pidTraj f p x0 xm1 k).2.2.ofLp j +
          1 * (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
            (pidTraj f p x0 xm1 k).2.1)).ofLp j
      ring
  · ext j
    rw [pidStateTraj_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (1 + p.βHat) * (pidTraj f p x0 xm1 k).1.ofLp j -
        p.βHat * (pidTraj f p x0 xm1 k).2.1.ofLp j =
      (1 + p.βHat) * (pidTraj f p x0 xm1 k).1.ofLp j +
        -p.βHat * (pidTraj f p x0 xm1 k).2.1.ofLp j +
        0 * (pidTraj f p x0 xm1 k).2.2.ofLp j +
        0 * (gradient f (pidQuery p (pidTraj f p x0 xm1 k).1
          (pidTraj f p x0 xm1 k).2.1)).ofLp j
    ring

private theorem unrelaxed_equil_coord_step {d : ℕ} (p : PIDParams)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    let phiStar := unrelaxedEquil xStar
    (∀ i : Fin 3, phiStar i = ∑ r : Fin 3, sysA p i r • phiStar r + sysB p i 0 • (0 : _)) ∧
      xStar = ∑ r : Fin 3, sysC p 0 r • phiStar r + sysD 0 0 • (0 : _) := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · ext j
      rw [unrelaxedEquil_apply]
      simp only [Fin.zero_eta, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      change xStar.ofLp j =
        (1 + p.β) * xStar.ofLp j + -p.β * xStar.ofLp j + p.γ * 0 + -(p.α + p.γ) * 0
      ring
    · ext j
      rw [unrelaxedEquil_apply]
      simp only [Fin.mk_one, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      change xStar.ofLp j = 1 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * 0 + 0 * 0
      ring
    · ext j
      rw [unrelaxedEquil_apply]
      simp only [Fin.reduceFinMk, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      change (0 : ℝ) = 0 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * 0 + 1 * 0
      ring
  · ext j
    rw [unrelaxedEquil_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    change xStar.ofLp j =
      (1 + p.βHat) * xStar.ofLp j + -p.βHat * xStar.ofLp j + 0 * 0 + 0 * 0
    ring

private theorem relaxed_coord_step {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β γ δ : ℝ) (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := relaxedTraj f α β γ δ x0 xm1
    let yk := phi k 0
    let vk := relaxedFeedback f γ δ yk
    (∀ i : Fin 3,
      phi (k + 1) i = ∑ r : Fin 3, relaxedA α β γ δ i r • phi k r + relaxedB α γ i 0 • vk) ∧
      yk = ∑ r : Fin 3, relaxedC 0 r • phi k r + relaxedD 0 0 • vk := by
  dsimp only
  refine ⟨fun _ ↦ rfl, ?_⟩
  ext j
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (relaxedTraj f α β γ δ x0 xm1 k 0).ofLp j =
    1 * (relaxedTraj f α β γ δ x0 xm1 k 0).ofLp j +
      0 * (relaxedTraj f α β γ δ x0 xm1 k 1).ofLp j +
      0 * (relaxedTraj f α β γ δ x0 xm1 k 2).ofLp j +
      0 * (relaxedFeedback f γ δ (relaxedTraj f α β γ δ x0 xm1 k 0)).ofLp j
  ring

private theorem relaxed_equil_coord_step {d : ℕ} (α β γ δ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    let phiStar := relaxedEquil δ xStar
    let vStar := (-δ) • xStar
    (∀ i : Fin 3,
      phiStar i = ∑ r : Fin 3, relaxedA α β γ δ i r • phiStar r + relaxedB α γ i 0 • vStar) ∧
      xStar = ∑ r : Fin 3, relaxedC 0 r • phiStar r + relaxedD 0 0 • vStar := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · ext j
      rw [relaxedEquil_apply]
      simp only [Fin.zero_eta, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      change xStar.ofLp j =
        (1 + β + ((α + γ) * δ) / γ) * xStar.ofLp j + -(β + δ) * xStar.ofLp j +
          -1 * (-δ * xStar.ofLp j) + ((α + γ) / γ) * (-δ * xStar.ofLp j)
      ring
    · ext j
      rw [relaxedEquil_apply]
      simp only [Fin.mk_one, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      change xStar.ofLp j =
        1 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * (-δ * xStar.ofLp j) + 0 * (-δ * xStar.ofLp j)
      ring
    · ext j
      rw [relaxedEquil_apply]
      simp only [Fin.reduceFinMk, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      change -δ * xStar.ofLp j =
        0 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * (-δ * xStar.ofLp j) + 1 * (-δ * xStar.ofLp j)
      ring
  · ext j
    rw [relaxedEquil_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change xStar.ofLp j =
      1 * xStar.ofLp j + 0 * xStar.ofLp j + 0 * (-δ * xStar.ofLp j) + 0 * (-δ * xStar.ofLp j)
    ring

/-- Kronecker-decoupled LTI state-space update (`\eqref{eq:LTI_model}`, `\eqref{eq:matrix}`) for
the unrelaxed PID trajectory:
$\boldsymbol{\phi}_{k+1} = (\mathbf{A}\otimes \mathbf{I}_d)\boldsymbol{\phi}_k +
(\mathbf{B}\otimes \mathbf{I}_d)\boldsymbol{u}_k$ and
$\boldsymbol{y}_k = (\mathbf{C}\otimes \mathbf{I}_d)\boldsymbol{\phi}_k +
(\mathbf{D}\otimes \mathbf{I}_d)\boldsymbol{u}_k$. -/
theorem pidStateTraj_kronecker_step {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : PIDParams)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := pidStateTraj f p x0 xm1
    let yk := pidQuery p (phi k 0) (phi k 1)
    let uk := gradient f yk
    flattenState (phi (k + 1)) =
        Matrix.kronecker (sysA p) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState (phi k) +
          Matrix.kronecker (sysB p) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState (![uk] : Fin 1 → EuclideanSpace ℝ (Fin d)) ∧
      flattenState (![yk] : Fin 1 → EuclideanSpace ℝ (Fin d)) =
        Matrix.kronecker (sysC p) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState (phi k) +
          Matrix.kronecker sysD (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState (![uk] : Fin 1 → EuclideanSpace ℝ (Fin d)) := by
  dsimp only
  obtain ⟨hstate, hout⟩ := unrelaxed_coord_step f p x0 xm1 k
  refine ⟨funext fun ⟨i, j⟩ ↦ ?_, funext fun ⟨i, j⟩ ↦ ?_⟩
  · simp only [Pi.add_apply, flattenState_apply, kronecker_one_mulVec_aux, Fin.sum_univ_one,
      Matrix.cons_val_zero]
    rw [hstate i]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  · fin_cases i
    simp only [Fin.zero_eta, Pi.add_apply, flattenState_apply, Matrix.cons_val_zero,
      kronecker_one_mulVec_aux, Fin.sum_univ_one]
    conv_lhs => rw [hout]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Kronecker-decoupled LTI state-space update (`\eqref{eq:LTI_model}`,
`\eqref{eq:relaxed_matrices}`) for the relaxed trajectory with $\boldsymbol{y}_k =
\boldsymbol{\phi}_k(0)$ and $\boldsymbol{v}_k = -\gamma\nabla f(\boldsymbol{y}_k) -
\delta\boldsymbol{y}_k$. -/
theorem relaxedTraj_kronecker_step {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β γ δ : ℝ) (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := relaxedTraj f α β γ δ x0 xm1
    let yk := phi k 0
    let vk := relaxedFeedback f γ δ yk
    flattenState (phi (k + 1)) =
        Matrix.kronecker (relaxedA α β γ δ) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState (phi k) +
          Matrix.kronecker (relaxedB α γ) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState (![vk] : Fin 1 → EuclideanSpace ℝ (Fin d)) ∧
      flattenState (![yk] : Fin 1 → EuclideanSpace ℝ (Fin d)) =
        Matrix.kronecker relaxedC (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState (phi k) +
          Matrix.kronecker relaxedD (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
            flattenState (![vk] : Fin 1 → EuclideanSpace ℝ (Fin d)) := by
  dsimp only
  obtain ⟨hstate, hout⟩ := relaxed_coord_step f α β γ δ x0 xm1 k
  refine ⟨funext fun ⟨i, j⟩ ↦ ?_, funext fun ⟨i, j⟩ ↦ ?_⟩
  · simp only [Pi.add_apply, flattenState_apply, kronecker_one_mulVec_aux, Fin.sum_univ_one,
      Matrix.cons_val_zero]
    rw [hstate i]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  · fin_cases i
    simp only [Fin.zero_eta, Pi.add_apply, flattenState_apply, Matrix.cons_val_zero,
      kronecker_one_mulVec_aux, Fin.sum_univ_one]
    conv_lhs => rw [hout]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

end KroneckerDynamics

section LyapunovQuadraticForm

/-- Lyapunov quadratic form $V(\boldsymbol{\phi}) =
\sum_{i=1}^m \sum_{j=1}^m P_{ij} \langle \boldsymbol{\phi}_i, \boldsymbol{\phi}_j \rangle =
\boldsymbol{\phi}^\top (\mathbf{P} \otimes \mathbf{I}_d) \boldsymbol{\phi}$ (`\eqref{eq:Ray}`).
-/
noncomputable def lyapVal {m d : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (phi : Fin m → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, P i j * ⟪phi i, phi j⟫

/-- Definitional unfolding of `lyapVal`. -/
theorem lyapVal_def {m d : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (phi : Fin m → EuclideanSpace ℝ (Fin d)) :
    lyapVal P phi = ∑ i : Fin m, ∑ j : Fin m, P i j * ⟪phi i, phi j⟫ := by
  unfold lyapVal
  rfl

/-- Kronecker-product representation of `lyapVal`:
$V(\boldsymbol{\phi}) = \boldsymbol{\phi}^\top (\mathbf{P} \otimes \mathbf{I}_d)\boldsymbol{\phi}$.
-/
theorem lyapVal_eq_kronecker {m d : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (phi : Fin m → EuclideanSpace ℝ (Fin d)) :
    lyapVal P phi =
      dotProduct (flattenState phi)
        (Matrix.kronecker P (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState phi) := by
  rw [lyapVal_def]
  simp only [dotProduct, Fintype.sum_prod_type, flattenState_apply, kronecker_one_mulVec]
  calc ∑ i : Fin m, ∑ k : Fin m, P i k * ⟪phi i, phi k⟫
      = ∑ i : Fin m, ∑ k : Fin m, P i k * ∑ j : Fin d, phi i j * phi k j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin d, phi i j * (P i k * phi k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin m, ∑ j : Fin d, ∑ k : Fin m, phi i j * (P i k * phi k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin d, phi i j * ∑ k : Fin m, P i k * phi k j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]

/-- Minimum eigenvalue $\lambda_{\min}(\mathbf{P})$ of a $3 \times 3$ positive definite matrix
$\mathbf{P} \succ 0$ (`\eqref{eq:Ray}`). -/
noncomputable def minEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ hP.1.eigenvalues i)

/-- Maximum eigenvalue $\lambda_{\max}(\mathbf{P})$ of a $3 \times 3$ positive definite matrix
$\mathbf{P} \succ 0$ (`\eqref{eq:Ray}`). -/
noncomputable def maxEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ hP.1.eigenvalues i)

theorem minEig_le_eigenvalues (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) (i : Fin 3) :
    minEig P hP ≤ hP.1.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem eigenvalues_le_maxEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) (i : Fin 3) :
    hP.1.eigenvalues i ≤ maxEig P hP :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem pos_minEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    0 < minEig P hP :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hP.eigenvalues_pos i

theorem minEig_le_maxEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    minEig P hP ≤ maxEig P hP :=
  le_trans (minEig_le_eigenvalues P hP 0) (eigenvalues_le_maxEig P hP 0)

theorem pos_maxEig (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    0 < maxEig P hP :=
  lt_of_lt_of_le (pos_minEig P hP) (minEig_le_maxEig P hP)

/-- Condition number $\kappa(\mathbf{P}) = \lambda_{\max}(\mathbf{P}) / \lambda_{\min}(\mathbf{P})$
of a $3 \times 3$ positive definite matrix $\mathbf{P} \succ 0$ (`\label{lem:stability}`). -/
noncomputable def condNum (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) : ℝ :=
  maxEig P hP / minEig P hP

/-- Definitional unfolding of `condNum`. -/
theorem condNum_def (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    condNum P hP = maxEig P hP / minEig P hP := by
  unfold condNum
  rfl

theorem one_le_condNum (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    1 ≤ condNum P hP :=
  (one_le_div (pos_minEig P hP)).mpr (minEig_le_maxEig P hP)

theorem pos_condNum (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) :
    0 < condNum P hP :=
  lt_of_lt_of_le zero_lt_one (one_le_condNum P hP)

private theorem quad_form_eq_sum_eigenvalues (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (v : EuclideanSpace ℝ (Fin 3)) :
    let b := hP.1.eigenvectorBasis
    dotProduct v.ofLp (P *ᵥ v.ofLp) =
      ∑ r : Fin 3, hP.1.eigenvalues r * (b.repr v r) ^ 2 := by
  dsimp only
  set b := hP.1.eigenvectorBasis
  have hv : v = ∑ r : Fin 3, (b.repr v r) • b r := (b.sum_repr v).symm
  have hPv : P *ᵥ v.ofLp = ∑ r : Fin 3, (b.repr v r * hP.1.eigenvalues r) • (b r).ofLp := by
    conv_lhs => rw [hv]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [b]
    rw [hP.1.mulVec_eigenvectorBasis r]
    simp only [smul_smul]
  have hdot_inner : ∀ u w : EuclideanSpace ℝ (Fin 3), dotProduct u.ofLp w.ofLp = ⟪u, w⟫ := by
    intro u w
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm, dotProduct]
  calc dotProduct v.ofLp (P *ᵥ v.ofLp)
      = dotProduct (∑ r : Fin 3, (b.repr v r) • b r).ofLp
          (∑ s : Fin 3, (b.repr v s * hP.1.eigenvalues s) • b s).ofLp := by
          rw [← hv, hPv]
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    _ = ⟪∑ r : Fin 3, (b.repr v r) • b r,
          ∑ s : Fin 3, (b.repr v s * hP.1.eigenvalues s) • b s⟫ :=
          hdot_inner _ _
    _ = ∑ r : Fin 3, ∑ s : Fin 3,
          (b.repr v r) * ((b.repr v s * hP.1.eigenvalues s) * ⟪b r, b s⟫) := by
          simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
    _ = ∑ r : Fin 3, hP.1.eigenvalues r * (b.repr v r) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r]
            ring
          · intro s _ hsr
            simp [b.orthonormal.2 (Ne.symm hsr)]
          · intro hr
            exact False.elim (hr (Finset.mem_univ r))

private theorem norm_sq_eq_sum_repr_sq (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (v : EuclideanSpace ℝ (Fin 3)) :
    let b := hP.1.eigenvectorBasis
    ‖v‖ ^ 2 = ∑ r : Fin 3, (b.repr v r) ^ 2 := by
  intro b
  have h1 := b.repr.norm_map v
  rw [← h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private theorem rayleigh_bounds_vec (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (v : EuclideanSpace ℝ (Fin 3)) :
    minEig P hP * ‖v‖ ^ 2 ≤ dotProduct v.ofLp (P *ᵥ v.ofLp) ∧
      dotProduct v.ofLp (P *ᵥ v.ofLp) ≤ maxEig P hP * ‖v‖ ^ 2 := by
  rw [quad_form_eq_sum_eigenvalues P hP v, norm_sq_eq_sum_repr_sq P hP v,
    Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun r _ ↦ ?_, Finset.sum_le_sum fun r _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (minEig_le_eigenvalues P hP r) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig P hP r) (sq_nonneg _)

private theorem lyapVal_fin3_sum_coords {d : ℕ} (P : Matrix (Fin 3) (Fin 3) ℝ)
    (phi : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    lyapVal P phi =
      ∑ j : Fin d,
        let vj : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ phi i j)
        dotProduct vj.ofLp (P *ᵥ vj.ofLp) := by
  rw [lyapVal_def]
  calc ∑ i : Fin 3, ∑ k : Fin 3, P i k * ⟪phi i, phi k⟫
      = ∑ i : Fin 3, ∑ k : Fin 3, P i k * ∑ j : Fin d, phi i j * phi k j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin d, phi i j * (P i k * phi k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin 3, ∑ j : Fin d, ∑ k : Fin 3, phi i j * (P i k * phi k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ j : Fin d, ∑ i : Fin 3, ∑ k : Fin 3, phi i j * (P i k * phi k j) := Finset.sum_comm
    _ = ∑ j : Fin d,
          let vj : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ phi i j)
          dotProduct vj.ofLp (P *ᵥ vj.ofLp) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

private theorem sum_norm_sq_fin3_sum_coords {d : ℕ}
    (phi : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin 3, ‖phi i‖ ^ 2 =
      ∑ j : Fin d,
        let vj : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ phi i j)
        ‖vj‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

/-- Lower Rayleigh-quotient bound (`\eqref{eq:Ray}`):
$\lambda_{\min}(\mathbf{P})\|\boldsymbol{\phi}\|^2 \le V(\boldsymbol{\phi})$. -/
theorem minEig_mul_norm_sq_le_lyapVal {d : ℕ} (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (phi : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    minEig P hP * ∑ i : Fin 3, ‖phi i‖ ^ 2 ≤ lyapVal P phi := by
  rw [lyapVal_fin3_sum_coords, sum_norm_sq_fin3_sum_coords, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (rayleigh_bounds_vec P hP _).1

/-- Upper Rayleigh-quotient bound (`\eqref{eq:Ray}`):
$V(\boldsymbol{\phi}) \le \lambda_{\max}(\mathbf{P})\|\boldsymbol{\phi}\|^2$. -/
theorem lyapVal_le_maxEig_mul_norm_sq {d : ℕ} (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef)
    (phi : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    lyapVal P phi ≤ maxEig P hP * ∑ i : Fin 3, ‖phi i‖ ^ 2 := by
  rw [lyapVal_fin3_sum_coords, sum_norm_sq_fin3_sum_coords, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (rayleigh_bounds_vec P hP _).2

end LyapunovQuadraticForm

section QuadraticConstraints

private theorem lyapVal_fin2_expand {d : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M.IsSymm) (y u : EuclideanSpace ℝ (Fin d)) :
    lyapVal M ![y, u] =
      M 0 0 * ‖y‖ ^ 2 + 2 * M 0 1 * ⟪y, u⟫ + M 1 1 * ‖u‖ ^ 2 := by
  rw [lyapVal_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq]
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  rw [h10, real_inner_comm u y]
  ring

/-- Pointwise quadratic constraint (`\label{lem:quad_constraint}`, `\eqref{eq:wrc}`) deduced from
the Regularity Condition inequality at $\boldsymbol{y}$ around a stationary point
$\boldsymbol{x}_*$ ($\nabla f(\boldsymbol{x}_*) = \mathbf{0}$). -/
theorem lemma1_quad_constraint_of_rc_ineq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar y : EuclideanSpace ℝ (Fin d)} {μ lam : ℝ}
    (hstat : gradient f xStar = 0)
    (hrc : (μ / 2) * ‖gradient f y‖ ^ 2 + (lam / 2) * ‖y - xStar‖ ^ 2 ≤
      ⟪gradient f y, y - xStar⟫) :
    let yTilde := y - xStar
    let uTilde := gradient f y - gradient f xStar
    (0 ≤ -lam * ‖yTilde‖ ^ 2 + 2 * ⟪yTilde, uTilde⟫ - μ * ‖uTilde‖ ^ 2) ∧
      (0 ≤ dotProduct (flattenState ![yTilde, uTilde])
        (Matrix.kronecker (qcMult μ lam) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          flattenState ![yTilde, uTilde])) := by
  dsimp only
  have hu : gradient f y - gradient f xStar = gradient f y := by simp [hstat]
  have hinner :
      0 ≤ -lam * ‖y - xStar‖ ^ 2 + 2 * ⟪y - xStar, gradient f y - gradient f xStar⟫ -
        μ * ‖gradient f y - gradient f xStar‖ ^ 2 := by
    rw [hu, real_inner_comm]
    linarith
  refine ⟨hinner, ?_⟩
  rw [← lyapVal_eq_kronecker, lyapVal_fin2_expand (qcMult μ lam) (isSymm_qcMult μ lam)]
  change 0 ≤ (-lam) * ‖y - xStar‖ ^ 2 + 2 * 1 * ⟪y - xStar, gradient f y - gradient f xStar⟫ +
    (-μ) * ‖gradient f y - gradient f xStar‖ ^ 2
  linarith

/-- **Lemma 1 (Quadratic Constraint)** (`\label{lem:quad_constraint}`, `\eqref{eq:wrc}`):
under global $\mathrm{RC}(\mu, \lambda)$ around $\boldsymbol{x}_*$, the output error
$\tilde{\boldsymbol{y}} = \boldsymbol{y} - \boldsymbol{x}_*$ and gradient error
$\tilde{\boldsymbol{u}} = \nabla f(\boldsymbol{y}) - \nabla f(\boldsymbol{x}_*)$ satisfy
$[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{u}}^\top](\mathbf{M}\otimes \mathbf{I}_d)
[\tilde{\boldsymbol{y}}^\top, \tilde{\boldsymbol{u}}^\top]^\top \ge 0$. -/
theorem lemma1_quad_constraint {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam) (y : EuclideanSpace ℝ (Fin d)) :
    let yTilde := y - xStar
    let uTilde := gradient f y - gradient f xStar
    (0 ≤ -lam * ‖yTilde‖ ^ 2 + 2 * ⟪yTilde, uTilde⟫ - μ * ‖uTilde‖ ^ 2) ∧
      (0 ≤ dotProduct (flattenState ![yTilde, uTilde])
        (Matrix.kronecker (qcMult μ lam) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          flattenState ![yTilde, uTilde])) :=
  lemma1_quad_constraint_of_rc_ineq hrc.2.2.1 (hrc.2.2.2 y)

/-- Pointwise modified quadratic constraint (`\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`)
for the relaxed feedback $\boldsymbol{v}(\boldsymbol{y}) = -\gamma\nabla f(\boldsymbol{y}) -
\delta\boldsymbol{y}$ ($\gamma \neq 0$) deduced from the Regularity Condition inequality at
$\boldsymbol{y}$ around $\boldsymbol{x}_*$. -/
theorem relaxed_quad_constraint_of_rc_ineq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar y : EuclideanSpace ℝ (Fin d)} {μ lam γ δ : ℝ}
    (hγ : γ ≠ 0) (hstat : gradient f xStar = 0)
    (hrc : (μ / 2) * ‖gradient f y‖ ^ 2 + (lam / 2) * ‖y - xStar‖ ^ 2 ≤
      ⟪gradient f y, y - xStar⟫) :
    let yTilde := y - xStar
    let vTilde := relaxedFeedback f γ δ y - relaxedFeedback f γ δ xStar
    0 ≤ dotProduct (flattenState ![yTilde, vTilde])
      (Matrix.kronecker (relaxedQCMult μ lam γ δ) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
        flattenState ![yTilde, vTilde]) := by
  dsimp only
  set yTilde := y - xStar
  set vTilde := relaxedFeedback f γ δ y - relaxedFeedback f γ δ xStar
  have hv_eq : vTilde = (-γ) • gradient f y - δ • yTilde := by
    change (-γ) • gradient f y - δ • y - ((-γ) • gradient f xStar - δ • xStar) =
      (-γ) • gradient f y - δ • (y - xStar)
    rw [hstat, smul_zero, zero_sub]
    module
  have hg_eq : gradient f y = (-γ⁻¹) • (vTilde + δ • yTilde) := by
    rw [hv_eq, smul_add, smul_sub, smul_smul, smul_smul]
    have h1 : -γ⁻¹ * -γ = 1 := by field_simp
    have h2 : -γ⁻¹ * δ = -(γ⁻¹ * δ) := by ring
    rw [h1, h2]
    module
  have hnorm_g :
      ‖gradient f y‖ ^ 2 =
        (1 / γ ^ 2) * (‖vTilde‖ ^ 2 + 2 * δ * ⟪yTilde, vTilde⟫ + δ ^ 2 * ‖yTilde‖ ^ 2) := by
    rw [hg_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_comm vTilde yTilde]
    field_simp
    ring
  have hinner_gy :
      ⟪gradient f y, yTilde⟫ = (-1 / γ) * (⟪yTilde, vTilde⟫ + δ * ‖yTilde‖ ^ 2) := by
    rw [hg_eq]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm vTilde yTilde]
    field_simp
  have hrc' : (μ / 2) * ‖gradient f y‖ ^ 2 + (lam / 2) * ‖yTilde‖ ^ 2 ≤ ⟪gradient f y, yTilde⟫ :=
    hrc
  rw [hnorm_g, hinner_gy] at hrc'
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hscaled :
      0 ≤ 2 * γ ^ 2 * ((-1 / γ) * (⟪yTilde, vTilde⟫ + δ * ‖yTilde‖ ^ 2) -
        ((μ / 2) * ((1 / γ ^ 2) *
          (‖vTilde‖ ^ 2 + 2 * δ * ⟪yTilde, vTilde⟫ + δ ^ 2 * ‖yTilde‖ ^ 2)) +
          (lam / 2) * ‖yTilde‖ ^ 2)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hrc')
  have hclear :
      2 * γ ^ 2 * ((-1 / γ) * (⟪yTilde, vTilde⟫ + δ * ‖yTilde‖ ^ 2) -
        ((μ / 2) * ((1 / γ ^ 2) *
          (‖vTilde‖ ^ 2 + 2 * δ * ⟪yTilde, vTilde⟫ + δ ^ 2 * ‖yTilde‖ ^ 2)) +
          (lam / 2) * ‖yTilde‖ ^ 2)) =
        relaxedR1 μ lam γ δ * ‖yTilde‖ ^ 2 + 2 * relaxedR2 μ γ δ * ⟪yTilde, vTilde⟫ +
          (-μ) * ‖vTilde‖ ^ 2 := by
    change 2 * γ ^ 2 * ((-1 / γ) * (⟪yTilde, vTilde⟫ + δ * ‖yTilde‖ ^ 2) -
        ((μ / 2) * ((1 / γ ^ 2) *
          (‖vTilde‖ ^ 2 + 2 * δ * ⟪yTilde, vTilde⟫ + δ ^ 2 * ‖yTilde‖ ^ 2)) +
          (lam / 2) * ‖yTilde‖ ^ 2)) =
        -(γ ^ 2 * lam + 2 * γ * δ + μ * δ ^ 2) * ‖yTilde‖ ^ 2 +
          2 * -(γ + μ * δ) * ⟪yTilde, vTilde⟫ + -μ * ‖vTilde‖ ^ 2
    field_simp
    ring
  rw [← lyapVal_eq_kronecker,
    lyapVal_fin2_expand (relaxedQCMult μ lam γ δ) (isSymm_relaxedQCMult μ lam γ δ)]
  change 0 ≤ relaxedR1 μ lam γ δ * ‖yTilde‖ ^ 2 +
    2 * relaxedR2 μ γ δ * ⟪yTilde, vTilde⟫ + (-μ) * ‖vTilde‖ ^ 2
  linarith

/-- Modified quadratic constraint (`\label{lem:relaxed_qc}`, `\eqref{eq:relaxed_qc}`) under
global $\mathrm{RC}(\mu, \lambda)$ around $\boldsymbol{x}_*$. -/
theorem relaxed_quad_constraint {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam γ δ : ℝ}
    (hγ : γ ≠ 0) (hrc : SatisfiesGlobalRC f xStar μ lam) (y : EuclideanSpace ℝ (Fin d)) :
    let yTilde := y - xStar
    let vTilde := relaxedFeedback f γ δ y - relaxedFeedback f γ δ xStar
    0 ≤ dotProduct (flattenState ![yTilde, vTilde])
      (Matrix.kronecker (relaxedQCMult μ lam γ δ) (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ
        flattenState ![yTilde, vTilde]) :=
  relaxed_quad_constraint_of_rc_ineq hγ hrc.2.2.1 (hrc.2.2.2 y)

end QuadraticConstraints

section LMIStability

/-- Quadratic-constraint supply-rate matrix
$\mathbf{\Pi} = \begin{bmatrix} \mathbf{C} & \mathbf{D} \\ \mathbf{0} & 1 \end{bmatrix}^\top
\mathbf{M} \begin{bmatrix} \mathbf{C} & \mathbf{D} \\ \mathbf{0} & 1 \end{bmatrix}
\in \mathbb{R}^{(3+1)\times(3+1)}$ (`\eqref{eq:LMI}`). -/
def lmiSupplyMat (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  let W : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks C D 0 1
  Wᵀ * M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) * W

/-- Definitional unfolding of `lmiSupplyMat`. -/
theorem lmiSupplyMat_def (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    lmiSupplyMat C D M =
      let W : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks C D 0 1
      Wᵀ * M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) * W := by
  unfold lmiSupplyMat
  rfl

theorem isSymm_lmiSupplyMat (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    (lmiSupplyMat C D M).IsSymm := by
  rw [lmiSupplyMat_def]
  dsimp only
  have hM' :
      (M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)).IsSymm := by
    ext i j
    simp [hM.apply (finSumFinEquiv j) (finSumFinEquiv i)]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM'.eq, Matrix.mul_assoc]

/-- Decay-weighted KYP LMI matrix
$\mathbf{\Pi} + \begin{bmatrix} \mathbf{A}^\top \mathbf{P}\mathbf{A} - \rho^2\mathbf{P} &
\mathbf{A}^\top \mathbf{P}\mathbf{B} \\ \mathbf{B}^\top \mathbf{P}\mathbf{A} &
\mathbf{B}^\top \mathbf{P}\mathbf{B} \end{bmatrix}$ (`\eqref{eq:LMI}`). -/
def decayLMI (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  lmiSupplyMat C D M +
    Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B)

/-- Definitional unfolding of `decayLMI`. -/
theorem decayLMI_def (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    decayLMI A B C D M P ρ =
      lmiSupplyMat C D M +
        Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B) (Bᵀ * P * A) (Bᵀ * P * B) := by
  unfold decayLMI
  rfl

/-- Unrelaxed decay-rate LMI condition (`\eqref{eq:LMI}`) for
`(sysA p, sysB p, sysC p, sysD)` and quadratic constraint multiplier `qcMult μ lam`. -/
def UnrelaxedLMIHolds (p : PIDParams) (μ lam : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) : Prop :=
  ∀ w : Fin 3 ⊕ Fin 1 → ℝ,
    dotProduct w (decayLMI (sysA p) (sysB p) (sysC p) sysD (qcMult μ lam) P ρ *ᵥ w) ≤ 0

@[simp]
theorem unrelaxedLMIHolds_iff (p : PIDParams) (μ lam : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    UnrelaxedLMIHolds p μ lam P ρ ↔
      ∀ w : Fin 3 ⊕ Fin 1 → ℝ,
        dotProduct w (decayLMI (sysA p) (sysB p) (sysC p) sysD (qcMult μ lam) P ρ *ᵥ w) ≤ 0 := by
  unfold UnrelaxedLMIHolds
  exact Iff.rfl

/-- Relaxed decay-rate LMI condition (`\eqref{eq:LMI}`, `\eqref{eq:relaxed_matrices}`) for
`(relaxedA α β γ δ, relaxedB α γ, relaxedC, relaxedD)` and modified quadratic constraint
multiplier `relaxedQCMult μ lam γ δ`. -/
noncomputable def RelaxedLMIHolds (α β γ δ μ lam : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) : Prop :=
  ∀ w : Fin 3 ⊕ Fin 1 → ℝ,
    dotProduct w (decayLMI (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
      (relaxedQCMult μ lam γ δ) P ρ *ᵥ w) ≤ 0

@[simp]
theorem relaxedLMIHolds_iff (α β γ δ μ lam : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    RelaxedLMIHolds α β γ δ μ lam P ρ ↔
      ∀ w : Fin 3 ⊕ Fin 1 → ℝ,
        dotProduct w (decayLMI (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
          (relaxedQCMult μ lam γ δ) P ρ *ᵥ w) ≤ 0 := by
  unfold RelaxedLMIHolds
  exact Iff.rfl

private theorem supply_quad_coord (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) (u y : ℝ)
    (hy : y = ∑ k : Fin 3, C 0 k * x k + D 0 0 * u) :
    let w : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ u)
    dotProduct w (lmiSupplyMat C D M *ᵥ w) =
      M 0 0 * y ^ 2 + (M 0 1 + M 1 0) * (y * u) + M 1 1 * u ^ 2 := by
  intro w
  rw [lmiSupplyMat_def]
  dsimp only
  set W : Matrix (Fin 1 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks C D 0 1
  set M' := M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
    (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
  have hassoc :
      dotProduct w ((Wᵀ * M' * W) *ᵥ w) = dotProduct (W *ᵥ w) (M' *ᵥ (W *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  have hW0 :
      (∑ a₁ : Fin 3, W (Sum.inl 0) (Sum.inl a₁) * w (Sum.inl a₁)) +
        W (Sum.inl 0) (Sum.inr 0) * w (Sum.inr 0) = y := by
    simp only [W, w, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Sum.elim_inl, Sum.elim_inr, hy]
  have hW1 :
      (∑ a₁ : Fin 3, W (Sum.inr 0) (Sum.inl a₁) * w (Sum.inl a₁)) +
        W (Sum.inr 0) (Sum.inr 0) * w (Sum.inr 0) = u := by
    simp only [W, w, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, Matrix.one_apply_eq, Sum.elim_inr, zero_add]
    ring
  rw [hassoc]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
  rw [hW0, hW1]
  dsimp only [M']
  simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  change y * (M 0 0 * y + M 0 1 * u) + u * (M 1 0 * y + M 1 1 * u) =
    M 0 0 * y ^ 2 + (M 0 1 + M 1 0) * (y * u) + M 1 1 * u ^ 2
  ring

private theorem lyap_block_quad_coord (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm) (ρ : ℝ)
    (x xNext : Fin 3 → ℝ) (u : ℝ)
    (hxNext : ∀ i : Fin 3, xNext i = ∑ k : Fin 3, A i k * x k + B i 0 * u) :
    let w : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim x (fun _ ↦ u)
    dotProduct w (Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B)
      (Bᵀ * P * A) (Bᵀ * P * B) *ᵥ w) =
      dotProduct xNext (P *ᵥ xNext) - ρ ^ 2 * dotProduct x (P *ᵥ x) := by
  intro w
  set z : Fin 3 → ℝ := fun i ↦ ∑ k : Fin 3, A i k * x k
  set b : Fin 3 → ℝ := fun i ↦ B i 0 * u
  have hxNext_eq : xNext = z + b := funext fun i ↦ hxNext i
  have hBu : (B *ᵥ fun _ : Fin 1 ↦ u) = b := by
    ext i
    simp [b, Matrix.mulVec, dotProduct]
  have hAz : A *ᵥ x = z := rfl
  have h11 : dotProduct x ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ x) =
      dotProduct z (P *ᵥ z) - ρ ^ 2 * dotProduct x (P *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hAz]
  have h12 : dotProduct x ((Aᵀ * P * B) *ᵥ fun _ ↦ u) = dotProduct z (P *ᵥ b) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hAz, hBu]
  have h21 : dotProduct (fun _ ↦ u) ((Bᵀ * P * A) *ᵥ x) = dotProduct b (P *ᵥ z) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hAz, hBu]
  have h22 : dotProduct (fun _ ↦ u) ((Bᵀ * P * B) *ᵥ fun _ ↦ u) = dotProduct b (P *ᵥ b) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hBu]
  have hsymm_cross : dotProduct b (P *ᵥ z) = dotProduct z (P *ᵥ b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP.apply i j]
    ring
  have hblock :
      dotProduct w (Matrix.fromBlocks (Aᵀ * P * A - ρ ^ 2 • P) (Aᵀ * P * B)
        (Bᵀ * P * A) (Bᵀ * P * B) *ᵥ w) =
        dotProduct x ((Aᵀ * P * A - ρ ^ 2 • P) *ᵥ x) +
          dotProduct x ((Aᵀ * P * B) *ᵥ fun _ ↦ u) +
          dotProduct (fun _ ↦ u) ((Bᵀ * P * A) *ᵥ x) +
          dotProduct (fun _ ↦ u) ((Bᵀ * P * B) *ᵥ fun _ ↦ u) := by
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
      mul_add, Finset.sum_add_distrib]
    ring
  rw [hblock, h11, h12, h21, h22, hxNext_eq, Matrix.mulVec_add,
    dotProduct_add, add_dotProduct, add_dotProduct]
  linarith [hsymm_cross]

private theorem abstract_lmi_step {d : ℕ}
    (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 3) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P.PosDef) (ρ : ℝ)
    (hLMI : ∀ w : Fin 3 ⊕ Fin 1 → ℝ, dotProduct w (decayLMI A B C D M P ρ *ᵥ w) ≤ 0)
    (eCurr eNext : Fin 3 → EuclideanSpace ℝ (Fin d)) (eu ey : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ i : Fin 3, eNext i = ∑ r : Fin 3, A i r • eCurr r + B i 0 • eu)
    (hout : ey = ∑ r : Fin 3, C 0 r • eCurr r + D 0 0 • eu)
    (hqc : 0 ≤ dotProduct (flattenState ![ey, eu])
      (Matrix.kronecker M (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState ![ey, eu])) :
    lyapVal P eNext ≤ ρ ^ 2 * lyapVal P eCurr := by
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.1
  have hsum_le :
      (∑ j : Fin d,
        dotProduct (Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ eu j))
          (decayLMI A B C D M P ρ *ᵥ Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ eu j))) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hLMI _
  have hsum_eq :
      (∑ j : Fin d,
        dotProduct (Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ eu j))
          (decayLMI A B C D M P ρ *ᵥ Sum.elim (fun i ↦ eCurr i j) (fun _ ↦ eu j))) =
        dotProduct (flattenState ![ey, eu])
          (Matrix.kronecker M (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ flattenState ![ey, eu]) +
          (lyapVal P eNext - ρ ^ 2 * lyapVal P eCurr) := by
    rw [← lyapVal_eq_kronecker, lyapVal_fin3_sum_coords P eNext, lyapVal_fin3_sum_coords P eCurr]
    dsimp only
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hM_coord :
        lyapVal M ![ey, eu] =
          ∑ j : Fin d, (M 0 0 * (ey j) ^ 2 + (M 0 1 + M 1 0) * (ey j * eu j) +
            M 1 1 * (eu j) ^ 2) := by
      rw [lyapVal_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hM_coord, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [decayLMI_def, Matrix.add_mulVec, dotProduct_add]
    have hs1 := supply_quad_coord C D M (fun i ↦ eCurr i j) (eu j) (ey j) (by
      have := congr_fun (congr_arg WithLp.ofLp hout) j
      simpa [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul] using this)
    have hs2 := lyap_block_quad_coord A B hP_symm ρ
      (fun i ↦ eCurr i j) (fun i ↦ eNext i j) (eu j) (fun i ↦ by
        have := congr_fun (congr_arg WithLp.ofLp (hstep i)) j
        simpa [WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] using this)
    rw [hs1, hs2]
  linarith

private theorem decay_from_one_step {d : ℕ} {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (e : ℕ → Fin 3 → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ k : ℕ, lyapVal P (e (k + 1)) ≤ ρ ^ 2 * lyapVal P (e k)) (k : ℕ) :
    lyapVal P (e k) ≤ ρ ^ (2 * k) * lyapVal P (e 0) ∧
      lyapVal P (e k) ≤ lyapVal P (e 0) ∧
      ∑ i : Fin 3, ‖e k i‖ ^ 2 ≤ condNum P hP * ρ ^ (2 * k) * ∑ i : Fin 3, ‖e 0 i‖ ^ 2 := by
  have hpow : ∀ n : ℕ, lyapVal P (e n) ≤ ρ ^ (2 * n) * lyapVal P (e 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc lyapVal P (e (n + 1))
          ≤ ρ ^ 2 * lyapVal P (e n) := hstep n
        _ ≤ ρ ^ 2 * (ρ ^ (2 * n) * lyapVal P (e 0)) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg ρ)
        _ = ρ ^ (2 * (n + 1)) * lyapVal P (e 0) := by
            rw [Nat.mul_add, pow_add]
            ring
  have hk := hpow k
  have hlyap0_nonneg : 0 ≤ lyapVal P (e 0) :=
    le_trans (mul_nonneg (pos_minEig P hP).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (minEig_mul_norm_sq_le_lyapVal P hP (e 0))
  have hpow_le_one : ρ ^ (2 * k) ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hmon : lyapVal P (e k) ≤ lyapVal P (e 0) :=
    le_trans hk (mul_le_of_le_one_left hlyap0_nonneg hpow_le_one)
  have hlow := minEig_mul_norm_sq_le_lyapVal P hP (e k)
  have hhigh := lyapVal_le_maxEig_mul_norm_sq P hP (e 0)
  have hchain :
      minEig P hP * ∑ i : Fin 3, ‖e k i‖ ^ 2 ≤
        ρ ^ (2 * k) * (maxEig P hP * ∑ i : Fin 3, ‖e 0 i‖ ^ 2) :=
    le_trans hlow (le_trans hk (mul_le_mul_of_nonneg_left hhigh (pow_pos hρ0 (2 * k)).le))
  have hdiv :
      ∑ i : Fin 3, ‖e k i‖ ^ 2 ≤
        (ρ ^ (2 * k) * (maxEig P hP * ∑ i : Fin 3, ‖e 0 i‖ ^ 2)) / minEig P hP :=
    (le_div_iff₀' (pos_minEig P hP)).mpr hchain
  have hrearr :
      (ρ ^ (2 * k) * (maxEig P hP * ∑ i : Fin 3, ‖e 0 i‖ ^ 2)) / minEig P hP =
        condNum P hP * ρ ^ (2 * k) * ∑ i : Fin 3, ‖e 0 i‖ ^ 2 := by
    rw [condNum_def]
    ring
  exact ⟨hk, hmon, hrearr ▸ hdiv⟩

/-- **Lemma 2 (Linear Convergence via LMI — Unrelaxed System)** (`\label{lem:stability}`,
`\eqref{eq:LMI}`, `\eqref{eq:Ray}`): if $f$ satisfies global $\mathrm{RC}(\mu, \lambda)$ around
$\boldsymbol{x}_*$, $\mathbf{P} \succ 0$, $0 < \rho \le 1$, and `UnrelaxedLMIHolds p μ lam P ρ`,
then $V(\boldsymbol{\phi}_{k+1} - \boldsymbol{\phi}_*) \le
\rho^2 V(\boldsymbol{\phi}_k - \boldsymbol{\phi}_*)$ and
$\|\boldsymbol{\phi}_k - \boldsymbol{\phi}_*\|^2 \le \kappa(\mathbf{P})\rho^{2k}
\|\boldsymbol{\phi}_0 - \boldsymbol{\phi}_*\|^2$. -/
theorem lemma2_stability {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam : ℝ} {p : PIDParams}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hrc : SatisfiesGlobalRC f xStar μ lam) (hP : P.PosDef)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hLMI : UnrelaxedLMIHolds p μ lam P ρ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := pidStateTraj f p x0 xm1
    let phiStar := unrelaxedEquil xStar
    lyapVal P (fun i ↦ phi (k + 1) i - phiStar i) ≤
        ρ ^ 2 * lyapVal P (fun i ↦ phi k i - phiStar i) ∧
      lyapVal P (fun i ↦ phi k i - phiStar i) ≤
        ρ ^ (2 * k) * lyapVal P (fun i ↦ phi 0 i - phiStar i) ∧
      ∑ i : Fin 3, ‖phi k i - phiStar i‖ ^ 2 ≤
        condNum P hP * ρ ^ (2 * k) * ∑ i : Fin 3, ‖phi 0 i - phiStar i‖ ^ 2 := by
  dsimp only
  set phi := pidStateTraj f p x0 xm1
  set phiStar := unrelaxedEquil xStar
  set e : ℕ → Fin 3 → EuclideanSpace ℝ (Fin d) := fun n i ↦ phi n i - phiStar i
  have honce : ∀ n : ℕ, lyapVal P (e (n + 1)) ≤ ρ ^ 2 * lyapVal P (e n) := by
    intro n
    set yn := pidQuery p (phi n 0) (phi n 1)
    set un := gradient f yn
    obtain ⟨hstate, hout⟩ := unrelaxed_coord_step f p x0 xm1 n
    obtain ⟨hstateStar, houtStar⟩ := unrelaxed_equil_coord_step p xStar
    refine abstract_lmi_step (sysA p) (sysB p) (sysC p) sysD (qcMult μ lam) P hP ρ hLMI
      (e n) (e (n + 1)) (un - gradient f xStar) (yn - xStar) ?_ ?_
      (lemma1_quad_constraint hrc yn).2
    · intro i
      dsimp only [e, phi, phiStar]
      rw [hstate i, hstateStar i]
      simp only [Fin.sum_univ_three, hrc.2.2.1, sub_eq_add_neg]
      module
    · calc yn - xStar
          = (∑ r : Fin 3, sysC p 0 r • phi n r + sysD 0 0 • un) -
              (∑ r : Fin 3, sysC p 0 r • phiStar r + sysD 0 0 • 0) := by rw [← hout, ← houtStar]
        _ = ∑ r : Fin 3, sysC p 0 r • e n r + sysD 0 0 • (un - gradient f xStar) := by
              dsimp only [e]
              simp only [Fin.sum_univ_three, hrc.2.2.1, sub_eq_add_neg]
              module
  obtain ⟨hpow, _, hnorm⟩ := decay_from_one_step hP hρ0 hρ1 e honce k
  exact ⟨honce k, hpow, hnorm⟩

/-- **Lemma 2 (Linear Convergence via LMI — Relaxed System)** (`\label{lem:stability}`,
`\eqref{eq:LMI}`, `\eqref{eq:Ray}`): for $\gamma \neq 0$, if $f$ satisfies global
$\mathrm{RC}(\mu, \lambda)$ around $\boldsymbol{x}_*$, $\mathbf{P} \succ 0$, $0 < \rho \le 1$,
and `RelaxedLMIHolds α β γ δ μ lam P ρ`, then the relaxed trajectory satisfies
$V(\boldsymbol{\phi}_{k+1} - \boldsymbol{\phi}_*) \le
\rho^2 V(\boldsymbol{\phi}_k - \boldsymbol{\phi}_*)$ and
$\|\boldsymbol{\phi}_k - \boldsymbol{\phi}_*\|^2 \le \kappa(\mathbf{P})\rho^{2k}
\|\boldsymbol{\phi}_0 - \boldsymbol{\phi}_*\|^2$. -/
theorem lemma2_relaxed_stability {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {μ lam α β γ δ : ℝ}
    {P : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hγ : γ ≠ 0) (hrc : SatisfiesGlobalRC f xStar μ lam) (hP : P.PosDef)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hLMI : RelaxedLMIHolds α β γ δ μ lam P ρ)
    (x0 xm1 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let phi := relaxedTraj f α β γ δ x0 xm1
    let phiStar := relaxedEquil δ xStar
    lyapVal P (fun i ↦ phi (k + 1) i - phiStar i) ≤
        ρ ^ 2 * lyapVal P (fun i ↦ phi k i - phiStar i) ∧
      lyapVal P (fun i ↦ phi k i - phiStar i) ≤
        ρ ^ (2 * k) * lyapVal P (fun i ↦ phi 0 i - phiStar i) ∧
      ∑ i : Fin 3, ‖phi k i - phiStar i‖ ^ 2 ≤
        condNum P hP * ρ ^ (2 * k) * ∑ i : Fin 3, ‖phi 0 i - phiStar i‖ ^ 2 := by
  dsimp only
  set phi := relaxedTraj f α β γ δ x0 xm1
  set phiStar := relaxedEquil δ xStar
  set e : ℕ → Fin 3 → EuclideanSpace ℝ (Fin d) := fun n i ↦ phi n i - phiStar i
  have hvStar : relaxedFeedback f γ δ xStar = (-δ) • xStar := by
    change (-γ) • gradient f xStar - δ • xStar = (-δ) • xStar
    rw [hrc.2.2.1, smul_zero, zero_sub, neg_smul]
  have honce : ∀ n : ℕ, lyapVal P (e (n + 1)) ≤ ρ ^ 2 * lyapVal P (e n) := by
    intro n
    set yn := phi n 0
    set vn := relaxedFeedback f γ δ yn
    obtain ⟨hstate, hout⟩ := relaxed_coord_step f α β γ δ x0 xm1 n
    obtain ⟨hstateStar, houtStar⟩ := relaxed_equil_coord_step α β γ δ xStar
    refine abstract_lmi_step (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
      (relaxedQCMult μ lam γ δ) P hP ρ hLMI
      (e n) (e (n + 1)) (vn - relaxedFeedback f γ δ xStar) (yn - xStar) ?_ ?_
      (relaxed_quad_constraint hγ hrc yn)
    · intro i
      dsimp only [e, phi, phiStar]
      rw [hstate i, hstateStar i]
      simp only [Fin.sum_univ_three, hvStar, sub_eq_add_neg]
      module
    · calc yn - xStar
          = (∑ r : Fin 3, relaxedC 0 r • phi n r + relaxedD 0 0 • vn) -
              (∑ r : Fin 3, relaxedC 0 r • phiStar r + relaxedD 0 0 • ((-δ) • xStar)) := by
              rw [← hout, ← houtStar]
        _ = ∑ r : Fin 3, relaxedC 0 r • e n r +
              relaxedD 0 0 • (vn - relaxedFeedback f γ δ xStar) := by
              dsimp only [e]
              simp only [Fin.sum_univ_three, hvStar, sub_eq_add_neg]
              module
  obtain ⟨hpow, _, hnorm⟩ := decay_from_one_step hP hρ0 hρ1 e honce k
  exact ⟨honce k, hpow, hnorm⟩

end LMIStability

section KYPLemmaAndCorollary

/-- **Lemma 3 (Discrete-Time KYP Lemma)** (`\label{lem:kyp}`, `\eqref{eq:FDI}`,
`\eqref{eq:LMI_generic}`): given $\mathbf{A} \in \mathbb{R}^{n \times n}$,
$\mathbf{B} \in \mathbb{R}^{n \times m}$, and a symmetric matrix
$\mathbf{\Pi} \in \mathbb{R}^{(n+m)\times(n+m)}$ with
$\det(e^{i\omega}\mathbf{I} - \mathbf{A}) \neq 0$ for all $\omega \in \mathbb{R}$, the strict
frequency-domain inequality $G(\omega)^* \mathbf{\Pi}_{\mathbb{C}} G(\omega) \prec 0$ holds for
all $\omega \in \mathbb{R}$ if and only if there exists a real symmetric matrix $\mathbf{P}$
satisfying the strict LMI (`\eqref{eq:LMI_generic}`). -/
theorem lemma3_kyp {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm)
    (hdet : ∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
      A.map Complex.ofRealHom).det ≠ 0) :
    (∀ ω : ℝ, (-(Matrix.discreteKYPFreqMat A B PiMat ω)).PosDef) ↔
      ∃ P : Matrix n n ℝ, P.IsSymm ∧ (-(Matrix.discreteKYPMatrix A B PiMat P)).PosDef :=
  Matrix.exists_isSymm_discreteKYP_iff hPi hdet

/-- The KYPC prerequisites $\mathrm{KYPC}(\mathbf{A}, \mathbf{\Pi})$ (`\label{coro:kypc}`):
(1) $\det(e^{i\omega}\mathbf{I} - \mathbf{A}) \neq 0$ for all $\omega \in \mathbb{R}$,
(2) $\mathbf{A}$ is strictly Schur stable, and
(3) the upper-left block $\mathbf{\Pi}_{11}$ is positive semidefinite. -/
def SatisfiesKYPC {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  (∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
    A.map Complex.ofRealHom).det ≠ 0) ∧
    A.IsSchurStable ∧ (PiMat.toBlocks₁₁).PosSemidef

@[simp]
theorem satisfiesKYPC_iff {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    SatisfiesKYPC A PiMat ↔
      ((∀ ω : ℝ, (Complex.exp (Complex.I * ω) • (1 : Matrix n n ℂ) -
        A.map Complex.ofRealHom).det ≠ 0) ∧
        A.IsSchurStable ∧ (PiMat.toBlocks₁₁).PosSemidef) := Iff.rfl

/-- Strict Schur stability of $\mathbf{A}$ together with positive semidefiniteness of
$\mathbf{\Pi}_{11}$ automatically implies $\det(e^{i\omega}\mathbf{I} - \mathbf{A}) \neq 0$
for all $\omega \in \mathbb{R}$, establishing `SatisfiesKYPC A PiMat`. -/
theorem satisfiesKYPC_of_isSchurStable {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hA : A.IsSchurStable) (hPi₁₁ : (PiMat.toBlocks₁₁).PosSemidef) :
    SatisfiesKYPC A PiMat := by
  refine ⟨fun ω h0 ↦ ?_, hA, hPi₁₁⟩
  have hmem : Complex.exp (Complex.I * ω) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact h0
  have hlt := (Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hA) _ hmem
  have hnorm : ‖Complex.exp (Complex.I * ω)‖ = 1 := by simp
  linarith

/-- **Corollary 1 (KYPC Corollary)** (`\label{coro:kypc}`): under $\mathrm{KYPC}(\mathbf{A},
\mathbf{\Pi})$ with symmetric $\mathbf{\Pi}$, the strict FDI (`\eqref{eq:FDI}`) holds for all
$\omega \in \mathbb{R}$ if and only if there exists a positive definite matrix $\mathbf{P} \succ 0$
satisfying the strict LMI (`\eqref{eq:LMI_generic}`). -/
theorem coro1_kypc {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {PiMat : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPi : PiMat.IsSymm)
    (hkypc : SatisfiesKYPC A PiMat) :
    (∀ ω : ℝ, (-(Matrix.discreteKYPFreqMat A B PiMat ω)).PosDef) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(Matrix.discreteKYPMatrix A B PiMat P)).PosDef :=
  Matrix.exists_posDef_discreteKYP_iff hPi hkypc.2.1 hkypc.2.2

/-- Strict-to-decay contraction perturbation for the relaxed system: if there exists
$\mathbf{P} \succ 0$ solving the strict discrete KYP LMI (`\eqref{eq:LMI_generic}`) for
$(\mathbf{\hat{A}}, \mathbf{\hat{B}}, \mathbf{\hat{\Pi}})$, then there exist $\mathbf{P} \succ 0$
and a strict contraction factor $\rho \in (0, 1)$ satisfying `RelaxedLMIHolds`. -/
theorem exists_rho_lt_one_of_strict_LMI (α β γ δ μ lam : ℝ)
    (h : ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef ∧
      (-(Matrix.discreteKYPMatrix (relaxedA α β γ δ) (relaxedB α γ)
        (lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)) P)).PosDef) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, ∃ ρ : ℝ,
      P.PosDef ∧ 0 < ρ ∧ ρ < 1 ∧ RelaxedLMIHolds α β γ δ μ lam P ρ := by
  have hPi : (lmiSupplyMat relaxedC relaxedD (relaxedQCMult μ lam γ δ)).IsSymm :=
    isSymm_lmiSupplyMat relaxedC relaxedD (isSymm_relaxedQCMult μ lam γ δ)
  obtain ⟨P, ρ, hP, hρ0, hρ1, hStrict⟩ :=
    Matrix.exists_rho_lt_one_discreteKYP_of_exists_posDef hPi h
  refine ⟨P, ρ, hP, hρ0, hρ1, fun w ↦ ?_⟩
  have hnonneg :
      0 ≤ dotProduct w
        ((-(decayLMI (relaxedA α β γ δ) (relaxedB α γ) relaxedC relaxedD
          (relaxedQCMult μ lam γ δ) P ρ)) *ᵥ w) := by
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hStrict.posSemidef).2 w
    rw [star_trivial] at hpsd
    exact hpsd
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg
  linarith

end KYPLemmaAndCorollary

end Papers.arxiv_2606_07340
