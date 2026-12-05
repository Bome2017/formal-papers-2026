module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Tonini, Soroush Rastegarpour,
Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson, "Safe Exploration for
Nonlinear Processes Using Online Gaussian Process Learning", arXiv:2605.09772 (v1),
https://arxiv.org/abs/2605.09772. Original paper copyright (c) 2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_09772/README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2605_09772.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Probabilistic Control-Invariant Sets, Safe Excitation CLF-QP, and Discrete-Time Safety Guarantees

Formalization of Sections 2.2, 3, and 4 of S. Tonini, S. Rastegarpour, H. R. Feyzmahdavian,
N. Bastianello, and K. H. Johansson, *Safe Exploration for Nonlinear Processes Using Online Gaussian
Process Learning* (`arXiv:2605.09772v1`):

1. **Continuous-time GP-PCIS (Section 4.2, `\eqref{eq:PCI}`)**: `contGPPCIS_subset`,
   `contLyapunovDeriv_le_contLyapunovSafetyLHS`, `exists_contLyapunov_decay_of_mem_contGPPCIS`,
   `prob_exists_contLyapunov_decay_of_mem_contGPPCIS`, `contGPPCIS_mono_sigma`, exponential decay
   `contLyapunov_exp_decay_of_hasDerivAt`, sublevel-set invariance
   `contLyapunov_sublevelSet_invariance_of_hasDerivAt`, and trajectory invariance
   `contGPPCIS_trajectory_invariance_of_hasDerivAt`.
2. **Safe excitation CLF-QP (Section 4.3 & Algorithm 1, `\eqref{eq:QP}`)**:
   `euclideanClfQpCost_eq_clfQpCost_one`, `isContClfQpFeasible_max_zero`,
   `mem_contGPPCIS_iff_exists_zero_slack`, `clfQpCost_nonneg`, `clfQpCost_eq_zero_iff`,
   `slack_le_of_clfQpCost_le_zero_slack`, feasible-set convexity `convex_contClfQpFeasibleSet`,
   objective convexity `convexOn_clfQpCost`, and compact optimal control attainment
   `exists_isMinOn_contClfQp`.
3. **Discrete-time A1–A4, GP-PCIS, and repaired Theorem 4.1**: `IsNominalCLF.decay_le_one`,
`abs_grad_dot_sub_le_sum`,
   `sum_componentwise_margin_le_induced_norm`, `safety_of_stateEstimate_margin`,
   `discGPPCIS_subset`, `discGPPCIS_mono_sigma`, `discLyapunov_decrease_of_feasible`,
   `discLyapunov_contraction_of_zero_slack`, `sublevelSet_step_invariance_of_discGPPCIS`,
   `isRobustPositiveInvariantSet_lyapunovSublevelSet_of_discGPPCIS`,
   `prob_step_invariance_of_discGPPCIS`, `prob_infinite_horizon_invariance_of_discGPPCIS`, and
   `prob_finite_horizon_safety_of_risk_budget`.
-/

namespace Papers.arxiv_2605_09772

open scoped Matrix Real

public section

/-! ### Section 4.2: Continuous-Time GP-Aware Probabilistic Control-Invariant Set -/

section ContinuousGPPCIS

variable {n m : Type*}

/-- Every state in `contGPPCIS` lies in the state constraint set `X`. -/
theorem contGPPCIS_subset [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) :
    contGPPCIS P A B μ σ β lam X U ⊆ X :=
  fun _ hx ↦ ((mem_contGPPCIS_iff ..).mp hx).1

private lemma dotProduct_self_nonneg [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_le_sqrt_mul_sqrt [Fintype n] (v w : n → ℝ) :
    v ⬝ᵥ w ≤ √(v ⬝ᵥ v) * √(w ⬝ᵥ w) := by
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w)
  have hle : v ⬝ᵥ w ≤ √((v ⬝ᵥ w) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self (v ⬝ᵥ w)
  calc
    v ⬝ᵥ w ≤ √((v ⬝ᵥ w) ^ 2) := hle
    _ ≤ √((v ⬝ᵥ v) * (w ⬝ᵥ w)) := Real.sqrt_le_sqrt hcs
    _ = √(v ⬝ᵥ v) * √(w ⬝ᵥ w) := Real.sqrt_mul (dotProduct_self_nonneg v) (w ⬝ᵥ w)

/-- Under `InEuclideanGPEnvelope`, the true continuous-time Lyapunov derivative plus decay term
$\nabla V(x)^\top f(x, u) + \lambda V(x)$ is bounded above by `contLyapunovSafetyLHS`. -/
theorem contLyapunovDeriv_le_contLyapunovSafetyLHS [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (g μ : (n → ℝ) → (n → ℝ))
    (σ : (n → ℝ) → ℝ) (β lam : ℝ) (x : n → ℝ) (u : m → ℝ)
    (hEnv : InEuclideanGPEnvelope g μ σ β x) :
    quadLyapunovGrad P x ⬝ᵥ controlAffinePlant A B g x u + lam * quadLyapunov P x ≤
      contLyapunovSafetyLHS P A B μ σ β lam x u := by
  rw [contLyapunovSafetyLHS_def, controlAffinePlant_def, inEuclideanGPEnvelope_iff] at *
  have hdecomp : A *ᵥ x + B *ᵥ u + g x = (A *ᵥ x + B *ᵥ u + μ x) + (g x - μ x) := by ext i; simp
  rw [hdecomp, dotProduct_add]
  have hcs := dotProduct_le_sqrt_mul_sqrt (quadLyapunovGrad P x) (g x - μ x)
  have hmul : √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) *
      √((g x - μ x) ⬝ᵥ (g x - μ x)) ≤
      β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hEnv (Real.sqrt_nonneg _)
  linarith

/-- For any state $x \in \mathrm{PCI}$, `InEuclideanGPEnvelope` yields an admissible control
$u \in \mathcal{U}$ such that $\nabla V(x)^\top f(x, u) \le -\lambda V(x)$. -/
theorem exists_contLyapunov_decay_of_mem_contGPPCIS [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g μ : (n → ℝ) → (n → ℝ)}
    {σ : (n → ℝ) → ℝ} {β lam : ℝ} {X : Set (n → ℝ)} {U : Set (m → ℝ)} {x : n → ℝ}
    (hx : x ∈ contGPPCIS P A B μ σ β lam X U) (hEnv : InEuclideanGPEnvelope g μ σ β x) :
    ∃ u ∈ U, quadLyapunovGrad P x ⬝ᵥ controlAffinePlant A B g x u ≤
      -lam * quadLyapunov P x := by
  rcases ((mem_contGPPCIS_iff ..).mp hx).2 with ⟨u, huU, hLHS⟩
  refine ⟨u, huU, ?_⟩
  have hle := contLyapunovDeriv_le_contLyapunovSafetyLHS P A B g μ σ β lam x u hEnv
  linarith

/-- High-probability continuous-time Lyapunov decay guarantee on `contGPPCIS`. -/
theorem prob_exists_contLyapunov_decay_of_mem_contGPPCIS
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure ℙ] [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g : Ω → (n → ℝ) → (n → ℝ)}
    {μ : (n → ℝ) → (n → ℝ)} {σ : (n → ℝ) → ℝ} {β lam δ : ℝ}
    {X : Set (n → ℝ)} {U : Set (m → ℝ)} {x : n → ℝ}
    (hx : x ∈ contGPPCIS P A B μ σ β lam X U)
    (hProb : 1 - δ ≤ ℙ.real {ω | InEuclideanGPEnvelope (g ω) μ σ β x}) :
    1 - δ ≤ ℙ.real {ω | ∃ u ∈ U,
      quadLyapunovGrad P x ⬝ᵥ controlAffinePlant A B (g ω) x u ≤ -lam * quadLyapunov P x} :=
  hProb.trans <| MeasureTheory.measureReal_mono fun _ hω ↦
    exists_contLyapunov_decay_of_mem_contGPPCIS hx hω

/-- Adaptive expansion of `contGPPCIS` as GP posterior uncertainty contracts
($\sigma_2 \le \sigma_1$ with $\beta \ge 0$). -/
theorem contGPPCIS_mono_sigma [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ))
    {σ₁ σ₂ : (n → ℝ) → ℝ} {β : ℝ} (hβ : 0 ≤ β) (lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) (hσ : ∀ x ∈ X, σ₂ x ≤ σ₁ x) :
    contGPPCIS P A B μ σ₁ β lam X U ⊆ contGPPCIS P A B μ σ₂ β lam X U := by
  intro x hx
  rcases (mem_contGPPCIS_iff ..).mp hx with ⟨hxX, u, huU, hLHS⟩
  rw [mem_contGPPCIS_iff]
  refine ⟨hxX, u, huU, ?_⟩
  have hmul : β * σ₂ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) ≤
      β * σ₁ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ x hxX) hβ) (Real.sqrt_nonneg _)
  rw [contLyapunovSafetyLHS_def] at hLHS ⊢
  linarith

private lemma hasDerivAt_quadLyapunov [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ} (hx : ∀ i, HasDerivAt (fun s ↦ x s i) (v i) t) :
    HasDerivAt (fun s ↦ quadLyapunov P (x s)) (quadLyapunovGrad P (x t) ⬝ᵥ v) t := by
  have hSum : HasDerivAt (fun s ↦ ∑ i : n, ∑ j : n, x s i * (P i j * x s j))
      (∑ i : n, ∑ j : n, (v i * (P i j * x t j) + x t i * (P i j * v j))) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hx i).mul ((hx j).const_mul (P i j))
  have hEqFun : (fun s ↦ quadLyapunov P (x s)) =
      fun s ↦ ∑ i : n, ∑ j : n, x s i * (P i j * x s j) := by
    ext s; simp [quadLyapunov_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hEqDeriv : (∑ i : n, ∑ j : n, (v i * (P i j * x t j) + x t i * (P i j * v j))) =
      quadLyapunovGrad P (x t) ⬝ᵥ v := by
    have hsplit : (∑ i : n, ∑ j : n, (v i * (P i j * x t j) + x t i * (P i j * v j))) =
        (∑ i : n, ∑ j : n, v i * (P i j * x t j)) + ∑ i : n, ∑ j : n, x t i * (P i j * v j) := by
      simp [Finset.sum_add_distrib]
    have hswap : (∑ i : n, ∑ j : n, x t i * (P i j * v j)) =
        ∑ i : n, ∑ j : n, v i * (P i j * x t j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP.apply j i]; ring
    rw [hsplit, hswap, ← two_mul]
    simp only [quadLyapunovGrad_def, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  convert hSum using 1
  exact hEqDeriv.symm

/-- Continuous-time exponential Lyapunov decay along trajectories of `\eqref{eq:plant}`: if
$P = P^\top$, $\dot{x}(t) = A x(t) + B u(t) + g(x(t))$, `InEuclideanGPEnvelope`, and
$g_{\mathrm{safety}}(x(t), u(t)) \le 0$ on $[0, T]$, then $V(x(t)) \le e^{-\lambda t} V(x(0))$
for all $t \in [0, T]$. -/
theorem contLyapunov_exp_decay_of_hasDerivAt [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} (hP : P.IsSymm) (B : Matrix n m ℝ)
    {g μ : (n → ℝ) → (n → ℝ)} {σ : (n → ℝ) → ℝ} {β lam T : ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivAt (fun s ↦ x s i) (controlAffinePlant A B g (x t) (u t) i) t)
    (hEnv : ∀ t ∈ Set.Icc 0 T, InEuclideanGPEnvelope g μ σ β (x t))
    (hSafe : ∀ t ∈ Set.Icc 0 T, contLyapunovSafetyLHS P A B μ σ β lam (x t) (u t) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, quadLyapunov P (x t) ≤ Real.exp (-lam * t) * quadLyapunov P (x 0) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * quadLyapunov P (x s)
  let φ' : ℝ → ℝ := fun s ↦ Real.exp (lam * s) *
    (quadLyapunovGrad P (x s) ⬝ᵥ controlAffinePlant A B g (x s) (u s) +
      lam * quadLyapunov P (x s))
  have hDeriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).exp
    convert hexp.mul (hasDerivAt_quadLyapunov hP (hx t ht)) using 1
    dsimp only [φ']; ring
  have hAnti : AntitoneOn φ (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hDeriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hDeriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        ((contLyapunovDeriv_le_contLyapunovSafetyLHS P A B g μ σ β lam (x t) (u t)
          (hEnv t (interior_subset ht))).trans (hSafe t (interior_subset ht))))
  intro t ht
  have hφ_le : φ t ≤ φ 0 := hAnti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [φ] at hφ_le
  rw [mul_zero, Real.exp_zero, one_mul] at hφ_le
  have hexp_mul : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
  calc
    quadLyapunov P (x t) = Real.exp (-lam * t) * (Real.exp (lam * t) * quadLyapunov P (x t)) := by
      rw [← mul_assoc, hexp_mul, one_mul]
    _ ≤ Real.exp (-lam * t) * quadLyapunov P (x 0) :=
      mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos _).le

/-- Continuous-time sublevel-set trajectory invariance for $P \succeq 0$ and $\lambda \ge 0$. -/
theorem contLyapunov_sublevelSet_invariance_of_hasDerivAt [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} (hP : P.PosSemidef) (B : Matrix n m ℝ)
    {g μ : (n → ℝ) → (n → ℝ)} {σ : (n → ℝ) → ℝ} {β lam α T : ℝ}
    (hlam : 0 ≤ lam) {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx0 : x 0 ∈ lyapunovSublevelSet P α)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivAt (fun s ↦ x s i) (controlAffinePlant A B g (x t) (u t) i) t)
    (hEnv : ∀ t ∈ Set.Icc 0 T, InEuclideanGPEnvelope g μ σ β (x t))
    (hSafe : ∀ t ∈ Set.Icc 0 T, contLyapunovSafetyLHS P A B μ σ β lam (x t) (u t) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ lyapunovSublevelSet P α := by
  have hPsymm : P.IsSymm := by ext i j; simpa using hP.isHermitian.apply i j
  intro t ht
  rw [mem_lyapunovSublevelSet_iff]
  have hdec := contLyapunov_exp_decay_of_hasDerivAt hPsymm B hx hEnv hSafe t ht
  have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hV0_nn : 0 ≤ quadLyapunov P (x 0) := quadLyapunov_nonneg hP (x 0)
  have hV0_le : quadLyapunov P (x 0) ≤ α := (mem_lyapunovSublevelSet_iff P α (x 0)).mp hx0
  nlinarith

/-- Continuous-time `contGPPCIS` and state-constraint invariance when
$\Omega_\alpha(P) \subseteq \mathrm{PCI}$. -/
theorem contGPPCIS_trajectory_invariance_of_hasDerivAt [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} (hP : P.PosSemidef) (B : Matrix n m ℝ)
    {g μ : (n → ℝ) → (n → ℝ)} {σ : (n → ℝ) → ℝ} {β lam α T : ℝ}
    {X : Set (n → ℝ)} {U : Set (m → ℝ)}
    (hlam : 0 ≤ lam) (hSub : lyapunovSublevelSet P α ⊆ contGPPCIS P A B μ σ β lam X U)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx0 : x 0 ∈ lyapunovSublevelSet P α)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivAt (fun s ↦ x s i) (controlAffinePlant A B g (x t) (u t) i) t)
    (hEnv : ∀ t ∈ Set.Icc 0 T, InEuclideanGPEnvelope g μ σ β (x t))
    (hSafe : ∀ t ∈ Set.Icc 0 T, contLyapunovSafetyLHS P A B μ σ β lam (x t) (u t) ≤ 0) :
    ∀ t ∈ Set.Icc 0 T,
      x t ∈ lyapunovSublevelSet P α ∧ x t ∈ contGPPCIS P A B μ σ β lam X U ∧ x t ∈ X := by
  have hSubAll := contLyapunov_sublevelSet_invariance_of_hasDerivAt hP B hlam hx0 hx hEnv hSafe
  intro t ht
  have ht_sub := hSubAll t ht
  exact ⟨ht_sub, hSub ht_sub, ((mem_contGPPCIS_iff ..).mp (hSub ht_sub)).1⟩

end ContinuousGPPCIS

/-! ### Section 4.3 & Algorithm 1: Safe Excitation CLF-QP -/

section SafeExcitationCLFQP

variable {n m : Type*}

/-- The Euclidean CLF-QP cost coincides with `clfQpCost` evaluated at $R_s = I_m$. -/
theorem euclideanClfQpCost_eq_clfQpCost_one [Fintype m] [DecidableEq m]
    (uLin u : m → ℝ) (ρ s : ℝ) :
    euclideanClfQpCost uLin u ρ s = clfQpCost (1 : Matrix m m ℝ) uLin u ρ s := by
  simp [euclideanClfQpCost_def, clfQpCost_def]

/-- Every admissible control $u \in \mathcal{U}$ is feasible for the continuous-time CLF-QP with
slack $s = \max(0, g_{\mathrm{safety}}(x, u))$. -/
theorem isContClfQpFeasible_max_zero [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    {U : Set (m → ℝ)} (x : n → ℝ) {u : m → ℝ} (hu : u ∈ U) :
    IsContClfQpFeasible P A B μ σ β lam U x u
      (max 0 (contLyapunovSafetyLHS P A B μ σ β lam x u)) :=
  (isContClfQpFeasible_iff ..).mpr ⟨hu, le_max_left _ _, le_max_right _ _⟩

/-- For $x \in \mathcal{X}$, membership in `contGPPCIS` is equivalent to zero-slack feasibility. -/
theorem mem_contGPPCIS_iff_exists_zero_slack [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    {X : Set (n → ℝ)} (U : Set (m → ℝ)) {x : n → ℝ} (hx : x ∈ X) :
    x ∈ contGPPCIS P A B μ σ β lam X U ↔
      ∃ u, IsContClfQpFeasible P A B μ σ β lam U x u 0 := by
  simp [hx]

/-- When $R_s \succeq 0$, $\rho \ge 0$, and $s \ge 0$, `clfQpCost` is nonnegative. -/
theorem clfQpCost_nonneg [Fintype m] {Rs : Matrix m m ℝ} (hRs : Rs.PosSemidef)
    (uLin u : m → ℝ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) :
    0 ≤ clfQpCost Rs uLin u ρ s := by
  rw [clfQpCost_def]
  exact add_nonneg (hRs.dotProduct_mulVec_nonneg (u - uLin)) (mul_nonneg hρ hs)

/-- When $R_s \succ 0$, $\rho > 0$, and $s \ge 0$, `clfQpCost` vanishes iff $u = u_{\mathrm{lin}}$
and $s = 0$. -/
theorem clfQpCost_eq_zero_iff [Fintype m] {Rs : Matrix m m ℝ} (hRs : Rs.PosDef)
    (uLin u : m → ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) :
    clfQpCost Rs uLin u ρ s = 0 ↔ u = uLin ∧ s = 0 := by
  rw [clfQpCost_def]
  have hquad_nn : 0 ≤ (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) :=
    hRs.posSemidef.dotProduct_mulVec_nonneg (u - uLin)
  have hslack_nn := mul_nonneg hρ.le hs
  refine ⟨fun hsum ↦ ?_, fun ⟨hu, hs0⟩ ↦ by simp [hu, hs0]⟩
  have hq0 : (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) = 0 := by linarith
  have hs0 : ρ * s = 0 := by linarith
  have hu : u = uLin := by
    by_contra hne
    have hpos : 0 < (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) := by
      simpa using hRs.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith
  exact ⟨hu, (mul_eq_zero.mp hs0).resolve_left hρ.ne'⟩

/-- Inverse-penalty slack bound $s^\star \le (u_0 - u_{\mathrm{lin}}(x))^\top R_s
(u_0 - u_{\mathrm{lin}}(x)) / \rho$ whenever $(u^\star, s^\star)$ beats a zero-slack candidate
$(u_0, 0)$. -/
theorem slack_le_of_clfQpCost_le_zero_slack [Fintype m] {Rs : Matrix m m ℝ}
    (hRs : Rs.PosSemidef) (uLin : (n → ℝ) → (m → ℝ)) (x : n → ℝ)
    (uStar u₀ : m → ℝ) {ρ sStar : ℝ} (hρ : 0 < ρ)
    (hOpt : clfQpCost Rs (uLin x) uStar ρ sStar ≤ clfQpCost Rs (uLin x) u₀ ρ 0) :
    sStar ≤ ((u₀ - uLin x) ⬝ᵥ (Rs *ᵥ (u₀ - uLin x))) / ρ := by
  rw [clfQpCost_def, clfQpCost_def, mul_zero, add_zero] at hOpt
  have hnn : 0 ≤ (uStar - uLin x) ⬝ᵥ (Rs *ᵥ (uStar - uLin x)) :=
    hRs.dotProduct_mulVec_nonneg (uStar - uLin x)
  rw [le_div_iff₀ hρ]; linarith

private lemma contLyapunovSafetyLHS_split [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β lam : ℝ) (x : n → ℝ) (u : m → ℝ) :
    contLyapunovSafetyLHS P A B μ σ β lam x u =
      quadLyapunovGrad P x ⬝ᵥ (B *ᵥ u) +
        (quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + μ x) +
          β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) +
          lam * quadLyapunov P x) := by
  rw [contLyapunovSafetyLHS_def]
  have hvec : A *ᵥ x + B *ᵥ u + μ x = B *ᵥ u + (A *ᵥ x + μ x) := by ext i; simp; ring
  rw [hvec, dotProduct_add]; ring

private lemma contLyapunovSafetyLHS_convex_comb [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β lam : ℝ) (x : n → ℝ) (u₁ u₂ : m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    contLyapunovSafetyLHS P A B μ σ β lam x (a • u₁ + b • u₂) =
      a * contLyapunovSafetyLHS P A B μ σ β lam x u₁ +
        b * contLyapunovSafetyLHS P A B μ σ β lam x u₂ := by
  rw [contLyapunovSafetyLHS_split, contLyapunovSafetyLHS_split, contLyapunovSafetyLHS_split]
  have hlin : quadLyapunovGrad P x ⬝ᵥ (B *ᵥ (a • u₁ + b • u₂)) =
      a * (quadLyapunovGrad P x ⬝ᵥ (B *ᵥ u₁)) + b * (quadLyapunovGrad P x ⬝ᵥ (B *ᵥ u₂)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin]
  set c : ℝ := quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + μ x) +
    β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) + lam * quadLyapunov P x
  linear_combination c * hab.symm

/-- When $\mathcal{U}$ is convex, the feasible region of the continuous-time relaxed CLF-QP
`\eqref{eq:QP}` is convex. -/
theorem convex_contClfQpFeasibleSet [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β lam : ℝ) {U : Set (m → ℝ)} (hU : Convex ℝ U) (x : n → ℝ) :
    Convex ℝ {p : (m → ℝ) × ℝ | IsContClfQpFeasible P A B μ σ β lam U x p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases (isContClfQpFeasible_iff ..).mp hp₁ with ⟨hu₁, hs₁, hLHS₁⟩
  rcases (isContClfQpFeasible_iff ..).mp hp₂ with ⟨hu₂, hs₂, hLHS₂⟩
  rw [Set.mem_ofPred_eq, isContClfQpFeasible_iff]
  refine ⟨hU hu₁ hu₂ ha hb hab, add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂), ?_⟩
  change contLyapunovSafetyLHS P A B μ σ β lam x (a • p₁.1 + b • p₂.1) ≤ a * p₁.2 + b * p₂.2
  rw [contLyapunovSafetyLHS_convex_comb P A B μ σ β lam x p₁.1 p₂.1 hab]
  nlinarith

private lemma quad_comb_eq [Fintype m] {Rs : Matrix m m ℝ} (hRs : Rs.PosSemidef)
    (c d : ℝ) (x y : m → ℝ) :
    (c • x + d • y) ⬝ᵥ (Rs *ᵥ (c • x + d • y)) =
      c ^ 2 * (x ⬝ᵥ (Rs *ᵥ x)) + 2 * c * d * (x ⬝ᵥ (Rs *ᵥ y)) +
        d ^ 2 * (y ⬝ᵥ (Rs *ᵥ y)) := by
  have hcross : (∑ i : m, ∑ j : m, x i * (Rs i j * y j)) =
      ∑ i : m, ∑ j : m, y i * (Rs i j * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : Rs j i = Rs i j := by simpa using hRs.isHermitian.apply i j
    rw [hsym]; ring
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (∑ i : m, ∑ j : m, (c * x i + d * y i) * (Rs i j * (c * x j + d * y j))) =
      (∑ i : m, ∑ j : m, c ^ 2 * (x i * (Rs i j * x j))) +
        (∑ i : m, ∑ j : m, c * d * (x i * (Rs i j * y j))) +
        (∑ i : m, ∑ j : m, c * d * (y i * (Rs i j * x j))) +
        (∑ i : m, ∑ j : m, d ^ 2 * (y i * (Rs i j * y j))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : m, ∑ j : m, c * d * (y i * (Rs i j * x j))) =
      ∑ i : m, ∑ j : m, c * d * (x i * (Rs i j * y j)) := by
    simp only [← Finset.mul_sum]; congr 1; simp only [Finset.mul_sum]; exact hcross.symm
  simp only [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- When $R_s \succeq 0$, `clfQpCost` is jointly convex in $(u, s)$ on
$\mathbb{R}^m \times \mathbb{R}$. -/
theorem convexOn_clfQpCost [Fintype m] {Rs : Matrix m m ℝ} (hRs : Rs.PosSemidef)
    (uLin : m → ℝ) (ρ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : (m → ℝ) × ℝ ↦ clfQpCost Rs uLin p.1 ρ p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [clfQpCost_def, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  set v₁ : m → ℝ := p₁.1 - uLin
  set v₂ : m → ℝ := p₂.1 - uLin
  have hv_comb : (a • p₁.1 + b • p₂.1) - uLin = a • v₁ + b • v₂ := by
    ext j; simp only [v₁, v₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -uLin j * hab.symm
  have hv_diff : (1 : ℝ) • v₁ + (-1 : ℝ) • v₂ = v₁ - v₂ := by ext j; simp [sub_eq_add_neg]
  rw [hv_comb]
  have hcomb := quad_comb_eq hRs a b v₁ v₂
  have hdiff := quad_comb_eq hRs 1 (-1) v₁ v₂
  rw [hv_diff] at hdiff
  have hdiff_nn : 0 ≤ (v₁ - v₂) ⬝ᵥ (Rs *ᵥ (v₁ - v₂)) := hRs.dotProduct_mulVec_nonneg (v₁ - v₂)
  have hgap : a * (v₁ ⬝ᵥ (Rs *ᵥ v₁)) + b * (v₂ ⬝ᵥ (Rs *ᵥ v₂)) -
      (a • v₁ + b • v₂) ⬝ᵥ (Rs *ᵥ (a • v₁ + b • v₂)) =
      a * b * ((v₁ - v₂) ⬝ᵥ (Rs *ᵥ (v₁ - v₂))) := by
    rw [hcomb, hdiff]
    have h1 : a = a * (a + b) := by rw [hab, mul_one]
    have h2 : b = b * (a + b) := by rw [hab, mul_one]
    calc
      a * (v₁ ⬝ᵥ (Rs *ᵥ v₁)) + b * (v₂ ⬝ᵥ (Rs *ᵥ v₂)) -
          (a ^ 2 * (v₁ ⬝ᵥ (Rs *ᵥ v₁)) + 2 * a * b * (v₁ ⬝ᵥ (Rs *ᵥ v₂)) +
            b ^ 2 * (v₂ ⬝ᵥ (Rs *ᵥ v₂)))
        = a * (a + b) * (v₁ ⬝ᵥ (Rs *ᵥ v₁)) + b * (a + b) * (v₂ ⬝ᵥ (Rs *ᵥ v₂)) -
            (a ^ 2 * (v₁ ⬝ᵥ (Rs *ᵥ v₁)) + 2 * a * b * (v₁ ⬝ᵥ (Rs *ᵥ v₂)) +
              b ^ 2 * (v₂ ⬝ᵥ (Rs *ᵥ v₂))) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hab_nn := mul_nonneg (mul_nonneg ha hb) hdiff_nn
  linarith [show ρ * (a * p₁.2 + b * p₂.2) = a * (ρ * p₁.2) + b * (ρ * p₂.2) by ring]

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_contLyapunovSafetyLHS [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β lam : ℝ) (x : n → ℝ) :
    Continuous (fun u : m → ℝ ↦ contLyapunovSafetyLHS P A B μ σ β lam x u) := by
  have h1 : Continuous (fun u : m → ℝ ↦ quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + B *ᵥ u + μ x)) := by
    change Continuous fun u : m → ℝ ↦
      ∑ i : n, quadLyapunovGrad P x i * ((∑ j : n, A i j * x j) + (∑ j : m, B i j * u j) + μ x i)
    refine continuous_sum_real Finset.univ fun i _ ↦ continuous_const.mul ?_
    refine (continuous_const.add ?_).add continuous_const
    exact continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hEq : (fun u : m → ℝ ↦ contLyapunovSafetyLHS P A B μ σ β lam x u) =
      fun u : m → ℝ ↦ quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + B *ᵥ u + μ x) +
        (β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) + lam * quadLyapunov P x) := by
    ext u; rw [contLyapunovSafetyLHS_def, add_assoc]
  rw [hEq]
  exact h1.add continuous_const

private lemma continuous_clfQpCost [Fintype m] (Rs : Matrix m m ℝ) (uLin : m → ℝ) (ρ : ℝ) :
    Continuous (fun p : (m → ℝ) × ℝ ↦ clfQpCost Rs uLin p.1 ρ p.2) := by
  have h1 : Continuous (fun u : m → ℝ ↦ (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin))) := by
    change Continuous fun u : m → ℝ ↦
      ∑ i : m, (u i - uLin i) * (∑ j : m, Rs i j * (u j - uLin j))
    refine continuous_sum_real Finset.univ fun i _ ↦
      ((continuous_apply i).sub continuous_const).mul ?_
    exact continuous_sum_real Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).sub continuous_const)
  have hEq : (fun p : (m → ℝ) × ℝ ↦ clfQpCost Rs uLin p.1 ρ p.2) =
      fun p : (m → ℝ) × ℝ ↦ ((p.1 - uLin) ⬝ᵥ (Rs *ᵥ (p.1 - uLin))) + ρ * p.2 := by
    ext p; rw [clfQpCost_def]
  rw [hEq]
  exact (h1.comp continuous_fst).add (continuous_const.mul continuous_snd)

/-- Existence of a globally optimal safe excitation control $(u^\star, s^\star)$ for the
continuous-time CLF-QP `\eqref{eq:QP}` when $R_s \succeq 0$, $\rho > 0$, and $\mathcal{U}$ is
compact and nonempty. -/
theorem exists_isMinOn_contClfQp [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β lam : ℝ) {Rs : Matrix m m ℝ} (hRs : Rs.PosSemidef) (uLin : m → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set (m → ℝ)} (hUcomp : IsCompact U) (hUne : U.Nonempty)
    (x : n → ℝ) :
    ∃ (uStar : m → ℝ) (sStar : ℝ),
      IsContClfQpFeasible P A B μ σ β lam U x uStar sStar ∧
      ∀ u s, IsContClfQpFeasible P A B μ σ β lam U x u s →
        clfQpCost Rs uLin uStar ρ sStar ≤ clfQpCost Rs uLin u ρ s := by
  rcases hUne with ⟨u₀, hu₀⟩
  let s₀ : ℝ := max 0 (contLyapunovSafetyLHS P A B μ σ β lam x u₀)
  let c₀ : ℝ := clfQpCost Rs uLin u₀ ρ s₀
  let F : Set ((m → ℝ) × ℝ) := {p | IsContClfQpFeasible P A B μ σ β lam U x p.1 p.2}
  let K : Set ((m → ℝ) × ℝ) := {p | p ∈ F ∧ p.2 ≤ c₀ / ρ}
  have hp₀F : (u₀, s₀) ∈ F := isContClfQpFeasible_max_zero P A B μ σ β lam x hu₀
  have hs₀_le : s₀ ≤ c₀ / ρ := by
    rw [le_div_iff₀ hρ]; dsimp only [c₀]; rw [clfQpCost_def]
    have hnn : 0 ≤ (u₀ - uLin) ⬝ᵥ (Rs *ᵥ (u₀ - uLin)) := hRs.dotProduct_mulVec_nonneg (u₀ - uLin)
    linarith
  have hp₀K : (u₀, s₀) ∈ K := ⟨hp₀F, hs₀_le⟩
  have hKsub : K ⊆ U ×ˢ Set.Icc 0 (c₀ / ρ) := by
    rintro ⟨u, s⟩ ⟨hpF, hs_top⟩
    rcases (isContClfQpFeasible_iff ..).mp hpF with ⟨huU, hs0, _⟩
    exact ⟨huU, hs0, hs_top⟩
  have hKclosed : IsClosed K := by
    have hEq : K =
        ({p : (m → ℝ) × ℝ | p.1 ∈ U} ∩ {p : (m → ℝ) × ℝ | 0 ≤ p.2}) ∩
          ({p : (m → ℝ) × ℝ | p.2 ≤ c₀ / ρ} ∩
            {p : (m → ℝ) × ℝ | contLyapunovSafetyLHS P A B μ σ β lam x p.1 ≤ p.2}) := by
      ext ⟨u, s⟩; simp only [K, F, Set.mem_ofPred_eq, isContClfQpFeasible_iff, Set.mem_inter_iff]
      tauto
    rw [hEq]
    exact ((hUcomp.isClosed.preimage continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le ((continuous_contLyapunovSafetyLHS P A B μ σ β lam x).comp continuous_fst)
          continuous_snd))
  have hKcomp : IsCompact K := (hUcomp.prod isCompact_Icc).of_isClosed_subset hKclosed hKsub
  rcases hKcomp.exists_isMinOn ⟨(u₀, s₀), hp₀K⟩ (continuous_clfQpCost Rs uLin ρ).continuousOn with
    ⟨⟨uStar, sStar⟩, hpStarK, hmin⟩
  refine ⟨uStar, sStar, hpStarK.1, fun u s hpF ↦ ?_⟩
  by_cases hs_le : s ≤ c₀ / ρ
  · exact hmin (show (u, s) ∈ K from ⟨hpF, hs_le⟩)
  · push Not at hs_le
    have hc_lt : c₀ < ρ * s := by
      have h1 := (div_lt_iff₀ hρ).mp hs_le; linarith [show s * ρ = ρ * s by ring]
    have hnn : 0 ≤ (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) := hRs.dotProduct_mulVec_nonneg (u - uLin)
    have hpStar_le : clfQpCost Rs uLin uStar ρ sStar ≤ c₀ := hmin hp₀K
    rw [clfQpCost_def] at hpStar_le; rw [clfQpCost_def, clfQpCost_def]; linarith

end SafeExcitationCLFQP

/-! ### Section 4.4: Assumptions A1–A4, Discrete-Time GP-PCIS, and Probabilistic Invariance -/

section DiscreteGPPCIS

variable {n m : Type*}

/-- If `IsNominalCLF P Ad Bd K lam D` holds on a domain containing a nonzero state, then
$\lambda \le 1$. -/
theorem IsNominalCLF.decay_le_one [Fintype n] [Fintype m]
    {P Ad : Matrix n n ℝ} {Bd : Matrix n m ℝ} {K : Matrix m n ℝ} {lam : ℝ} {D : Set (n → ℝ)}
    (h : IsNominalCLF P Ad Bd K lam D) (hne : ∃ x ∈ D, x ≠ 0) :
    lam ≤ 1 := by
  rcases hne with ⟨x, hxD, hx0⟩
  have hVx_pos := quadLyapunov_pos h.posDef_P hx0
  have hVnext_nn := quadLyapunov_nonneg h.posDef_P.posSemidef (nominalClosedLoopMap Ad Bd K x)
  have hdec := h.nominal_decrease x hxD
  nlinarith

/-- Componentwise GP-UCB inner-product bound
$|\nabla V(x)^\top (g(x) - \mu(x))| \le \sum_{i=1}^n \beta \sigma_i(x) |[\nabla V(x)]_i|$. -/
theorem abs_grad_dot_sub_le_sum [Fintype n] (P : Matrix n n ℝ)
    {g μ σ : (n → ℝ) → (n → ℝ)} {β : ℝ} {x : n → ℝ}
    (hEnv : InComponentwiseEnvelope g μ σ β x) :
    |quadLyapunovGrad P x ⬝ᵥ (g x - μ x)| ≤
      ∑ i : n, β * σ x i * |quadLyapunovGrad P x i| := by
  rw [inComponentwiseEnvelope_iff] at hEnv
  calc
    |quadLyapunovGrad P x ⬝ᵥ (g x - μ x)|
      = |∑ i : n, quadLyapunovGrad P x i * (g x i - μ x i)| := rfl
    _ ≤ ∑ i : n, |quadLyapunovGrad P x i * (g x i - μ x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |g x i - μ x i| * |quadLyapunovGrad P x i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
    _ ≤ ∑ i : n, β * σ x i * |quadLyapunovGrad P x i| :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hEnv i) (abs_nonneg (quadLyapunovGrad P x i))

/-- Induced $(\infty, 1)$-norm upper bound on the componentwise GP uncertainty margin. -/
theorem sum_componentwise_margin_le_induced_norm [Fintype n] (P : Matrix n n ℝ)
    (σ : (n → ℝ) → (n → ℝ)) {β σSup : ℝ} (hβ : 0 ≤ β) (x : n → ℝ)
    (hσ : ∀ i : n, σ x i ≤ σSup) :
    ∑ i : n, β * σ x i * |quadLyapunovGrad P x i| ≤
      β * σSup * ∑ i : n, |quadLyapunovGrad P x i| := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ i) hβ)
      (abs_nonneg (quadLyapunovGrad P x i))

/-- State-estimation margin absorption under Assumption A4. -/
theorem safety_of_stateEstimate_margin [Fintype n] {safetyFun : (n → ℝ) → ℝ}
    {x xHat : n → ℝ} {εx lip : ℝ}
    (hEst : InStateEstimateBound x xHat εx) (hLipNonneg : 0 ≤ lip)
    (hLip : |safetyFun x - safetyFun xHat| ≤ lip * √((x - xHat) ⬝ᵥ (x - xHat)))
    (hMargin : safetyFun xHat + lip * εx ≤ 0) :
    safetyFun x ≤ 0 := by
  rw [inStateEstimateBound_iff] at hEst
  have hdiff := (le_abs_self _).trans hLip
  have hmul := mul_le_mul_of_nonneg_left hEst hLipNonneg
  linarith

/-- Every state in `discGPPCIS` lies in the state constraint set `X`. -/
theorem discGPPCIS_subset [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) :
    discGPPCIS P A B μ σ β η dt lam X U ⊆ X :=
  fun _ hx ↦ ((mem_discGPPCIS_iff ..).mp hx).1

/-- Adaptive expansion of `discGPPCIS` as componentwise GP uncertainty contracts. -/
theorem discGPPCIS_mono_sigma [Fintype n] [Fintype m]
    (P A : Matrix n n ℝ) (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ))
    {σ₁ σ₂ : (n → ℝ) → (n → ℝ)} {β : ℝ} (hβ : 0 ≤ β) (η dt lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) (hσ : ∀ x ∈ X, ∀ i, σ₂ x i ≤ σ₁ x i) :
    discGPPCIS P A B μ σ₁ β η dt lam X U ⊆ discGPPCIS P A B μ σ₂ β η dt lam X U := by
  intro x hx
  rcases (mem_discGPPCIS_iff ..).mp hx with ⟨hxX, u, hFeas⟩
  rcases (isDiscPcisConstraintFeasible_iff ..).mp hFeas with ⟨huU, hs0, hLHS⟩
  rw [mem_discGPPCIS_iff]
  refine ⟨hxX, u, (isDiscPcisConstraintFeasible_iff ..).mpr ⟨huU, hs0, ?_⟩⟩
  have hsum : (∑ i : n, β * σ₂ x i * |quadLyapunovGrad P x i|) ≤
      ∑ i : n, β * σ₁ x i * |quadLyapunovGrad P x i| :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ x hxX i) hβ)
        (abs_nonneg (quadLyapunovGrad P x i))
  rw [discLyapunovSafetyLHS_def] at hLHS ⊢
  linarith

/-- One-step discrete-time Lyapunov bound $V(x^+) - V(x) \le -\lambda V(x) + s$ under relaxed QP
feasibility, `InComponentwiseEnvelope`, and `InDiscretizationBound`. -/
theorem discLyapunov_decrease_of_feasible [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g μ σ : (n → ℝ) → (n → ℝ)}
    {β η dt lam : ℝ} {U : Set (m → ℝ)} {x xNext : n → ℝ} {u : m → ℝ} {s : ℝ}
    (hFeas : IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u s)
    (hEnv : InComponentwiseEnvelope g μ σ β x)
    (hDisc : InDiscretizationBound P A B g μ η dt x xNext u) :
    quadLyapunov P xNext - quadLyapunov P x ≤ -lam * quadLyapunov P x + s := by
  rw [inDiscretizationBound_iff] at hDisc
  have hDisc_le := (le_abs_self _).trans hDisc
  have hGrad_le := (le_abs_self _).trans (abs_grad_dot_sub_le_sum P hEnv)
  have hLHS := ((isDiscPcisConstraintFeasible_iff ..).mp hFeas).2.2
  rw [discEulerModelDelta_def] at hDisc_le; rw [discLyapunovSafetyLHS_def] at hLHS; linarith

/-- Zero-slack discrete-time Lyapunov contraction $V(x^+) - V(x) \le -\lambda V(x)$ and
$V(x^+) \le (1 - \lambda) V(x)$. -/
theorem discLyapunov_contraction_of_zero_slack [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g μ σ : (n → ℝ) → (n → ℝ)}
    {β η dt lam : ℝ} {U : Set (m → ℝ)} {x xNext : n → ℝ} {u : m → ℝ}
    (hFeas : IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0)
    (hEnv : InComponentwiseEnvelope g μ σ β x)
    (hDisc : InDiscretizationBound P A B g μ η dt x xNext u) :
    quadLyapunov P xNext - quadLyapunov P x ≤ -lam * quadLyapunov P x ∧
      quadLyapunov P xNext ≤ (1 - lam) * quadLyapunov P x := by
  have hdec := discLyapunov_decrease_of_feasible hFeas hEnv hDisc
  exact ⟨by linarith, by linarith⟩

/-- Deterministic one-step sublevel-set and PCIS invariance when
$\Omega_\alpha(P) \subseteq \mathcal{S}_t$ and $s = 0$. -/
theorem sublevelSet_step_invariance_of_discGPPCIS [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g μ σ : (n → ℝ) → (n → ℝ)}
    {β η dt lam α : ℝ} {X : Set (n → ℝ)} {U : Set (m → ℝ)} {x xNext : n → ℝ} {u : m → ℝ}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hSub : lyapunovSublevelSet P α ⊆ discGPPCIS P A B μ σ β η dt lam X U)
    (hx : x ∈ lyapunovSublevelSet P α)
    (hFeas : IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0)
    (hEnv : InComponentwiseEnvelope g μ σ β x)
    (hDisc : InDiscretizationBound P A B g μ η dt x xNext u) :
    xNext ∈ lyapunovSublevelSet P α ∧
      xNext ∈ discGPPCIS P A B μ σ β η dt lam X U ∧
      xNext ∈ X ∧ u ∈ U := by
  have hVx_nn := quadLyapunov_nonneg hP x
  have hdec := (discLyapunov_contraction_of_zero_slack hFeas hEnv hDisc).1
  have hlamVx_nn := mul_nonneg hlam hVx_nn
  have hx_le := (mem_lyapunovSublevelSet_iff P α x).mp hx
  have hxNext_sub : xNext ∈ lyapunovSublevelSet P α := by rw [mem_lyapunovSublevelSet_iff]; linarith
  have hxNext_pcis := hSub hxNext_sub
  exact ⟨hxNext_sub, hxNext_pcis,
    ((mem_discGPPCIS_iff ..).mp hxNext_pcis).1,
    ((isDiscPcisConstraintFeasible_iff ..).mp hFeas).1⟩

/-- Bridge from `sublevelSet_step_invariance_of_discGPPCIS` to
`Dynamics.IsRobustPositiveInvariantSet`. -/
theorem isRobustPositiveInvariantSet_lyapunovSublevelSet_of_discGPPCIS [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {μ σ : (n → ℝ) → (n → ℝ)}
    {β η dt lam α : ℝ} {X : Set (n → ℝ)} {U : Set (m → ℝ)}
    {uPolicy : (n → ℝ) → (m → ℝ)}
    {nextState : (n → ℝ) → ((n → ℝ) → (n → ℝ)) → (n → ℝ)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hSub : lyapunovSublevelSet P α ⊆ discGPPCIS P A B μ σ β η dt lam X U)
    (hFeas : ∀ x ∈ lyapunovSublevelSet P α,
      IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x (uPolicy x) 0)
    (hDisc : ∀ x ∈ lyapunovSublevelSet P α, ∀ g,
      InComponentwiseEnvelope g μ σ β x →
        InDiscretizationBound P A B g μ η dt x (nextState x g) (uPolicy x)) :
    Dynamics.IsRobustPositiveInvariantSet nextState X
      {g | ∀ x ∈ X, InComponentwiseEnvelope g μ σ β x}
      (lyapunovSublevelSet P α) := by
  rw [Dynamics.isRobustPositiveInvariantSet_iff]
  refine ⟨hSub.trans (discGPPCIS_subset P A B μ σ β η dt lam X U), fun x hx g hg ↦ ?_⟩
  have hxX := ((mem_discGPPCIS_iff ..).mp (hSub hx)).1
  exact (sublevelSet_step_invariance_of_discGPPCIS hP hlam hSub hx (hFeas x hx) (hg x hxX)
    (hDisc x hx g (hg x hxX))).1

/-- Repaired one-step probabilistic invariance guarantee (Theorem 4.1). -/
theorem prob_step_invariance_of_discGPPCIS
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure ℙ] [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g : Ω → (n → ℝ) → (n → ℝ)}
    {μ σ : (n → ℝ) → (n → ℝ)} {β η dt lam α δt : ℝ}
    {X : Set (n → ℝ)} {U : Set (m → ℝ)} {x : n → ℝ} {xNext : Ω → (n → ℝ)} {u : m → ℝ}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hSub : lyapunovSublevelSet P α ⊆ discGPPCIS P A B μ σ β η dt lam X U)
    (hx : x ∈ lyapunovSublevelSet P α)
    (hFeas : IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0)
    (hDisc : ∀ ω, InDiscretizationBound P A B (g ω) μ η dt x (xNext ω) u)
    (hProb : 1 - δt ≤ ℙ.real {ω | InComponentwiseEnvelope (g ω) μ σ β x}) :
    1 - δt ≤ ℙ.real {ω | xNext ω ∈ lyapunovSublevelSet P α ∧
      xNext ω ∈ discGPPCIS P A B μ σ β η dt lam X U ∧
      xNext ω ∈ X ∧ u ∈ U} :=
  hProb.trans <| MeasureTheory.measureReal_mono fun ω hω ↦
    sublevelSet_step_invariance_of_discGPPCIS hP hlam hSub hx hFeas hω (hDisc ω)

/-- Repaired all-time recursive probabilistic invariance guarantee (Theorem 4.1). -/
theorem prob_infinite_horizon_invariance_of_discGPPCIS
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure ℙ] [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g : Ω → (n → ℝ) → (n → ℝ)}
    {μ σ : (n → ℝ) → (n → ℝ)} {β η dt lam α δt : ℝ}
    {X : Set (n → ℝ)} {U : Set (m → ℝ)}
    {xSeq : ℕ → Ω → (n → ℝ)} {uSeq : ℕ → Ω → (m → ℝ)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hSub : lyapunovSublevelSet P α ⊆ discGPPCIS P A B μ σ β η dt lam X U)
    (hInit : ∀ ω, xSeq 0 ω ∈ lyapunovSublevelSet P α)
    (hStep : ∀ ω j, xSeq j ω ∈ lyapunovSublevelSet P α →
      IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U (xSeq j ω) (uSeq j ω) 0 ∧
        InDiscretizationBound P A B (g ω) μ η dt (xSeq j ω) (xSeq (j + 1) ω) (uSeq j ω))
    (hProb : 1 - δt ≤ ℙ.real {ω | ∀ x ∈ X, InComponentwiseEnvelope (g ω) μ σ β x}) :
    1 - δt ≤ ℙ.real {ω | ∀ j : ℕ,
      xSeq j ω ∈ lyapunovSublevelSet P α ∧
        xSeq j ω ∈ discGPPCIS P A B μ σ β η dt lam X U ∧
        xSeq j ω ∈ X ∧ uSeq j ω ∈ U} := by
  refine hProb.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  have hSubAll : ∀ j : ℕ, xSeq j ω ∈ lyapunovSublevelSet P α := by
    intro j
    induction j with
    | zero => exact hInit ω
    | succ j ih =>
      have hxX := ((mem_discGPPCIS_iff ..).mp (hSub ih)).1
      rcases hStep ω j ih with ⟨hFeas, hDisc⟩
      exact (sublevelSet_step_invariance_of_discGPPCIS hP hlam hSub ih hFeas (hω _ hxX) hDisc).1
  intro j
  have hj := hSubAll j
  have hpcis := hSub hj
  exact ⟨hj, hpcis, ((mem_discGPPCIS_iff ..).mp hpcis).1,
    ((isDiscPcisConstraintFeasible_iff ..).mp (hStep ω j hj).1).1⟩

private lemma measureReal_biInter_range_ge
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ]
    (E : ℕ → Set Ω) (δSeq : ℕ → ℝ) (T : ℕ)
    (hMeas : ∀ k < T, MeasurableSet (E k))
    (hStep : ∀ k < T, 1 - δSeq k ≤ ℙ.real (E k)) :
    1 - (∑ k ∈ Finset.range T, δSeq k) ≤ ℙ.real (⋂ k ∈ Finset.range T, E k) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hIH := ih (fun k hk ↦ hMeas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hStep k (Nat.lt_succ_of_lt hk))
    let A : Set Ω := ⋂ k ∈ Finset.range T, E k
    have hInter_eq : (⋂ k ∈ Finset.range (T + 1), E k) = A ∩ E T := by
      ext ω
      simp only [A, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), h T (Or.inr rfl)⟩,
        fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) fun hEq ↦ hEq ▸ h2⟩
    rw [hInter_eq, Finset.sum_range_succ]
    have hET_meas := hMeas T (Nat.lt_succ_self T)
    have hET_prob := hStep T (Nat.lt_succ_self T)
    have hAdd : ℙ.real (A ∪ E T) + ℙ.real (A ∩ E T) = ℙ.real A + ℙ.real (E T) := by
      have hm := MeasureTheory.measure_union_add_inter A hET_meas (μ := ℙ)
      have h1 : (ℙ (A ∪ E T) + ℙ (A ∩ E T)).toReal = ℙ.real (A ∪ E T) + ℙ.real (A ∩ E T) :=
        ENNReal.toReal_add (MeasureTheory.measure_ne_top ℙ _) (MeasureTheory.measure_ne_top ℙ _)
      have h2 : (ℙ A + ℙ (E T)).toReal = ℙ.real A + ℙ.real (E T) :=
        ENNReal.toReal_add (MeasureTheory.measure_ne_top ℙ _) (MeasureTheory.measure_ne_top ℙ _)
      rw [← h1, hm, h2]
    have hUnion_le : ℙ.real (A ∪ E T) ≤ 1 :=
      (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans (by simp)
    linarith

/-- Repaired finite-horizon union-bound safety guarantee under time-varying GP posteriors and
per-step risk allocation (Section 2.2 `\label{subsec:risk}`, Theorem 4.1 `\label{thm:pcis}`). -/
theorem prob_finite_horizon_safety_of_risk_budget
    {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure ℙ] [Fintype n] [Fintype m]
    {P A : Matrix n n ℝ} {B : Matrix n m ℝ} {g : Ω → (n → ℝ) → (n → ℝ)}
    {μSeq σSeq : ℕ → (n → ℝ) → (n → ℝ)} {βSeq δSeq : ℕ → ℝ}
    {η dt lam α δ : ℝ} {T : ℕ}
    {X : Set (n → ℝ)} {U : Set (m → ℝ)}
    {xSeq : ℕ → Ω → (n → ℝ)} {uSeq : ℕ → Ω → (m → ℝ)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hSub : ∀ k ≤ T, lyapunovSublevelSet P α ⊆
      discGPPCIS P A B (μSeq k) (σSeq k) (βSeq k) η dt lam X U)
    (hInit : ∀ ω, xSeq 0 ω ∈ lyapunovSublevelSet P α)
    (hStep : ∀ ω, ∀ k < T, xSeq k ω ∈ lyapunovSublevelSet P α →
      IsDiscPcisConstraintFeasible P A B (μSeq k) (σSeq k) (βSeq k) η dt lam U
          (xSeq k ω) (uSeq k ω) 0 ∧
        InDiscretizationBound P A B (g ω) (μSeq k) η dt (xSeq k ω) (xSeq (k + 1) ω) (uSeq k ω))
    (hTerm : ∀ ω, xSeq T ω ∈ lyapunovSublevelSet P α → uSeq T ω ∈ U)
    (hMeas : ∀ k < T, MeasurableSet
      {ω | InComponentwiseEnvelope (g ω) (μSeq k) (σSeq k) (βSeq k) (xSeq k ω)})
    (hProb : ∀ k < T, 1 - δSeq k ≤ ℙ.real
      {ω | InComponentwiseEnvelope (g ω) (μSeq k) (σSeq k) (βSeq k) (xSeq k ω)})
    (hBudget : ∑ k ∈ Finset.range T, δSeq k ≤ δ) :
    1 - δ ≤ ℙ.real {ω | ∀ j ≤ T,
      xSeq j ω ∈ lyapunovSublevelSet P α ∧
        xSeq j ω ∈ discGPPCIS P A B (μSeq j) (σSeq j) (βSeq j) η dt lam X U ∧
        xSeq j ω ∈ X ∧ uSeq j ω ∈ U} := by
  let E : ℕ → Set Ω := fun k ↦
    {ω | InComponentwiseEnvelope (g ω) (μSeq k) (σSeq k) (βSeq k) (xSeq k ω)}
  have hInter : 1 - δ ≤ ℙ.real (⋂ k ∈ Finset.range T, E k) := by
    have h1 := measureReal_biInter_range_ge ℙ E δSeq T hMeas hProb
    linarith
  refine hInter.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  have hEnvAll : ∀ k < T,
      InComponentwiseEnvelope (g ω) (μSeq k) (σSeq k) (βSeq k) (xSeq k ω) := fun k hk ↦
    (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) k)) (Finset.mem_range.mpr hk)
  have hSubAll : ∀ j ≤ T, xSeq j ω ∈ lyapunovSublevelSet P α := by
    intro j
    induction j with
    | zero => intro _; exact hInit ω
    | succ j ih =>
      intro hjT
      have hj_lt := Nat.lt_of_succ_le hjT
      have hj_le := Nat.le_of_succ_le hjT
      have hj_sub := ih hj_le
      rcases hStep ω j hj_lt hj_sub with ⟨hFeas, hDisc⟩
      exact (sublevelSet_step_invariance_of_discGPPCIS hP hlam (hSub j hj_le)
        hj_sub hFeas (hEnvAll j hj_lt) hDisc).1
  intro j hjT
  have hj_sub := hSubAll j hjT
  have hj_pcis := hSub j hjT hj_sub
  have hj_X := ((mem_discGPPCIS_iff ..).mp hj_pcis).1
  have hj_U : uSeq j ω ∈ U := by
    rcases Nat.lt_or_eq_of_le hjT with hj_lt | rfl
    · exact ((isDiscPcisConstraintFeasible_iff ..).mp (hStep ω j hj_lt hj_sub).1).1
    · exact hTerm ω hj_sub
  exact ⟨hj_sub, hj_pcis, hj_X, hj_U⟩

end DiscreteGPPCIS

end

end Papers.arxiv_2605_09772
