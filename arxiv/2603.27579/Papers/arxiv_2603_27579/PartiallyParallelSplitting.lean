module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Tang, Hongjin He, "A Robust Low-Rank
   Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise",
   arXiv:2603.27579 (v1), https://arxiv.org/abs/2603.27579. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_27579/README.md.
-/

public import Papers.arxiv_2603_27579.Subproblems
public import PaperLib.Optimization.FirstOrder.BregmanIteration

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Partially Parallel Splitting Method for RLRP (`\Phi = I`) and Theorem 1

Formalizes the three-block separable convex splitting reformulation (`\eqref{R-RLRP}`,
`\eqref{tb}`), the augmented Lagrangian (`\eqref{alag}`), the saddle-point formulation
(`\eqref{SD-one}`), Algorithm 1 (`\ref{alg_I}`, `\eqref{u_update}`–`\eqref{relax}`), and
**Theorem 1** establishing global convergence and worst-case
$\mathcal{O}(1/N)$ iteration complexity under $rs > 2$ and $\gamma \in (0, 2)$ from Section 3.2
of Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **Three-block saddle point (`\eqref{tb}`, `\eqref{alag}`, `\eqref{SD-one}`)**: `ppsmAugmentedLag`,
  `IsPPSMSaddlePoint`, `PPSMDualSolSet`, `isPPSMSaddlePoint_iff_kkt`.
- **Metric $Q$ & positive definiteness (`rs > 2`)**: `PPSMState`, `ppsmQInner`, `ppsmQNormSq`,
  `ppsmQNormSq_eq_sum_squares`, `exists_pos_mul_norm_sq_le_ppsmQNormSq`.
- **Algorithm 1 & Theorem 1 (`\ref{alg_I}`)**: `IsPPSMTrajectory`,
  `ppsm_contraction_step`, `ppsm_step_diff_antitone`, `theorem_1_ppsm_convergence_and_rate`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`), Section 3.2:
- `\eqref{alag}`, `\eqref{SD-one}`: `ppsmAugmentedLag`, `IsPPSMSaddlePoint`, `PPSMDualSolSet`.
- `\eqref{u_update}`–`\eqref{relax}`, Algorithm `\ref{alg_I}`: `IsPPSMTrajectory`.
- **Theorem 1**: `theorem_1_ppsm_convergence_and_rate`.

## Formalization Notes

None (the RLRP specialization and `\eqref{prel}` errata witness live in
`Papers.arxiv_2603_27579.RLRPPartiallyParallel`).
-/

@[expose] public section

namespace Papers.arxiv_2603_27579

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Filter Topology

/-! ### 1. Three-Block Separable Problem, Augmented Lagrangian, and Saddle Points -/

section SaddlePointSetup

/-- Reduced state vector $\zeta = (v, w, \lambda)$ in
$\mathcal{V} \times \mathcal{W} \times \mathcal{L}$ equipped with the $\ell_2$ product inner
product. -/
abbrev PPSMState (V W L : Type*) := WithLp 2 (V × W × L)

private lemma ppsmState_ext {V W L : Type*} {ζ₁ ζ₂ : PPSMState V W L}
    (h1 : ζ₁.ofLp.1 = ζ₂.ofLp.1) (h2 : ζ₁.ofLp.2.1 = ζ₂.ofLp.2.1)
    (h3 : ζ₁.ofLp.2.2 = ζ₂.ofLp.2.2) : ζ₁ = ζ₂ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 (Prod.ext h2 h3))

private lemma continuous_ofLp_ppsm {V W L : Type*}
    [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace L] :
    Continuous (WithLp.ofLp : PPSMState V W L → V × W × L) :=
  WithLp.prod_continuous_ofLp 2 V (W × L)

variable {U V W L : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Augmented Lagrangian function (`\eqref{alag}`, lines 288–291):
$\mathcal{L}_\beta(u, v, w, \lambda) = f(u) + g(v) + h(w) - \langle \lambda, Au + Bv + Cw \rangle +
\frac{\beta}{2}\|Au + Bv + Cw\|^2$. Setting $\beta = 0$ yields $\mathcal{L}_0$
(`\eqref{SD-one}`). -/
def ppsmAugmentedLag (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (β : ℝ) (u : U) (v : V) (w : W) (lam : L) : ℝ :=
  f u + g v + h w - ⟪lam, A u + B v + C w⟫_ℝ + (β / 2) * ‖A u + B v + C w‖ ^ 2

/-- Saddle-point condition for `\eqref{SD-one}`: $\xi^* = (u^*, v^*, w^*, \lambda^*) \in \Omega^*$
satisfies $\mathcal{L}_0(u^*, v^*, w^*, \lambda) \le \mathcal{L}_0(u^*, v^*, w^*, \lambda^*) \le
\mathcal{L}_0(u, v, w, \lambda^*)$ for all $(u, v, w, \lambda)$. -/
def IsPPSMSaddlePoint (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (u : U) (v : V) (w : W) (lam : L) : Prop :=
  (∀ lam' : L, ppsmAugmentedLag f g h A B C 0 u v w lam' ≤
    ppsmAugmentedLag f g h A B C 0 u v w lam) ∧
  (∀ (u' : U) (v' : V) (w' : W), ppsmAugmentedLag f g h A B C 0 u v w lam ≤
    ppsmAugmentedLag f g h A B C 0 u' v' w' lam)

theorem ppsmAugmentedLag_def (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (β : ℝ) (u : U) (v : V) (w : W) (lam : L) :
    ppsmAugmentedLag f g h A B C β u v w lam =
      f u + g v + h w - ⟪lam, A u + B v + C w⟫_ℝ + (β / 2) * ‖A u + B v + C w‖ ^ 2 := rfl

theorem isPPSMSaddlePoint_def (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (u : U) (v : V) (w : W) (lam : L) :
    IsPPSMSaddlePoint f g h A B C u v w lam ↔
      (∀ lam' : L, ppsmAugmentedLag f g h A B C 0 u v w lam' ≤
        ppsmAugmentedLag f g h A B C 0 u v w lam) ∧
      (∀ (u' : U) (v' : V) (w' : W), ppsmAugmentedLag f g h A B C 0 u v w lam ≤
        ppsmAugmentedLag f g h A B C 0 u' v' w' lam) := Iff.rfl

/-- Reduced saddle-point set $\Delta^* := \{\zeta^* = (v^*, w^*, \lambda^*) \mid \exists u^*,
(u^*, v^*, w^*, \lambda^*) \in \Omega^*\}$ (`\label{theorem_1}`, line 432). -/
def PPSMDualSolSet (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L) : Set (PPSMState V W L) :=
  {ζ | ∃ u : U, IsPPSMSaddlePoint f g h A B C u ζ.ofLp.1 ζ.ofLp.2.1 ζ.ofLp.2.2}

/-- Equivalence between the minimax saddle-point condition `\eqref{SD-one}` and the KKT
subdifferential optimality conditions $A u^* + B v^* + C w^* = 0$,
$A^* \lambda^* \in \partial f(u^*)$, $B^* \lambda^* \in \partial g(v^*)$,
$C^* \lambda^* \in \partial h(w^*)$. -/
theorem isPPSMSaddlePoint_iff_kkt {f : U → ℝ} {g : V → ℝ} {h : W → ℝ}
    {A : U →ₗ[ℝ] L} {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    {As : L →ₗ[ℝ] U} {Bs : L →ₗ[ℝ] V} {Cs : L →ₗ[ℝ] W}
    (hA : Optimization.IsAdjointPair A As)
    (hB : Optimization.IsAdjointPair B Bs)
    (hC : Optimization.IsAdjointPair C Cs)
    (u : U) (v : V) (w : W) (lam : L) :
    IsPPSMSaddlePoint f g h A B C u v w lam ↔
      A u + B v + C w = 0 ∧
      As lam ∈ Optimization.hilbertSubdiff f u ∧
      Bs lam ∈ Optimization.hilbertSubdiff g v ∧
      Cs lam ∈ Optimization.hilbertSubdiff h w := by
  simp only [IsPPSMSaddlePoint, ppsmAugmentedLag, zero_div, zero_mul, add_zero,
    Optimization.mem_hilbertSubdiff_iff]
  constructor
  · rintro ⟨hmax, hmin⟩
    have hfeas : A u + B v + C w = 0 := by
      set r : L := A u + B v + C w
      have h1 := hmax (lam - r)
      rw [inner_sub_left] at h1
      have hsq : ‖r‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨hfeas, fun u' ↦ ?_, fun v' ↦ ?_, fun w' ↦ ?_⟩
    · have h1 := hmin u' v w
      rw [hfeas, inner_zero_right, sub_zero] at h1
      have hadj : ⟪As lam, u' - u⟫_ℝ = ⟪lam, A u' + B v + C w⟫_ℝ := by
        rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hA (u' - u) lam,
          real_inner_comm, map_sub]
        have hAu : A u = -(B v + C w) := by
          calc A u = (A u + B v + C w) - (B v + C w) := by abel
            _ = -(B v + C w) := by rw [hfeas, zero_sub]
        rw [hAu, sub_neg_eq_add, add_assoc]
      linarith
    · have h1 := hmin u v' w
      rw [hfeas, inner_zero_right, sub_zero] at h1
      have hadj : ⟪Bs lam, v' - v⟫_ℝ = ⟪lam, A u + B v' + C w⟫_ℝ := by
        rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hB (v' - v) lam,
          real_inner_comm, map_sub]
        have hBv : B v = -(A u + C w) := by
          calc B v = (A u + B v + C w) - (A u + C w) := by abel
            _ = -(A u + C w) := by rw [hfeas, zero_sub]
        rw [hBv, sub_neg_eq_add, show B v' + (A u + C w) = A u + B v' + C w by abel]
      linarith
    · have h1 := hmin u v w'
      rw [hfeas, inner_zero_right, sub_zero] at h1
      have hadj : ⟪Cs lam, w' - w⟫_ℝ = ⟪lam, A u + B v + C w'⟫_ℝ := by
        rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hC (w' - w) lam,
          real_inner_comm, map_sub]
        have hCw : C w = -(A u + B v) := by
          calc C w = (A u + B v + C w) - (A u + B v) := by abel
            _ = -(A u + B v) := by rw [hfeas, zero_sub]
        rw [hCw, sub_neg_eq_add, show C w' + (A u + B v) = A u + B v + C w' by abel]
      linarith
  · rintro ⟨hfeas, hfu, hgv, hhw⟩
    refine ⟨fun lam' ↦ by rw [hfeas, inner_zero_right, inner_zero_right], fun u' v' w' ↦ ?_⟩
    rw [hfeas, inner_zero_right, sub_zero]
    have h1 := hfu u'
    have h2 := hgv v'
    have h3 := hhw w'
    rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hA (u' - u) lam,
      real_inner_comm, map_sub] at h1
    rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hB (v' - v) lam,
      real_inner_comm, map_sub] at h2
    rw [real_inner_comm, ← Optimization.isAdjointPair_iff.mp hC (w' - w) lam,
      real_inner_comm, map_sub] at h3
    have hsum : ⟪lam, A u' - A u⟫_ℝ + ⟪lam, B v' - B v⟫_ℝ + ⟪lam, C w' - C w⟫_ℝ =
        ⟪lam, A u' + B v' + C w'⟫_ℝ := by
      rw [← inner_add_right, ← inner_add_right]
      congr 1
      calc (A u' - A u) + (B v' - B v) + (C w' - C w)
          = (A u' + B v' + C w') - (A u + B v + C w) := by abel
        _ = A u' + B v' + C w' := by rw [hfeas, sub_zero]
    linarith

end SaddlePointSetup

/-! ### 2. The Metric Matrix $Q$ and Positive Definiteness under $rs > 2$ -/

section MetricQ

variable {V W L : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Bilinear form $\langle \zeta_1, Q \zeta_2 \rangle$ induced by the metric matrix $Q$
(`\label{sec:IPhi}`, line 424):
$$Q = \begin{pmatrix} r\beta B^\top B & O & -B^\top \\ O & r\beta C^\top C & -C^\top \\
-B & -C & \frac{s}{\beta} I \end{pmatrix}.$$ -/
def ppsmQInner (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L) (r s β : ℝ)
    (ζ₁ ζ₂ : PPSMState V W L) : ℝ :=
  r * β * ⟪B ζ₁.ofLp.1, B ζ₂.ofLp.1⟫_ℝ + r * β * ⟪C ζ₁.ofLp.2.1, C ζ₂.ofLp.2.1⟫_ℝ -
    ⟪B ζ₁.ofLp.1 + C ζ₁.ofLp.2.1, ζ₂.ofLp.2.2⟫_ℝ -
    ⟪ζ₁.ofLp.2.2, B ζ₂.ofLp.1 + C ζ₂.ofLp.2.1⟫_ℝ +
    (s / β) * ⟪ζ₁.ofLp.2.2, ζ₂.ofLp.2.2⟫_ℝ

/-- Squared $Q$-norm $\|\zeta\|_Q^2 := \langle \zeta, Q \zeta \rangle$ (`\label{theorem_1}`,
line 440). -/
def ppsmQNormSq (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L) (r s β : ℝ) (ζ : PPSMState V W L) : ℝ :=
  ppsmQInner B C r s β ζ ζ

theorem ppsmQInner_symm (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L) (r s β : ℝ)
    (ζ₁ ζ₂ : PPSMState V W L) :
    ppsmQInner B C r s β ζ₁ ζ₂ = ppsmQInner B C r s β ζ₂ ζ₁ := by
  unfold ppsmQInner
  rw [real_inner_comm (B ζ₁.ofLp.1), real_inner_comm (C ζ₁.ofLp.2.1),
    real_inner_comm (B ζ₁.ofLp.1 + C ζ₁.ofLp.2.1), real_inner_comm ζ₁.ofLp.2.2,
    real_inner_comm ζ₁.ofLp.2.2]
  ring

/-- Polarization identity in the $Q$-metric:
$\|\zeta_1\|_Q^2 - \|\zeta_2\|_Q^2 = 2\langle \zeta_1, Q(\zeta_1 - \zeta_2)\rangle -
\|\zeta_1 - \zeta_2\|_Q^2$. -/
theorem ppsmQNormSq_sub_eq (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L) (r s β : ℝ)
    (ζ₁ ζ₂ : PPSMState V W L) :
    ppsmQNormSq B C r s β ζ₁ - ppsmQNormSq B C r s β ζ₂ =
      2 * ppsmQInner B C r s β ζ₁ (ζ₁ - ζ₂) - ppsmQNormSq B C r s β (ζ₁ - ζ₂) := by
  have h1 : (ζ₁ - ζ₂).ofLp.1 = ζ₁.ofLp.1 - ζ₂.ofLp.1 := rfl
  have h2 : (ζ₁ - ζ₂).ofLp.2.1 = ζ₁.ofLp.2.1 - ζ₂.ofLp.2.1 := rfl
  have h3 : (ζ₁ - ζ₂).ofLp.2.2 = ζ₁.ofLp.2.2 - ζ₂.ofLp.2.2 := rfl
  unfold ppsmQNormSq ppsmQInner
  rw [h1, h2, h3]
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  rw [real_inner_comm (B ζ₂.ofLp.1) (B ζ₁.ofLp.1),
    real_inner_comm (C ζ₂.ofLp.2.1) (C ζ₁.ofLp.2.1),
    real_inner_comm ζ₂.ofLp.2.2 ζ₁.ofLp.2.2,
    real_inner_comm (B ζ₁.ofLp.1) ζ₁.ofLp.2.2,
    real_inner_comm (C ζ₁.ofLp.2.1) ζ₁.ofLp.2.2,
    real_inner_comm (B ζ₁.ofLp.1) ζ₂.ofLp.2.2,
    real_inner_comm (C ζ₁.ofLp.2.1) ζ₂.ofLp.2.2,
    real_inner_comm (B ζ₂.ofLp.1) ζ₁.ofLp.2.2,
    real_inner_comm (C ζ₂.ofLp.2.1) ζ₁.ofLp.2.2,
    real_inner_comm (B ζ₂.ofLp.1) ζ₂.ofLp.2.2,
    real_inner_comm (C ζ₂.ofLp.2.1) ζ₂.ofLp.2.2]
  ring

/-- Complete-the-square decomposition of $\|\zeta\|_Q^2$ (`\label{sec:IPhi}`, line 429):
$$\|\zeta\|_Q^2 = r\beta \left\|Bv - \frac{1}{r\beta}\lambda\right\|^2 +
r\beta \left\|Cw - \frac{1}{r\beta}\lambda\right\|^2 + \frac{rs - 2}{r\beta}\|\lambda\|^2.$$ -/
theorem ppsmQNormSq_eq_sum_squares (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    {r s β : ℝ} (hr : r ≠ 0) (hβ : β ≠ 0) (ζ : PPSMState V W L) :
    ppsmQNormSq B C r s β ζ =
      r * β * ‖B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 +
        r * β * ‖C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 +
        ((r * s - 2) / (r * β)) * ‖ζ.ofLp.2.2‖ ^ 2 := by
  unfold ppsmQNormSq ppsmQInner
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm ζ.ofLp.2.2 (B ζ.ofLp.1), real_inner_comm ζ.ofLp.2.2 (C ζ.ofLp.2.1)]
  field_simp [hr, hβ]
  ring

theorem ppsmQNormSq_nonneg (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    {r s β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hrs : 2 ≤ r * s) (ζ : PPSMState V W L) :
    0 ≤ ppsmQNormSq B C r s β ζ := by
  rw [ppsmQNormSq_eq_sum_squares B C hr.ne' hβ.ne']
  have h1 : 0 ≤ r * β * ‖B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 := by positivity
  have h2 : 0 ≤ r * β * ‖C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 := by positivity
  have h3 : 0 ≤ ((r * s - 2) / (r * β)) * ‖ζ.ofLp.2.2‖ ^ 2 := by
    refine mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  linarith

/-- Strict positive definiteness of $Q$ when $r > 0$, $\beta > 0$, $rs > 2$, and $B, C$ are
injective (`\label{sec:IPhi}`, line 429). -/
theorem ppsmQNormSq_pos_of_ne_zero {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    (hB_inj : Function.Injective B) (hC_inj : Function.Injective C)
    {r s β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hrs : 2 < r * s)
    {ζ : PPSMState V W L} (hζ : ζ ≠ 0) :
    0 < ppsmQNormSq B C r s β ζ := by
  have hnn := ppsmQNormSq_nonneg B C hr hβ hrs.le ζ
  refine lt_of_le_of_ne hnn fun h0 ↦ hζ ?_
  rw [ppsmQNormSq_eq_sum_squares B C hr.ne' hβ.ne'] at h0
  have h1 : 0 ≤ r * β * ‖B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 := by positivity
  have h2 : 0 ≤ r * β * ‖C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 := by positivity
  have hc3 : 0 < (r * s - 2) / (r * β) := div_pos (by linarith) (by positivity)
  have h3 : 0 ≤ ((r * s - 2) / (r * β)) * ‖ζ.ofLp.2.2‖ ^ 2 := by positivity
  have hlam0 : ζ.ofLp.2.2 = 0 := by
    have : ((r * s - 2) / (r * β)) * ‖ζ.ofLp.2.2‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hc3.ne'))
  have hv0 : ζ.ofLp.1 = 0 := by
    have : r * β * ‖B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 = 0 := by linarith
    have hBv : B ζ.ofLp.1 = 0 := by
      have hn : ‖B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
      have hsub0 : B ζ.ofLp.1 - (1 / (r * β)) • ζ.ofLp.2.2 = 0 := norm_eq_zero.mp hn
      rw [hlam0, smul_zero, sub_zero] at hsub0
      exact hsub0
    exact hB_inj (hBv.trans (map_zero B).symm)
  have hw0 : ζ.ofLp.2.1 = 0 := by
    have : r * β * ‖C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ ^ 2 = 0 := by linarith
    have hCw : C ζ.ofLp.2.1 = 0 := by
      have hn : ‖C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2‖ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
      have hsub0 : C ζ.ofLp.2.1 - (1 / (r * β)) • ζ.ofLp.2.2 = 0 := norm_eq_zero.mp hn
      rw [hlam0, smul_zero, sub_zero] at hsub0
      exact hsub0
    exact hC_inj (hCw.trans (map_zero C).symm)
  exact ppsmState_ext hv0 hw0 hlam0

/-- Coercivity lower bound $\exists \alpha > 0, \forall \zeta, \alpha \|\zeta\|^2 \le \|\zeta\|_Q^2$
on finite-dimensional spaces when $rs > 2$ and $B, C$ are injective. -/
theorem exists_pos_mul_norm_sq_le_ppsmQNormSq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ L] {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    (hB_inj : Function.Injective B) (hC_inj : Function.Injective C)
    {r s β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hrs : 2 < r * s) :
    ∃ α : ℝ, 0 < α ∧ ∀ ζ : PPSMState V W L, α * ‖ζ‖ ^ 2 ≤ ppsmQNormSq B C r s β ζ := by
  by_cases hnt : Nontrivial (PPSMState V W L)
  · have hcont_B : Continuous B := LinearMap.continuous_of_finiteDimensional B
    have hcont_C : Continuous C := LinearMap.continuous_of_finiteDimensional C
    have hcont_Q : Continuous (ppsmQNormSq B C r s β) := by
      unfold ppsmQNormSq ppsmQInner
      have h1 : Continuous (fun ζ : PPSMState V W L ↦ B ζ.ofLp.1) :=
        hcont_B.comp (continuous_fst.comp continuous_ofLp_ppsm)
      have h2 : Continuous (fun ζ : PPSMState V W L ↦ C ζ.ofLp.2.1) :=
        hcont_C.comp (continuous_fst.comp (continuous_snd.comp continuous_ofLp_ppsm))
      have h3 : Continuous (fun ζ : PPSMState V W L ↦ ζ.ofLp.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_ofLp_ppsm)
      exact ((((continuous_const.mul (h1.inner h1)).add
        (continuous_const.mul (h2.inner h2))).sub ((h1.add h2).inner h3)).sub
        (h3.inner (h1.add h2))).add (continuous_const.mul (h3.inner h3))
    have hne_sphere : (Metric.sphere (0 : PPSMState V W L) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ :=
      (isCompact_sphere (0 : PPSMState V W L) 1).exists_isMinOn hne_sphere hcont_Q.continuousOn
    have hζ₀_norm : ‖ζ₀‖ = 1 := by simpa using hζ₀_mem
    have hα_pos : 0 < ppsmQNormSq B C r s β ζ₀ :=
      ppsmQNormSq_pos_of_ne_zero hB_inj hC_inj hr hβ hrs (by
        intro h0; simp [h0] at hζ₀_norm)
    refine ⟨ppsmQNormSq B C r s β ζ₀, hα_pos, fun ζ ↦ ?_⟩
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp [ppsmQNormSq, ppsmQInner]
    · have hn_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      let u : PPSMState V W L := ‖ζ‖⁻¹ • ζ
      have hu_mem : u ∈ Metric.sphere (0 : PPSMState V W L) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hn_pos.ne']
      have hmin : ppsmQNormSq B C r s β ζ₀ ≤ ppsmQNormSq B C r s β u := hζ₀_min hu_mem
      have hhom : ppsmQNormSq B C r s β u = (‖ζ‖⁻¹) ^ 2 * ppsmQNormSq B C r s β ζ := by
        have h1 : u.ofLp.1 = ‖ζ‖⁻¹ • ζ.ofLp.1 := rfl
        have h2 : u.ofLp.2.1 = ‖ζ‖⁻¹ • ζ.ofLp.2.1 := rfl
        have h3 : u.ofLp.2.2 = ‖ζ‖⁻¹ • ζ.ofLp.2.2 := rfl
        unfold ppsmQNormSq ppsmQInner
        rw [h1, h2, h3]
        simp only [map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]
        ring
      rw [hhom] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖ζ‖)
      calc ppsmQNormSq B C r s β ζ₀ * ‖ζ‖ ^ 2
          = ‖ζ‖ ^ 2 * ppsmQNormSq B C r s β ζ₀ := by ring
        _ ≤ ‖ζ‖ ^ 2 * ((‖ζ‖⁻¹) ^ 2 * ppsmQNormSq B C r s β ζ) := hmul
        _ = ppsmQNormSq B C r s β ζ := by field_simp [hn_pos.ne']
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun ζ ↦ ?_⟩
    have h0 : ζ = 0 := Subsingleton.elim ζ 0
    subst h0; simp [ppsmQNormSq, ppsmQInner]

end MetricQ

/-! ### 3. Algorithm 1 (`\ref{alg_I}`) and Theorem 1 -/

section Theorem1

variable {U V W L : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Sequence predicate for Algorithm 1 (`\ref{alg_I}`, `\eqref{u_update}`–`\eqref{relax}`):
given iterates $\zeta^k = (v^k, w^k, \lambda^k)$, predictions $\tilde{\zeta}^k =
(\tilde{v}^k, \tilde{w}^k, \tilde{\lambda}^k)$, and $u^{k+1}$:
1. $u^{k+1}$ minimizes
   $u \mapsto f(u) + \frac{\beta}{2s}\|Au + Bv^k + Cw^k - \frac{s}{\beta}\lambda^k\|^2$,
2. $\tilde{\lambda}^k = \lambda^k - \frac{\beta}{s}(A u^{k+1} + B v^k + C w^k)$ (`\eqref{ppsml}`),
3. $\tilde{v}^k$ minimizes
   $v \mapsto g(v) + \frac{r\beta}{2}
   \|Bv - Bv^k - \frac{1}{r\beta}(2\tilde{\lambda}^k - \lambda^k)\|^2$ (`\eqref{ppsmvw}`),
4. $\tilde{w}^k$ minimizes
   $w \mapsto h(w) + \frac{r\beta}{2}
   \|Cw - Cw^k - \frac{1}{r\beta}(2\tilde{\lambda}^k - \lambda^k)\|^2$ (`\eqref{ppsmvw}`),
5. $\zeta^{k+1} = \zeta^k - \gamma(\zeta^k - \tilde{\zeta}^k)$ (`\eqref{relax}`). -/
def IsPPSMTrajectory (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (r s β γ : ℝ) (u : ℕ → U) (ζ ζTilde : ℕ → PPSMState V W L) : Prop :=
  ∀ k : ℕ,
    (∀ u' : U,
      f (u (k + 1)) + (β / (2 * s)) *
        ‖A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2 ≤
      f u' + (β / (2 * s)) *
        ‖A u' + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2) ∧
    (ζTilde k).ofLp.2.2 =
      (ζ k).ofLp.2.2 - (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) ∧
    (∀ v' : V,
      g (ζTilde k).ofLp.1 + (r * β / 2) *
        ‖B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1 - (1 / (r * β)) •
          ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
      g v' + (r * β / 2) *
        ‖B v' - B (ζ k).ofLp.1 - (1 / (r * β)) •
          ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ∧
    (∀ w' : W,
      h (ζTilde k).ofLp.2.1 + (r * β / 2) *
        ‖C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1 - (1 / (r * β)) •
          ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
      h w' + (r * β / 2) *
        ‖C w' - C (ζ k).ofLp.2.1 - (1 / (r * β)) •
          ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ∧
    ζ (k + 1) = ζ k - γ • (ζ k - ζTilde k)

theorem isPPSMTrajectory_def (f : U → ℝ) (g : V → ℝ) (h : W → ℝ)
    (A : U →ₗ[ℝ] L) (B : V →ₗ[ℝ] L) (C : W →ₗ[ℝ] L)
    (r s β γ : ℝ) (u : ℕ → U) (ζ ζTilde : ℕ → PPSMState V W L) :
    IsPPSMTrajectory f g h A B C r s β γ u ζ ζTilde ↔
      ∀ k : ℕ,
        (∀ u' : U,
          f (u (k + 1)) + (β / (2 * s)) *
            ‖A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2 ≤
          f u' + (β / (2 * s)) *
            ‖A u' + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2) ∧
        (ζTilde k).ofLp.2.2 =
          (ζ k).ofLp.2.2 - (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) ∧
        (∀ v' : V,
          g (ζTilde k).ofLp.1 + (r * β / 2) *
            ‖B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1 - (1 / (r * β)) •
              ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
          g v' + (r * β / 2) *
            ‖B v' - B (ζ k).ofLp.1 - (1 / (r * β)) •
              ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ∧
        (∀ w' : W,
          h (ζTilde k).ofLp.2.1 + (r * β / 2) *
            ‖C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1 - (1 / (r * β)) •
              ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
          h w' + (r * β / 2) *
            ‖C w' - C (ζ k).ofLp.2.1 - (1 / (r * β)) •
              ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ∧
        ζ (k + 1) = ζ k - γ • (ζ k - ζTilde k) := Iff.rfl

private lemma subgrad_ineq_of_isMin_quad {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {φ : X → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (K : X →ₗ[ℝ] Y) (r₀ : Y)
    {c : ℝ} (hc : 0 < c) {x₀ : X}
    (hmin : ∀ x' : X, φ x₀ + (c / 2) * ‖K x₀ - r₀‖ ^ 2 ≤ φ x' + (c / 2) * ‖K x' - r₀‖ ^ 2)
    (x' : X) :
    φ x₀ - φ x' ≤ ⟪c • (K x₀ - r₀), K x' - K x₀⟫_ℝ := by
  set d : Y := K x' - K x₀
  have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 →
      φ x₀ - φ x' ≤ c * ⟪K x₀ - r₀, d⟫_ℝ + t * ((c / 2) * ‖d‖ ^ 2) := by
    intro t ht0 ht1
    let xt : X := (1 - t) • x₀ + t • x'
    have hconv := hφ.2 (Set.mem_univ x₀) (Set.mem_univ x') (sub_nonneg.mpr ht1) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hxt_eq : xt = x₀ + t • (x' - x₀) := by
      dsimp [xt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hlin : K xt - r₀ = (K x₀ - r₀) + t • d := by
      rw [hxt_eq, map_add, map_smul, map_sub]
      dsimp [d]
      abel
    have h1 := hmin xt
    rw [hlin, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at h1
    have hmul : t * (φ x₀ - φ x') ≤
        t * (c * ⟪K x₀ - r₀, d⟫_ℝ + t * ((c / 2) * ‖d‖ ^ 2)) := by
      have hconv' : t * (φ x₀ - φ x') ≤ φ x₀ - φ xt := by linarith
      have hcoeff : (c / 2) * (2 * (t * ⟪K x₀ - r₀, d⟫_ℝ)) =
          t * (c * ⟪K x₀ - r₀, d⟫_ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  have hle : φ x₀ - φ x' ≤ c * ⟪K x₀ - r₀, d⟫_ℝ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set M : ℝ := (c / 2) * ‖d‖ ^ 2 + 1
    have hM : 0 < M := by positivity
    set t : ℝ := min 1 (ε / M)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε hM)
    have ht1 : t ≤ 1 := min_le_left 1 (ε / M)
    have htM : t * ((c / 2) * ‖d‖ ^ 2) ≤ ε := by
      calc t * ((c / 2) * ‖d‖ ^ 2) ≤ (ε / M) * M := by
            refine mul_le_mul (min_le_right 1 (ε / M)) ?_ (by positivity) (div_nonneg hε.le hM.le)
            dsimp [M]; linarith
        _ = ε := div_mul_cancel₀ ε hM.ne'
    linarith [hquad t ht0 ht1]
  rw [real_inner_smul_left]
  exact hle

private lemma ppsm_step_vi {f : U → ℝ} {g : V → ℝ} {h : W → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)
    {A : U →ₗ[ℝ] L} {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    {r s β γ : ℝ} (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β)
    {u : ℕ → U} {ζ ζTilde : ℕ → PPSMState V W L}
    (htraj : IsPPSMTrajectory f g h A B C r s β γ u ζ ζTilde) (k : ℕ) :
    (∀ u' : U, f (u (k + 1)) - f u' ≤ ⟪(ζTilde k).ofLp.2.2, A (u (k + 1)) - A u'⟫_ℝ) ∧
    (∀ v' : V, g (ζTilde k).ofLp.1 - g v' ≤
      ⟪(ζTilde k).ofLp.2.2 - (r * β) • (B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) +
        ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), B (ζTilde k).ofLp.1 - B v'⟫_ℝ) ∧
    (∀ w' : W, h (ζTilde k).ofLp.2.1 - h w' ≤
      ⟪(ζTilde k).ofLp.2.2 - (r * β) • (C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) +
        ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), C (ζTilde k).ofLp.2.1 - C w'⟫_ℝ) := by
  obtain ⟨hu_min, hlam_eq, hv_min, hw_min, _⟩ := htraj k
  refine ⟨fun u' ↦ ?_, fun v' ↦ ?_, fun w' ↦ ?_⟩
  · have hmin' : ∀ x' : U,
        f (u (k + 1)) + ((β / s) / 2) *
          ‖A (u (k + 1)) - ((s / β) • (ζ k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1)‖ ^ 2 ≤
        f x' + ((β / s) / 2) *
          ‖A x' - ((s / β) • (ζ k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1)‖ ^ 2 := by
      intro x'
      have hrew : ∀ x : U,
          A x - ((s / β) • (ζ k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1) =
            A x + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2 :=
        fun x ↦ by abel
      rw [hrew, hrew, show (β / s) / 2 = β / (2 * s) by ring]
      exact hu_min x'
    have hvi := subgrad_ineq_of_isMin_quad hf A
      ((s / β) • (ζ k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1)
      (div_pos hβ hs) hmin' u'
    have hcoeff : (β / s) • (A (u (k + 1)) -
        ((s / β) • (ζ k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1)) =
        -(ζTilde k).ofLp.2.2 := by
      rw [hlam_eq]
      simp only [smul_sub, smul_add, smul_smul]
      rw [show (β / s) * (s / β) = 1 by field_simp [hs.ne', hβ.ne'], one_smul]
      module
    rw [hcoeff, inner_neg_left, ← inner_neg_right, neg_sub] at hvi
    exact hvi
  · have hmin' : ∀ x' : V,
        g (ζTilde k).ofLp.1 + ((r * β) / 2) *
          ‖B (ζTilde k).ofLp.1 - (B (ζ k).ofLp.1 + (1 / (r * β)) •
            ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))‖ ^ 2 ≤
        g x' + ((r * β) / 2) *
          ‖B x' - (B (ζ k).ofLp.1 + (1 / (r * β)) •
            ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))‖ ^ 2 := by
      intro x'
      rw [← sub_sub, ← sub_sub]
      exact hv_min x'
    have hvi := subgrad_ineq_of_isMin_quad hg B
      (B (ζ k).ofLp.1 + (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))
      (mul_pos hr hβ) hmin' v'
    have hcoeff : (r * β) • (B (ζTilde k).ofLp.1 -
        (B (ζ k).ofLp.1 + (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))) =
        -((ζTilde k).ofLp.2.2 - (r * β) • (B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) +
          ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)) := by
      rw [sub_add_eq_sub_sub, smul_sub, smul_smul,
        show (r * β) * (1 / (r * β)) = 1 by field_simp [hr.ne', hβ.ne'], one_smul, two_smul]
      abel
    rw [hcoeff, inner_neg_left, ← inner_neg_right, neg_sub] at hvi
    exact hvi
  · have hmin' : ∀ x' : W,
        h (ζTilde k).ofLp.2.1 + ((r * β) / 2) *
          ‖C (ζTilde k).ofLp.2.1 - (C (ζ k).ofLp.2.1 + (1 / (r * β)) •
            ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))‖ ^ 2 ≤
        h x' + ((r * β) / 2) *
          ‖C x' - (C (ζ k).ofLp.2.1 + (1 / (r * β)) •
            ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))‖ ^ 2 := by
      intro x'
      rw [← sub_sub, ← sub_sub]
      exact hw_min x'
    have hvi := subgrad_ineq_of_isMin_quad hh C
      (C (ζ k).ofLp.2.1 + (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))
      (mul_pos hr hβ) hmin' w'
    have hcoeff : (r * β) • (C (ζTilde k).ofLp.2.1 -
        (C (ζ k).ofLp.2.1 + (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2))) =
        -((ζTilde k).ofLp.2.2 - (r * β) • (C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) +
          ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)) := by
      rw [sub_add_eq_sub_sub, smul_sub, smul_smul,
        show (r * β) * (1 / (r * β)) = 1 by field_simp [hr.ne', hβ.ne'], one_smul, two_smul]
      abel
    rw [hcoeff, inner_neg_left, ← inner_neg_right, neg_sub] at hvi
    exact hvi

/-- Fejér-type contraction inequality for Algorithm 1 (`\label{theorem_1}`, He–Hou–Yang 2016):
$$\|\zeta^{k+1} - \zeta^*\|_Q^2 + \gamma(2 - \gamma)\|\zeta^k - \tilde{\zeta}^k\|_Q^2 \le
\|\zeta^k - \zeta^*\|_Q^2.$$ -/
theorem ppsm_contraction_step {f : U → ℝ} {g : V → ℝ} {h : W → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)
    {A : U →ₗ[ℝ] L} {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    {r s β γ : ℝ} (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β) (hγ : 0 < γ)
    {u : ℕ → U} {ζ ζTilde : ℕ → PPSMState V W L}
    (htraj : IsPPSMTrajectory f g h A B C r s β γ u ζ ζTilde)
    {uStar : U} {ζStar : PPSMState V W L}
    (hsaddle : IsPPSMSaddlePoint f g h A B C uStar ζStar.ofLp.1 ζStar.ofLp.2.1 ζStar.ofLp.2.2)
    (k : ℕ) :
    ppsmQNormSq B C r s β (ζ (k + 1) - ζStar) +
      γ * (2 - γ) * ppsmQNormSq B C r s β (ζ k - ζTilde k) ≤
    ppsmQNormSq B C r s β (ζ k - ζStar) := by
  obtain ⟨hmax, hmin⟩ := hsaddle
  have hfeas : A uStar + B ζStar.ofLp.1 + C ζStar.ofLp.2.1 = 0 := by
    set res : L := A uStar + B ζStar.ofLp.1 + C ζStar.ofLp.2.1
    have h1 := hmax (ζStar.ofLp.2.2 - res)
    simp only [ppsmAugmentedLag, zero_div, zero_mul, add_zero, inner_sub_left] at h1
    have hsq : ‖res‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  obtain ⟨hvi_u, hvi_v, hvi_w⟩ := ppsm_step_vi hf hg hh hr hs hβ htraj k
  obtain ⟨_, hlam_eq, _, _, hrelax⟩ := htraj k
  have hsp := hmin (u (k + 1)) (ζTilde k).ofLp.1 (ζTilde k).ofLp.2.1
  simp only [ppsmAugmentedLag, zero_div, zero_mul, add_zero, hfeas, inner_zero_right,
    sub_zero] at hsp
  have hsum_vi : ⟪ζStar.ofLp.2.2, A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1⟫_ℝ ≤
      ⟪(ζTilde k).ofLp.2.2, A (u (k + 1)) - A uStar⟫_ℝ +
      ⟪(ζTilde k).ofLp.2.2 - (r * β) • (B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) +
        ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), B (ζTilde k).ofLp.1 - B ζStar.ofLp.1⟫_ℝ +
      ⟪(ζTilde k).ofLp.2.2 - (r * β) • (C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) +
        ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1⟫_ℝ := by
    linarith [hvi_u uStar, hvi_v ζStar.ofLp.1, hvi_w ζStar.ofLp.2.1]
  set dv : L := B (ζ k).ofLp.1 - B (ζTilde k).ofLp.1
  set dw : L := C (ζ k).ofLp.2.1 - C (ζTilde k).ofLp.2.1
  set dlam : L := (ζ k).ofLp.2.2 - (ζTilde k).ofLp.2.2
  set ev : L := B (ζ k).ofLp.1 - B ζStar.ofLp.1
  set ew : L := C (ζ k).ofLp.2.1 - C ζStar.ofLp.2.1
  set elam : L := (ζ k).ofLp.2.2 - ζStar.ofLp.2.2
  have hAu_eq : A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1 =
      (s / β) • dlam - (dv + dw) := by
    have h1 : A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 = (s / β) • dlam := by
      have h2 : (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) = dlam := by
        change (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) =
          (ζ k).ofLp.2.2 - (ζTilde k).ofLp.2.2
        rw [hlam_eq]; abel
      rw [← h2, smul_smul, show (s / β) * (β / s) = 1 by field_simp [hs.ne', hβ.ne'], one_smul]
    calc A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1
        = (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) - (dv + dw) := by
            dsimp [dv, dw]; abel
      _ = (s / β) • dlam - (dv + dw) := by rw [h1]
  have hB_tilde_k : B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1 = -dv := by dsimp [dv]; abel
  have hC_tilde_k : C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1 = -dw := by dsimp [dw]; abel
  have hB_tilde_s : B (ζTilde k).ofLp.1 - B ζStar.ofLp.1 = ev - dv := by dsimp [ev, dv]; abel
  have hC_tilde_s : C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1 = ew - dw := by dsimp [ew, dw]; abel
  have hlam_tilde_k : (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2 = -dlam := by dsimp [dlam]; abel
  have hlam_tilde_s : (ζTilde k).ofLp.2.2 - ζStar.ofLp.2.2 = elam - dlam := by
    dsimp [elam, dlam]; abel
  have hlhs_eq : ⟪(ζTilde k).ofLp.2.2, A (u (k + 1)) - A uStar⟫_ℝ +
      ⟪(ζTilde k).ofLp.2.2, B (ζTilde k).ofLp.1 - B ζStar.ofLp.1⟫_ℝ +
      ⟪(ζTilde k).ofLp.2.2, C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1⟫_ℝ -
      ⟪ζStar.ofLp.2.2, A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1⟫_ℝ =
      ⟪elam - dlam, (s / β) • dlam - (dv + dw)⟫_ℝ := by
    have hA_diff : (A (u (k + 1)) - A uStar) + (B (ζTilde k).ofLp.1 - B ζStar.ofLp.1) +
        (C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1) =
        A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1 := by
      calc (A (u (k + 1)) - A uStar) + (B (ζTilde k).ofLp.1 - B ζStar.ofLp.1) +
            (C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1)
          = (A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1) -
              (A uStar + B ζStar.ofLp.1 + C ζStar.ofLp.2.1) := by abel
        _ = A (u (k + 1)) + B (ζTilde k).ofLp.1 + C (ζTilde k).ofLp.2.1 := by rw [hfeas, sub_zero]
    rw [← inner_add_right, ← inner_add_right, hA_diff, ← inner_sub_left, hlam_tilde_s, hAu_eq]
  have hvi_inner :
      ppsmQNormSq B C r s β (ζ k - ζTilde k) ≤
        ppsmQInner B C r s β (ζ k - ζStar) (ζ k - ζTilde k) := by
    have hexp : 0 ≤ ppsmQInner B C r s β (ζ k - ζStar) (ζ k - ζTilde k) -
        ppsmQNormSq B C r s β (ζ k - ζTilde k) := by
      have h1 : 0 ≤ ⟪elam - dlam, (s / β) • dlam - (dv + dw)⟫_ℝ +
          ⟪-(r * β) • (-dv) + (-dlam), ev - dv⟫_ℝ +
          ⟪-(r * β) • (-dw) + (-dlam), ew - dw⟫_ℝ := by
        have hrew1 : ⟪(ζTilde k).ofLp.2.2 - (r * β) • (B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) +
              ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), B (ζTilde k).ofLp.1 - B ζStar.ofLp.1⟫_ℝ =
            ⟪(ζTilde k).ofLp.2.2, B (ζTilde k).ofLp.1 - B ζStar.ofLp.1⟫_ℝ +
              ⟪-(r * β) • (-dv) + (-dlam), ev - dv⟫_ℝ := by
          rw [hB_tilde_k, hlam_tilde_k, hB_tilde_s, ← inner_add_left]
          congr 1; module
        have hrew2 : ⟪(ζTilde k).ofLp.2.2 - (r * β) • (C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) +
              ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2), C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1⟫_ℝ =
            ⟪(ζTilde k).ofLp.2.2, C (ζTilde k).ofLp.2.1 - C ζStar.ofLp.2.1⟫_ℝ +
              ⟪-(r * β) • (-dw) + (-dlam), ew - dw⟫_ℝ := by
          rw [hC_tilde_k, hlam_tilde_k, hC_tilde_s, ← inner_add_left]
          congr 1; module
        rw [hrew1, hrew2] at hsum_vi
        linarith
      have hsub1 : (ζ k - ζStar).ofLp.1 = (ζ k).ofLp.1 - ζStar.ofLp.1 := rfl
      have hsub2 : (ζ k - ζStar).ofLp.2.1 = (ζ k).ofLp.2.1 - ζStar.ofLp.2.1 := rfl
      have hsub3 : (ζ k - ζStar).ofLp.2.2 = (ζ k).ofLp.2.2 - ζStar.ofLp.2.2 := rfl
      have ht1 : (ζ k - ζTilde k).ofLp.1 = (ζ k).ofLp.1 - (ζTilde k).ofLp.1 := rfl
      have ht2 : (ζ k - ζTilde k).ofLp.2.1 = (ζ k).ofLp.2.1 - (ζTilde k).ofLp.2.1 := rfl
      have ht3 : (ζ k - ζTilde k).ofLp.2.2 = (ζ k).ofLp.2.2 - (ζTilde k).ofLp.2.2 := rfl
      have hq_diff : ppsmQInner B C r s β (ζ k - ζStar) (ζ k - ζTilde k) -
          ppsmQNormSq B C r s β (ζ k - ζTilde k) =
          ⟪elam - dlam, (s / β) • dlam - (dv + dw)⟫_ℝ +
          ⟪-(r * β) • (-dv) + (-dlam), ev - dv⟫_ℝ +
          ⟪-(r * β) • (-dw) + (-dlam), ew - dw⟫_ℝ := by
        unfold ppsmQNormSq ppsmQInner
        rw [hsub1, hsub2, hsub3, ht1, ht2, ht3, map_sub, map_sub, map_sub, map_sub]
        change r * β * ⟪ev, dv⟫_ℝ + r * β * ⟪ew, dw⟫_ℝ - ⟪ev + ew, dlam⟫_ℝ -
            ⟪elam, dv + dw⟫_ℝ + (s / β) * ⟪elam, dlam⟫_ℝ -
            (r * β * ⟪dv, dv⟫_ℝ + r * β * ⟪dw, dw⟫_ℝ - ⟪dv + dw, dlam⟫_ℝ -
              ⟪dlam, dv + dw⟫_ℝ + (s / β) * ⟪dlam, dlam⟫_ℝ) = _
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          inner_neg_left, real_inner_smul_left, real_inner_smul_right, neg_smul]
        rw [real_inner_comm dv ev, real_inner_comm dw ew,
          real_inner_comm ev dlam, real_inner_comm ew dlam,
          real_inner_comm dv dlam, real_inner_comm dw dlam]
        ring
      linarith
    linarith
  have hrel_star : ζ (k + 1) - ζStar = (ζ k - ζStar) - γ • (ζ k - ζTilde k) := by
    rw [hrelax]; abel
  have hpol := ppsmQNormSq_sub_eq B C r s β (ζ k - ζStar) (ζ (k + 1) - ζStar)
  have hdiff_eq : (ζ k - ζStar) - (ζ (k + 1) - ζStar) = γ • (ζ k - ζTilde k) := by
    rw [hrel_star]; abel
  rw [hdiff_eq] at hpol
  have hsm1 : (γ • (ζ k - ζTilde k)).ofLp.1 = γ • (ζ k - ζTilde k).ofLp.1 := rfl
  have hsm2 : (γ • (ζ k - ζTilde k)).ofLp.2.1 = γ • (ζ k - ζTilde k).ofLp.2.1 := rfl
  have hsm3 : (γ • (ζ k - ζTilde k)).ofLp.2.2 = γ • (ζ k - ζTilde k).ofLp.2.2 := rfl
  have hlin_Q : ppsmQInner B C r s β (ζ k - ζStar) (γ • (ζ k - ζTilde k)) =
      γ * ppsmQInner B C r s β (ζ k - ζStar) (ζ k - ζTilde k) := by
    unfold ppsmQInner
    rw [hsm1, hsm2, hsm3]
    simp only [map_smul, inner_add_right, real_inner_smul_right]
    ring
  have hhom_Q : ppsmQNormSq B C r s β (γ • (ζ k - ζTilde k)) =
      γ ^ 2 * ppsmQNormSq B C r s β (ζ k - ζTilde k) := by
    unfold ppsmQNormSq ppsmQInner
    rw [hsm1, hsm2, hsm3]
    simp only [map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hlin_Q, hhom_Q] at hpol
  nlinarith [mul_le_mul_of_nonneg_left hvi_inner hγ.le]

/-- Monotonicity of the squared $Q$-norm step residual $\|\zeta^k - \tilde{\zeta}^k\|_Q^2$
along Algorithm 1 (`\label{theorem_1}` (b), He–Hou–Yang 2016):
$$\|\zeta^{k+1} - \tilde{\zeta}^{k+1}\|_Q^2 \le \|\zeta^k - \tilde{\zeta}^k\|_Q^2.$$ -/
theorem ppsm_step_diff_antitone {f : U → ℝ} {g : V → ℝ} {h : W → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)
    {A : U →ₗ[ℝ] L} {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    {r s β γ : ℝ} (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hrs : 2 ≤ r * s)
    {u : ℕ → U} {ζ ζTilde : ℕ → PPSMState V W L}
    (htraj : IsPPSMTrajectory f g h A B C r s β γ u ζ ζTilde)
    (k : ℕ) :
    ppsmQNormSq B C r s β (ζ (k + 1) - ζTilde (k + 1)) ≤
      ppsmQNormSq B C r s β (ζ k - ζTilde k) := by
  obtain ⟨hu_k, hv_k, hw_k⟩ := ppsm_step_vi hf hg hh hr hs hβ htraj k
  obtain ⟨hu_k1, hv_k1, hw_k1⟩ := ppsm_step_vi hf hg hh hr hs hβ htraj (k + 1)
  obtain ⟨_, hlam_k, _, _, hrelax_k⟩ := htraj k
  obtain ⟨_, hlam_k1, _, _, _⟩ := htraj (k + 1)
  have hsum_u : 0 ≤ ⟪(ζTilde k).ofLp.2.2 - (ζTilde (k + 1)).ofLp.2.2,
      A (u (k + 1)) - A (u (k + 2))⟫_ℝ := by
    have h1 := hu_k (u (k + 2))
    have h2 := hu_k1 (u (k + 1))
    have hrew : ⟪(ζTilde (k + 1)).ofLp.2.2, A (u (k + 2)) - A (u (k + 1))⟫_ℝ =
        -⟪(ζTilde (k + 1)).ofLp.2.2, A (u (k + 1)) - A (u (k + 2))⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [hrew] at h2
    rw [inner_sub_left]
    linarith
  have hsum_v : 0 ≤ ⟪((ζTilde k).ofLp.2.2 - (ζTilde (k + 1)).ofLp.2.2) -
      (r * β) • ((B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) -
        (B (ζTilde (k + 1)).ofLp.1 - B (ζ (k + 1)).ofLp.1)) +
      (((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2) -
        ((ζTilde (k + 1)).ofLp.2.2 - (ζ (k + 1)).ofLp.2.2)),
      B (ζTilde k).ofLp.1 - B (ζTilde (k + 1)).ofLp.1⟫_ℝ := by
    have h1 := hv_k (ζTilde (k + 1)).ofLp.1
    have h2 := hv_k1 (ζTilde k).ofLp.1
    have hrew : B (ζTilde (k + 1)).ofLp.1 - B (ζTilde k).ofLp.1 =
        -(B (ζTilde k).ofLp.1 - B (ζTilde (k + 1)).ofLp.1) := by abel
    rw [hrew, inner_neg_right] at h2
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1 h2 ⊢
    linarith
  have hsum_w : 0 ≤ ⟪((ζTilde k).ofLp.2.2 - (ζTilde (k + 1)).ofLp.2.2) -
      (r * β) • ((C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) -
        (C (ζTilde (k + 1)).ofLp.2.1 - C (ζ (k + 1)).ofLp.2.1)) +
      (((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2) -
        ((ζTilde (k + 1)).ofLp.2.2 - (ζ (k + 1)).ofLp.2.2)),
      C (ζTilde k).ofLp.2.1 - C (ζTilde (k + 1)).ofLp.2.1⟫_ℝ := by
    have h1 := hw_k (ζTilde (k + 1)).ofLp.2.1
    have h2 := hw_k1 (ζTilde k).ofLp.2.1
    have hrew : C (ζTilde (k + 1)).ofLp.2.1 - C (ζTilde k).ofLp.2.1 =
        -(C (ζTilde k).ofLp.2.1 - C (ζTilde (k + 1)).ofLp.2.1) := by abel
    rw [hrew, inner_neg_right] at h2
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h1 h2 ⊢
    linarith
  set dk : PPSMState V W L := ζ k - ζTilde k
  set dk1 : PPSMState V W L := ζ (k + 1) - ζTilde (k + 1)
  set δ : PPSMState V W L := dk - dk1
  set dv : L := B dk.ofLp.1
  set dw : L := C dk.ofLp.2.1
  set dlam : L := dk.ofLp.2.2
  set δv : L := B δ.ofLp.1
  set δw : L := C δ.ofLp.2.1
  set δlam : L := δ.ofLp.2.2
  have hrel_v : (ζ (k + 1)).ofLp.1 = (ζ k).ofLp.1 - γ • dk.ofLp.1 := by
    change (ζ (k + 1)).ofLp.1 = (ζ k - γ • dk).ofLp.1
    rw [hrelax_k]
  have hrel_w : (ζ (k + 1)).ofLp.2.1 = (ζ k).ofLp.2.1 - γ • dk.ofLp.2.1 := by
    change (ζ (k + 1)).ofLp.2.1 = (ζ k - γ • dk).ofLp.2.1
    rw [hrelax_k]
  have hrel_lam : (ζ (k + 1)).ofLp.2.2 = (ζ k).ofLp.2.2 - γ • dk.ofLp.2.2 := by
    change (ζ (k + 1)).ofLp.2.2 = (ζ k - γ • dk).ofLp.2.2
    rw [hrelax_k]
  have htilde_v : B (ζTilde k).ofLp.1 - B (ζTilde (k + 1)).ofLp.1 = γ • dv - δv := by
    simp only [δv, dv, δ, dk, dk1, WithLp.ofLp_sub, Prod.fst_sub, hrel_v,
      map_sub, map_smul]
    module
  have htilde_w : C (ζTilde k).ofLp.2.1 - C (ζTilde (k + 1)).ofLp.2.1 = γ • dw - δw := by
    simp only [δw, dw, δ, dk, dk1, WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub, hrel_w,
      map_sub, map_smul]
    module
  have htilde_lam : (ζTilde k).ofLp.2.2 - (ζTilde (k + 1)).ofLp.2.2 = γ • dlam - δlam := by
    simp only [δlam, dlam, δ, dk, dk1, WithLp.ofLp_sub, Prod.snd_sub, hrel_lam]
    module
  have hA_diff : A (u (k + 1)) - A (u (k + 2)) = (s / β) • δlam - γ • (dv + dw) := by
    have h1 : A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 = (s / β) • dlam := by
      have h2 : (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) = dlam := by
        simp only [dlam, dk, WithLp.ofLp_sub, Prod.snd_sub, hlam_k]
        module
      rw [← h2, smul_smul, show (s / β) * (β / s) = 1 by field_simp [hs.ne', hβ.ne'], one_smul]
    have h2 : A (u (k + 2)) + B (ζ (k + 1)).ofLp.1 + C (ζ (k + 1)).ofLp.2.1 =
        (s / β) • dk1.ofLp.2.2 := by
      have h3 : (β / s) • (A (u (k + 2)) + B (ζ (k + 1)).ofLp.1 + C (ζ (k + 1)).ofLp.2.1) =
          dk1.ofLp.2.2 := by
        simp only [dk1, WithLp.ofLp_sub, Prod.snd_sub, hlam_k1]
        module
      rw [← h3, smul_smul, show (s / β) * (β / s) = 1 by field_simp [hs.ne', hβ.ne'], one_smul]
    have hBv : B (ζ k).ofLp.1 - B (ζ (k + 1)).ofLp.1 = γ • dv := by
      simp only [dv, hrel_v, map_sub, map_smul]
      module
    have hCw : C (ζ k).ofLp.2.1 - C (ζ (k + 1)).ofLp.2.1 = γ • dw := by
      simp only [dw, hrel_w, map_sub, map_smul]
      module
    have hdlam_sub : (s / β) • dlam - (s / β) • dk1.ofLp.2.2 = (s / β) • δlam := by
      simp only [δlam, dlam, δ, WithLp.ofLp_sub, Prod.snd_sub, smul_sub]
    calc A (u (k + 1)) - A (u (k + 2))
        = (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) -
            (A (u (k + 2)) + B (ζ (k + 1)).ofLp.1 + C (ζ (k + 1)).ofLp.2.1) -
            (B (ζ k).ofLp.1 - B (ζ (k + 1)).ofLp.1) -
            (C (ζ k).ofLp.2.1 - C (ζ (k + 1)).ofLp.2.1) := by abel
      _ = (s / β) • dlam - (s / β) • dk1.ofLp.2.2 - γ • dv - γ • dw := by
            rw [h1, h2, hBv, hCw]
      _ = (s / β) • δlam - γ • (dv + dw) := by
            rw [hdlam_sub, smul_add]; abel
  have hB_diff_k : (B (ζTilde k).ofLp.1 - B (ζ k).ofLp.1) -
      (B (ζTilde (k + 1)).ofLp.1 - B (ζ (k + 1)).ofLp.1) = -δv := by
    simp only [δv, δ, dk, dk1, WithLp.ofLp_sub, Prod.fst_sub, map_sub]
    module
  have hC_diff_k : (C (ζTilde k).ofLp.2.1 - C (ζ k).ofLp.2.1) -
      (C (ζTilde (k + 1)).ofLp.2.1 - C (ζ (k + 1)).ofLp.2.1) = -δw := by
    simp only [δw, δ, dk, dk1, WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub, map_sub]
    module
  have hlam_diff_k : ((ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2) -
      ((ζTilde (k + 1)).ofLp.2.2 - (ζ (k + 1)).ofLp.2.2) = -δlam := by
    simp only [δlam, δ, dk, dk1, WithLp.ofLp_sub, Prod.snd_sub]
    module
  have hcross : ppsmQNormSq B C r s β δ ≤ γ * ppsmQInner B C r s β dk δ := by
    rw [htilde_lam, hA_diff] at hsum_u
    rw [htilde_lam, hB_diff_k, hlam_diff_k, htilde_v] at hsum_v
    rw [htilde_lam, hC_diff_k, hlam_diff_k, htilde_w] at hsum_w
    have hexp : γ * ppsmQInner B C r s β dk δ - ppsmQNormSq B C r s β δ =
        ⟪γ • dlam - δlam, (s / β) • δlam - γ • (dv + dw)⟫_ℝ +
        ⟪(γ • dlam - δlam) - (r * β) • (-δv) + (-δlam), γ • dv - δv⟫_ℝ +
        ⟪(γ • dlam - δlam) - (r * β) • (-δw) + (-δlam), γ • dw - δw⟫_ℝ := by
      unfold ppsmQNormSq ppsmQInner
      change γ * (r * β * ⟪dv, δv⟫_ℝ + r * β * ⟪dw, δw⟫_ℝ - ⟪dv + dw, δlam⟫_ℝ -
          ⟪dlam, δv + δw⟫_ℝ + (s / β) * ⟪dlam, δlam⟫_ℝ) -
          (r * β * ⟪δv, δv⟫_ℝ + r * β * ⟪δw, δw⟫_ℝ - ⟪δv + δw, δlam⟫_ℝ -
            ⟪δlam, δv + δw⟫_ℝ + (s / β) * ⟪δlam, δlam⟫_ℝ) = _
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_neg_left, real_inner_smul_left, real_inner_smul_right]
      have hc1 : ⟪δv, dv⟫_ℝ = ⟪dv, δv⟫_ℝ := real_inner_comm _ _
      have hc2 : ⟪δw, dw⟫_ℝ = ⟪dw, δw⟫_ℝ := real_inner_comm _ _
      have hc3 : ⟪δlam, dv⟫_ℝ = ⟪dv, δlam⟫_ℝ := real_inner_comm _ _
      have hc4 : ⟪δlam, dw⟫_ℝ = ⟪dw, δlam⟫_ℝ := real_inner_comm _ _
      have hc6 : ⟪dlam, δv⟫_ℝ = ⟪δv, dlam⟫_ℝ := real_inner_comm _ _
      have hc7 : ⟪dlam, δw⟫_ℝ = ⟪δw, dlam⟫_ℝ := real_inner_comm _ _
      have hc8 : ⟪δv, δlam⟫_ℝ = ⟪δlam, δv⟫_ℝ := real_inner_comm _ _
      have hc9 : ⟪δw, δlam⟫_ℝ = ⟪δlam, δw⟫_ℝ := real_inner_comm _ _
      rw [hc1, hc2, hc3, hc4, hc6, hc7, hc8, hc9]
      ring
    linarith
  have hpol := ppsmQNormSq_sub_eq B C r s β dk dk1
  change ppsmQNormSq B C r s β dk - ppsmQNormSq B C r s β dk1 =
      2 * ppsmQInner B C r s β dk δ - ppsmQNormSq B C r s β δ at hpol
  have hδ_nn : 0 ≤ ppsmQNormSq B C r s β δ := ppsmQNormSq_nonneg B C hr hβ hrs δ
  have h2γ : 2 * ppsmQNormSq B C r s β δ ≤ 2 * (γ * ppsmQInner B C r s β dk δ) := by linarith
  have hmul_γ : 2 * ppsmQNormSq B C r s β δ ≤ γ * (2 * ppsmQInner B C r s β dk δ) := by linarith
  have hsub_pos : 0 ≤ (2 - γ) * ppsmQNormSq B C r s β δ :=
    mul_nonneg (by linarith) hδ_nn
  have hγ_prod : γ * (2 * ppsmQInner B C r s β dk δ - ppsmQNormSq B C r s β δ) ≥ 0 := by
    nlinarith
  have hnonneg : 0 ≤ 2 * ppsmQInner B C r s β dk δ - ppsmQNormSq B C r s β δ :=
    nonneg_of_mul_nonneg_right hγ_prod hγ
  linarith

/-- **Theorem 1** (`\label{theorem_1}`, lines 431–442 of `RLRP_0329.tex`):
Let $\Omega^*$ be the saddle-point solution set of `\eqref{SD-one}` and
$\Delta^* = \{\zeta^* = (v^*, w^*, \lambda^*) \mid \xi^* \in \Omega^*\}$.
For any trajectory generated by Algorithm 1 (`\ref{alg_I}`) with $r, s, \beta > 0$, $rs > 2$, and
$\gamma \in (0, 2)$:
- **(a)** In finite dimensions (with $A, B, C$ injective), $\{\zeta^k\}$ converges globally to a
  limit $\zeta^\infty \in \Delta^*$, and $\{u^{k+1}\}$ converges to the accompanying $u^\infty$.
- **(b)** For every $N \in \mathbb{N}$, the squared $Q$-norm residual satisfies the worst-case
  $\mathcal{O}(1/N)$ bound:
  $$\|\zeta^N - \tilde{\zeta}^N\|_Q^2 \le
  \frac{1}{\gamma(2 - \gamma)(N + 1)}\|\zeta^0 - \zeta^*\|_Q^2.$$ -/
theorem theorem_1_ppsm_convergence_and_rate [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ L]
    {f : U → ℝ} {g : V → ℝ} {h : W → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hh : ConvexOn ℝ Set.univ h)
    {A : U →ₗ[ℝ] L} {B : V →ₗ[ℝ] L} {C : W →ₗ[ℝ] L}
    (hA_inj : Function.Injective A) (hB_inj : Function.Injective B)
    (hC_inj : Function.Injective C)
    {r s β γ : ℝ} (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hrs : 2 < r * s)
    {u : ℕ → U} {ζ ζTilde : ℕ → PPSMState V W L}
    (htraj : IsPPSMTrajectory f g h A B C r s β γ u ζ ζTilde)
    {uStar : U} {ζStar : PPSMState V W L}
    (hsaddle : IsPPSMSaddlePoint f g h A B C uStar ζStar.ofLp.1 ζStar.ofLp.2.1 ζStar.ofLp.2.2) :
    (∃ uInf : U, ∃ ζInf ∈ PPSMDualSolSet f g h A B C,
      Tendsto ζ atTop (𝓝 ζInf) ∧ Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 uInf)) ∧
    (∀ N : ℕ, ppsmQNormSq B C r s β (ζ N - ζTilde N) ≤
      (1 / (γ * (2 - γ) * ((N : ℝ) + 1))) * ppsmQNormSq B C r s β (ζ 0 - ζStar)) := by
  have hγ_coeff_pos : 0 < γ * (2 - γ) := mul_pos hγ (by linarith)
  have htele : ∀ N : ℕ,
      ppsmQNormSq B C r s β (ζ (N + 1) - ζStar) +
        γ * (2 - γ) * ∑ k ∈ Finset.range (N + 1), ppsmQNormSq B C r s β (ζ k - ζTilde k) ≤
      ppsmQNormSq B C r s β (ζ 0 - ζStar) := by
    intro N
    induction N with
    | zero =>
      simpa using ppsm_contraction_step hf hg hh hr hs hβ hγ htraj hsaddle 0
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := ppsm_contraction_step hf hg hh hr hs hβ hγ htraj hsaddle (n + 1)
      linarith
  have hrate : ∀ N : ℕ, ppsmQNormSq B C r s β (ζ N - ζTilde N) ≤
      (1 / (γ * (2 - γ) * ((N : ℝ) + 1))) * ppsmQNormSq B C r s β (ζ 0 - ζStar) := by
    intro N
    have hanti : Antitone (fun k ↦ ppsmQNormSq B C r s β (ζ k - ζTilde k)) :=
      antitone_nat_of_succ_le fun k ↦
        ppsm_step_diff_antitone hf hg hh hr hs hβ hγ hγ2 hrs.le htraj k
    have hsum_lb : ((N : ℝ) + 1) * ppsmQNormSq B C r s β (ζ N - ζTilde N) ≤
        ∑ k ∈ Finset.range (N + 1), ppsmQNormSq B C r s β (ζ k - ζTilde k) := by
      have h1 : ∑ k ∈ Finset.range (N + 1), ppsmQNormSq B C r s β (ζ N - ζTilde N) ≤
          ∑ k ∈ Finset.range (N + 1), ppsmQNormSq B C r s β (ζ k - ζTilde k) :=
        Finset.sum_le_sum fun k hk ↦ hanti (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using h1
    have hnn_next : 0 ≤ ppsmQNormSq B C r s β (ζ (N + 1) - ζStar) :=
      ppsmQNormSq_nonneg B C hr hβ hrs.le _
    have hbound : γ * (2 - γ) * ((N : ℝ) + 1) * ppsmQNormSq B C r s β (ζ N - ζTilde N) ≤
        ppsmQNormSq B C r s β (ζ 0 - ζStar) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_lb hγ_coeff_pos.le
      linarith [htele N]
    have hden_pos : 0 < γ * (2 - γ) * ((N : ℝ) + 1) := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  refine ⟨?_, hrate⟩
  obtain ⟨α, hα_pos, hα⟩ := exists_pos_mul_norm_sq_le_ppsmQNormSq hB_inj hC_inj hr hβ hrs
  have hQ_anti : Antitone (fun k ↦ ppsmQNormSq B C r s β (ζ k - ζStar)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hstep := ppsm_contraction_step hf hg hh hr hs hβ hγ htraj hsaddle k
      have hnn := ppsmQNormSq_nonneg B C hr hβ hrs.le (ζ k - ζTilde k)
      nlinarith
  set C₀ : ℝ := ppsmQNormSq B C r s β (ζ 0 - ζStar)
  have hC₀_nn : 0 ≤ C₀ := ppsmQNormSq_nonneg B C hr hβ hrs.le _
  set R : ℝ := Real.sqrt (C₀ / α) + 1
  have hmem_ball : ∀ k : ℕ, ζ k ∈ Metric.closedBall ζStar R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : α * ‖ζ k - ζStar‖ ^ 2 ≤ C₀ := le_trans (hα _) (hQ_anti (Nat.zero_le k))
    have h2 : ‖ζ k - ζStar‖ ^ 2 ≤ C₀ / α := (le_div_iff₀' hα_pos).mpr h1
    have h3 : ‖ζ k - ζStar‖ ≤ Real.sqrt (C₀ / α) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt h2
    dsimp [R]; linarith
  obtain ⟨ζInf, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall ζStar R).tendsto_subseq hmem_ball
  have hdiff_tendsto : Tendsto (fun k ↦ ζ k - ζTilde k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun k : ℕ ↦ ‖ζ k - ζTilde k‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ (0 : ℝ))
        (h := fun k : ℕ ↦ (1 / (α * γ * (2 - γ))) * (1 / ((k : ℝ) + 1)) * C₀)
        tendsto_const_nhds ?_ (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      · have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hconst : Tendsto (fun _ : ℕ ↦ (1 / (α * γ * (2 - γ)) : ℝ)) atTop
            (𝓝 (1 / (α * γ * (2 - γ)))) := tendsto_const_nhds
        simpa using (hconst.mul hinv).mul (tendsto_const_nhds (x := C₀))
      · have h1 : α * ‖ζ k - ζTilde k‖ ^ 2 ≤
            (1 / (γ * (2 - γ) * ((k : ℝ) + 1))) * C₀ :=
          le_trans (hα _) (hrate k)
        calc ‖ζ k - ζTilde k‖ ^ 2 ≤ ((1 / (γ * (2 - γ) * ((k : ℝ) + 1))) * C₀) / α :=
              (le_div_iff₀' hα_pos).mpr h1
          _ = (1 / (α * γ * (2 - γ))) * (1 / ((k : ℝ) + 1)) * C₀ := by
              field_simp [hα_pos.ne', hγ.ne', (by linarith : (2 : ℝ) - γ ≠ 0)]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    have hnorm_eq : (fun k : ℕ ↦ Real.sqrt (‖ζ k - ζTilde k‖ ^ 2)) =
        (fun k : ℕ ↦ ‖ζ k - ζTilde k‖) :=
      funext fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [Real.sqrt_zero, Function.comp_def, hnorm_eq] at hsqrt
    exact hsqrt
  have htilde_subseq : Tendsto (fun m ↦ ζTilde (φ m)) atTop (𝓝 ζInf) := by
    have h1 : ∀ m, ζTilde (φ m) = ζ (φ m) - (ζ (φ m) - ζTilde (φ m)) := fun m ↦ by abel
    have hlim_sub : Tendsto (fun m ↦ ζ (φ m) - (ζ (φ m) - ζTilde (φ m))) atTop (𝓝 (ζInf - 0)) :=
      hφ_lim.sub (hdiff_tendsto.comp hφ_mono.tendsto_atTop)
    rw [sub_zero] at hlim_sub
    convert hlim_sub using 1
    exact funext h1
  have hcont_A : Continuous A := LinearMap.continuous_of_finiteDimensional A
  have hcont_B : Continuous B := LinearMap.continuous_of_finiteDimensional B
  have hcont_C : Continuous C := LinearMap.continuous_of_finiteDimensional C
  have hAu_formula : ∀ k : ℕ,
      A (u (k + 1)) = (s / β) • (ζ k - ζTilde k).ofLp.2.2 -
        B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1 := by
    intro k
    obtain ⟨_, hlam_eq, _, _, _⟩ := htraj k
    have h1 : (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) =
        (ζ k - ζTilde k).ofLp.2.2 := by
      change (β / s) • (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) =
        (ζ k).ofLp.2.2 - (ζTilde k).ofLp.2.2
      rw [hlam_eq]; abel
    have h2 : A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1 =
        (s / β) • (ζ k - ζTilde k).ofLp.2.2 := by
      rw [← h1, smul_smul, show (s / β) * (β / s) = 1 by field_simp [hs.ne', hβ.ne'], one_smul]
    calc A (u (k + 1)) = (A (u (k + 1)) + B (ζ k).ofLp.1 + C (ζ k).ofLp.2.1) -
            B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1 := by abel
      _ = (s / β) • (ζ k - ζTilde k).ofLp.2.2 - B (ζ k).ofLp.1 - C (ζ k).ofLp.2.1 := by
            rw [h2]
  have hlim_rhs : Tendsto (fun m ↦ A (u (φ m + 1))) atTop
      (𝓝 ((s / β) • (0 : PPSMState V W L).ofLp.2.2 -
        B ζInf.ofLp.1 - C ζInf.ofLp.2.1)) := by
    simp_rw [hAu_formula]
    have h1 : Tendsto (fun m ↦ (ζ (φ m) - ζTilde (φ m)).ofLp.2.2) atTop
        (𝓝 (0 : PPSMState V W L).ofLp.2.2) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_ofLp_ppsm)).tendsto 0).comp
        (hdiff_tendsto.comp hφ_mono.tendsto_atTop)
    have h2 : Tendsto (fun m ↦ B (ζ (φ m)).ofLp.1) atTop (𝓝 (B ζInf.ofLp.1)) :=
      ((hcont_B.comp (continuous_fst.comp continuous_ofLp_ppsm)).tendsto ζInf).comp hφ_lim
    have h3 : Tendsto (fun m ↦ C (ζ (φ m)).ofLp.2.1) atTop (𝓝 (C ζInf.ofLp.2.1)) :=
      ((hcont_C.comp (continuous_fst.comp (continuous_snd.comp continuous_ofLp_ppsm))).tendsto
        ζInf).comp hφ_lim
    exact ((tendsto_const_nhds.smul h1).sub h2).sub h3
  have hclosed_range : IsClosed (Set.range A) :=
    (LinearMap.range A).isClosed_of_finiteDimensional
  have hmem_range : ((s / β) • (0 : PPSMState V W L).ofLp.2.2 -
      B ζInf.ofLp.1 - C ζInf.ofLp.2.1) ∈ Set.range A :=
    hclosed_range.mem_of_tendsto hlim_rhs (Eventually.of_forall fun m ↦ ⟨u (φ m + 1), rfl⟩)
  obtain ⟨uInf, huInf_eq⟩ := hmem_range
  have hfeas_inf : A uInf + B ζInf.ofLp.1 + C ζInf.ofLp.2.1 = 0 := by
    rw [huInf_eq]
    change (s / β) • (0 : L) - B ζInf.ofLp.1 - C ζInf.ofLp.2.1 +
      B ζInf.ofLp.1 + C ζInf.ofLp.2.1 = 0
    rw [smul_zero]
    abel
  have hu_subseq : Tendsto (fun m ↦ u (φ m + 1)) atTop (𝓝 uInf) := by
    have hlim_A : Tendsto (fun m ↦ A (u (φ m + 1))) atTop (𝓝 (A uInf)) := by
      simpa [huInf_eq] using hlim_rhs
    exact ((A.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA_inj)).tendsto_nhds_iff (g := fun m ↦ u (φ m + 1))).mpr hlim_A
  have hf_cont : Continuous f := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hf)
  have hg_cont : Continuous g := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hg)
  have hh_cont : Continuous h := continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh)
  have hsaddle_inf : IsPPSMSaddlePoint f g h A B C
      uInf ζInf.ofLp.1 ζInf.ofLp.2.1 ζInf.ofLp.2.2 := by
    refine ⟨fun lam' ↦ ?_, fun u' v' w' ↦ ?_⟩
    · simp only [ppsmAugmentedLag, zero_div, zero_mul, add_zero, hfeas_inf, inner_zero_right,
        sub_zero, le_rfl]
    · simp only [ppsmAugmentedLag, zero_div, zero_mul, add_zero, hfeas_inf, inner_zero_right,
        sub_zero]
      have hvi_lim : f uInf - f u' + (g ζInf.ofLp.1 - g v') + (h ζInf.ofLp.2.1 - h w') ≤
          ⟪ζInf.ofLp.2.2, A uInf - A u'⟫_ℝ +
          ⟪ζInf.ofLp.2.2 - (r * β) • (B ζInf.ofLp.1 - B ζInf.ofLp.1) +
            (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), B ζInf.ofLp.1 - B v'⟫_ℝ +
          ⟪ζInf.ofLp.2.2 - (r * β) • (C ζInf.ofLp.2.1 - C ζInf.ofLp.2.1) +
            (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), C ζInf.ofLp.2.1 - C w'⟫_ℝ := by
        have hlim_lhs : Tendsto (fun m ↦
            (f (u (φ m + 1)) - f u') + (g (ζTilde (φ m)).ofLp.1 - g v') +
              (h (ζTilde (φ m)).ofLp.2.1 - h w')) atTop
            (𝓝 ((f uInf - f u') + (g ζInf.ofLp.1 - g v') + (h ζInf.ofLp.2.1 - h w'))) :=
          ((((hf_cont.tendsto uInf).comp hu_subseq).sub tendsto_const_nhds).add
            (((hg_cont.tendsto ζInf.ofLp.1).comp
              (((continuous_fst.comp (continuous_ofLp_ppsm (V := V) (W := W) (L := L))).tendsto
                ζInf).comp htilde_subseq)).sub tendsto_const_nhds)).add
            (((hh_cont.tendsto ζInf.ofLp.2.1).comp
              (((continuous_fst.comp (continuous_snd.comp
                (continuous_ofLp_ppsm (V := V) (W := W) (L := L)))).tendsto ζInf).comp
                htilde_subseq)).sub tendsto_const_nhds)
        have hlam_t : Tendsto (fun m ↦ (ζTilde (φ m)).ofLp.2.2) atTop (𝓝 ζInf.ofLp.2.2) :=
          ((continuous_snd.comp (continuous_snd.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L)))).tendsto ζInf).comp
            htilde_subseq
        have hlam_k : Tendsto (fun m ↦ (ζ (φ m)).ofLp.2.2) atTop (𝓝 ζInf.ofLp.2.2) :=
          ((continuous_snd.comp (continuous_snd.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L)))).tendsto ζInf).comp hφ_lim
        have hBv_t : Tendsto (fun m ↦ B (ζTilde (φ m)).ofLp.1) atTop (𝓝 (B ζInf.ofLp.1)) :=
          ((hcont_B.comp (continuous_fst.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L)))).tendsto ζInf).comp
            htilde_subseq
        have hBv_k : Tendsto (fun m ↦ B (ζ (φ m)).ofLp.1) atTop (𝓝 (B ζInf.ofLp.1)) :=
          ((hcont_B.comp (continuous_fst.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L)))).tendsto ζInf).comp hφ_lim
        have hCw_t : Tendsto (fun m ↦ C (ζTilde (φ m)).ofLp.2.1) atTop (𝓝 (C ζInf.ofLp.2.1)) :=
          ((hcont_C.comp (continuous_fst.comp (continuous_snd.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L))))).tendsto ζInf).comp
            htilde_subseq
        have hCw_k : Tendsto (fun m ↦ C (ζ (φ m)).ofLp.2.1) atTop (𝓝 (C ζInf.ofLp.2.1)) :=
          ((hcont_C.comp (continuous_fst.comp (continuous_snd.comp
            (continuous_ofLp_ppsm (V := V) (W := W) (L := L))))).tendsto ζInf).comp hφ_lim
        have hAu_t : Tendsto (fun m ↦ A (u (φ m + 1))) atTop (𝓝 (A uInf)) :=
          (hcont_A.tendsto uInf).comp hu_subseq
        have hlim_rhs : Tendsto (fun m ↦
            ⟪(ζTilde (φ m)).ofLp.2.2, A (u (φ m + 1)) - A u'⟫_ℝ +
            ⟪(ζTilde (φ m)).ofLp.2.2 - (r * β) • (B (ζTilde (φ m)).ofLp.1 - B (ζ (φ m)).ofLp.1) +
              ((ζTilde (φ m)).ofLp.2.2 - (ζ (φ m)).ofLp.2.2), B (ζTilde (φ m)).ofLp.1 - B v'⟫_ℝ +
            ⟪(ζTilde (φ m)).ofLp.2.2 -
                (r * β) • (C (ζTilde (φ m)).ofLp.2.1 - C (ζ (φ m)).ofLp.2.1) +
              ((ζTilde (φ m)).ofLp.2.2 - (ζ (φ m)).ofLp.2.2), C (ζTilde (φ m)).ofLp.2.1 - C w'⟫_ℝ)
            atTop
            (𝓝 (⟪ζInf.ofLp.2.2, A uInf - A u'⟫_ℝ +
              ⟪ζInf.ofLp.2.2 - (r * β) • (B ζInf.ofLp.1 - B ζInf.ofLp.1) +
                (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), B ζInf.ofLp.1 - B v'⟫_ℝ +
              ⟪ζInf.ofLp.2.2 - (r * β) • (C ζInf.ofLp.2.1 - C ζInf.ofLp.2.1) +
                (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), C ζInf.ofLp.2.1 - C w'⟫_ℝ)) :=
          ((hlam_t.inner (hAu_t.sub tendsto_const_nhds)).add
            (((hlam_t.sub (tendsto_const_nhds.smul (hBv_t.sub hBv_k))).add
              (hlam_t.sub hlam_k)).inner (hBv_t.sub tendsto_const_nhds))).add
            (((hlam_t.sub (tendsto_const_nhds.smul (hCw_t.sub hCw_k))).add
              (hlam_t.sub hlam_k)).inner (hCw_t.sub tendsto_const_nhds))
        refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun m ↦ ?_)
        obtain ⟨h1, h2, h3⟩ := ppsm_step_vi hf hg hh hr hs hβ htraj (φ m)
        linarith [h1 u', h2 v', h3 w']
      have hrhs_eq : ⟪ζInf.ofLp.2.2, A uInf - A u'⟫_ℝ +
          ⟪ζInf.ofLp.2.2 - (r * β) • (B ζInf.ofLp.1 - B ζInf.ofLp.1) +
            (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), B ζInf.ofLp.1 - B v'⟫_ℝ +
          ⟪ζInf.ofLp.2.2 - (r * β) • (C ζInf.ofLp.2.1 - C ζInf.ofLp.2.1) +
            (ζInf.ofLp.2.2 - ζInf.ofLp.2.2), C ζInf.ofLp.2.1 - C w'⟫_ℝ =
          -⟪ζInf.ofLp.2.2, A u' + B v' + C w'⟫_ℝ := by
        simp only [sub_self, smul_zero, sub_zero, add_zero]
        rw [← inner_add_right, ← inner_add_right]
        have hdiff : (A uInf - A u') + (B ζInf.ofLp.1 - B v') + (C ζInf.ofLp.2.1 - C w') =
            -(A u' + B v' + C w') := by
          calc (A uInf - A u') + (B ζInf.ofLp.1 - B v') + (C ζInf.ofLp.2.1 - C w')
              = (A uInf + B ζInf.ofLp.1 + C ζInf.ofLp.2.1) - (A u' + B v' + C w') := by abel
            _ = -(A u' + B v' + C w') := by rw [hfeas_inf, zero_sub]
        rw [hdiff, inner_neg_right]
      linarith
  have hQ_inf_anti : Antitone (fun k ↦ ppsmQNormSq B C r s β (ζ k - ζInf)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hstep := ppsm_contraction_step hf hg hh hr hs hβ hγ htraj hsaddle_inf k
      have hnn := ppsmQNormSq_nonneg B C hr hβ hrs.le (ζ k - ζTilde k)
      nlinarith
  have hcont_Q : Continuous (ppsmQNormSq B C r s β) := by
    unfold ppsmQNormSq ppsmQInner
    have h1 : Continuous (fun ζ : PPSMState V W L ↦ B ζ.ofLp.1) :=
      hcont_B.comp (continuous_fst.comp continuous_ofLp_ppsm)
    have h2 : Continuous (fun ζ : PPSMState V W L ↦ C ζ.ofLp.2.1) :=
      hcont_C.comp (continuous_fst.comp (continuous_snd.comp continuous_ofLp_ppsm))
    have h3 : Continuous (fun ζ : PPSMState V W L ↦ ζ.ofLp.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_ofLp_ppsm)
    exact ((((continuous_const.mul (h1.inner h1)).add
      (continuous_const.mul (h2.inner h2))).sub ((h1.add h2).inner h3)).sub
      (h3.inner (h1.add h2))).add (continuous_const.mul (h3.inner h3))
  have hQ_subseq_lim : Tendsto (fun m ↦ ppsmQNormSq B C r s β (ζ (φ m) - ζInf)) atTop (𝓝 0) := by
    have h0 : ppsmQNormSq B C r s β 0 = 0 := by simp [ppsmQNormSq, ppsmQInner]
    rw [← h0]
    exact (hcont_Q.tendsto 0).comp (by simpa using hφ_lim.sub (tendsto_const_nhds (x := ζInf)))
  have hQ_full_lim : Tendsto (fun k ↦ ppsmQNormSq B C r s β (ζ k - ζInf)) atTop (𝓝 0) := by
    have hb : BddBelow (Set.range fun k ↦ ppsmQNormSq B C r s β (ζ k - ζInf)) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact ppsmQNormSq_nonneg B C hr hβ hrs.le _⟩
    have hci := tendsto_atTop_ciInf hQ_inf_anti hb
    have hl0 : (⨅ k, ppsmQNormSq B C r s β (ζ k - ζInf)) = 0 :=
      tendsto_nhds_unique (hci.comp hφ_mono.tendsto_atTop) hQ_subseq_lim
    rwa [hl0] at hci
  have hζ_full_lim : Tendsto ζ atTop (𝓝 ζInf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun k ↦ ‖ζ k - ζInf‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ (0 : ℝ))
        (h := fun k : ℕ ↦ (1 / α) * ppsmQNormSq B C r s β (ζ k - ζInf))
        tendsto_const_nhds (by simpa using tendsto_const_nhds.mul hQ_full_lim)
        (fun k ↦ sq_nonneg _) (fun k ↦ by
          dsimp only
          rw [one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]
          exact hα (ζ k - ζInf))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    have hnorm_eq : (fun k : ℕ ↦ Real.sqrt (‖ζ k - ζInf‖ ^ 2)) =
        (fun k : ℕ ↦ ‖ζ k - ζInf‖) :=
      funext fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [Real.sqrt_zero, Function.comp_def, hnorm_eq] at hsqrt
    exact hsqrt
  have hu_full_lim : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 uInf) := by
    have hlim_A : Tendsto (fun k ↦ A (u (k + 1))) atTop (𝓝 (A uInf)) := by
      rw [huInf_eq]
      simp_rw [hAu_formula]
      have h1 : Tendsto (fun k ↦ (ζ k - ζTilde k).ofLp.2.2) atTop
          (𝓝 (0 : PPSMState V W L).ofLp.2.2) :=
        ((continuous_snd.comp (continuous_snd.comp continuous_ofLp_ppsm)).tendsto 0).comp
          hdiff_tendsto
      have h2 : Tendsto (fun k ↦ B (ζ k).ofLp.1) atTop (𝓝 (B ζInf.ofLp.1)) :=
        ((hcont_B.comp (continuous_fst.comp continuous_ofLp_ppsm)).tendsto ζInf).comp hζ_full_lim
      have h3 : Tendsto (fun k ↦ C (ζ k).ofLp.2.1) atTop (𝓝 (C ζInf.ofLp.2.1)) :=
        ((hcont_C.comp (continuous_fst.comp (continuous_snd.comp continuous_ofLp_ppsm))).tendsto
          ζInf).comp hζ_full_lim
      exact ((tendsto_const_nhds.smul h1).sub h2).sub h3
    exact ((A.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA_inj)).tendsto_nhds_iff (g := fun k ↦ u (k + 1))).mpr hlim_A
  exact ⟨uInf, ζInf, ⟨uInf, hsaddle_inf⟩, hζ_full_lim, hu_full_lim⟩

end Theorem1

end

end Papers.arxiv_2603_27579
