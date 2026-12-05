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
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.LocallyConvex.WeakSpace

/-!
# Chambolle–Pock Primal–Dual Hybrid Gradient (Algorithm 2 and Theorem 2)

Formalizes the general Hilbert-space convex–concave saddle-point problem (`\eqref{c-p_problem}`),
the primal–dual hybrid gradient (PDHG) iteration (`\eqref{c-p_iter}`, Algorithm `\ref{alg_II}`),
and **Theorem 2** covering (a) finite-dimensional global iterate convergence,
(b) Hilbert-space iterate boundedness with explicit constant $(1 - \eta \sigma \|K\|^2)^{-1}$, and
(c) the $\mathcal{O}(1/N)$ ergodic restricted primal–dual gap bound and weak cluster-point
saddle-point optimality, together with a counterexample showing necessity of the initialization
$\bar{\bm{x}}^0 = \bm{x}^0$, from Section 3.3 of Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **Saddle-point problem & PDHG scheme (`\eqref{c-p_problem}`, `\eqref{c-p_iter}`)**: `pdhgLag`,
  `IsPDHGSaddlePoint`, `IsPDHGTrajectory`, `pdhgAvg`, `pdhgGap`, `pdhgDiamBound`.
- **Theorem 2**: `theorem_2_pdhg_bounded`, `theorem_2_pdhg_convergence`,
  `theorem_2_pdhg_ergodic_gap`, `theorem_2_pdhg_weak_cluster_point`,
  `theorem_2_pdhg_weak_cluster_point_prod`, `theorem_2_pdhg`.
- **Boundary counterexample**: `pdhg_bar_x0_ne_x0_counterexample`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`), Section 3.3:
- `\eqref{c-p_problem}`: `pdhgLag`, `IsPDHGSaddlePoint`.
- `\eqref{c-p_iter}`, Algorithm `\ref{alg_II}`: `IsPDHGTrajectory`.
- **Theorem 2**: `theorem_2_pdhg_convergence` (part a),
  `theorem_2_pdhg_bounded` (part b), `theorem_2_pdhg_ergodic_gap` and
  `theorem_2_pdhg_weak_cluster_point` (part c), bundled in `theorem_2_pdhg`.

## Formalization Notes

- Algorithm `\ref{alg_II}` (line 565) and **Theorem 2** (lines 578–580) leave $\bar{\bm{x}}^0$
  unspecified, whereas Section 4 (line 608) takes $\bar{u}^0 = u^0$ and $\bar{v}^0 = v^0$. Without
  $\bar{\bm{x}}^0 = \bm{x}^0$, the constant $C \le (1 - \eta\sigma\|K\|^2)^{-1}$ in Theorem 2(b)
  can fail (`pdhg_bar_x0_ne_x0_counterexample`).
-/

public section

namespace Papers.arxiv_2603_27579

noncomputable section

open scoped InnerProductSpace
open Filter Topology

/-! ### 1. Saddle-Point Formulation, PDHG Iteration, and Restricted Gap -/

section PDHGDefs

section LagDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Primal–dual Lagrangian $\mathcal{L}(\bm{x}, \bm{\lambda}) = \langle K\bm{x}, \bm{\lambda}
\rangle + G(\bm{x}) - F^*(\bm{\lambda})$ in `\eqref{c-p_problem}` (line 516). -/
def pdhgLag (K : X →L[ℝ] Y) (G : X → ℝ) (fStar : Y → ℝ) (x : X) (lam : Y) : ℝ :=
  ⟪K x, lam⟫_ℝ + G x - fStar lam

theorem pdhgLag_def (K : X →L[ℝ] Y) (G : X → ℝ) (fStar : Y → ℝ) (x : X) (lam : Y) :
    pdhgLag K G fStar x lam = ⟪K x, lam⟫_ℝ + G x - fStar lam := by
  rfl

/-- Saddle-point condition for `\eqref{c-p_problem}` over closed convex effective domains
`C : Set X` and `D : Set Y`. -/
def IsPDHGSaddlePoint (K : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (G : X → ℝ) (fStar : Y → ℝ) (x : X) (lam : Y) : Prop :=
  x ∈ C ∧ lam ∈ D ∧
    (∀ lam' ∈ D, pdhgLag K G fStar x lam' ≤ pdhgLag K G fStar x lam) ∧
    (∀ x' ∈ C, pdhgLag K G fStar x lam ≤ pdhgLag K G fStar x' lam)

theorem isPDHGSaddlePoint_def (K : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (G : X → ℝ) (fStar : Y → ℝ) (x : X) (lam : Y) :
    IsPDHGSaddlePoint K C D G fStar x lam ↔
      x ∈ C ∧ lam ∈ D ∧
        (∀ lam' ∈ D, pdhgLag K G fStar x lam' ≤ pdhgLag K G fStar x lam) ∧
        (∀ x' ∈ C, pdhgLag K G fStar x lam ≤ pdhgLag K G fStar x' lam) := by
  rfl

/-- Restricted primal–dual gap $\mathcal{G}_{\mathbb{B}_1 \times \mathbb{B}_2}(\bm{x},
\bm{\lambda})$ over effective domains (`\label{theorem_2}`, lines 594–596). -/
def pdhgGap (K : X →L[ℝ] Y) (C : Set X) (D : Set Y) (G : X → ℝ) (fStar : Y → ℝ)
    (B₁ : Set X) (B₂ : Set Y) (x : X) (lam : Y) : ℝ :=
  sSup ((fun lam' ↦ ⟪K x, lam'⟫_ℝ - fStar lam' + G x) '' (B₂ ∩ D)) -
    sInf ((fun x' ↦ ⟪K x', lam⟫_ℝ - fStar lam + G x') '' (B₁ ∩ C))

theorem pdhgGap_def (K : X →L[ℝ] Y) (C : Set X) (D : Set Y) (G : X → ℝ) (fStar : Y → ℝ)
    (B₁ : Set X) (B₂ : Set Y) (x : X) (lam : Y) :
    pdhgGap K C D G fStar B₁ B₂ x lam =
      sSup ((fun lam' ↦ ⟪K x, lam'⟫_ℝ - fStar lam' + G x) '' (B₂ ∩ D)) -
        sInf ((fun x' ↦ ⟪K x', lam⟫_ℝ - fStar lam + G x') '' (B₁ ∩ C)) := by
  rfl

end LagDefs

section TrajDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sequence predicate for the Chambolle–Pock PDHG scheme `\eqref{c-p_iter}` (lines 519–525):
1. $\bm{\lambda}^{k+1} = \mathrm{prox}_{\sigma F^*}(\bm{\lambda}^k + \sigma K\bar{\bm{x}}^k)$,
2. $\bm{x}^{k+1} = \mathrm{prox}_{\eta G}(\bm{x}^k - \eta K^\top \bm{\lambda}^{k+1})$,
3. $\bar{\bm{x}}^{k+1} = 2\bm{x}^{k+1} - \bm{x}^k$. -/
def IsPDHGTrajectory (K : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (G : X → ℝ) (fStar : Y → ℝ) (η σ : ℝ)
    (x xBar : ℕ → X) (lam : ℕ → Y) : Prop :=
  ∀ k : ℕ,
    lam (k + 1) ∈ D ∧
    (∀ lam' ∈ D,
      fStar (lam (k + 1)) +
          (1 / (2 * σ)) * ‖lam (k + 1) - (lam k + σ • K (xBar k))‖ ^ 2 ≤
        fStar lam' + (1 / (2 * σ)) * ‖lam' - (lam k + σ • K (xBar k))‖ ^ 2) ∧
    x (k + 1) ∈ C ∧
    (∀ x' ∈ C,
      G (x (k + 1)) +
          (1 / (2 * η)) * ‖x (k + 1) - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2 ≤
        G x' + (1 / (2 * η)) * ‖x' - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2) ∧
    xBar (k + 1) = (2 : ℝ) • x (k + 1) - x k

theorem isPDHGTrajectory_def (K : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    (G : X → ℝ) (fStar : Y → ℝ) (η σ : ℝ)
    (x xBar : ℕ → X) (lam : ℕ → Y) :
    IsPDHGTrajectory K C D G fStar η σ x xBar lam ↔
      ∀ k : ℕ,
        lam (k + 1) ∈ D ∧
        (∀ lam' ∈ D,
          fStar (lam (k + 1)) +
              (1 / (2 * σ)) * ‖lam (k + 1) - (lam k + σ • K (xBar k))‖ ^ 2 ≤
            fStar lam' + (1 / (2 * σ)) * ‖lam' - (lam k + σ • K (xBar k))‖ ^ 2) ∧
        x (k + 1) ∈ C ∧
        (∀ x' ∈ C,
          G (x (k + 1)) +
              (1 / (2 * η)) * ‖x (k + 1) - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2 ≤
            G x' + (1 / (2 * η)) * ‖x' - (x k - η • K.adjoint (lam (k + 1)))‖ ^ 2) ∧
        xBar (k + 1) = (2 : ℝ) • x (k + 1) - x k := by
  rfl

end TrajDefs

/-- Ergodic average $\bm{z}^N = \frac{1}{N} \sum_{k=1}^N \bm{z}^k$ (`\label{theorem_2}`,
line 588). -/
def pdhgAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (z : ℕ → E) (N : ℕ) : E :=
  ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, z (k + 1)

theorem pdhgAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (z : ℕ → E) (N : ℕ) :
    pdhgAvg z N = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, z (k + 1) := by
  rfl

section DiamDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Weighted initial distance bound $\mathcal{D}(\mathbb{B}_1, \mathbb{B}_2) =
\sup_{(\bm{x}, \bm{\lambda}) \in \mathbb{B}_1 \times \mathbb{B}_2}
\left\{\frac{\|\bm{x} - \bm{x}^0\|^2}{2\eta} +
\frac{\|\bm{\lambda} - \bm{\lambda}^0\|^2}{2\sigma}\right\}$
(`\label{theorem_2}`, line 598). -/
def pdhgDiamBound (η σ : ℝ) (x₀ : X) (lam₀ : Y) (B₁ : Set X) (B₂ : Set Y) : ℝ :=
  sSup ((fun p : X × Y ↦ ‖p.1 - x₀‖ ^ 2 / (2 * η) + ‖p.2 - lam₀‖ ^ 2 / (2 * σ)) ''
    (B₁ ×ˢ B₂))

theorem pdhgDiamBound_def (η σ : ℝ) (x₀ : X) (lam₀ : Y) (B₁ : Set X) (B₂ : Set Y) :
    pdhgDiamBound η σ x₀ lam₀ B₁ B₂ =
      sSup ((fun p : X × Y ↦ ‖p.1 - x₀‖ ^ 2 / (2 * η) + ‖p.2 - lam₀‖ ^ 2 / (2 * σ)) ''
        (B₁ ×ˢ B₂)) := by
  rfl

end DiamDefs

end PDHGDefs

/-! ### 2. Variational Inequalities, Telescoping Energy, and Theorem 2(b) -/

section PDHGCore

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma subgrad_ineq_of_isMinOn_quad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) (r₀ : E) {c : ℝ} (hc : 0 < c)
    {x₀ : E} (hx₀ : x₀ ∈ C)
    (hmin : ∀ x' ∈ C, φ x₀ + (c / 2) * ‖x₀ - r₀‖ ^ 2 ≤ φ x' + (c / 2) * ‖x' - r₀‖ ^ 2)
    {x' : E} (hx' : x' ∈ C) :
    φ x₀ - φ x' ≤ c * ⟪r₀ - x₀, x₀ - x'⟫_ℝ := by
  let d : E := x' - x₀
  have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 →
      φ x₀ - φ x' ≤ c * ⟪x₀ - r₀, d⟫_ℝ + t * ((c / 2) * ‖d‖ ^ 2) := by
    intro t ht0 ht1
    let xt : E := (1 - t) • x₀ + t • x'
    have hxt_mem : xt ∈ C := hφ.1 hx₀ hx' (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hconv := hφ.2 hx₀ hx' (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hxt_eq : xt = x₀ + t • d := by
      dsimp [xt, d]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hdiff : xt - r₀ = (x₀ - r₀) + t • d := by rw [hxt_eq]; abel
    have h1 := hmin xt hxt_mem
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at h1
    have hmul : t * (φ x₀ - φ x') ≤
        t * (c * ⟪x₀ - r₀, d⟫_ℝ + t * ((c / 2) * ‖d‖ ^ 2)) := by
      have hconv' : t * (φ x₀ - φ x') ≤ φ x₀ - φ xt := by linarith
      have hcoeff : (c / 2) * (2 * (t * ⟪x₀ - r₀, d⟫_ℝ)) =
          t * (c * ⟪x₀ - r₀, d⟫_ℝ) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul ht0
  have hle : φ x₀ - φ x' ≤ c * ⟪x₀ - r₀, d⟫_ℝ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set M : ℝ := (c / 2) * ‖d‖ ^ 2 + 1
    have hM : 0 < M := by positivity
    set t : ℝ := min 1 (ε / M)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hε hM)
    have ht1 : t ≤ 1 := min_le_left 1 (ε / M)
    have htM : t * ((c / 2) * ‖d‖ ^ 2) ≤ ε := by
      calc t * ((c / 2) * ‖d‖ ^ 2) ≤ (ε / M) * M := by
            refine mul_le_mul (min_le_right 1 (ε / M)) ?_ (by positivity)
              (div_nonneg hε.le hM.le)
            dsimp [M]; linarith
        _ = ε := div_mul_cancel₀ ε hM.ne'
    linarith [hquad t ht0 ht1]
  have hflip : ⟪x₀ - r₀, d⟫_ℝ = ⟪r₀ - x₀, x₀ - x'⟫_ℝ := by
    dsimp [d]
    rw [← neg_sub r₀ x₀, ← neg_sub x₀ x', inner_neg_neg]
  rwa [hflip] at hle

private def seqPrev {E : Type*} (z : ℕ → E) : ℕ → E
  | 0 => z 0
  | k + 1 => z k

private lemma seqPrev_zero {E : Type*} (z : ℕ → E) : seqPrev z 0 = z 0 := rfl

private lemma seqPrev_succ {E : Type*} (z : ℕ → E) (k : ℕ) : seqPrev z (k + 1) = z k := rfl

private lemma pdhg_step_vi {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    (k : ℕ) {x' : X} (hx' : x' ∈ C) {lam' : Y} (hlam' : lam' ∈ D) :
    pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1)) ≤
      (‖x k - x'‖ ^ 2 / (2 * η) + ‖lam k - lam'‖ ^ 2 / (2 * σ) +
        ⟪K (x k - seqPrev x k), lam k - lam'⟫_ℝ) -
      (‖x (k + 1) - x'‖ ^ 2 / (2 * η) + ‖lam (k + 1) - lam'‖ ^ 2 / (2 * σ) +
        ⟪K (x (k + 1) - x k), lam (k + 1) - lam'⟫_ℝ) -
      ‖x (k + 1) - x k‖ ^ 2 / (2 * η) - ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ) +
      ⟪K (x k - seqPrev x k), lam (k + 1) - lam k⟫_ℝ := by
  obtain ⟨hlam_mem, hlam_min, hx_mem, hx_min, _⟩ := htraj k
  have h1 := subgrad_ineq_of_isMinOn_quad hfStar_conv (lam k + σ • K (xBar k))
    (one_div_pos.mpr hσ) hlam_mem (fun y hy ↦ by
      simpa only [one_div_div, mul_inv_rev, show (1 / σ) / 2 = 1 / (2 * σ) by ring] using
        hlam_min y hy)
    hlam'
  have h2 := subgrad_ineq_of_isMinOn_quad hG_conv (x k - η • K.adjoint (lam (k + 1)))
    (one_div_pos.mpr hη) hx_mem (fun z hz ↦ by
      simpa only [one_div_div, mul_inv_rev, show (1 / η) / 2 = 1 / (2 * η) by ring] using
        hx_min z hz)
    hx'
  have h1' : fStar (lam (k + 1)) - fStar lam' ≤
      (1 / σ) * ⟪lam k - lam (k + 1), lam (k + 1) - lam'⟫_ℝ +
        ⟪K (xBar k), lam (k + 1) - lam'⟫_ℝ := by
    have hsplit : lam k + σ • K (xBar k) - lam (k + 1) =
        (lam k - lam (k + 1)) + σ • K (xBar k) := by abel
    rw [hsplit, inner_add_left, real_inner_smul_left, mul_add] at h1
    have hcancel : (1 / σ) * (σ * ⟪K (xBar k), lam (k + 1) - lam'⟫_ℝ) =
        ⟪K (xBar k), lam (k + 1) - lam'⟫_ℝ := by field_simp [hσ.ne']
    linarith
  have h2' : G (x (k + 1)) - G x' ≤
      (1 / η) * ⟪x k - x (k + 1), x (k + 1) - x'⟫_ℝ -
        ⟪K (x (k + 1) - x'), lam (k + 1)⟫_ℝ := by
    have hsplit : x k - η • K.adjoint (lam (k + 1)) - x (k + 1) =
        (x k - x (k + 1)) - η • K.adjoint (lam (k + 1)) := by abel
    rw [hsplit, inner_sub_left, real_inner_smul_left, mul_sub] at h2
    have hcancel : (1 / η) * (η * ⟪K.adjoint (lam (k + 1)), x (k + 1) - x'⟫_ℝ) =
        ⟪K (x (k + 1) - x'), lam (k + 1)⟫_ℝ := by
      have hadj : ⟪K.adjoint (lam (k + 1)), x (k + 1) - x'⟫_ℝ =
          ⟪K (x (k + 1) - x'), lam (k + 1)⟫_ℝ := by
        rw [real_inner_comm, K.adjoint_inner_right, real_inner_comm]
      rw [hadj]
      field_simp [hη.ne']
    linarith
  have hpolar_x : (1 / η) * ⟪x k - x (k + 1), x (k + 1) - x'⟫_ℝ =
      ‖x k - x'‖ ^ 2 / (2 * η) - ‖x (k + 1) - x'‖ ^ 2 / (2 * η) -
        ‖x (k + 1) - x k‖ ^ 2 / (2 * η) := by
    have hp : 2 * ⟪x k - x (k + 1), x (k + 1) - x'⟫_ℝ =
        ‖x k - x'‖ ^ 2 - ‖x (k + 1) - x'‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 := by
      have h := norm_add_sq_real (x k - x (k + 1)) (x (k + 1) - x')
      rw [show (x k - x (k + 1)) + (x (k + 1) - x') = x k - x' by abel,
        norm_sub_rev (x k) (x (k + 1))] at h
      linarith
    field_simp [hη.ne']
    linarith
  have hpolar_lam : (1 / σ) * ⟪lam k - lam (k + 1), lam (k + 1) - lam'⟫_ℝ =
      ‖lam k - lam'‖ ^ 2 / (2 * σ) - ‖lam (k + 1) - lam'‖ ^ 2 / (2 * σ) -
        ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ) := by
    have hp : 2 * ⟪lam k - lam (k + 1), lam (k + 1) - lam'⟫_ℝ =
        ‖lam k - lam'‖ ^ 2 - ‖lam (k + 1) - lam'‖ ^ 2 - ‖lam (k + 1) - lam k‖ ^ 2 := by
      have h := norm_add_sq_real (lam k - lam (k + 1)) (lam (k + 1) - lam')
      rw [show (lam k - lam (k + 1)) + (lam (k + 1) - lam') = lam k - lam' by abel,
        norm_sub_rev (lam k) (lam (k + 1))] at h
      linarith
    field_simp [hσ.ne']
    linarith
  have hxBar_diff : xBar k - x (k + 1) = (x k - seqPrev x k) - (x (k + 1) - x k) := by
    cases k with
    | zero => rw [hxBar0, seqPrev_zero, sub_self, zero_sub, neg_sub]
    | succ m =>
      obtain ⟨_, _, _, _, hxb⟩ := htraj m
      rw [hxb, seqPrev_succ, two_smul]
      abel
  have hK_id : ⟪K (x (k + 1)), lam'⟫_ℝ - ⟪K x', lam (k + 1)⟫_ℝ +
      ⟪K (xBar k), lam (k + 1) - lam'⟫_ℝ - ⟪K (x (k + 1) - x'), lam (k + 1)⟫_ℝ =
      ⟪K (x k - seqPrev x k), lam k - lam'⟫_ℝ -
        ⟪K (x (k + 1) - x k), lam (k + 1) - lam'⟫_ℝ +
        ⟪K (x k - seqPrev x k), lam (k + 1) - lam k⟫_ℝ := by
    have hK1 : ⟪K (x (k + 1)), lam'⟫_ℝ - ⟪K x', lam (k + 1)⟫_ℝ +
        ⟪K (xBar k), lam (k + 1) - lam'⟫_ℝ - ⟪K (x (k + 1) - x'), lam (k + 1)⟫_ℝ =
        ⟪K (xBar k - x (k + 1)), lam (k + 1) - lam'⟫_ℝ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hK1, hxBar_diff, map_sub, inner_sub_left,
      show lam (k + 1) - lam' = (lam k - lam') + (lam (k + 1) - lam k) by abel,
      inner_add_right]
    ring
  rw [pdhgLag_def, pdhgLag_def]
  linarith [h1', h2', hpolar_x, hpolar_lam, hK_id]

end PDHGCore

section PDHGStepCore

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma inner_K_le_symm {K : X →L[ℝ] Y} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (a : X) (b : Y) :
    ⟪K a, b⟫_ℝ ≤ (‖K‖ * Real.sqrt (η * σ)) *
      (‖a‖ ^ 2 / (2 * η) + ‖b‖ ^ 2 / (2 * σ)) := by
  have hcs : ⟪K a, b⟫_ℝ ≤ ‖K‖ * ‖a‖ * ‖b‖ := by
    calc ⟪K a, b⟫_ℝ ≤ ‖K a‖ * ‖b‖ := real_inner_le_norm (K a) b
      _ ≤ ‖K‖ * ‖a‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right (K.le_opNorm a) (norm_nonneg b)
  have hs_pos : 0 < Real.sqrt (η * σ) := Real.sqrt_pos.mpr (mul_pos hη hσ)
  have hyoung : 2 * (‖a‖ / Real.sqrt η * (‖b‖ / Real.sqrt σ)) ≤
      (‖a‖ / Real.sqrt η) ^ 2 + (‖b‖ / Real.sqrt σ) ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ / Real.sqrt η - ‖b‖ / Real.sqrt σ)]
  have hmul := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (norm_nonneg K) hs_pos.le)
  have hlhs : ‖K‖ * Real.sqrt (η * σ) *
      (2 * (‖a‖ / Real.sqrt η * (‖b‖ / Real.sqrt σ))) = 2 * (‖K‖ * ‖a‖ * ‖b‖) := by
    rw [Real.sqrt_mul hη.le]
    have h1 : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have h2 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    field_simp
  have hrhs : ‖K‖ * Real.sqrt (η * σ) *
      ((‖a‖ / Real.sqrt η) ^ 2 + (‖b‖ / Real.sqrt σ) ^ 2) =
      2 * ((‖K‖ * Real.sqrt (η * σ)) * (‖a‖ ^ 2 / (2 * η) + ‖b‖ ^ 2 / (2 * σ))) := by
    rw [div_pow, div_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hσ.le]
    ring
  linarith

private lemma neg_inner_K_le_asym {K : X →L[ℝ] Y} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (a : X) (b : Y) :
    -⟪K a, b⟫_ℝ ≤ ‖a‖ ^ 2 / (2 * η) + (η * σ * ‖K‖ ^ 2) * (‖b‖ ^ 2 / (2 * σ)) := by
  have hcs : -⟪K a, b⟫_ℝ ≤ ‖K‖ * ‖a‖ * ‖b‖ := by
    calc -⟪K a, b⟫_ℝ = ⟪K (-a), b⟫_ℝ := by rw [map_neg, inner_neg_left]
      _ ≤ ‖K (-a)‖ * ‖b‖ := real_inner_le_norm _ _
      _ ≤ (‖K‖ * ‖-a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (K.le_opNorm (-a)) (norm_nonneg b)
      _ = ‖K‖ * ‖a‖ * ‖b‖ := by rw [norm_neg]
  have hsq : 0 ≤ (‖a‖ - η * ‖K‖ * ‖b‖) ^ 2 / (2 * η) := by positivity
  have hid : ‖a‖ ^ 2 / (2 * η) + (η * σ * ‖K‖ ^ 2) * (‖b‖ ^ 2 / (2 * σ)) - ‖K‖ * ‖a‖ * ‖b‖ =
      (‖a‖ - η * ‖K‖ * ‖b‖) ^ 2 / (2 * η) := by
    field_simp [hη.ne', hσ.ne']
    ring
  linarith

private noncomputable def pdhgLyapunov {K : X →L[ℝ] Y} (η σ : ℝ)
    (x : ℕ → X) (lam : ℕ → Y) (x' : X) (lam' : Y) (N : ℕ) : ℝ :=
  ‖x N - x'‖ ^ 2 / (2 * η) + ‖lam N - lam'‖ ^ 2 / (2 * σ) +
    ⟪K (x N - seqPrev x N), lam N - lam'⟫_ℝ + ‖x N - seqPrev x N‖ ^ 2 / (2 * η)

private lemma pdhgLyapunov_lower_bound {K : X →L[ℝ] Y} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (x : ℕ → X) (lam : ℕ → Y) (x' : X) (lam' : Y) (N : ℕ) :
    ‖x N - x'‖ ^ 2 / (2 * η) + (1 - η * σ * ‖K‖ ^ 2) * (‖lam N - lam'‖ ^ 2 / (2 * σ)) ≤
      pdhgLyapunov (K := K) η σ x lam x' lam' N := by
  have hneg := neg_inner_K_le_asym (K := K) hη hσ (x N - seqPrev x N) (lam N - lam')
  unfold pdhgLyapunov
  linarith

private lemma r_lt_one_of_step {K : X →L[ℝ] Y} {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (hstep : η * σ * ‖K‖ ^ 2 < 1) :
    ‖K‖ * Real.sqrt (η * σ) < 1 := by
  have hnn : 0 ≤ ‖K‖ * Real.sqrt (η * σ) := mul_nonneg (norm_nonneg K) (Real.sqrt_nonneg _)
  have hsq : (‖K‖ * Real.sqrt (η * σ)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hη hσ).le, one_pow]
    linarith
  nlinarith

/-- Helper converting the paper's step-size condition $\sqrt{\sigma \eta} < \frac{1}{\|K\|}$
(`\label{sec:GPhi}`, line 565) into $\eta \sigma \|K\|^2 < 1$. -/
theorem step_prod_norm_sq_lt_one_of_sqrt_lt {K : X →L[ℝ] Y} {η σ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hK : 0 < ‖K‖)
    (h : Real.sqrt (σ * η) < 1 / ‖K‖) :
    η * σ * ‖K‖ ^ 2 < 1 := by
  have hlt : ‖K‖ * Real.sqrt (η * σ) < 1 := by
    rw [mul_comm η σ]
    have h1 := mul_lt_mul_of_pos_left h hK
    rwa [mul_one_div_cancel hK.ne'] at h1
  have hsq : (‖K‖ * Real.sqrt (η * σ)) ^ 2 < 1 ^ 2 := by
    nlinarith [mul_nonneg hK.le (Real.sqrt_nonneg (η * σ))]
  rw [mul_pow, Real.sq_sqrt (mul_pos hη hσ).le, one_pow] at hsq
  linarith

end PDHGStepCore

section PDHGCoreTraj

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma pdhg_telescoping_sum_le {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {x' : X} (hx' : x' ∈ C) {lam' : Y} (hlam' : lam' ∈ D) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        (pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1)))) +
      pdhgLyapunov (K := K) η σ x lam x' lam' N +
      (1 - ‖K‖ * Real.sqrt (η * σ)) *
        ∑ k ∈ Finset.range N,
          (‖x k - seqPrev x k‖ ^ 2 / (2 * η) + ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ)) ≤
      ‖x 0 - x'‖ ^ 2 / (2 * η) + ‖lam 0 - lam'‖ ^ 2 / (2 * σ) := by
  set r : ℝ := ‖K‖ * Real.sqrt (η * σ)
  induction N with
  | zero =>
    simp [pdhgLyapunov, seqPrev_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hvi := pdhg_step_vi hG_conv hfStar_conv hη hσ hxBar0 htraj k hx' hlam'
    have hinner := inner_K_le_symm (K := K) hη hσ (x k - seqPrev x k) (lam (k + 1) - lam k)
    have hprev : seqPrev x (k + 1) = x k := seqPrev_succ x k
    have hlyap : pdhgLyapunov (K := K) η σ x lam x' lam' (k + 1) -
        pdhgLyapunov (K := K) η σ x lam x' lam' k +
        (pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1))) +
        (1 - r) * (‖x k - seqPrev x k‖ ^ 2 / (2 * η) + ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ)) ≤
        0 := by
      unfold pdhgLyapunov
      rw [hprev]
      linarith
    linarith

private lemma pdhg_main_sum_le {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {x' : X} (hx' : x' ∈ C) {lam' : Y} (hlam' : lam' ∈ D) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        (pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1)))) +
      ‖x N - x'‖ ^ 2 / (2 * η) + (1 - η * σ * ‖K‖ ^ 2) * (‖lam N - lam'‖ ^ 2 / (2 * σ)) +
      (1 - ‖K‖ * Real.sqrt (η * σ)) *
        ∑ k ∈ Finset.range N,
          (‖x k - seqPrev x k‖ ^ 2 / (2 * η) + ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ)) ≤
      ‖x 0 - x'‖ ^ 2 / (2 * η) + ‖lam 0 - lam'‖ ^ 2 / (2 * σ) := by
  have htel := pdhg_telescoping_sum_le hG_conv hfStar_conv hη hσ hxBar0 htraj hx' hlam' N
  have hlb := pdhgLyapunov_lower_bound (K := K) hη hσ x lam x' lam' N
  linarith

/-- **Theorem 2(b)** (`\label{theorem_2}`, lines 582–587): in any complete real Hilbert spaces
$X, Y$, under $\eta, \sigma > 0$, $\eta \sigma \|K\|^2 < 1$, and $\bar{\bm{x}}^0 = \bm{x}^0$,
for any saddle point $(\hat{\bm{x}}, \hat{\bm{\lambda}})$ and every $k \in \mathbb{N}$,
$$\frac{\|\bm{\lambda}^k - \hat{\bm{\lambda}}\|^2}{2\sigma} +
\frac{\|\bm{x}^k - \hat{\bm{x}}\|^2}{2\eta} \le
(1 - \eta \sigma \|K\|^2)^{-1}
\left(\frac{\|\bm{\lambda}^0 - \hat{\bm{\lambda}}\|^2}{2\sigma} +
\frac{\|\bm{x}^0 - \hat{\bm{x}}\|^2}{2\eta}\right).$$ -/
theorem theorem_2_pdhg_bounded {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xHat : X} {lamHat : Y} (hsad : IsPDHGSaddlePoint K C D G fStar xHat lamHat) (k : ℕ) :
    ‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η) ≤
      (1 - η * σ * ‖K‖ ^ 2)⁻¹ *
        (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η)) := by
  obtain ⟨hxHat, hlamHat, hmax, hmin⟩ := (isPDHGSaddlePoint_def _ _ _ _ _ _ _).mp hsad
  have hmain := pdhg_main_sum_le hG_conv hfStar_conv hη hσ hxBar0 htraj hxHat hlamHat k
  have hgap_nn : 0 ≤ ∑ j ∈ Finset.range k,
      (pdhgLag K G fStar (x (j + 1)) lamHat - pdhgLag K G fStar xHat (lam (j + 1))) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    obtain ⟨hlamj, _, hxj, _, _⟩ := htraj j
    have h1 := hmin (x (j + 1)) hxj
    have h2 := hmax (lam (j + 1)) hlamj
    linarith
  have hstep_pos : 0 < 1 - η * σ * ‖K‖ ^ 2 := sub_pos.mpr hstep
  have hstep_le : 1 - η * σ * ‖K‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ η * σ * ‖K‖ ^ 2 := by positivity
    linarith
  have hr_nn : 0 ≤ 1 - ‖K‖ * Real.sqrt (η * σ) :=
    sub_nonneg.mpr (r_lt_one_of_step hη hσ hstep).le
  have hd_nn : 0 ≤ ∑ j ∈ Finset.range k,
      (‖x j - seqPrev x j‖ ^ 2 / (2 * η) + ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hbound : (1 - η * σ * ‖K‖ ^ 2) *
      (‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η)) ≤
      ‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η) := by
    have hx_le : (1 - η * σ * ‖K‖ ^ 2) * (‖x k - xHat‖ ^ 2 / (2 * η)) ≤
        ‖x k - xHat‖ ^ 2 / (2 * η) :=
      mul_le_of_le_one_left (by positivity) hstep_le
    nlinarith [mul_nonneg hr_nn hd_nn]
  calc ‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η)
      ≤ (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η)) /
          (1 - η * σ * ‖K‖ ^ 2) := (le_div_iff₀' hstep_pos).mpr hbound
    _ = (1 - η * σ * ‖K‖ ^ 2)⁻¹ *
          (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η)) :=
        div_eq_inv_mul _ _

end PDHGCoreTraj

/-! ### 3. Theorem 2(a): Finite-Dimensional Global Convergence -/

section PDHGConvergence

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Theorem 2(a)** (`\label{theorem_2}`, line 581): in finite-dimensional Hilbert spaces, under
$\eta, \sigma > 0$, $\eta \sigma \|K\|^2 < 1$, and $\bar{\bm{x}}^0 = \bm{x}^0$, if $C, D$ are closed
convex and $G, F^*$ are convex and lower semicontinuous on $C, D$, and a saddle point exists, then
there exists a saddle point $(\bm{x}^\star, \bm{\lambda}^\star)$ such that $\bm{x}^k \to
\bm{x}^\star$ and $\bm{\lambda}^k \to \bm{\lambda}^\star$. -/
theorem theorem_2_pdhg_convergence [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hG_lsc : LowerSemicontinuousOn G C)
    (hfStar_conv : ConvexOn ℝ D fStar) (hfStar_lsc : LowerSemicontinuousOn fStar D)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xHat : X} {lamHat : Y} (hsad : IsPDHGSaddlePoint K C D G fStar xHat lamHat) :
    ∃ xStar : X, ∃ lamStar : Y,
      IsPDHGSaddlePoint K C D G fStar xStar lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  obtain ⟨hxHat, hlamHat, hmaxHat, hminHat⟩ :=
    (isPDHGSaddlePoint_def _ _ _ _ _ _ _).mp hsad
  have hr_lt : ‖K‖ * Real.sqrt (η * σ) < 1 := r_lt_one_of_step hη hσ hstep
  have hr_pos : 0 < 1 - ‖K‖ * Real.sqrt (η * σ) := sub_pos.mpr hr_lt
  have hstep_pos : 0 < 1 - η * σ * ‖K‖ ^ 2 := sub_pos.mpr hstep
  set E₀ : ℝ := ‖x 0 - xHat‖ ^ 2 / (2 * η) + ‖lam 0 - lamHat‖ ^ 2 / (2 * σ)
  have hsum_bd : ∀ N : ℕ,
      ∑ j ∈ Finset.range N,
        (‖x j - seqPrev x j‖ ^ 2 / (2 * η) + ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) ≤
      E₀ / (1 - ‖K‖ * Real.sqrt (η * σ)) := by
    intro N
    have hmain := pdhg_main_sum_le hG_conv hfStar_conv hη hσ hxBar0 htraj hxHat hlamHat N
    have hgap_nn : 0 ≤ ∑ j ∈ Finset.range N,
        (pdhgLag K G fStar (x (j + 1)) lamHat - pdhgLag K G fStar xHat (lam (j + 1))) := by
      refine Finset.sum_nonneg fun j _ ↦ ?_
      obtain ⟨hlamj, _, hxj, _, _⟩ := htraj j
      linarith [hminHat (x (j + 1)) hxj, hmaxHat (lam (j + 1)) hlamj]
    have h1 : 0 ≤ ‖x N - xHat‖ ^ 2 / (2 * η) := by positivity
    have h2 : 0 ≤ (1 - η * σ * ‖K‖ ^ 2) * (‖lam N - lamHat‖ ^ 2 / (2 * σ)) :=
      mul_nonneg hstep_pos.le (by positivity)
    rw [le_div_iff₀' hr_pos]
    linarith
  have hs_summable : Summable (fun j : ℕ ↦
      ‖x j - seqPrev x j‖ ^ 2 / (2 * η) + ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) :=
    summable_of_sum_range_le (fun j ↦ by positivity) hsum_bd
  have hdiff_tendsto : Tendsto (fun j : ℕ ↦
      ‖x j - seqPrev x j‖ ^ 2 / (2 * η) + ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ))
      atTop (𝓝 0) :=
    hs_summable.tendsto_atTop_zero
  have hx_prev_zero : Tendsto (fun j : ℕ ↦ x j - seqPrev x j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ j : ℕ, ‖x j - seqPrev x j‖ ^ 2 ≤
        (2 * η) * (‖x j - seqPrev x j‖ ^ 2 / (2 * η) +
          ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) := fun j ↦ by
      have hnn : 0 ≤ ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ) := by positivity
      have h1 : ‖x j - seqPrev x j‖ ^ 2 =
          (2 * η) * (‖x j - seqPrev x j‖ ^ 2 / (2 * η)) := by field_simp [hη.ne']
      have h2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn :
        ‖x j - seqPrev x j‖ ^ 2 / (2 * η) ≤ _) (by positivity : 0 ≤ 2 * η)
      linarith
    have hsq : Tendsto (fun j ↦ ‖x j - seqPrev x j‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hle
        (by simpa only [mul_zero] using hdiff_tendsto.const_mul (2 * η))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlam_diff_zero : Tendsto (fun j : ℕ ↦ lam (j + 1) - lam j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ j : ℕ, ‖lam (j + 1) - lam j‖ ^ 2 ≤
        (2 * σ) * (‖x j - seqPrev x j‖ ^ 2 / (2 * η) +
          ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) := fun j ↦ by
      have hnn : 0 ≤ ‖x j - seqPrev x j‖ ^ 2 / (2 * η) := by positivity
      have h1 : ‖lam (j + 1) - lam j‖ ^ 2 =
          (2 * σ) * (‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ)) := by field_simp [hσ.ne']
      have h2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn :
        ‖lam (j + 1) - lam j‖ ^ 2 / (2 * σ) ≤ _) (by positivity : 0 ≤ 2 * σ)
      linarith
    have hsq : Tendsto (fun j ↦ ‖lam (j + 1) - lam j‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hle
        (by simpa only [mul_zero] using hdiff_tendsto.const_mul (2 * σ))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hx_diff_zero : Tendsto (fun j : ℕ ↦ x (j + 1) - x j) atTop (𝓝 0) := by
    simpa only [Function.comp_def, seqPrev_succ] using
      hx_prev_zero.comp (tendsto_add_atTop_nat 1)
  have hbdd := fun k ↦ theorem_2_pdhg_bounded hG_conv hfStar_conv hη hσ hstep hxBar0 htraj hsad k
  set C₀ : ℝ := (1 - η * σ * ‖K‖ ^ 2)⁻¹ *
    (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η))
  set Rx : ℝ := Real.sqrt (2 * η * C₀) + 1
  set Rl : ℝ := Real.sqrt (2 * σ * C₀) + 1
  have hmem_ball : ∀ k : ℕ, (x k, lam k) ∈
      Metric.closedBall xHat Rx ×ˢ Metric.closedBall lamHat Rl := by
    intro k
    have hk := hbdd k
    have hnnx : 0 ≤ ‖x k - xHat‖ ^ 2 / (2 * η) := by positivity
    have hnnl : 0 ≤ ‖lam k - lamHat‖ ^ 2 / (2 * σ) := by positivity
    have hx_sq : ‖x k - xHat‖ ^ 2 ≤ 2 * η * C₀ := by
      have h1 : ‖x k - xHat‖ ^ 2 / (2 * η) ≤ C₀ := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    have hl_sq : ‖lam k - lamHat‖ ^ 2 ≤ 2 * σ * C₀ := by
      have h1 : ‖lam k - lamHat‖ ^ 2 / (2 * σ) ≤ C₀ := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hrt : ‖x k - xHat‖ ≤ Real.sqrt (2 * η * C₀) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hx_sq
      dsimp [Rx]; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hrt : ‖lam k - lamHat‖ ≤ Real.sqrt (2 * σ * C₀) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hl_sq
      dsimp [Rl]; linarith
  obtain ⟨pStar, _, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closedBall xHat Rx).prod (isCompact_closedBall lamHat Rl)).tendsto_subseq hmem_ball
  set xStar : X := pStar.1
  set lamStar : Y := pStar.2
  have hx_sub : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xStar) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hlam_sub : Tendsto (fun m ↦ lam (φ m)) atTop (𝓝 lamStar) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hx_succ_sub : Tendsto (fun m ↦ x (φ m + 1)) atTop (𝓝 xStar) := by
    have h : (fun m ↦ x (φ m + 1)) = (fun m ↦ x (φ m) + (x (φ m + 1) - x (φ m))) :=
      funext fun m ↦ by abel
    rw [h]
    simpa only [Function.comp_def, add_zero] using
      hx_sub.add (hx_diff_zero.comp hφ_mono.tendsto_atTop)
  have hlam_succ_sub : Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝 lamStar) := by
    have h : (fun m ↦ lam (φ m + 1)) =
        (fun m ↦ lam (φ m) + (lam (φ m + 1) - lam (φ m))) :=
      funext fun m ↦ by abel
    rw [h]
    simpa only [Function.comp_def, add_zero] using
      hlam_sub.add (hlam_diff_zero.comp hφ_mono.tendsto_atTop)
  have hxBar_sub : Tendsto (fun m ↦ xBar (φ m)) atTop (𝓝 xStar) := by
    have hEq : (fun m ↦ xBar (φ m)) =
        (fun m ↦ x (φ m) + (x (φ m) - seqPrev x (φ m))) := funext fun m ↦ by
      cases hk : φ m with
      | zero => simp [hxBar0, seqPrev_zero]
      | succ k' =>
        obtain ⟨_, _, _, _, hxb⟩ := htraj k'
        rw [hxb, seqPrev_succ]
        module
    rw [hEq]
    simpa only [Function.comp_def, add_zero] using
      hx_sub.add (hx_prev_zero.comp hφ_mono.tendsto_atTop)
  have hxStar_mem : xStar ∈ C :=
    hC_closed.mem_of_tendsto hx_succ_sub (Eventually.of_forall fun m ↦ (htraj (φ m)).2.2.1)
  have hlamStar_mem : lamStar ∈ D :=
    hD_closed.mem_of_tendsto hlam_succ_sub (Eventually.of_forall fun m ↦ (htraj (φ m)).1)
  have hG_vi : ∀ x' ∈ C, G xStar - G x' ≤ -⟪K (xStar - x'), lamStar⟫_ℝ := by
    intro x' hx'
    have hlim_rhs : Tendsto (fun m ↦
        (1 / η) * ⟪x (φ m) - x (φ m + 1), x (φ m + 1) - x'⟫_ℝ -
          ⟪K (x (φ m + 1) - x'), lam (φ m + 1)⟫_ℝ)
        atTop (𝓝 (-⟪K (xStar - x'), lamStar⟫_ℝ)) := by
      have hdx : Tendsto (fun m ↦ x (φ m) - x (φ m + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_sub, neg_zero] using
          ((hx_diff_zero.comp hφ_mono.tendsto_atTop).neg)
      have h1 : Tendsto (fun m ↦ (1 / η) * ⟪x (φ m) - x (φ m + 1), x (φ m + 1) - x'⟫_ℝ)
          atTop (𝓝 0) := by
        simpa only [inner_zero_left, mul_zero] using
          (hdx.inner (hx_succ_sub.sub tendsto_const_nhds)).const_mul (1 / η)
      have h2 : Tendsto (fun m ↦ ⟪K (x (φ m + 1) - x'), lam (φ m + 1)⟫_ℝ)
          atTop (𝓝 ⟪K (xStar - x'), lamStar⟫_ℝ) :=
        ((K.continuous.tendsto (xStar - x')).comp
          (hx_succ_sub.sub tendsto_const_nhds)).inner hlam_succ_sub
      simpa only [zero_sub] using h1.sub h2
    have hstep_ineq : ∀ m : ℕ, G (x (φ m + 1)) - G x' ≤
        (1 / η) * ⟪x (φ m) - x (φ m + 1), x (φ m + 1) - x'⟫_ℝ -
          ⟪K (x (φ m + 1) - x'), lam (φ m + 1)⟫_ℝ := by
      intro m
      obtain ⟨_, _, hxm, hminm, _⟩ := htraj (φ m)
      have hsub := subgrad_ineq_of_isMinOn_quad hG_conv
        (x (φ m) - η • K.adjoint (lam (φ m + 1))) (one_div_pos.mpr hη) hxm
        (fun z hz ↦ by
          simpa only [one_div_div, mul_inv_rev, show (1 / η) / 2 = 1 / (2 * η) by ring] using
            hminm z hz)
        hx'
      have hsplit : x (φ m) - η • K.adjoint (lam (φ m + 1)) - x (φ m + 1) =
          (x (φ m) - x (φ m + 1)) - η • K.adjoint (lam (φ m + 1)) := by abel
      rw [hsplit, inner_sub_left, real_inner_smul_left, mul_sub] at hsub
      have hcancel : (1 / η) * (η * ⟪K.adjoint (lam (φ m + 1)), x (φ m + 1) - x'⟫_ℝ) =
          ⟪K (x (φ m + 1) - x'), lam (φ m + 1)⟫_ℝ := by
        rw [real_inner_comm, K.adjoint_inner_right, real_inner_comm]
        field_simp [hη.ne']
      linarith
    have hGx : G xStar ≤ G x' - ⟪K (xStar - x'), lamStar⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hwithin : Tendsto (fun m ↦ x (φ m + 1)) atTop (𝓝[C] xStar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_succ_sub
          (Eventually.of_forall fun m ↦ (htraj (φ m)).2.2.1)
      have hev₁ : ∀ᶠ m in atTop, G xStar - ε / 2 < G (x (φ m + 1)) :=
        hwithin.eventually (hG_lsc xStar hxStar_mem _ (sub_lt_self (G xStar) (half_pos hε)))
      have hev₂ : ∀ᶠ m in atTop,
          (1 / η) * ⟪x (φ m) - x (φ m + 1), x (φ m + 1) - x'⟫_ℝ -
            ⟪K (x (φ m + 1) - x'), lam (φ m + 1)⟫_ℝ <
          -⟪K (xStar - x'), lamStar⟫_ℝ + ε / 2 :=
        hlim_rhs.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
      obtain ⟨m, hm1, hm2⟩ := (hev₁.and hev₂).exists
      have hm3 := hstep_ineq m
      linarith
    linarith
  have hf_vi : ∀ lam' ∈ D, fStar lamStar - fStar lam' ≤ ⟪K xStar, lamStar - lam'⟫_ℝ := by
    intro lam' hlam'
    have hlim_rhs : Tendsto (fun m ↦
        (1 / σ) * ⟪lam (φ m) - lam (φ m + 1), lam (φ m + 1) - lam'⟫_ℝ +
          ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ)
        atTop (𝓝 ⟪K xStar, lamStar - lam'⟫_ℝ) := by
      have hdl : Tendsto (fun m ↦ lam (φ m) - lam (φ m + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_sub, neg_zero] using
          ((hlam_diff_zero.comp hφ_mono.tendsto_atTop).neg)
      have h1 : Tendsto (fun m ↦
          (1 / σ) * ⟪lam (φ m) - lam (φ m + 1), lam (φ m + 1) - lam'⟫_ℝ) atTop (𝓝 0) := by
        simpa only [inner_zero_left, mul_zero] using
          (hdl.inner (hlam_succ_sub.sub tendsto_const_nhds)).const_mul (1 / σ)
      have h2 : Tendsto (fun m ↦ ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ)
          atTop (𝓝 ⟪K xStar, lamStar - lam'⟫_ℝ) :=
        ((K.continuous.tendsto xStar).comp hxBar_sub).inner
          (hlam_succ_sub.sub tendsto_const_nhds)
      simpa only [zero_add] using h1.add h2
    have hstep_ineq : ∀ m : ℕ, fStar (lam (φ m + 1)) - fStar lam' ≤
        (1 / σ) * ⟪lam (φ m) - lam (φ m + 1), lam (φ m + 1) - lam'⟫_ℝ +
          ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ := by
      intro m
      obtain ⟨hlamm, hminm, _, _, _⟩ := htraj (φ m)
      have hsub := subgrad_ineq_of_isMinOn_quad hfStar_conv
        (lam (φ m) + σ • K (xBar (φ m))) (one_div_pos.mpr hσ) hlamm
        (fun z hz ↦ by
          simpa only [one_div_div, mul_inv_rev, show (1 / σ) / 2 = 1 / (2 * σ) by ring] using
            hminm z hz)
        hlam'
      have hsplit : lam (φ m) + σ • K (xBar (φ m)) - lam (φ m + 1) =
          (lam (φ m) - lam (φ m + 1)) + σ • K (xBar (φ m)) := by abel
      rw [hsplit, inner_add_left, real_inner_smul_left, mul_add] at hsub
      have hcancel : (1 / σ) * (σ * ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ) =
          ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ := by field_simp [hσ.ne']
      linarith
    have hfStar_le : fStar lamStar ≤ fStar lam' + ⟪K xStar, lamStar - lam'⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hwithin : Tendsto (fun m ↦ lam (φ m + 1)) atTop (𝓝[D] lamStar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_succ_sub
          (Eventually.of_forall fun m ↦ (htraj (φ m)).1)
      have hev₁ : ∀ᶠ m in atTop, fStar lamStar - ε / 2 < fStar (lam (φ m + 1)) :=
        hwithin.eventually
          (hfStar_lsc lamStar hlamStar_mem _ (sub_lt_self (fStar lamStar) (half_pos hε)))
      have hev₂ : ∀ᶠ m in atTop,
          (1 / σ) * ⟪lam (φ m) - lam (φ m + 1), lam (φ m + 1) - lam'⟫_ℝ +
            ⟪K (xBar (φ m)), lam (φ m + 1) - lam'⟫_ℝ <
          ⟪K xStar, lamStar - lam'⟫_ℝ + ε / 2 :=
        hlim_rhs.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
      obtain ⟨m, hm1, hm2⟩ := (hev₁.and hev₂).exists
      have hm3 := hstep_ineq m
      linarith
    linarith
  have hsadStar : IsPDHGSaddlePoint K C D G fStar xStar lamStar := by
    rw [isPDHGSaddlePoint_def]
    refine ⟨hxStar_mem, hlamStar_mem, fun lam' hlam' ↦ ?_, fun x' hx' ↦ ?_⟩
    · rw [pdhgLag_def, pdhgLag_def]
      have h1 := hf_vi lam' hlam'
      rw [inner_sub_right] at h1
      linarith
    · rw [pdhgLag_def, pdhgLag_def]
      have h1 := hG_vi x' hx'
      rw [map_sub, inner_sub_left] at h1
      linarith
  let V : ℕ → ℝ := fun k ↦ pdhgLyapunov (K := K) η σ x lam xStar lamStar k
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have hvi := pdhg_step_vi hG_conv hfStar_conv hη hσ hxBar0 htraj k hxStar_mem hlamStar_mem
    have hinner := inner_K_le_symm (K := K) hη hσ (x k - seqPrev x k) (lam (k + 1) - lam k)
    obtain ⟨hlamk, _, hxk, _, _⟩ := htraj k
    have hgap_nn : 0 ≤ pdhgLag K G fStar (x (k + 1)) lamStar -
        pdhgLag K G fStar xStar (lam (k + 1)) := by
      obtain ⟨_, _, hmaxS, hminS⟩ := (isPDHGSaddlePoint_def _ _ _ _ _ _ _).mp hsadStar
      linarith [hminS (x (k + 1)) hxk, hmaxS (lam (k + 1)) hlamk]
    dsimp [V, pdhgLyapunov]
    rw [seqPrev_succ]
    have hnn_x : 0 ≤ ‖x k - seqPrev x k‖ ^ 2 / (2 * η) := by positivity
    have hnn_l : 0 ≤ ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ) := by positivity
    have hmul_x : (‖K‖ * Real.sqrt (η * σ)) * (‖x k - seqPrev x k‖ ^ 2 / (2 * η)) ≤
        ‖x k - seqPrev x k‖ ^ 2 / (2 * η) :=
      mul_le_of_le_one_left hnn_x hr_lt.le
    have hmul_l : (‖K‖ * Real.sqrt (η * σ)) * (‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ)) ≤
        ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ) :=
      mul_le_of_le_one_left hnn_l hr_lt.le
    rw [mul_add] at hinner
    linarith
  have hV_nn : ∀ k : ℕ, 0 ≤ V k := fun k ↦ by
    have hlb := pdhgLyapunov_lower_bound (K := K) hη hσ x lam xStar lamStar k
    have hnn1 : 0 ≤ ‖x k - xStar‖ ^ 2 / (2 * η) := by positivity
    have hnn2 : 0 ≤ (1 - η * σ * ‖K‖ ^ 2) * (‖lam k - lamStar‖ ^ 2 / (2 * σ)) :=
      mul_nonneg hstep_pos.le (by positivity)
    dsimp [V]; linarith
  have hV_sub : Tendsto (fun m ↦ V (φ m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ ‖x (φ m) - xStar‖ ^ 2 / (2 * η)) atTop (𝓝 0) := by
      have h := (((hx_sub.sub (tendsto_const_nhds (x := xStar))).norm).pow 2).div_const (2 * η)
      simpa using h
    have h2 : Tendsto (fun m ↦ ‖lam (φ m) - lamStar‖ ^ 2 / (2 * σ)) atTop (𝓝 0) := by
      have h := (((hlam_sub.sub (tendsto_const_nhds (x := lamStar))).norm).pow 2).div_const (2 * σ)
      simpa using h
    have h3 : Tendsto (fun m ↦ ⟪K (x (φ m) - seqPrev x (φ m)), lam (φ m) - lamStar⟫_ℝ)
        atTop (𝓝 0) := by
      have hK := (K.continuous.tendsto 0).comp (hx_prev_zero.comp hφ_mono.tendsto_atTop)
      rw [map_zero] at hK
      have h : Tendsto
          (fun m ↦ ⟪K (x (φ m) - seqPrev x (φ m)), lam (φ m) - lamStar⟫_ℝ)
          atTop (𝓝 ⟪(0 : Y), lamStar - lamStar⟫_ℝ) :=
        hK.inner (hlam_sub.sub (tendsto_const_nhds (x := lamStar)))
      simpa using h
    have h4 : Tendsto (fun m ↦ ‖x (φ m) - seqPrev x (φ m)‖ ^ 2 / (2 * η)) atTop (𝓝 0) := by
      have h := (((hx_prev_zero.comp hφ_mono.tendsto_atTop).norm).pow 2).div_const (2 * η)
      simpa using h
    simpa only [V, pdhgLyapunov, add_zero] using ((h1.add h2).add h3).add h4
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hci := tendsto_atTop_ciInf hV_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact hV_nn k⟩
    have hl0 : (⨅ k, V k) = 0 := tendsto_nhds_unique (hci.comp hφ_mono.tendsto_atTop) hV_sub
    rwa [hl0] at hci
  have hx_conv : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          have hlb := pdhgLyapunov_lower_bound (K := K) hη hσ x lam xStar lamStar k
          have hnn2 : 0 ≤ (1 - η * σ * ‖K‖ ^ 2) * (‖lam k - lamStar‖ ^ 2 / (2 * σ)) :=
            mul_nonneg hstep_pos.le (by positivity)
          have h1 : ‖x k - xStar‖ ^ 2 / (2 * η) ≤ V k := by dsimp [V]; linarith
          have h2 : ‖x k - xStar‖ ^ 2 ≤ (2 * η) * V k := by
            rw [div_le_iff₀ (by positivity), mul_comm] at h1
            exact h1
          exact h2)
        (by simpa using hV_lim.const_mul (2 * η))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlam_conv : Tendsto lam atTop (𝓝 lamStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k ↦ ‖lam k - lamStar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          have hlb := pdhgLyapunov_lower_bound (K := K) hη hσ x lam xStar lamStar k
          have hnn1 : 0 ≤ ‖x k - xStar‖ ^ 2 / (2 * η) := by positivity
          have h1 : (1 - η * σ * ‖K‖ ^ 2) * (‖lam k - lamStar‖ ^ 2 / (2 * σ)) ≤ V k := by
            dsimp [V]; linarith
          have h2 : ‖lam k - lamStar‖ ^ 2 / (2 * σ) ≤ V k / (1 - η * σ * ‖K‖ ^ 2) :=
            (le_div_iff₀' hstep_pos).mpr h1
          have h3 : ‖lam k - lamStar‖ ^ 2 ≤ (2 * σ) * (V k / (1 - η * σ * ‖K‖ ^ 2)) := by
            rw [div_le_iff₀ (by positivity), mul_comm] at h2
            exact h2
          exact h3)
        (by simpa using (hV_lim.div_const (1 - η * σ * ‖K‖ ^ 2)).const_mul (2 * σ))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact ⟨xStar, lamStar, hsadStar, hx_conv, hlam_conv⟩

end PDHGConvergence

/-! ### 4. Theorem 2(c): $\mathcal{O}(1/N)$ Ergodic Gap and Weak Cluster Points -/

section PDHGErgodicGap

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma pdhg_avg_mem_dom {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {z : ℕ → E} (hz : ∀ k, z (k + 1) ∈ S)
    {N : ℕ} (hN : 0 < N) :
    pdhgAvg z N ∈ S := by
  rw [pdhgAvg_def, Finset.smul_sum]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine hS.sum_mem (fun k _ ↦ by positivity) ?_ (fun k _ ↦ hz k)
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_pos.ne']

private lemma pdhg_avg_gap_le {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {x' : X} (hx' : x' ∈ C) {lam' : Y} (hlam' : lam' ∈ D)
    {N : ℕ} (hN : 0 < N) :
    pdhgLag K G fStar (pdhgAvg x N) lam' - pdhgLag K G fStar x' (pdhgAvg lam N) ≤
      (‖x' - x 0‖ ^ 2 / (2 * η) + ‖lam' - lam 0‖ ^ 2 / (2 * σ)) / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmain := pdhg_main_sum_le hG_conv hfStar_conv hη hσ hxBar0 htraj hx' hlam' N
  have hr_pos : 0 ≤ 1 - ‖K‖ * Real.sqrt (η * σ) :=
    sub_nonneg.mpr (r_lt_one_of_step hη hσ hstep).le
  have hstep_nn : 0 ≤ 1 - η * σ * ‖K‖ ^ 2 := sub_nonneg.mpr hstep.le
  have hsum_le : ∑ k ∈ Finset.range N,
      (pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1))) ≤
      ‖x' - x 0‖ ^ 2 / (2 * η) + ‖lam' - lam 0‖ ^ 2 / (2 * σ) := by
    have hnn1 : 0 ≤ ‖x N - x'‖ ^ 2 / (2 * η) := by positivity
    have hnn2 : 0 ≤ (1 - η * σ * ‖K‖ ^ 2) * (‖lam N - lam'‖ ^ 2 / (2 * σ)) :=
      mul_nonneg hstep_nn (by positivity)
    have hnn3 : 0 ≤ (1 - ‖K‖ * Real.sqrt (η * σ)) * ∑ k ∈ Finset.range N,
        (‖x k - seqPrev x k‖ ^ 2 / (2 * η) + ‖lam (k + 1) - lam k‖ ^ 2 / (2 * σ)) :=
      mul_nonneg hr_pos (Finset.sum_nonneg fun _ _ ↦ by positivity)
    rw [norm_sub_rev (x 0) x', norm_sub_rev (lam 0) lam'] at hmain
    linarith
  have hw_sum : ∑ k ∈ Finset.range N, ((N : ℝ)⁻¹ : ℝ) = 1 := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_pos.ne']
  have hjG : G (pdhgAvg x N) ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, G (x (k + 1)) := by
    rw [pdhgAvg_def, Finset.smul_sum]
    have h := hG_conv.map_sum_le (fun _ _ ↦ by positivity) hw_sum fun k _ ↦ (htraj k).2.2.1
    simpa only [smul_eq_mul, ← Finset.mul_sum] using h
  have hjF : fStar (pdhgAvg lam N) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, fStar (lam (k + 1)) := by
    rw [pdhgAvg_def, Finset.smul_sum]
    have h := hfStar_conv.map_sum_le (fun _ _ ↦ by positivity) hw_sum fun k _ ↦ (htraj k).1
    simpa only [smul_eq_mul, ← Finset.mul_sum] using h
  have hK1 : ⟪K (pdhgAvg x N), lam'⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪K (x (k + 1)), lam'⟫_ℝ := by
    rw [pdhgAvg_def, map_smul, map_sum, real_inner_smul_left, sum_inner]
  have hK2 : ⟪K x', pdhgAvg lam N⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪K x', lam (k + 1)⟫_ℝ := by
    rw [pdhgAvg_def, real_inner_smul_right, inner_sum]
  have havg_ineq : pdhgLag K G fStar (pdhgAvg x N) lam' - pdhgLag K G fStar x' (pdhgAvg lam N) ≤
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (pdhgLag K G fStar (x (k + 1)) lam' - pdhgLag K G fStar x' (lam (k + 1))) := by
    simp only [pdhgLag_def]
    have hsum_split : ∑ k ∈ Finset.range N,
        ((⟪K (x (k + 1)), lam'⟫_ℝ + G (x (k + 1)) - fStar lam') -
          (⟪K x', lam (k + 1)⟫_ℝ + G x' - fStar (lam (k + 1)))) =
        ∑ k ∈ Finset.range N, ⟪K (x (k + 1)), lam'⟫_ℝ +
          ∑ k ∈ Finset.range N, G (x (k + 1)) -
          ∑ k ∈ Finset.range N, fStar lam' -
          ∑ k ∈ Finset.range N, ⟪K x', lam (k + 1)⟫_ℝ -
          ∑ k ∈ Finset.range N, G x' +
          ∑ k ∈ Finset.range N, fStar (lam (k + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsum_split]
    have hconst1 : (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, fStar lam' = fStar lam' := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_pos.ne']
    have hconst2 : (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, G x' = G x' := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN_pos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
  exact havg_ineq.trans (hmul.trans_eq (inv_mul_eq_div _ _))

/-- **Theorem 2(c), rate bound** (`\label{theorem_2}`, lines 588–598): for any bounded sets
$\mathbb{B}_1, \mathbb{B}_2$ meeting $C, D$, and any $N \ge 1$,
$$\mathcal{G}_{\mathbb{B}_1 \times \mathbb{B}_2}(\bm{x}^N, \bm{\lambda}^N) \le
\frac{\mathcal{D}(\mathbb{B}_1, \mathbb{B}_2)}{N}.$$ -/
theorem theorem_2_pdhg_ergodic_gap {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hfStar_conv : ConvexOn ℝ D fStar)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xHat : X} {lamHat : Y} (hsad : IsPDHGSaddlePoint K C D G fStar xHat lamHat)
    {B₁ : Set X} {B₂ : Set Y}
    (hB₁_bdd : Bornology.IsBounded B₁) (hB₂_bdd : Bornology.IsBounded B₂)
    (hB₁_ne : (B₁ ∩ C).Nonempty) (hB₂_ne : (B₂ ∩ D).Nonempty)
    {N : ℕ} (hN : 0 < N) :
    pdhgGap K C D G fStar B₁ B₂ (pdhgAvg x N) (pdhgAvg lam N) ≤
      pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N := by
  obtain ⟨hxHat, hlamHat, hmaxHat, hminHat⟩ :=
    (isPDHGSaddlePoint_def _ _ _ _ _ _ _).mp hsad
  obtain ⟨R₁, hR₁⟩ := hB₁_bdd.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hB₂_bdd.exists_norm_le
  have hD_bdd : BddAbove ((fun p : X × Y ↦
      ‖p.1 - x 0‖ ^ 2 / (2 * η) + ‖p.2 - lam 0‖ ^ 2 / (2 * σ)) '' (B₁ ×ˢ B₂)) := by
    refine ⟨(R₁ + ‖x 0‖) ^ 2 / (2 * η) + (R₂ + ‖lam 0‖) ^ 2 / (2 * σ), ?_⟩
    rintro _ ⟨⟨x', lam'⟩, ⟨hx', hlam'⟩, rfl⟩
    have hn1 : ‖x' - x 0‖ ≤ R₁ + ‖x 0‖ := by
      linarith [norm_sub_le x' (x 0), hR₁ x' hx']
    have hn2 : ‖lam' - lam 0‖ ≤ R₂ + ‖lam 0‖ := by
      linarith [norm_sub_le lam' (lam 0), hR₂ lam' hlam']
    have hsq1 : ‖x' - x 0‖ ^ 2 ≤ (R₁ + ‖x 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖lam' - lam 0‖ ^ 2 ≤ (R₂ + ‖lam 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    exact add_le_add (div_le_div_of_nonneg_right hsq1 (by positivity))
      (div_le_div_of_nonneg_right hsq2 (by positivity))
  have hG_minor : ∀ x' ∈ C,
      G xHat + ⟪K (xHat - x'), lamHat⟫_ℝ ≤ G x' := fun x' hx' ↦ by
    have h := hminHat x' hx'
    simp only [pdhgLag_def, map_sub, inner_sub_left] at h ⊢
    linarith
  have hf_minor : ∀ lam' ∈ D,
      fStar lamHat + ⟪K xHat, lam' - lamHat⟫_ℝ ≤ fStar lam' := fun lam' hlam' ↦ by
    have h := hmaxHat lam' hlam'
    simp only [pdhgLag_def, inner_sub_right] at h ⊢
    linarith
  have h_sup_bdd : BddAbove
      ((fun lam' ↦ ⟪K (pdhgAvg x N), lam'⟫_ℝ - fStar lam' + G (pdhgAvg x N)) ''
        (B₂ ∩ D)) := by
    refine ⟨‖K‖ * ‖pdhgAvg x N‖ * R₂ - (fStar lamHat - ‖K xHat‖ * (R₂ + ‖lamHat‖)) +
        G (pdhgAvg x N), ?_⟩
    rintro _ ⟨lam', ⟨hlamB, hlamD⟩, rfl⟩
    have h1 : ⟪K (pdhgAvg x N), lam'⟫_ℝ ≤ ‖K‖ * ‖pdhgAvg x N‖ * R₂ :=
      (real_inner_le_norm _ _).trans (mul_le_mul (K.le_opNorm _) (hR₂ lam' hlamB)
        (norm_nonneg _) (by positivity))
    have h2 : fStar lamHat - ‖K xHat‖ * (R₂ + ‖lamHat‖) ≤ fStar lam' := by
      have hm := hf_minor lam' hlamD
      have hcs : -⟪K xHat, lam' - lamHat⟫_ℝ ≤ ‖K xHat‖ * (R₂ + ‖lamHat‖) := by
        calc -⟪K xHat, lam' - lamHat⟫_ℝ = ⟪K xHat, lamHat - lam'⟫_ℝ := by
              rw [← inner_neg_right, neg_sub]
          _ ≤ ‖K xHat‖ * ‖lamHat - lam'‖ := real_inner_le_norm _ _
          _ ≤ ‖K xHat‖ * (‖lamHat‖ + ‖lam'‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ ‖K xHat‖ * (R₂ + ‖lamHat‖) := by
              have := hR₂ lam' hlamB
              nlinarith [norm_nonneg (K xHat)]
      linarith
    linarith
  have h_inf_bdd : BddBelow
      ((fun x' ↦ ⟪K x', pdhgAvg lam N⟫_ℝ - fStar (pdhgAvg lam N) + G x') ''
        (B₁ ∩ C)) := by
    refine ⟨-(‖K‖ * R₁ * ‖pdhgAvg lam N‖) - fStar (pdhgAvg lam N) +
        (G xHat - ‖K‖ * (‖xHat‖ + R₁) * ‖lamHat‖), ?_⟩
    rintro _ ⟨x', ⟨hxB, hxC⟩, rfl⟩
    have h1 : -(‖K‖ * R₁ * ‖pdhgAvg lam N‖) ≤ ⟪K x', pdhgAvg lam N⟫_ℝ := by
      have hcs : -⟪K x', pdhgAvg lam N⟫_ℝ ≤ ‖K‖ * R₁ * ‖pdhgAvg lam N‖ :=
        calc -⟪K x', pdhgAvg lam N⟫_ℝ = ⟪K (-x'), pdhgAvg lam N⟫_ℝ := by
              rw [map_neg, inner_neg_left]
          _ ≤ ‖K (-x')‖ * ‖pdhgAvg lam N‖ := real_inner_le_norm _ _
          _ ≤ (‖K‖ * ‖-x'‖) * ‖pdhgAvg lam N‖ :=
              mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
          _ = ‖K‖ * ‖x'‖ * ‖pdhgAvg lam N‖ := by rw [norm_neg, mul_assoc]
          _ ≤ ‖K‖ * R₁ * ‖pdhgAvg lam N‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hR₁ x' hxB) (norm_nonneg K)) (norm_nonneg _)
      linarith
    have h2 : G xHat - ‖K‖ * (‖xHat‖ + R₁) * ‖lamHat‖ ≤ G x' := by
      have hm := hG_minor x' hxC
      have hcs : -⟪K (xHat - x'), lamHat⟫_ℝ ≤ ‖K‖ * (‖xHat‖ + R₁) * ‖lamHat‖ :=
        calc -⟪K (xHat - x'), lamHat⟫_ℝ = ⟪K (x' - xHat), lamHat⟫_ℝ := by
              rw [← inner_neg_left, ← map_neg, neg_sub]
          _ ≤ ‖K (x' - xHat)‖ * ‖lamHat‖ := real_inner_le_norm _ _
          _ ≤ (‖K‖ * ‖x' - xHat‖) * ‖lamHat‖ :=
              mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
          _ ≤ (‖K‖ * (‖xHat‖ + R₁)) * ‖lamHat‖ := by
              have hn : ‖x' - xHat‖ ≤ ‖xHat‖ + R₁ := by
                linarith [norm_sub_le x' xHat, hR₁ x' hxB]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hn (norm_nonneg K)) (norm_nonneg _)
      linarith
    linarith
  have hpoint : ∀ x' ∈ B₁ ∩ C, ∀ lam' ∈ B₂ ∩ D,
      (⟪K (pdhgAvg x N), lam'⟫_ℝ - fStar lam' + G (pdhgAvg x N)) -
        (⟪K x', pdhgAvg lam N⟫_ℝ - fStar (pdhgAvg lam N) + G x') ≤
      pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N := by
    intro x' ⟨hxB, hxC⟩ lam' ⟨hlamB, hlamD⟩
    have hg := pdhg_avg_gap_le hG_conv hfStar_conv hη hσ hstep hxBar0 htraj hxC hlamD hN
    have hD_ge : ‖x' - x 0‖ ^ 2 / (2 * η) + ‖lam' - lam 0‖ ^ 2 / (2 * σ) ≤
        pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ :=
      le_csSup hD_bdd ⟨(x', lam'), ⟨hxB, hlamB⟩, rfl⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdiv := div_le_div_of_nonneg_right hD_ge hN_pos.le
    simp only [pdhgLag_def] at hg
    linarith
  have hsup_le : sSup ((fun lam' ↦ ⟪K (pdhgAvg x N), lam'⟫_ℝ - fStar lam' + G (pdhgAvg x N)) ''
      (B₂ ∩ D)) ≤
      pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N +
        sInf ((fun x' ↦ ⟪K x', pdhgAvg lam N⟫_ℝ - fStar (pdhgAvg lam N) + G x') ''
          (B₁ ∩ C)) := by
    refine csSup_le (hB₂_ne.image _) ?_
    rintro _ ⟨lam', hlam', rfl⟩
    have hle_inf : ⟪K (pdhgAvg x N), lam'⟫_ℝ - fStar lam' + G (pdhgAvg x N) -
        pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N ≤
        sInf ((fun x' ↦ ⟪K x', pdhgAvg lam N⟫_ℝ - fStar (pdhgAvg lam N) + G x') ''
          (B₁ ∩ C)) := by
      refine le_csInf (hB₁_ne.image _) ?_
      rintro _ ⟨x', hx', rfl⟩
      linarith [hpoint x' hx' lam' hlam']
    linarith
  rw [pdhgGap_def]
  linarith

private lemma mem_of_mapClusterPt_toWeakSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {z : ℕ → E} (hz : ∀ k, z (k + 1) ∈ S) {zInf : E}
    (hclus : MapClusterPt (toWeakSpace ℝ E zInf) atTop (fun N ↦ toWeakSpace ℝ E (z N))) :
    zInf ∈ S := by
  have hS_weak_closed : IsClosed (toWeakSpace ℝ E '' S) := by
    rw [← closure_eq_iff_isClosed, ← hS_conv.toWeakSpace_closure ℝ, hS_closed.closure_eq]
  have hmem_clus : toWeakSpace ℝ E zInf ∈ closure (toWeakSpace ℝ E '' S) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [mapClusterPt_iff_frequently] at hclus
    have hfreq := hclus U hU
    obtain ⟨N, hNU, hN_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
    have hN_mem : z N ∈ S := by
      cases N with
      | zero => omega
      | succ m => exact hz m
    exact ⟨toWeakSpace ℝ E (z N), hNU, z N, hN_mem, rfl⟩
  rw [hS_weak_closed.closure_eq] at hmem_clus
  obtain ⟨y, hyS, hy_eq⟩ := hmem_clus
  exact ((toWeakSpace ℝ E).injective hy_eq) ▸ hyS

private lemma lowerSemicontinuous_weakSpace_ite_coe {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} [DecidablePred (· ∈ C)] (hC : IsClosed C) {f : E → ℝ}
    (hf_conv : ConvexOn ℝ C f) (hf_lsc : LowerSemicontinuousOn f C) :
    LowerSemicontinuous
      (fun w : WeakSpace ℝ E ↦
        if (toWeakSpace ℝ E).symm w ∈ C then (f ((toWeakSpace ℝ E).symm w) : EReal) else ⊤) := by
  let φ : E → EReal := fun x ↦ if x ∈ C then (f x : EReal) else ⊤
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ by
    induction a with
    | top =>
      have huniv : φ ⁻¹' Set.Iic ⊤ = Set.univ := by simp
      exact huniv ▸ isClosed_univ
    | bot =>
      have hempty : φ ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false,
          iff_false]
        exact TauCeti.ite_ne_bot x
      exact hempty ▸ isClosed_empty
    | coe r =>
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf_lsc r
      have hsub : φ ⁻¹' Set.Iic (r : EReal) = C ∩ f ⁻¹' Set.Iic r := by
        ext x; by_cases hx : x ∈ C <;> simp [φ, hx]
      exact (hsub.trans hv_eq) ▸ hC.inter hv_closed
  have hφ_weak := (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph
    (TauCeti.convexOn_iff_convex_epigraph_ite.mp hf_conv)).mp hφ_lsc
  exact hφ_weak

private lemma continuous_inner_weakSpace_left {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (y : E) :
    Continuous (fun w : WeakSpace ℝ E ↦ ⟪(toWeakSpace ℝ E).symm w, y⟫_ℝ) := by
  let ℓ : StrongDual ℝ E := (InnerProductSpace.toDual ℝ E) y
  have heq : (fun w : WeakSpace ℝ E ↦ ⟪(toWeakSpace ℝ E).symm w, y⟫_ℝ) =
      fun w ↦ ℓ ((toWeakSpace ℝ E).symm w) := by
    funext w
    dsimp only [ℓ]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [heq]
  exact WeakBilin.eval_continuous (topDualPairing ℝ E).flip ℓ

/-- **Theorem 2(c), weak cluster point optimality** (`\label{theorem_2}`, line 599):
in arbitrary complete real Hilbert spaces $X, Y$, any weak cluster point $(\bm{x}^\infty,
\bm{\lambda}^\infty)$ of the ergodic averages $(\bm{x}^N, \bm{\lambda}^N)$ is a saddle point
of `\eqref{c-p_problem}`. -/
theorem theorem_2_pdhg_weak_cluster_point {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hG_lsc : LowerSemicontinuousOn G C)
    (hfStar_conv : ConvexOn ℝ D fStar) (hfStar_lsc : LowerSemicontinuousOn fStar D)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xInf : X} {lamInf : Y}
    (hclus : MapClusterPt (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) atTop
      (fun N ↦ (toWeakSpace ℝ X (pdhgAvg x N), toWeakSpace ℝ Y (pdhgAvg lam N)))) :
    IsPDHGSaddlePoint K C D G fStar xInf lamInf := by
  classical
  have hx_mem : ∀ N : ℕ, pdhgAvg x (N + 1) ∈ C := fun N ↦
    pdhg_avg_mem_dom hG_conv.1 (fun k ↦ (htraj k).2.2.1) (Nat.succ_pos N)
  have hlam_mem : ∀ N : ℕ, pdhgAvg lam (N + 1) ∈ D := fun N ↦
    pdhg_avg_mem_dom hfStar_conv.1 (fun k ↦ (htraj k).1) (Nat.succ_pos N)
  have hclus_x : MapClusterPt (toWeakSpace ℝ X xInf) atTop
      (fun N ↦ toWeakSpace ℝ X (pdhgAvg x N)) := by
    rw [mapClusterPt_iff_frequently] at hclus ⊢
    intro s hs
    exact hclus (Prod.fst ⁻¹' s) (continuous_fst.continuousAt.preimage_mem_nhds hs)
  have hclus_lam : MapClusterPt (toWeakSpace ℝ Y lamInf) atTop
      (fun N ↦ toWeakSpace ℝ Y (pdhgAvg lam N)) := by
    rw [mapClusterPt_iff_frequently] at hclus ⊢
    intro s hs
    exact hclus (Prod.snd ⁻¹' s) (continuous_snd.continuousAt.preimage_mem_nhds hs)
  have hxInf_C : xInf ∈ C :=
    mem_of_mapClusterPt_toWeakSpace hC_closed hG_conv.1 (fun k ↦ hx_mem k) hclus_x
  have hlamInf_D : lamInf ∈ D :=
    mem_of_mapClusterPt_toWeakSpace hD_closed hfStar_conv.1 (fun k ↦ hlam_mem k) hclus_lam
  have hpair_le : ∀ x' ∈ C, ∀ lam' ∈ D,
      pdhgLag K G fStar xInf lam' ≤ pdhgLag K G fStar x' lamInf := by
    intro x' hx' lam' hlam'
    let Φ : WeakSpace ℝ X × WeakSpace ℝ Y → EReal := fun q ↦
      ((⟪(toWeakSpace ℝ X).symm q.1, K.adjoint lam'⟫_ℝ -
          ⟪K x', (toWeakSpace ℝ Y).symm q.2⟫_ℝ : ℝ) : EReal) +
        ((if (toWeakSpace ℝ X).symm q.1 ∈ C then
            (G ((toWeakSpace ℝ X).symm q.1) : EReal) else ⊤) +
         (if (toWeakSpace ℝ Y).symm q.2 ∈ D then
            (fStar ((toWeakSpace ℝ Y).symm q.2) : EReal) else ⊤))
    have hΦ_lsc : LowerSemicontinuous Φ := by
      have hc1 : Continuous (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          ((⟪(toWeakSpace ℝ X).symm q.1, K.adjoint lam'⟫_ℝ -
              ⟪K x', (toWeakSpace ℝ Y).symm q.2⟫_ℝ : ℝ) : EReal)) := by
        refine continuous_coe_real_ereal.comp ?_
        have ha := (continuous_inner_weakSpace_left (K.adjoint lam')).comp
          (continuous_fst (X := WeakSpace ℝ X) (Y := WeakSpace ℝ Y))
        have hb := (continuous_inner_weakSpace_left (K x')).comp
          (continuous_snd (X := WeakSpace ℝ X) (Y := WeakSpace ℝ Y))
        have hb' : Continuous (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
            ⟪K x', (toWeakSpace ℝ Y).symm q.2⟫_ℝ) := by
          have heq : (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
              ⟪K x', (toWeakSpace ℝ Y).symm q.2⟫_ℝ) =
              (fun w ↦ ⟪(toWeakSpace ℝ Y).symm w, K x'⟫_ℝ) ∘ Prod.snd :=
            funext fun q ↦ real_inner_comm _ _
          exact heq ▸ hb
        exact ha.sub hb'
      have hl1 : LowerSemicontinuous (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          if (toWeakSpace ℝ X).symm q.1 ∈ C then
            (G ((toWeakSpace ℝ X).symm q.1) : EReal) else ⊤) :=
        (lowerSemicontinuous_weakSpace_ite_coe hC_closed hG_conv hG_lsc).comp continuous_fst
      have hl2 : LowerSemicontinuous (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          if (toWeakSpace ℝ Y).symm q.2 ∈ D then
            (fStar ((toWeakSpace ℝ Y).symm q.2) : EReal) else ⊤) :=
        (lowerSemicontinuous_weakSpace_ite_coe hD_closed hfStar_conv hfStar_lsc).comp
          continuous_snd
      have h12 : LowerSemicontinuous (fun q : WeakSpace ℝ X × WeakSpace ℝ Y ↦
          (if (toWeakSpace ℝ X).symm q.1 ∈ C then
              (G ((toWeakSpace ℝ X).symm q.1) : EReal) else ⊤) +
          (if (toWeakSpace ℝ Y).symm q.2 ∈ D then
              (fStar ((toWeakSpace ℝ Y).symm q.2) : EReal) else ⊤)) :=
        hl1.add' hl2 fun _ ↦
          EReal.continuousAt_add (Or.inr (TauCeti.ite_ne_bot _)) (Or.inl (TauCeti.ite_ne_bot _))
      exact hc1.lowerSemicontinuous.add' h12 fun _ ↦
        EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))
    have hΦ_p : Φ (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) =
        ((⟪xInf, K.adjoint lam'⟫_ℝ - ⟪K x', lamInf⟫_ℝ + G xInf + fStar lamInf : ℝ) : EReal) := by
      dsimp only [Φ]
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        ite_eq_left hxInf_C, ite_eq_left hlamInf_D, ← EReal.coe_add, ← EReal.coe_add, add_assoc]
    have hΦ_p' : Φ (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) =
        ((pdhgLag K G fStar xInf lam' - pdhgLag K G fStar x' lamInf +
          fStar lam' + G x' : ℝ) : EReal) := by
      rw [hΦ_p, pdhgLag_def, pdhgLag_def, K.adjoint_inner_right]
      congr 1; ring
    have h_diff_le : pdhgLag K G fStar xInf lam' - pdhgLag K G fStar x' lamInf ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set target : ℝ := pdhgLag K G fStar xInf lam' - pdhgLag K G fStar x' lamInf +
        fStar lam' + G x' - ε / 2
      have hlt : ((target : ℝ) : EReal) <
          Φ (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) := by
        rw [hΦ_p', EReal.coe_lt_coe_iff]
        dsimp [target]; linarith
      have hU_mem : {q | ((target : ℝ) : EReal) < Φ q} ∈
          𝓝 (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) :=
        (hΦ_lsc.isOpen_preimage (target : EReal)).mem_nhds hlt
      have hfreq := (mapClusterPt_iff_frequently.mp hclus) _ hU_mem
      set D₀ : ℝ := ‖x' - x 0‖ ^ 2 / (2 * η) + ‖lam' - lam 0‖ ^ 2 / (2 * σ)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D₀ / (ε / 2))
      have hN₀_ge : 1 ≤ max N₀ 1 := le_max_right N₀ 1
      obtain ⟨N, hN_mem, hN_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (max N₀ 1))).exists
      have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos 0) (le_trans hN₀_ge hN_ge)
      have hN_C : pdhgAvg x N ∈ C := by
        cases N with
        | zero => omega
        | succ m => exact hx_mem m
      have hN_D : pdhgAvg lam N ∈ D := by
        cases N with
        | zero => omega
        | succ m => exact hlam_mem m
      have hΦ_N : Φ (toWeakSpace ℝ X (pdhgAvg x N), toWeakSpace ℝ Y (pdhgAvg lam N)) =
          ((pdhgLag K G fStar (pdhgAvg x N) lam' - pdhgLag K G fStar x' (pdhgAvg lam N) +
            fStar lam' + G x' : ℝ) : EReal) := by
        dsimp only [Φ]
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          ite_eq_left hN_C, ite_eq_left hN_D, ← EReal.coe_add, ← EReal.coe_add,
          pdhgLag_def, pdhgLag_def, K.adjoint_inner_right]
        congr 1; ring
      have hgt_N : target < pdhgLag K G fStar (pdhgAvg x N) lam' -
          pdhgLag K G fStar x' (pdhgAvg lam N) + fStar lam' + G x' := by
        change ((target : ℝ) : EReal) < Φ _ at hN_mem
        rw [hΦ_N, EReal.coe_lt_coe_iff] at hN_mem
        exact hN_mem
      have hgap_N := pdhg_avg_gap_le hG_conv hfStar_conv hη hσ hstep hxBar0 htraj hx' hlam' hN_pos
      have hD_lt : D₀ / N < ε / 2 := by
        have hN_gt : D₀ / (ε / 2) < N :=
          lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN_ge))
        have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
        rw [div_lt_iff₀ hN_rpos]
        have h1 := (div_lt_iff₀ (half_pos hε)).mp hN_gt
        linarith
      dsimp only [target] at hgt_N
      dsimp only [D₀] at hD_lt
      linarith
    linarith
  rw [isPDHGSaddlePoint_def]
  exact ⟨hxInf_C, hlamInf_D,
    fun lam' hlam' ↦ hpair_le xInf hxInf_C lam' hlam',
    fun x' hx' ↦ hpair_le x' hx' lamInf hlamInf_D⟩

/-- Weak cluster point optimality phrased on `WeakSpace ℝ (X × Y)` (`\label{theorem_2}`,
line 599). -/
theorem theorem_2_pdhg_weak_cluster_point_prod {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hG_lsc : LowerSemicontinuousOn G C)
    (hfStar_conv : ConvexOn ℝ D fStar) (hfStar_lsc : LowerSemicontinuousOn fStar D)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xInf : X} {lamInf : Y}
    (hclus : MapClusterPt (toWeakSpace ℝ (X × Y) (xInf, lamInf)) atTop
      (fun N ↦ toWeakSpace ℝ (X × Y) (pdhgAvg x N, pdhgAvg lam N))) :
    IsPDHGSaddlePoint K C D G fStar xInf lamInf := by
  let proj : WeakSpace ℝ (X × Y) → WeakSpace ℝ X × WeakSpace ℝ Y := fun w ↦
    (toWeakSpace ℝ X ((toWeakSpace ℝ (X × Y)).symm w).1,
     toWeakSpace ℝ Y ((toWeakSpace ℝ (X × Y)).symm w).2)
  have hproj_cont : Continuous proj := by
    have h1 : Continuous (fun w : WeakSpace ℝ (X × Y) ↦
        toWeakSpace ℝ X ((toWeakSpace ℝ (X × Y)).symm w).1) :=
      WeakBilin.continuous_of_continuous_eval _ fun ℓ ↦ by
        let ℓ' : StrongDual ℝ (X × Y) := ℓ.comp (ContinuousLinearMap.fst ℝ X Y)
        exact WeakBilin.eval_continuous (topDualPairing ℝ (X × Y)).flip ℓ'
    have h2 : Continuous (fun w : WeakSpace ℝ (X × Y) ↦
        toWeakSpace ℝ Y ((toWeakSpace ℝ (X × Y)).symm w).2) :=
      WeakBilin.continuous_of_continuous_eval _ fun ℓ ↦ by
        let ℓ' : StrongDual ℝ (X × Y) := ℓ.comp (ContinuousLinearMap.snd ℝ X Y)
        exact WeakBilin.eval_continuous (topDualPairing ℝ (X × Y)).flip ℓ'
    exact h1.prodMk h2
  have hclus_prod : MapClusterPt (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) atTop
      (fun N ↦ (toWeakSpace ℝ X (pdhgAvg x N), toWeakSpace ℝ Y (pdhgAvg lam N))) := by
    rw [mapClusterPt_iff_frequently] at hclus ⊢
    intro s hs
    have hpre : proj ⁻¹' s ∈ 𝓝 (toWeakSpace ℝ (X × Y) (xInf, lamInf)) := by
      have heq : proj (toWeakSpace ℝ (X × Y) (xInf, lamInf)) =
          (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) := by
        simp [proj]
      rw [← heq] at hs
      exact hproj_cont.continuousAt.preimage_mem_nhds hs
    simpa only [Set.mem_preimage, proj, LinearEquiv.symm_apply_apply] using hclus _ hpre
  exact theorem_2_pdhg_weak_cluster_point hC_closed hD_closed hG_conv hG_lsc
    hfStar_conv hfStar_lsc hη hσ hstep hxBar0 htraj hclus_prod

/-- Combined statement of **Theorem 2** (`\label{theorem_2}`, lines 578–601 of
`RLRP_0329.tex`) assembling parts (a), (b), and (c). -/
theorem theorem_2_pdhg [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {K : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    (hC_closed : IsClosed C) (hD_closed : IsClosed D)
    {G : X → ℝ} {fStar : Y → ℝ}
    (hG_conv : ConvexOn ℝ C G) (hG_lsc : LowerSemicontinuousOn G C)
    (hfStar_conv : ConvexOn ℝ D fStar) (hfStar_lsc : LowerSemicontinuousOn fStar D)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hstep : η * σ * ‖K‖ ^ 2 < 1)
    {x xBar : ℕ → X} {lam : ℕ → Y}
    (hxBar0 : xBar 0 = x 0) (htraj : IsPDHGTrajectory K C D G fStar η σ x xBar lam)
    {xHat : X} {lamHat : Y} (hsad : IsPDHGSaddlePoint K C D G fStar xHat lamHat) :
    (∃ xStar : X, ∃ lamStar : Y,
      IsPDHGSaddlePoint K C D G fStar xStar lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar)) ∧
    (∀ k : ℕ, ‖lam k - lamHat‖ ^ 2 / (2 * σ) + ‖x k - xHat‖ ^ 2 / (2 * η) ≤
      (1 - η * σ * ‖K‖ ^ 2)⁻¹ *
        (‖lam 0 - lamHat‖ ^ 2 / (2 * σ) + ‖x 0 - xHat‖ ^ 2 / (2 * η))) ∧
    ((∀ {B₁ : Set X} {B₂ : Set Y},
        Bornology.IsBounded B₁ → Bornology.IsBounded B₂ →
        (B₁ ∩ C).Nonempty → (B₂ ∩ D).Nonempty → ∀ {N : ℕ}, 0 < N →
        pdhgGap K C D G fStar B₁ B₂ (pdhgAvg x N) (pdhgAvg lam N) ≤
          pdhgDiamBound η σ (x 0) (lam 0) B₁ B₂ / N) ∧
      (∀ {xInf : X} {lamInf : Y},
        MapClusterPt (toWeakSpace ℝ X xInf, toWeakSpace ℝ Y lamInf) atTop
          (fun N ↦ (toWeakSpace ℝ X (pdhgAvg x N), toWeakSpace ℝ Y (pdhgAvg lam N))) →
        IsPDHGSaddlePoint K C D G fStar xInf lamInf)) :=
  ⟨theorem_2_pdhg_convergence hC_closed hD_closed hG_conv hG_lsc hfStar_conv hfStar_lsc
      hη hσ hstep hxBar0 htraj hsad,
   theorem_2_pdhg_bounded hG_conv hfStar_conv hη hσ hstep hxBar0 htraj hsad,
   fun {_B₁} {_B₂} hB₁ hB₂ h1 h2 {_N} hN ↦
      theorem_2_pdhg_ergodic_gap hG_conv hfStar_conv hη hσ hstep hxBar0 htraj hsad
        hB₁ hB₂ h1 h2 hN,
   fun {_xInf} {_lamInf} hclus ↦
      theorem_2_pdhg_weak_cluster_point hC_closed hD_closed hG_conv hG_lsc
        hfStar_conv hfStar_lsc hη hσ hstep hxBar0 htraj hclus⟩

end PDHGErgodicGap

/-! ### 4. Boundary Counterexample When $\bar{\bm{x}}^0 \neq \bm{x}^0$ -/

section Counterexample

/-- Counterexample showing that if $\bar{\bm{x}}^0 \neq \bm{x}^0$ (which Algorithm `\ref{alg_II}`
leaves unconstrained at line 565), then the energy bound of **Theorem 2(b)** with constant
$C = (1 - \eta\sigma\|K\|^2)^{-1}$ fails at $k = 1$ along a genuine infinite trajectory
satisfying `IsPDHGTrajectory`: on $X = Y = \mathbb{R}$, $K = I$, $G = 0$, $F^* = 0$,
$\eta = \sigma = 1/2$, saddle point $(0, 0)$, starting at $x^0 = 0, \lambda^0 = 0, \bar{x}^0 = 2$
gives $\frac{\|\lambda^1\|^2}{2\sigma} + \frac{\|x^1\|^2}{2\eta} > 0 =
(1 - \eta\sigma)^{-1}(\frac{\|\lambda^0\|^2}{2\sigma} + \frac{\|x^0\|^2}{2\eta})$. -/
theorem pdhg_bar_x0_ne_x0_counterexample :
    let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let G : ℝ → ℝ := fun _ ↦ 0
    let fStar : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s ↦
      let lamNext := s.2.2 + σ • K s.2.1
      let xNext := s.1 - η • K.adjoint lamNext
      (xNext, (2 : ℝ) • xNext - s.1, lamNext)
    let traj : ℕ → ℝ × ℝ × ℝ := fun k ↦ step^[k] (0, 2, 0)
    let x : ℕ → ℝ := fun k ↦ (traj k).1
    let xBar : ℕ → ℝ := fun k ↦ (traj k).2.1
    let lam : ℕ → ℝ := fun k ↦ (traj k).2.2
    IsPDHGSaddlePoint K Set.univ Set.univ G fStar 0 0 ∧
      0 < η ∧ 0 < σ ∧ η * σ * ‖K‖ ^ 2 < 1 ∧
      IsPDHGTrajectory K Set.univ Set.univ G fStar η σ x xBar lam ∧
      (1 - η * σ * ‖K‖ ^ 2)⁻¹ * (‖lam 0 - 0‖ ^ 2 / (2 * σ) + ‖x 0 - 0‖ ^ 2 / (2 * η)) <
        ‖lam 1 - 0‖ ^ 2 / (2 * σ) + ‖x 1 - 0‖ ^ 2 / (2 * η) := by
  intro K G fStar η σ step traj x xBar lam
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [isPDHGSaddlePoint_def]
    refine ⟨Set.mem_univ _, Set.mem_univ _, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
      simp [pdhgLag_def, K, G, fStar]
  · have hK : ‖K‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    dsimp [η, σ]
    nlinarith [norm_nonneg K]
  · rw [isPDHGTrajectory_def]
    intro k
    have hk : traj (k + 1) = step (traj k) := Function.iterate_succ_apply' step k (0, 2, 0)
    refine ⟨Set.mem_univ _, fun lam' _ ↦ ?_, Set.mem_univ _, fun x' _ ↦ ?_,
      by simp only [xBar, x, hk, step]⟩
    · have h0 : lam (k + 1) - (lam k + σ • K (xBar k)) = 0 := by
        simp only [lam, xBar, hk, step, sub_self]
      simp only [fStar, zero_add, h0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
    · have h0 : x (k + 1) - (x k - η • K.adjoint (lam (k + 1))) = 0 := by
        simp only [x, lam, hk, step, sub_self]
      simp only [G, zero_add, h0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  · have h1 : traj 1 = step (0, 2, 0) := Function.iterate_succ_apply' step 0 (0, 2, 0)
    have hl0 : lam 0 = 0 := rfl
    have hx0 : x 0 = 0 := rfl
    have hl1 : lam 1 = 1 := (by
      simp only [lam, h1, step, K, ContinuousLinearMap.id_apply, smul_eq_mul, σ]; norm_num)
    have hx1 : x 1 = -(1 / 2 : ℝ) := (by
      simp only [x, h1, step, K, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        smul_eq_mul, η, σ]; norm_num)
    rw [hl0, hx0, hl1, hx1]
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_zero]; norm_num

end Counterexample

end

end Papers.arxiv_2603_27579
