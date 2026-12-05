module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20498.ClusterConnStep

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global First-Order Convergence of CLUSTER-Conn

Complete formalization under standard Lean axioms of the global first-order convergence analysis
for the CLUSTER-Conn derivative-free trust-region algorithm on `EuclideanSpace ℝ (Fin n)`:

1. **Criticality step loop termination and exit lower bound**: geometric trust-region radius
   sequence `connCritRadius`, criticality exit condition `connCriticalityExit`, and
   `exists_connCriticalityExit_of_norm_gradient_pos`, proving finite termination whenever
   `‖gradient f xc‖ > 0` and the post-criticality radius lower bound
   `min R₀ (rShrink * μ * (‖gradient f xc‖ - κeg * R₀)) ≤ Rcrit`.
2. **CLUSTER-Conn outer iteration sequence (`IsClusterConnIterSeq`)**: links outer iterates `x k`,
   pre-step radii `R k`, post-criticality radii `Rcrit k`, interpolation sets `X k`, initial
   potential steps `xPot k`, and post-criticality models `qCrit k` directly to `clusterConnStep`
   and the standard Conn acceptance and radius-update rules.
3. **Forced step acceptance and radius convergence (`Rcrit k → 0`, `R k → 0`)**:
   `IsClusterConnIterSeq.antitone_f`, `IsClusterConnIterSeq.accepted_of_rcrit_le`,
   `IsClusterConnIterSeq.tendsto_rcrit_zero`, and `IsClusterConnIterSeq.tendsto_radius_zero`
   under boundedness below of `f`.
4. **Liminf and full global first-order stationarity (`‖gradient f (x k)‖ → 0`)**:
   `IsClusterConnIterSeq.liminf_norm_gradient_eq_zero`, the main global convergence theorem
   `IsClusterConnIterSeq.tendsto_norm_gradient_zero` via Conn's upcrossing argument, and the
   `ContDiff ℝ 2` bounded-Hessian specialization
   `IsClusterConnIterSeq.tendsto_norm_gradient_zero_of_contDiff_two`.

## Main declarations

- **Criticality loop**: `connCritRadius`, `connCriticalityExit`,
  `exists_connCriticalityExit_of_norm_gradient_pos`.
- **Outer CLUSTER-Conn iteration predicate**: `IsClusterConnIterSeq`, `isClusterConnIterSeq_def`,
  `IsClusterConnIterSeq.antitone_f`, `IsClusterConnIterSeq.accepted_of_rcrit_le`.
- **Radius & gradient convergence**: `IsClusterConnIterSeq.tendsto_rcrit_zero`,
  `IsClusterConnIterSeq.tendsto_radius_zero`, `IsClusterConnIterSeq.exists_norm_gradient_lt`,
  `IsClusterConnIterSeq.liminf_norm_gradient_eq_zero`,
  `IsClusterConnIterSeq.tendsto_norm_gradient_zero`,
  `IsClusterConnIterSeq.tendsto_norm_gradient_zero_of_contDiff_two`.

## Source correspondence

- `article.tex`:
  - Section 1.2  (line 100): standing assumptions (`BddBelow (Set.range f)`
    and twice-differentiable objective with bounded Hessian).
  - Appendix C  (lines 336–353): `connCritRadius`,
    `connCriticalityExit`, `IsClusterConnIterSeq`.
  - Appendix D  (lines 377–419):
    - Line 402 (`R → 0` and criticality exit): `exists_connCriticalityExit_of_norm_gradient_pos`,
      `IsClusterConnIterSeq.tendsto_rcrit_zero`, `IsClusterConnIterSeq.tendsto_radius_zero`.
    - Lines 380, 384–419 (global first-order convergence of CLUSTER-Conn):
      `IsClusterConnIterSeq.liminf_norm_gradient_eq_zero`,
      `IsClusterConnIterSeq.tendsto_norm_gradient_zero`,
      `IsClusterConnIterSeq.tendsto_norm_gradient_zero_of_contDiff_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2606_20498

/-! ### Criticality Step Loop Termination and Post-Criticality Radius Bound -/

/-- Trust-region radius `R₀ * rShrink ^ j` after `j` geometric contractions by `rShrink` in Conn's
criticality loop. -/
def connCritRadius (R₀ rShrink : ℝ) (j : ℕ) : ℝ := R₀ * rShrink ^ j

lemma connCritRadius_def (R₀ rShrink : ℝ) (j : ℕ) :
    connCritRadius R₀ rShrink j = R₀ * rShrink ^ j := rfl

@[simp, grind =]
lemma connCritRadius_zero (R₀ rShrink : ℝ) : connCritRadius R₀ rShrink 0 = R₀ := by
  simp [connCritRadius_def]

@[simp, grind =]
lemma connCritRadius_succ (R₀ rShrink : ℝ) (j : ℕ) :
    connCritRadius R₀ rShrink (j + 1) = rShrink * connCritRadius R₀ rShrink j := by
  rw [connCritRadius_def, connCritRadius_def, pow_succ]; ring

lemma connCritRadius_pos {R₀ rShrink : ℝ} (hR₀ : 0 < R₀) (hr : 0 < rShrink) (j : ℕ) :
    0 < connCritRadius R₀ rShrink j :=
  mul_pos hR₀ (pow_pos hr j)

lemma connCritRadius_le_init {R₀ rShrink : ℝ} (hR₀ : 0 ≤ R₀) (hr₀ : 0 ≤ rShrink)
    (hr₁ : rShrink ≤ 1) (j : ℕ) :
    connCritRadius R₀ rShrink j ≤ R₀ := by
  rw [connCritRadius_def]
  exact mul_le_of_le_one_right hR₀ (pow_le_one₀ hr₀ hr₁)

/-- Termination predicate for Conn's criticality loop at contraction index `j`:
`min εc (μ⁻¹ * R_j) ≤ ‖(qSeq j).g‖`. -/
noncomputable def connCriticalityExit {n : ℕ} (εc μ R₀ rShrink : ℝ)
    (qSeq : ℕ → CenteredQuadPoly n) (j : ℕ) : Prop :=
  min εc (μ⁻¹ * connCritRadius R₀ rShrink j) ≤ ‖(qSeq j).g‖

lemma connCriticalityExit_def {n : ℕ} (εc μ R₀ rShrink : ℝ)
    (qSeq : ℕ → CenteredQuadPoly n) (j : ℕ) :
    connCriticalityExit εc μ R₀ rShrink qSeq j =
      (min εc (μ⁻¹ * connCritRadius R₀ rShrink j) ≤ ‖(qSeq j).g‖) := rfl

/-- **Criticality loop termination and radius lower bound**: if `‖gradient f xc‖ > 0` and
`(qSeq j)` is `(κef, κeg)`-fully linear on `Metric.closedBall xc (R₀ * rShrink ^ j)`
(`0 < rShrink < 1`), there exists a contraction index `j` where `connCriticalityExit` holds and
the post-criticality radius satisfies
`min R₀ (rShrink * μ * (‖gradient f xc‖ - κeg * R₀)) ≤ connCritRadius R₀ rShrink j`. -/
theorem exists_connCriticalityExit_of_norm_gradient_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xc : EuclideanSpace ℝ (Fin n)}
    {R₀ rShrink μ εc κef κeg : ℝ} {qSeq : ℕ → CenteredQuadPoly n}
    (hR₀ : 0 < R₀) (hr_pos : 0 < rShrink) (hr_lt : rShrink < 1) (hμ : 0 < μ) (hκeg : 0 ≤ κeg)
    (hg_pos : 0 < ‖gradient f xc‖)
    (hxc : ∀ j, (qSeq j).xc = xc)
    (hfl : ∀ j, IsFullyLinearOnBall f (qSeq j) (connCritRadius R₀ rShrink j) κef κeg) :
    ∃ j : ℕ, connCriticalityExit εc μ R₀ rShrink qSeq j ∧
      min R₀ (rShrink * μ * (‖gradient f xc‖ - κeg * R₀)) ≤ connCritRadius R₀ rShrink j := by
  classical
  have hg_grad_lower : ∀ j : ℕ,
      ‖gradient f xc‖ - κeg * connCritRadius R₀ rShrink j ≤ ‖(qSeq j).g‖ := by
    intro j
    have hdiff := norm_gradient_sub_g_le_of_isFullyLinearOnBall
      (connCritRadius_pos hR₀ hr_pos j).le (hfl j)
    rw [hxc j] at hdiff
    have htri : ‖gradient f xc‖ ≤ ‖(qSeq j).g‖ + ‖gradient f xc - (qSeq j).g‖ := by
      have h1 := norm_add_le (gradient f xc - (qSeq j).g) (qSeq j).g
      rw [sub_add_cancel, add_comm] at h1
      exact h1
    linarith
  have hex : ∃ j : ℕ, connCriticalityExit εc μ R₀ rShrink qSeq j := by
    have htend : Tendsto (fun j ↦ connCritRadius R₀ rShrink j) atTop (nhds 0) := by
      simpa only [connCritRadius_def, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul R₀
    have hbound_pos : 0 < min (‖gradient f xc‖ / (2 * (κeg + 1))) (μ * (‖gradient f xc‖ / 2)) :=
      lt_min (div_pos hg_pos (by positivity)) (mul_pos hμ (half_pos hg_pos))
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) _ hbound_pos
    refine ⟨J, ?_⟩
    have hRJ_dist := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (connCritRadius_pos hR₀ hr_pos J)] at hRJ_dist
    have hRJ_1 : connCritRadius R₀ rShrink J < ‖gradient f xc‖ / (2 * (κeg + 1)) :=
      hRJ_dist.trans_le (min_le_left _ _)
    have hRJ_2 : connCritRadius R₀ rShrink J < μ * (‖gradient f xc‖ / 2) :=
      hRJ_dist.trans_le (min_le_right _ _)
    have hkeg_le : κeg * connCritRadius R₀ rShrink J ≤ ‖gradient f xc‖ / 2 := by
      have h1 : κeg * connCritRadius R₀ rShrink J ≤ (κeg + 1) * connCritRadius R₀ rShrink J :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (connCritRadius_pos hR₀ hr_pos J).le
      have h2 : (κeg + 1) * connCritRadius R₀ rShrink J ≤ ‖gradient f xc‖ / 2 := by
        have hmul := (lt_div_iff₀ (show (0 : ℝ) < 2 * (κeg + 1) by positivity)).mp hRJ_1
        linarith
      exact h1.trans h2
    have hmu_le : μ⁻¹ * connCritRadius R₀ rShrink J ≤ ‖gradient f xc‖ / 2 := by
      rw [inv_mul_eq_div, div_le_iff₀ hμ]
      linarith
    rw [connCriticalityExit_def]
    exact (min_le_right _ _).trans (hmu_le.trans (by linarith [hg_grad_lower J]))
  let jStar := Nat.find hex
  have hjStar : connCriticalityExit εc μ R₀ rShrink qSeq jStar := Nat.find_spec hex
  refine ⟨jStar, hjStar, ?_⟩
  rcases Nat.eq_zero_or_pos jStar with hj0 | hjpos
  · simp [hj0]
  · have hprev_not : ¬connCriticalityExit εc μ R₀ rShrink qSeq (jStar - 1) :=
      Nat.find_min hex (Nat.sub_lt hjpos Nat.zero_lt_one)
    rw [connCriticalityExit_def, not_le] at hprev_not
    have hprev_lt : ‖(qSeq (jStar - 1)).g‖ < μ⁻¹ * connCritRadius R₀ rShrink (jStar - 1) :=
      lt_of_lt_of_le hprev_not (min_le_right _ _)
    have hprev_r_le : connCritRadius R₀ rShrink (jStar - 1) ≤ R₀ :=
      connCritRadius_le_init hR₀.le hr_pos.le hr_lt.le (jStar - 1)
    have hprev_grad : ‖gradient f xc‖ - κeg * R₀ ≤ ‖(qSeq (jStar - 1)).g‖ := by
      have h1 := hg_grad_lower (jStar - 1)
      have h2 : κeg * connCritRadius R₀ rShrink (jStar - 1) ≤ κeg * R₀ :=
        mul_le_mul_of_nonneg_left hprev_r_le hκeg
      linarith
    have hmul_mu : μ * (‖gradient f xc‖ - κeg * R₀) ≤ connCritRadius R₀ rShrink (jStar - 1) := by
      have hlt : ‖gradient f xc‖ - κeg * R₀ < μ⁻¹ * connCritRadius R₀ rShrink (jStar - 1) :=
        lt_of_le_of_lt hprev_grad hprev_lt
      rw [inv_mul_eq_div, lt_div_iff₀ hμ, mul_comm] at hlt
      exact hlt.le
    have hsucc : jStar - 1 + 1 = jStar := Nat.sub_add_cancel hjpos
    calc min R₀ (rShrink * μ * (‖gradient f xc‖ - κeg * R₀))
        ≤ rShrink * μ * (‖gradient f xc‖ - κeg * R₀) := min_le_right _ _
      _ = rShrink * (μ * (‖gradient f xc‖ - κeg * R₀)) := by ring
      _ ≤ rShrink * connCritRadius R₀ rShrink (jStar - 1) :=
          mul_le_mul_of_nonneg_left hmul_mu hr_pos.le
      _ = connCritRadius R₀ rShrink (jStar - 1 + 1) :=
          (connCritRadius_succ R₀ rShrink (jStar - 1)).symm
      _ = connCritRadius R₀ rShrink jStar := by rw [hsucc]

/-! ### CLUSTER-Conn Outer Iteration Sequence and Forced Acceptance -/

/-- Outer iteration predicate for the CLUSTER-Conn algorithm on `EuclideanSpace ℝ (Fin n)`:
at each iteration `k`, `(Rcrit k, qCrit k)` satisfies Conn's criticality exit condition,
`clusterConnStep` computes the trial step `step_k` and final model `step_k.qFinal`, and
`(x (k + 1), R (k + 1))` follows the standard trust-region acceptance (`ared ≥ η₁ * pred`) and
radius contraction/expansion rules (`γ₁ < 1 ≤ γ₂`). -/
def IsClusterConnIterSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R Rcrit : ℕ → ℝ)
    (m : ℕ → ℕ) (X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n))
    (xPot : ℕ → EuclideanSpace ℝ (Fin n)) (qCrit : ℕ → CenteredQuadPoly n) : Prop :=
  ∀ k : ℕ,
    (qCrit k).xc = x k ∧
    0 < R k ∧
    0 < Rcrit k ∧
    Rcrit k ≤ R k ∧
    min (R k) (rShrink * μ * (‖gradient f (x k)‖ - κeg * R k)) ≤ Rcrit k ∧
    (∀ j, X k j ∈ Metric.closedBall (x k) (Rcrit k)) ∧
    (∀ j, (qCrit k).eval (X k j) = f (X k j)) ∧
    ‖hessCLM (qCrit k).H‖ ≤ M_H ∧
    IsFullyLinearOnBall f (qCrit k) (Rcrit k) κef κeg ∧
    min εc (μ⁻¹ * Rcrit k) ≤ ‖(qCrit k).g‖ ∧
    xPot k ∈ Metric.closedBall (x k) (Rcrit k) ∧
    let step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    let pred := step.qFinal.eval (x k) - step.qFinal.eval step.xNew
    let ared := f (x k) - f step.xNew
    if 0 < pred ∧ η₁ * pred ≤ ared then
      x (k + 1) = step.xNew ∧ Rcrit k ≤ R (k + 1) ∧ R (k + 1) ≤ γ₂ * Rcrit k
    else
      x (k + 1) = x k ∧ 0 < R (k + 1) ∧ R (k + 1) ≤ γ₁ * Rcrit k

lemma isClusterConnIterSeq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R Rcrit : ℕ → ℝ)
    (m : ℕ → ℕ) (X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n))
    (xPot : ℕ → EuclideanSpace ℝ (Fin n)) (qCrit : ℕ → CenteredQuadPoly n) :
    IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit =
      ∀ k : ℕ,
        (qCrit k).xc = x k ∧
        0 < R k ∧
        0 < Rcrit k ∧
        Rcrit k ≤ R k ∧
        min (R k) (rShrink * μ * (‖gradient f (x k)‖ - κeg * R k)) ≤ Rcrit k ∧
        (∀ j, X k j ∈ Metric.closedBall (x k) (Rcrit k)) ∧
        (∀ j, (qCrit k).eval (X k j) = f (X k j)) ∧
        ‖hessCLM (qCrit k).H‖ ≤ M_H ∧
        IsFullyLinearOnBall f (qCrit k) (Rcrit k) κef κeg ∧
        min εc (μ⁻¹ * Rcrit k) ≤ ‖(qCrit k).g‖ ∧
        xPot k ∈ Metric.closedBall (x k) (Rcrit k) ∧
        let step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
          κ₁ κ₂ τ M_H εc μ a κ₃
        let pred := step.qFinal.eval (x k) - step.qFinal.eval step.xNew
        let ared := f (x k) - f step.xNew
        if 0 < pred ∧ η₁ * pred ≤ ared then
          x (k + 1) = step.xNew ∧ Rcrit k ≤ R (k + 1) ∧ R (k + 1) ≤ γ₂ * Rcrit k
        else
          x (k + 1) = x k ∧ 0 < R (k + 1) ∧ R (k + 1) ≤ γ₁ * Rcrit k := rfl

namespace IsClusterConnIterSeq

/-- Single-step objective monotonicity `f (x (k + 1)) ≤ f (x k)` for `0 ≤ η₁`. -/
theorem f_succ_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hη₁ : 0 ≤ η₁) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  classical
  have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
    x R Rcrit m X xPot qCrit).mp hseq k
  rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, hupd⟩
  dsimp only at hupd
  split_ifs at hupd with hacc
  · rw [hupd.1]
    have hnonneg : 0 ≤ f (x k) - f (clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k)
        (qCrit k) κ₁ κ₂ τ M_H εc μ a κ₃).xNew :=
      (mul_nonneg hη₁ hacc.1.le).trans hacc.2
    linarith
  · rw [hupd.1]

/-- Global monotone descent `Antitone (fun k ↦ f (x k))` along CLUSTER-Conn iterates. -/
theorem antitone_f {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hη₁ : 0 ≤ η₁) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ f_succ_le hseq hη₁ k

/-- Next pre-criticality radius is uniformly bounded by `γ₂ * Rcrit k` in both accepted and
rejected iterations whenever `γ₁ ≤ γ₂`. -/
lemma radius_succ_le_gamma2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hγ : γ₁ ≤ γ₂) (k : ℕ) :
    R (k + 1) ≤ γ₂ * Rcrit k := by
  classical
  have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
    x R Rcrit m X xPot qCrit).mp hseq k
  rcases hk with ⟨_, _, hRcrit_pos, _, _, _, _, _, _, _, _, hupd⟩
  dsimp only at hupd
  split_ifs at hupd
  · exact hupd.2.2
  · exact hupd.2.2.trans (mul_le_mul_of_nonneg_right hγ hRcrit_pos.le)

private lemma step_xc_and_fullyLinear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    {L : ℝ≥0} (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (k : ℕ) :
    let step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    step.qFinal.xc = x k ∧ IsFullyLinearOnBall f step.qFinal (Rcrit k) κef κeg := by
  have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
    x R Rcrit m X xPot qCrit).mp hseq k
  rcases hk with ⟨hxc, _, hRcrit_pos, _, _, hX_ball, hX_interp, hH_le, hfl, _, _, _⟩
  refine ⟨(clusterConnStep_xc f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
    κ₁ κ₂ τ M_H εc μ a κ₃).trans hxc, ?_⟩
  exact (clusterConnStep_isFullyLinearOnBall P (xPot k) (x k) κ₁ κ₂ εc μ a κ₃
    hRcrit_pos hτ hf_diff hf_lip (by simpa only [hxc] using hX_ball) hkef hkeg
    hX_interp hH_le hfl).1

/-- **Forced step acceptance lemma**: when `Rcrit k` is sufficiently small relative to
`‖step_k.qFinal.g‖`, full linearity and Cauchy sufficient decrease force `ared_k ≥ η₁ * pred_k`
with `pred_k > 0`, so iteration `k` is accepted and `Rcrit k ≤ R (k + 1)`. -/
theorem accepted_of_rcrit_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    {L : ℝ≥0} (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hM_one : 1 ≤ M_H) (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1)
    (hη₁_lt : η₁ < 1)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    {k : ℕ} {gLower : ℝ} (hg_pos : 0 < gLower)
    (hg_le : gLower ≤ ‖(clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.g‖)
    (hR_M : Rcrit k ≤ gLower / M_H)
    (hR_ef : 2 * κef * Rcrit k ≤ (1 - η₁) * (κ₃ / 2) * gLower) :
    let step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    0 < step.qFinal.eval (x k) - step.qFinal.eval step.xNew ∧
      η₁ * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) ≤ f (x k) - f step.xNew ∧
      x (k + 1) = step.xNew ∧
      Rcrit k ≤ R (k + 1) := by
  classical
  have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
    x R Rcrit m X xPot qCrit).mp hseq k
  rcases hk with ⟨hxc, _, hRcrit_pos, _, _, _, _, hH_le, _, _, hxPot_ball, hupd⟩
  dsimp only
  set step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
    κ₁ κ₂ τ M_H εc μ a κ₃
  obtain ⟨hstep_xc, hfl_final⟩ := step_xc_and_fullyLinear hseq hτ hf_diff hf_lip hkef hkeg k
  have hsuff := (clusterConnStep_sufficient_decrease f P hRcrit_pos.le (xPot k) (x k)
    (X k) κ₁ κ₂ τ M_H εc μ a κ₃ hκ₃_pos hκ₃_le hM_one hH_le).2
  have hM_pos : 0 < M_H := zero_lt_one.trans_le hM_one
  have hR_step : Rcrit k ≤ ‖step.qFinal.g‖ / M_H :=
    hR_M.trans (div_le_div_of_nonneg_right hg_le hM_pos.le)
  have hmin_eq : min (‖step.qFinal.g‖ / M_H) (Rcrit k) = Rcrit k := min_eq_right hR_step
  have hpred_lower : (κ₃ / 2) * gLower * Rcrit k ≤
      step.qFinal.eval (x k) - step.qFinal.eval step.xNew := by
    have h1 : (κ₃ / 2) * gLower * Rcrit k ≤ (κ₃ / 2) * ‖step.qFinal.g‖ * Rcrit k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le (by positivity)) hRcrit_pos.le
    rw [← hstep_xc]
    calc (κ₃ / 2) * gLower * Rcrit k
        ≤ (κ₃ / 2) * ‖step.qFinal.g‖ * Rcrit k := h1
      _ = (κ₃ / 2) * ‖step.qFinal.g‖ * min (‖step.qFinal.g‖ / M_H) (Rcrit k) := by rw [hmin_eq]
      _ ≤ step.qFinal.eval step.qFinal.xc - step.qFinal.eval step.xNew := hsuff
  have hpred_pos : 0 < step.qFinal.eval (x k) - step.qFinal.eval step.xNew :=
    lt_of_lt_of_le (by positivity) hpred_lower
  have hfl_cb := isFullyLinearOnBall_iff_closedBall.mp hfl_final
  have herr_xc : |f (x k) - step.qFinal.eval (x k)| ≤ κef * Rcrit k ^ 2 := by
    have hmem0 : x k ∈ Metric.closedBall step.qFinal.xc (Rcrit k) := by
      rw [hstep_xc]; exact Metric.mem_closedBall_self hRcrit_pos.le
    exact (hfl_cb (x k) hmem0).2
  have herr_new : |f step.xNew - step.qFinal.eval step.xNew| ≤ κef * Rcrit k ^ 2 := by
    have hb := clusterConnStep_xNew_mem_closedBall f P hRcrit_pos.le (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃ hxc.symm (by simpa only [hxc] using hxPot_ball)
    rw [hxc] at hb
    have hmem1 : step.xNew ∈ Metric.closedBall step.qFinal.xc (Rcrit k) := by
      rwa [hstep_xc]
    exact (hfl_cb step.xNew hmem1).2
  have herr_diff :
      |(f (x k) - f step.xNew) - (step.qFinal.eval (x k) - step.qFinal.eval step.xNew)| ≤
        2 * κef * Rcrit k ^ 2 := by
    have heq : (f (x k) - f step.xNew) - (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) =
        (f (x k) - step.qFinal.eval (x k)) - (f step.xNew - step.qFinal.eval step.xNew) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  have h1m_eta : 0 ≤ 1 - η₁ := sub_nonneg.mpr hη₁_lt.le
  have herr_pred : 2 * κef * Rcrit k ^ 2 ≤
      (1 - η₁) * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) := by
    calc 2 * κef * Rcrit k ^ 2
        = (2 * κef * Rcrit k) * Rcrit k := by ring
      _ ≤ ((1 - η₁) * (κ₃ / 2) * gLower) * Rcrit k :=
          mul_le_mul_of_nonneg_right hR_ef hRcrit_pos.le
      _ = (1 - η₁) * ((κ₃ / 2) * gLower * Rcrit k) := by ring
      _ ≤ (1 - η₁) * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) :=
          mul_le_mul_of_nonneg_left hpred_lower h1m_eta
  have hared_ge : η₁ * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) ≤
      f (x k) - f step.xNew := by
    have hlow := (abs_le.mp herr_diff).1
    linarith
  dsimp only at hupd
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpred_pos, hared_ge⟩ h] at hupd
  exact ⟨hpred_pos, hared_ge, hupd.1, hupd.2.1⟩

/-! ### Convergence of Trust-Region Radii to Zero -/

private lemma geometric_eventually_lt {R₀ γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hε : 0 < ε) :
    ∃ J : ℕ, R₀ * γ ^ J < ε := by
  have htend : Tendsto (fun j ↦ R₀ * γ ^ j) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul R₀
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend) _ hε
  refine ⟨J, ?_⟩
  have hdist := hJ J le_rfl
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self _).trans_lt hdist

/-- **Post-criticality trust-region radius convergence (`Rcrit k → 0`)**: whenever `f` is bounded
below on `EuclideanSpace ℝ (Fin n)`, the post-criticality trust-region radii `Rcrit k` converge
to `0` as `k → ∞`. -/
theorem tendsto_rcrit_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁ : 0 < η₁)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hbdd : BddBelow (Set.range f)) :
    Tendsto Rcrit atTop (nhds 0) := by
  classical
  have hM_pos : 0 < M_H := zero_lt_one.trans_le hM_one
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂_one
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_f hseq hη₁.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hinf : ∀ N : ℕ, ∃ k ≥ N, ε ≤ Rcrit k := by
    intro N
    obtain ⟨k, hkN, hdist⟩ := hnot N
    have hRk_pos : 0 < Rcrit k :=
      ((isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
        x R Rcrit m X xPot qCrit).mp hseq k).2.2.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hRk_pos] at hdist
    exact ⟨k, hkN, hdist⟩
  let acc : ℕ → Prop := fun k ↦
    let step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    let pred := step.qFinal.eval (x k) - step.qFinal.eval step.xNew
    let ared := f (x k) - f step.xNew
    0 < pred ∧ η₁ * pred ≤ ared
  have hacc_inf : ∀ N : ℕ, ∃ k ≥ N, acc k ∧ ε / γ₂ ≤ Rcrit k := by
    intro N
    by_contra hno_acc
    push Not at hno_acc
    have hex_one_acc : ∃ k ≥ N, acc k := by
      by_contra hnone
      push Not at hnone
      have hgeom : ∀ j : ℕ, Rcrit (N + j) ≤ Rcrit N * γ₁ ^ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
            x R Rcrit m X xPot qCrit).mp hseq (N + j)
          rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, hupd⟩
          have hk2 := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
            x R Rcrit m X xPot qCrit).mp hseq (N + j + 1)
          rcases hk2 with ⟨_, _, _, hRcrit_le2, _, _, _, _, _, _, _, _⟩
          have hna : ¬acc (N + j) := fun ha_j ↦ hnone (N + j) (Nat.le_add_right N j) ha_j
          dsimp only [acc] at hna
          dsimp only at hupd
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna] at hupd
          calc Rcrit (N + (j + 1))
              = Rcrit (N + j + 1) := by ring_nf
            _ ≤ R (N + j + 1) := hRcrit_le2
            _ ≤ γ₁ * Rcrit (N + j) := hupd.2.2
            _ ≤ γ₁ * (Rcrit N * γ₁ ^ j) := mul_le_mul_of_nonneg_left ih hγ₁_pos.le
            _ = Rcrit N * γ₁ ^ (j + 1) := by rw [pow_succ]; ring
      obtain ⟨J, hJ⟩ := geometric_eventually_lt (R₀ := Rcrit N) hγ₁_pos.le hγ₁_lt hε
      obtain ⟨k', hk', hRk'⟩ := hinf (N + J)
      have hle1 : Rcrit k' ≤ Rcrit (N + J) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
        have hsub_geom : ∀ t : ℕ, Rcrit (N + J + t) ≤ Rcrit (N + J) * γ₁ ^ t := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            have hk :=
              (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
                x R Rcrit m X xPot qCrit).mp hseq (N + J + t)
            rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, hupd⟩
            have hk2 :=
              (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
                x R Rcrit m X xPot qCrit).mp hseq (N + J + t + 1)
            rcases hk2 with ⟨_, _, _, hRcrit_le2, _, _, _, _, _, _, _, _⟩
            have hna : ¬acc (N + J + t) := fun ha_t ↦ hnone (N + J + t) (by omega) ha_t
            dsimp only [acc] at hna
            dsimp only at hupd
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna] at hupd
            calc Rcrit (N + J + (t + 1))
                = Rcrit (N + J + t + 1) := by ring_nf
              _ ≤ R (N + J + t + 1) := hRcrit_le2
              _ ≤ γ₁ * Rcrit (N + J + t) := hupd.2.2
              _ ≤ γ₁ * (Rcrit (N + J) * γ₁ ^ t) := mul_le_mul_of_nonneg_left iht hγ₁_pos.le
              _ = Rcrit (N + J) * γ₁ ^ (t + 1) := by rw [pow_succ]; ring
        have hpow_le : γ₁ ^ d ≤ 1 := pow_le_one₀ hγ₁_pos.le hγ₁_lt.le
        have hR_nonneg : 0 ≤ Rcrit (N + J) :=
          ((isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
            x R Rcrit m X xPot qCrit).mp hseq (N + J)).2.2.1.le
        exact (hsub_geom d).trans (mul_le_of_le_one_right hR_nonneg hpow_le)
      have hlt_eps : Rcrit k' < ε := (hle1.trans (hgeom J)).trans_lt hJ
      linarith
    obtain ⟨k₀, hk₀N, hacc_k₀⟩ := hex_one_acc
    have hsmall : ∀ d : ℕ, Rcrit (k₀ + d) < ε := by
      intro d
      induction d with
      | zero =>
        rw [add_zero]
        have hlt1 : Rcrit k₀ < ε / γ₂ := hno_acc k₀ hk₀N hacc_k₀
        have hdiv_le : ε / γ₂ ≤ ε := div_le_self hε.le hγ₂_one
        exact hlt1.trans_le hdiv_le
      | succ d ih =>
        have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
          x R Rcrit m X xPot qCrit).mp hseq (k₀ + d)
        rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, hupd⟩
        have hk2 := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
          x R Rcrit m X xPot qCrit).mp hseq (k₀ + d + 1)
        rcases hk2 with ⟨_, _, _, hRcrit_le2, _, _, _, _, _, _, _, _⟩
        by_cases ha_d : acc (k₀ + d)
        · have hlt_div : Rcrit (k₀ + d) < ε / γ₂ := hno_acc (k₀ + d) (by omega) ha_d
          dsimp only [acc] at ha_d
          dsimp only at hupd
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ha_d h] at hupd
          calc Rcrit (k₀ + (d + 1))
              = Rcrit (k₀ + d + 1) := by ring_nf
            _ ≤ R (k₀ + d + 1) := hRcrit_le2
            _ ≤ γ₂ * Rcrit (k₀ + d) := hupd.2.2
            _ < γ₂ * (ε / γ₂) := mul_lt_mul_of_pos_left hlt_div hγ₂_pos
            _ = ε := mul_div_cancel₀ ε hγ₂_pos.ne'
        · dsimp only [acc] at ha_d
          dsimp only at hupd
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_d] at hupd
          have hR_nonneg : 0 ≤ Rcrit (k₀ + d) :=
            ((isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
              x R Rcrit m X xPot qCrit).mp hseq (k₀ + d)).2.2.1.le
          calc Rcrit (k₀ + (d + 1))
              = Rcrit (k₀ + d + 1) := by ring_nf
            _ ≤ R (k₀ + d + 1) := hRcrit_le2
            _ ≤ γ₁ * Rcrit (k₀ + d) := hupd.2.2
            _ ≤ 1 * Rcrit (k₀ + d) := mul_le_mul_of_nonneg_right hγ₁_lt.le hR_nonneg
            _ = Rcrit (k₀ + d) := one_mul _
            _ < ε := ih
    obtain ⟨k', hk', hRk'⟩ := hinf k₀
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
    linarith [hsmall d]
  set δ : ℝ := ε / γ₂
  have hδ_pos : 0 < δ := div_pos hε hγ₂_pos
  set gMin : ℝ := a * min εc (μ⁻¹ * δ)
  have hgMin_pos : 0 < gMin := mul_pos ha (lt_min hεc (mul_pos (inv_pos.mpr hμ) hδ_pos))
  set ΔMin : ℝ := η₁ * ((κ₃ / 2) * gMin * min (gMin / M_H) δ)
  have hΔMin_pos : 0 < ΔMin := by
    have hmin_pos : 0 < min (gMin / M_H) δ := lt_min (div_pos hgMin_pos hM_pos) hδ_pos
    exact mul_pos hη₁ (mul_pos (mul_pos (half_pos hκ₃_pos) hgMin_pos) hmin_pos)
  have hstep_drop : ∀ k : ℕ, acc k → δ ≤ Rcrit k → ΔMin ≤ f (x k) - f (x (k + 1)) := by
    intro k hacc hR_ge
    have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit).mp hseq k
    rcases hk with ⟨hxc, _, hRcrit_pos, _, _, _, _, hH_le, _, hgCrit, _, hupd⟩
    set step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    have hstep_xc : step.qFinal.xc = x k :=
      (clusterConnStep_xc f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
        κ₁ κ₂ τ M_H εc μ a κ₃).trans hxc
    have hmin_nonneg : 0 ≤ min εc (μ⁻¹ * Rcrit k) :=
      le_min hεc.le (mul_nonneg (inv_nonneg.mpr hμ.le) hRcrit_pos.le)
    have hgCrit_a : a * min εc (μ⁻¹ * Rcrit k) ≤ ‖(qCrit k).g‖ :=
      (mul_le_of_le_one_left hmin_nonneg ha_le).trans hgCrit
    have hg_step : gMin ≤ ‖step.qFinal.g‖ := by
      have hg1 := clusterConnStep_norm_g_ge f P (Rcrit k) (xPot k) (x k) (X k)
        κ₁ κ₂ τ M_H εc μ a κ₃ hgCrit_a
      have hg2 : gMin ≤ a * min εc (μ⁻¹ * Rcrit k) := by
        refine mul_le_mul_of_nonneg_left (min_le_min_left εc ?_) ha.le
        exact mul_le_mul_of_nonneg_left hR_ge (inv_nonneg.mpr hμ.le)
      exact hg2.trans hg1
    have hsuff := (clusterConnStep_sufficient_decrease f P hRcrit_pos.le (xPot k) (x k)
      (X k) κ₁ κ₂ τ M_H εc μ a κ₃ hκ₃_pos hκ₃_le hM_one hH_le).2
    rw [hstep_xc] at hsuff
    have hpred_ge : (κ₃ / 2) * gMin * min (gMin / M_H) δ ≤
        step.qFinal.eval (x k) - step.qFinal.eval step.xNew := by
      have hmin_le : min (gMin / M_H) δ ≤ min (‖step.qFinal.g‖ / M_H) (Rcrit k) :=
        min_le_min (div_le_div_of_nonneg_right hg_step hM_pos.le) hR_ge
      calc (κ₃ / 2) * gMin * min (gMin / M_H) δ
          ≤ (κ₃ / 2) * ‖step.qFinal.g‖ * min (‖step.qFinal.g‖ / M_H) (Rcrit k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_step (by positivity)) hmin_le
              (le_min (div_nonneg hgMin_pos.le hM_pos.le) hδ_pos.le) (by positivity)
        _ ≤ step.qFinal.eval (x k) - step.qFinal.eval step.xNew := hsuff
    dsimp only [acc] at hacc
    dsimp only at hupd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hacc h] at hupd
    rw [hupd.1]
    calc ΔMin = η₁ * ((κ₃ / 2) * gMin * min (gMin / M_H) δ) := rfl
      _ ≤ η₁ * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) :=
          mul_le_mul_of_nonneg_left hpred_ge hη₁.le
      _ ≤ f (x k) - f step.xNew := hacc.2
  obtain ⟨fLow, hfLow⟩ := hbdd
  have hfx_low : ∀ k : ℕ, fLow ≤ f (x k) := fun k ↦ hfLow ⟨x k, rfl⟩
  have hmulti_drop : ∀ M : ℕ, ∃ K : ℕ, (M : ℝ) * ΔMin ≤ f (x 0) - f (x K) := by
    intro M
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨k, hkK, hacc_k, hRk⟩ := hacc_inf K
      refine ⟨k + 1, ?_⟩
      have hmono1 : f (x k) ≤ f (x K) := hanti hkK
      have hdrop1 : ΔMin ≤ f (x k) - f (x (k + 1)) := hstep_drop k hacc_k hRk
      push_cast
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((f (x 0) - fLow) / ΔMin)
  obtain ⟨K, hK⟩ := hmulti_drop M
  have hM_mul : f (x 0) - fLow < (M : ℝ) * ΔMin := (div_lt_iff₀ hΔMin_pos).mp hM
  linarith [hfx_low K]

/-- **Pre-criticality trust-region radius convergence (`R k → 0`)**: whenever `f` is bounded
below, `R k → 0` as `k → ∞`. -/
theorem tendsto_radius_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁ : 0 < η₁)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hbdd : BddBelow (Set.range f)) :
    Tendsto R atTop (nhds 0) := by
  have hrcrit := tendsto_rcrit_zero hseq hM_one hεc hμ ha ha_le hκ₃_pos hκ₃_le hη₁
    hγ₁_pos hγ₁_lt hγ₂_one hbdd
  have hshift : Tendsto (fun k ↦ R (k + 1)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hrcrit.const_mul γ₂) ?_ ?_
    · intro k
      exact ((isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
        x R Rcrit m X xPot qCrit).mp hseq (k + 1)).2.1.le
    · intro k
      exact radius_succ_le_gamma2 hseq (hγ₁_lt.le.trans hγ₂_one) k
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-! ### Liminf and Global First-Order Gradient Convergence -/

/-- **Liminf stationarity**: for every `ε > 0` and `N : ℕ`, there exists an iterate `k ≥ N`
with `‖gradient f (x k)‖ < ε`. -/
theorem exists_norm_gradient_lt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    {L : ℝ≥0} (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < 1)
    (hr : 0 < rShrink)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hκef_pos : 0 < κef) (hκeg_pos : 0 < κeg)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (hbdd : BddBelow (Set.range f)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ‖gradient f (x k)‖ < ε := by
  classical
  by_contra hno
  push Not at hno
  have hR_tend := tendsto_radius_zero hseq hM_one hεc hμ ha ha_le hκ₃_pos hκ₃_le hη₁_pos
    hγ₁_pos hγ₁_lt hγ₂_one hbdd
  have hM_pos : 0 < M_H := zero_lt_one.trans_le hM_one
  set gLow : ℝ := ε / 2
  have hgLow_pos : 0 < gLow := half_pos hε
  set rThresh : ℝ := min (min (ε / (2 * κeg)) (rShrink * μ * (ε / 2)))
    (min (gLow / M_H) ((1 - η₁) * (κ₃ / 2) * gLow / (2 * κef)))
  have h1m_eta : 0 < 1 - η₁ := sub_pos.mpr hη₁_lt
  have hrThresh_pos : 0 < rThresh :=
    lt_min
      (lt_min (div_pos hε (by positivity)) (mul_pos (mul_pos hr hμ) (half_pos hε)))
      (lt_min (div_pos hgLow_pos hM_pos) (div_pos (by positivity) (by positivity)))
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hR_tend) _ hrThresh_pos
  let K := max N K₀
  have hRK_pos : 0 < R K :=
    ((isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit).mp hseq K).2.1
  have hR_mono : ∀ d : ℕ, R K ≤ R (K + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk_ge_N : N ≤ K + d := (le_max_left N K₀).trans (Nat.le_add_right K d)
      have hk_ge_K₀ : K₀ ≤ K + d := (le_max_right N K₀).trans (Nat.le_add_right K d)
      have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
        x R Rcrit m X xPot qCrit).mp hseq (K + d)
      rcases hk with ⟨hxc, hRk_pos, hRcrit_pos, hRcrit_le, hRcrit_ge,
        hX_ball, hX_interp, hH_le, hfl, _, _, _⟩
      have hRk_lt_thresh : R (K + d) < rThresh := by
        have hd := hK₀ (K + d) hk_ge_K₀
        rwa [Real.dist_eq, sub_zero, abs_of_pos hRk_pos] at hd
      have hRk_1 : R (K + d) ≤ ε / (2 * κeg) :=
        hRk_lt_thresh.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hRk_2 : R (K + d) ≤ rShrink * μ * (ε / 2) :=
        hRk_lt_thresh.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hRk_3 : R (K + d) ≤ gLow / M_H :=
        hRk_lt_thresh.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hRk_4 : R (K + d) ≤ (1 - η₁) * (κ₃ / 2) * gLow / (2 * κef) :=
        hRk_lt_thresh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hkeg_Rk : κeg * R (K + d) ≤ ε / 2 := by
        rw [le_div_iff₀ (by positivity)] at hRk_1
        linarith
      have hgrad_sub : ε / 2 ≤ ‖gradient f (x (K + d))‖ - κeg * R (K + d) := by
        have hg_ge := hno (K + d) hk_ge_N
        linarith
      have hrcrit_eq : Rcrit (K + d) = R (K + d) := by
        refine le_antisymm hRcrit_le ?_
        have hmul : R (K + d) ≤ rShrink * μ * (‖gradient f (x (K + d))‖ - κeg * R (K + d)) :=
          hRk_2.trans (mul_le_mul_of_nonneg_left hgrad_sub (by positivity))
        exact (le_min le_rfl hmul).trans hRcrit_ge
      set step := clusterConnStep f P (Rcrit (K + d)) (xPot (K + d)) (x (K + d))
        (X (K + d)) (qCrit (K + d)) κ₁ κ₂ τ M_H εc μ a κ₃
      obtain ⟨hstep_xc, hfl_final⟩ :=
        step_xc_and_fullyLinear hseq hτ hf_diff hf_lip hkef hkeg (K + d)
      change step.qFinal.xc = x (K + d) at hstep_xc
      change IsFullyLinearOnBall f step.qFinal (Rcrit (K + d)) κef κeg at hfl_final
      have hdiff_g := norm_gradient_sub_g_le_of_isFullyLinearOnBall hRcrit_pos.le hfl_final
      rw [hstep_xc, hrcrit_eq] at hdiff_g
      have hg_step : gLow ≤ ‖step.qFinal.g‖ := by
        have htri : ‖gradient f (x (K + d))‖ ≤
            ‖step.qFinal.g‖ + ‖gradient f (x (K + d)) - step.qFinal.g‖ := by
          have h1 := norm_add_le (gradient f (x (K + d)) - step.qFinal.g) step.qFinal.g
          rw [sub_add_cancel, add_comm ‖gradient f (x (K + d)) - step.qFinal.g‖] at h1
          exact h1
        dsimp only [gLow]
        linarith
      have h4_mul : 2 * κef * R (K + d) ≤ (1 - η₁) * (κ₃ / 2) * gLow := by
        have hmul := (le_div_iff₀ (show (0 : ℝ) < 2 * κef by positivity)).mp hRk_4
        linarith
      have hacc := accepted_of_rcrit_le hseq hτ hM_one hκ₃_pos hκ₃_le hη₁_lt
        hf_diff hf_lip hkef hkeg hgLow_pos hg_step
        (hrcrit_eq.le.trans hRk_3)
        ((mul_le_mul_of_nonneg_left hrcrit_eq.le (by positivity)).trans h4_mul)
      calc R K ≤ R (K + d) := ih
        _ = Rcrit (K + d) := hrcrit_eq.symm
        _ ≤ R (K + d + 1) := hacc.2.2.2
        _ = R (K + (d + 1)) := by ring_nf
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hR_tend) (R K) hRK_pos
  have hKJ := hJ (K + J) (Nat.le_add_left J K)
  have hRKJ_pos : 0 < R (K + J) := hRK_pos.trans_le (hR_mono J)
  rw [Real.dist_eq, sub_zero, abs_of_pos hRKJ_pos] at hKJ
  linarith [hR_mono J]

/-- **Liminf gradient norm equals zero (`Filter.liminf (fun k ↦ ‖gradient f (x k)‖) atTop = 0`)**:
at least one subsequence of CLUSTER-Conn outer iterates approaches first-order stationarity. -/
theorem liminf_norm_gradient_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    {L : ℝ≥0} (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < 1)
    (hr : 0 < rShrink)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hκef_pos : 0 < κef) (hκeg_pos : 0 < κeg)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (hbdd : BddBelow (Set.range f)) :
    Filter.liminf (fun k ↦ ‖gradient f (x k)‖) atTop = 0 := by
  have hbnd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖gradient f (x k)‖) :=
    Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hle_zero : ∀ b : ℝ, (∀ᶠ k in atTop, b ≤ ‖gradient f (x k)‖) → b ≤ 0 := by
    intro b hb
    by_contra hb_pos
    push Not at hb_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    obtain ⟨k, hkN, hlt⟩ := exists_norm_gradient_lt hseq hτ hM_one hεc hμ ha ha_le hκ₃_pos
      hκ₃_le hη₁_pos hη₁_lt hr hγ₁_pos hγ₁_lt hγ₂_one hκef_pos hκeg_pos hf_diff hf_lip
      hkef hkeg hbdd hb_pos N
    have hbk : b ≤ ‖gradient f (x k)‖ := hN k hkN
    linarith
  refine le_antisymm ?_ ?_
  · exact Filter.liminf_le_of_le hbnd hle_zero
  · exact Filter.le_liminf_of_le ⟨0, hle_zero⟩ (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-! ### Global First-Order Convergence Theorem (`‖gradient f (x k)‖ → 0`) -/

/-- **Global first-order convergence of CLUSTER-Conn (`‖gradient f (x k)‖ → 0`)**: under
boundedness below of `f` and global `L`-Lipschitz continuity of `gradient f`, every outer
CLUSTER-Conn iterate sequence satisfies
`Filter.Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0)`. -/
theorem tendsto_norm_gradient_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    {L : ℝ≥0} (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < 1)
    (hr : 0 < rShrink)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hκef_pos : 0 < κef) (hκeg_pos : 0 < κeg)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) := by
  classical
  have hM_pos : 0 < M_H := zero_lt_one.trans_le hM_one
  have hrcrit_tend := tendsto_rcrit_zero hseq hM_one hεc hμ ha ha_le hκ₃_pos hκ₃_le hη₁_pos
    hγ₁_pos hγ₁_lt hγ₂_one hbdd
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_f hseq hη₁_pos.le
  rw [Metric.tendsto_atTop]
  intro ε₂ hε₂
  set ε : ℝ := ε₂ / 2
  have hε : 0 < ε := half_pos hε₂
  have h2ε : 2 * ε = ε₂ := by dsimp only [ε]; ring
  by_contra hnot
  push Not at hnot
  have hinf_ge : ∀ N : ℕ, ∃ k ≥ N, 2 * ε ≤ ‖gradient f (x k)‖ := by
    intro N
    obtain ⟨k, hkN, hdist⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨k, hkN, by linarith⟩
  have hinf_lt : ∀ N : ℕ, ∃ k ≥ N, ‖gradient f (x k)‖ < ε := fun N ↦
    exists_norm_gradient_lt hseq hτ hM_one hεc hμ ha ha_le hκ₃_pos hκ₃_le hη₁_pos hη₁_lt
      hr hγ₁_pos hγ₁_lt hγ₂_one hκef_pos hκeg_pos hf_diff hf_lip hkef hkeg hbdd hε N
  set rSmall : ℝ := min (ε / (2 * κeg)) ((ε / 2) / M_H)
  have hrSmall_pos : 0 < rSmall :=
    lt_min (div_pos hε (by positivity)) (div_pos (half_pos hε) hM_pos)
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hrcrit_tend) _ hrSmall_pos
  set cStep : ℝ := η₁ * (κ₃ / 2) * (ε / 2)
  have hcStep_pos : 0 < cStep := by positivity
  have hstep_len : ∀ k ≥ K₀, ε ≤ ‖gradient f (x k)‖ →
      cStep * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := by
    intro k hkK₀ hgk
    have hk := (isClusterConnIterSeq_def f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit).mp hseq k
    rcases hk with ⟨hxc, _, hRcrit_pos, _, _, _, _, hH_le, _, _, hxPot_ball, hupd⟩
    have hRk_lt : Rcrit k < rSmall := by
      have hd := hK₀ k hkK₀
      rwa [Real.dist_eq, sub_zero, abs_of_pos hRcrit_pos] at hd
    set step := clusterConnStep f P (Rcrit k) (xPot k) (x k) (X k) (qCrit k)
      κ₁ κ₂ τ M_H εc μ a κ₃
    obtain ⟨hstep_xc, hfl_final⟩ :=
      step_xc_and_fullyLinear hseq hτ hf_diff hf_lip hkef hkeg k
    have hdiff_g := norm_gradient_sub_g_le_of_isFullyLinearOnBall hRcrit_pos.le hfl_final
    rw [hstep_xc] at hdiff_g
    have hkeg_le : κeg * Rcrit k ≤ ε / 2 := by
      have h1 : Rcrit k ≤ ε / (2 * κeg) := hRk_lt.le.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hg_step : ε / 2 ≤ ‖step.qFinal.g‖ := by
      have htri : ‖gradient f (x k)‖ ≤
          ‖step.qFinal.g‖ + ‖gradient f (x k) - step.qFinal.g‖ := by
        have h1 := norm_add_le (gradient f (x k) - step.qFinal.g) step.qFinal.g
        rw [sub_add_cancel, add_comm] at h1
        exact h1
      linarith
    have hR_M : Rcrit k ≤ ‖step.qFinal.g‖ / M_H := by
      have h1 : Rcrit k ≤ (ε / 2) / M_H := hRk_lt.le.trans (min_le_right _ _)
      exact h1.trans (div_le_div_of_nonneg_right hg_step hM_pos.le)
    have hsuff := (clusterConnStep_sufficient_decrease f P hRcrit_pos.le (xPot k) (x k)
      (X k) κ₁ κ₂ τ M_H εc μ a κ₃ hκ₃_pos hκ₃_le hM_one hH_le).2
    rw [hstep_xc] at hsuff
    have hpred_ge : (κ₃ / 2) * (ε / 2) * Rcrit k ≤
        step.qFinal.eval (x k) - step.qFinal.eval step.xNew := by
      calc (κ₃ / 2) * (ε / 2) * Rcrit k
          ≤ (κ₃ / 2) * ‖step.qFinal.g‖ * Rcrit k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_step (by positivity))
              hRcrit_pos.le
        _ = (κ₃ / 2) * ‖step.qFinal.g‖ * min (‖step.qFinal.g‖ / M_H) (Rcrit k) := by
            rw [min_eq_right hR_M]
        _ ≤ step.qFinal.eval (x k) - step.qFinal.eval step.xNew := hsuff
    dsimp only at hupd
    split_ifs at hupd with hacc
    · rw [hupd.1]
      have hxNew_ball : step.xNew ∈ Metric.closedBall (x k) (Rcrit k) := by
        have hb := clusterConnStep_xNew_mem_closedBall f P hRcrit_pos.le (X k) (qCrit k)
          κ₁ κ₂ τ M_H εc μ a κ₃ hxc.symm (by simpa only [hxc] using hxPot_ball)
        simpa only [hxc] using hb
      have hnorm_le : ‖step.xNew - x k‖ ≤ Rcrit k := mem_closedBall_iff_norm.mp hxNew_ball
      calc cStep * ‖step.xNew - x k‖
          ≤ cStep * Rcrit k := mul_le_mul_of_nonneg_left hnorm_le hcStep_pos.le
        _ = η₁ * ((κ₃ / 2) * (ε / 2) * Rcrit k) := by dsimp only [cStep]; ring
        _ ≤ η₁ * (step.qFinal.eval (x k) - step.qFinal.eval step.xNew) :=
            mul_le_mul_of_nonneg_left hpred_ge hη₁_pos.le
        _ ≤ f (x k) - f step.xNew := hacc.2
    · rw [hupd.1, sub_self, norm_zero, mul_zero, sub_self]
  have hblock : ∀ N ≥ K₀, ∃ m l : ℕ, N ≤ m ∧ m < l ∧
      cStep * ε ≤ (L : ℝ) * (f (x m) - f (x l)) := by
    intro N hNK₀
    obtain ⟨m, hmN, hgm⟩ := hinf_ge N
    have hex_drop : ∃ l > m, ‖gradient f (x l)‖ < ε := by
      obtain ⟨l, hlm, hgl⟩ := hinf_lt (m + 1)
      exact ⟨l, by omega, hgl⟩
    let l := Nat.find hex_drop
    have hl_spec : l > m ∧ ‖gradient f (x l)‖ < ε := Nat.find_spec hex_drop
    have hml : m < l := hl_spec.1
    have hgl : ‖gradient f (x l)‖ < ε := hl_spec.2
    have hge_mid : ∀ k, m ≤ k → k < l → ε ≤ ‖gradient f (x k)‖ := by
      intro k hmk hkl
      rcases eq_or_lt_of_le hmk with rfl | hmk_lt
      · linarith
      · by_contra hlt_k
        push Not at hlt_k
        exact Nat.find_min hex_drop hkl ⟨hmk_lt, hlt_k⟩
    have hdist_sum : ‖x l - x m‖ ≤ ∑ k ∈ Finset.Ico m l, ‖x (k + 1) - x k‖ := by
      have htel : x l - x m = ∑ k ∈ Finset.Ico m l, (x (k + 1) - x k) := by
        simpa using (Finset.sum_Ico_sub (fun k ↦ x k) hml.le).symm
      rw [htel]
      exact norm_sum_le _ _
    have hgrad_lip : ε ≤ (L : ℝ) * ‖x l - x m‖ := by
      have hsub_norm : ‖gradient f (x m)‖ - ‖gradient f (x l)‖ ≤
          ‖gradient f (x m) - gradient f (x l)‖ := norm_sub_norm_le _ _
      have hlip_m : ‖gradient f (x m) - gradient f (x l)‖ ≤ (L : ℝ) * ‖x m - x l‖ := by
        simpa [dist_eq_norm] using hf_lip.dist_le_mul (x m) (x l)
      rw [norm_sub_rev (x m) (x l)] at hlip_m
      linarith
    have hf_sum : cStep * (∑ k ∈ Finset.Ico m l, ‖x (k + 1) - x k‖) ≤ f (x m) - f (x l) := by
      rw [Finset.mul_sum]
      have hsum_le : ∑ k ∈ Finset.Ico m l, cStep * ‖x (k + 1) - x k‖ ≤
          ∑ k ∈ Finset.Ico m l, (f (x k) - f (x (k + 1))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rcases Finset.mem_Ico.mp hk with ⟨hmk, hkl⟩
        exact hstep_len k ((hNK₀.trans hmN).trans hmk) (hge_mid k hmk hkl)
      have htel_f : ∑ k ∈ Finset.Ico m l, (f (x k) - f (x (k + 1))) = f (x m) - f (x l) := by
        have h1 := Finset.sum_Ico_sub (fun k ↦ f (x k)) hml.le
        have hneg : ∑ k ∈ Finset.Ico m l, (f (x k) - f (x (k + 1))) =
            -(∑ k ∈ Finset.Ico m l, (f (x (k + 1)) - f (x k))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hneg, h1]; ring
      exact hsum_le.trans_eq htel_f
    refine ⟨m, l, hmN, hml, ?_⟩
    calc cStep * ε
        ≤ cStep * ((L : ℝ) * ‖x l - x m‖) := mul_le_mul_of_nonneg_left hgrad_lip hcStep_pos.le
      _ = (L : ℝ) * (cStep * ‖x l - x m‖) := by ring
      _ ≤ (L : ℝ) * (cStep * ∑ k ∈ Finset.Ico m l, ‖x (k + 1) - x k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist_sum hcStep_pos.le) L.coe_nonneg
      _ ≤ (L : ℝ) * (f (x m) - f (x l)) := mul_le_mul_of_nonneg_left hf_sum L.coe_nonneg
  have hL_pos : 0 < (L : ℝ) := by
    obtain ⟨m, l, _, _, hml_ineq⟩ := hblock K₀ le_rfl
    by_contra hL0
    have hLeq : (L : ℝ) = 0 := le_antisymm (not_lt.mp hL0) L.coe_nonneg
    rw [hLeq, zero_mul] at hml_ineq
    linarith [mul_pos hcStep_pos hε]
  set δBlock : ℝ := (cStep * ε) / (L : ℝ)
  have hδBlock_pos : 0 < δBlock := div_pos (mul_pos hcStep_pos hε) hL_pos
  have hmulti_block : ∀ M : ℕ, ∃ K ≥ K₀, (M : ℝ) * δBlock ≤ f (x K₀) - f (x K) := by
    intro M
    induction M with
    | zero => exact ⟨K₀, le_rfl, by simp⟩
    | succ M ih =>
      obtain ⟨K, hKK₀, hK⟩ := ih
      obtain ⟨m, l, hmK, hml, hblock_ml⟩ := hblock K hKK₀
      have hdrop_ml : δBlock ≤ f (x m) - f (x l) := (div_le_iff₀ hL_pos).mpr (by linarith)
      have hmono1 : f (x m) ≤ f (x K) := hanti hmK
      refine ⟨l, hKK₀.trans (hmK.trans hml.le), ?_⟩
      push_cast
      linarith
  obtain ⟨fLow, hfLow⟩ := hbdd
  have hfx_low : ∀ k : ℕ, fLow ≤ f (x k) := fun k ↦ hfLow ⟨x k, rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((f (x K₀) - fLow) / δBlock)
  obtain ⟨K, _, hK⟩ := hmulti_block M
  have hM_mul : f (x K₀) - fLow < (M : ℝ) * δBlock := (div_lt_iff₀ hδBlock_pos).mp hM
  linarith [hfx_low K]

/-- **Twice-differentiable bounded-Hessian global convergence specialization**: under the paper's
standing smoothness assumption (`ContDiff ℝ 2 f` with uniformly bounded Hessian operator norm
`‖Optimization.gradHessian f y‖ ≤ M_gradH`), every CLUSTER-Conn iterate sequence converges to
first-order stationarity `‖gradient f (x k)‖ → 0`. -/
theorem tendsto_norm_gradient_zero_of_contDiff_two {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg M_gradH : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R Rcrit : ℕ → ℝ}
    {m : ℕ → ℕ} {X : ∀ k, Fin (m k) → EuclideanSpace ℝ (Fin n)}
    {xPot : ℕ → EuclideanSpace ℝ (Fin n)} {qCrit : ℕ → CenteredQuadPoly n}
    (hseq : IsClusterConnIterSeq f P κ₁ κ₂ τ M_H εc μ a κ₃ η₁ rShrink γ₁ γ₂ κef κeg
      x R Rcrit m X xPot qCrit)
    (hτ : 0 < τ) (hM_one : 1 ≤ M_H) (hεc : 0 < εc) (hμ : 0 < μ) (ha : 0 < a) (ha_le : a ≤ 1)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hη₁_pos : 0 < η₁) (hη₁_lt : η₁ < 1)
    (hr : 0 < rShrink)
    (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) (hγ₂_one : 1 ≤ γ₂)
    (hκef_pos : 0 < κef) (hκeg_pos : 0 < κeg)
    (hf_c2 : ContDiff ℝ 2 f) (hM_gradH : 0 ≤ M_gradH)
    (hhess_bd : ∀ y : EuclideanSpace ℝ (Fin n), ‖Optimization.gradHessian f y‖ ≤ M_gradH)
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * (M_gradH + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * (M_gradH + M_H) ≤ κeg)
    (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ ‖gradient f (x k)‖) atTop (nhds 0) := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by decide)
  have hf_lip := (lipschitzWith_gradient_of_contDiff_two hf_c2 hhess_bd).2
  have hkef' : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ *
      ((Real.toNNReal M_gradH : ℝ) + M_H) ≤ κef := by
    rwa [Real.coe_toNNReal M_gradH hM_gradH]
  have hkeg' : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ *
      ((Real.toNNReal M_gradH : ℝ) + M_H) ≤ κeg := by
    rwa [Real.coe_toNNReal M_gradH hM_gradH]
  exact tendsto_norm_gradient_zero hseq hτ hM_one hεc hμ ha ha_le hκ₃_pos hκ₃_le
    hη₁_pos hη₁_lt hr hγ₁_pos hγ₁_lt hγ₂_one hκef_pos hκeg_pos hf_diff hf_lip hkef' hkeg' hbdd

end IsClusterConnIterSeq

end Papers.arxiv_2606_20498
