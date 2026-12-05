module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.SmallGain
public import Papers.arxiv_2610_00657.Examples

/-!
# Application: Fixed-Time Feedback Optimization in Discrete-Time

This module formalizes the fixed-time feedback-optimization interconnection for unconstrained
strongly convex smooth optimization in $\mathbb{R}^n$, proving fixed-time input-to-state stability
(FxT-ISS) of both the interconnected error dynamics (via the fixed-time small-gain theorem) and the
original plant-optimizer closed loop relative to the optimal equilibrium $\{(y^\star, y^\star)\}$.

## Main declarations

- `foGain`, `foGain_iterate_five`, `monotoneEnvelope_sub_foGain`, `foGain_memFxTExtinction_five`:
  the saturated dead-zone scalar gain $g(s) = 3 [s - 1]_+ / (1 + [s - 1]_+)$, its exact five-step
  extinction $g^5 \equiv 0$, monotone envelope $h_\psi = g$, and membership
  $\psi(s) = s - g(s) \in \mathcal{E}_{\mathrm{FxT}}^5$.
- `foNominalRef`, `foController`, `foLoopMap`, `foPlantErrMap`, `foOptErrMap`, `foErrorCoord`,
  `foDistMap`: the nominal optimizer reference, plant controller, closed-loop plant-optimizer map,
  interconnected plant/optimizer error maps, error coordinate transformation, and disturbance map.
- `foErrorCoord_foLoopMap`, `foErrorCoord_discreteTraj`: exact one-step and trajectory-level
  conjugacy between the feedback-optimization loop and the interconnected error dynamics.
- `foPlantErrMap_diss`, `foOptErrMap_diss`, `foErrorDynamics_isFxTISS`: subsystem dissipation
  inequalities and FxT-ISS of the interconnected error dynamics relative to $\{0\}$.
- `foErrorCoord_eq_zero_iff`, `foErrorCoord_norm_bounds`, `norm_foDistMap_le`, `foLoop_isFxTISS`,
  `foLoop_gradInv_isFxTISS`, `existsUnique_minimizer_and_foLoop_gradInv_isFxTISS`: explicit
  bi-Lipschitz equivalence between error and equilibrium coordinates, disturbance norm bound, and
  FxT-ISS of the closed-loop feedback-optimization system relative to $\{(y^\star, y^\star)\}$.
- `feedbackOptimization_quadratic_witness`: concrete 2D quadratic non-vacuity witness confirming
  joint satisfiability of all hypotheses.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section IV.B.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_00657

/-! ## Saturated Dead-Zone Scalar Gain Function -/

/-- Saturated dead-zone gain $g(s) = 3 \frac{[s - 1]_+}{1 + [s - 1]_+}$. -/
noncomputable def foGain (s : ℝ) : ℝ :=
  3 * (max (s - 1) 0 / (1 + max (s - 1) 0))

theorem foGain_def (s : ℝ) :
    foGain s = 3 * (max (s - 1) 0 / (1 + max (s - 1) 0)) := by rfl

@[simp]
theorem foGain_apply (s : ℝ) :
    foGain s = 3 * (max (s - 1) 0 / (1 + max (s - 1) 0)) := by rfl

/-- The feedback-optimization gain is nonnegative everywhere. -/
theorem foGain_nonneg (s : ℝ) : 0 ≤ foGain s := by
  rw [foGain_apply]
  have hu : 0 ≤ max (s - 1) 0 := le_max_right _ _
  positivity

/-- The feedback-optimization gain vanishes on $(-\infty, 1]$. -/
theorem foGain_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : foGain s = 0 := by
  rw [foGain_apply, max_eq_right (sub_nonpos.mpr hs)]
  norm_num

/-- The feedback-optimization gain vanishes at $0$. -/
theorem foGain_zero : foGain 0 = 0 :=
  foGain_eq_zero_of_le_one zero_le_one

/-- Global continuity of the feedback-optimization gain. -/
theorem foGain_continuous : Continuous foGain := by
  have hu : Continuous (fun s : ℝ ↦ max (s - 1) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hden : ∀ s : ℝ, 1 + max (s - 1) 0 ≠ 0 := fun s ↦ by
    have h0 : 0 ≤ max (s - 1) 0 := le_max_right _ _
    linarith
  exact continuous_const.mul (hu.div (continuous_const.add hu) hden)

/-- Continuity of the feedback-optimization gain on $[0, \infty)$. -/
theorem foGain_continuousOn : ContinuousOn foGain (Ici 0) :=
  foGain_continuous.continuousOn

/-- Global monotonicity of the feedback-optimization gain. -/
theorem foGain_monotone : Monotone foGain := by
  intro s₁ s₂ hle
  rw [foGain_apply, foGain_apply]
  set u₁ : ℝ := max (s₁ - 1) 0
  set u₂ : ℝ := max (s₂ - 1) 0
  have hu₁ : 0 ≤ u₁ := le_max_right _ _
  have hu₂ : 0 ≤ u₂ := le_max_right _ _
  have hu_le : u₁ ≤ u₂ := max_le_max_right 0 (by linarith)
  have hdiv : u₁ / (1 + u₁) ≤ u₂ / (1 + u₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

/-- Monotonicity of the feedback-optimization gain on $[0, \infty)$. -/
theorem foGain_monotoneOn : MonotoneOn foGain (Ici 0) :=
  foGain_monotone.monotoneOn (Ici 0)

/-- Commutation of the feedback-optimization gain with pairwise maximum. -/
theorem foGain_max (a b : ℝ) : foGain (max a b) = max (foGain a) (foGain b) :=
  foGain_monotone.map_max

/-- Strict global upper bound $g(s) < 3$. -/
theorem foGain_lt_three (s : ℝ) : foGain s < 3 := by
  rw [foGain_apply]
  set u : ℝ := max (s - 1) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hfrac : u / (1 + u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Global upper bound $g(s) \le 3$. -/
theorem foGain_le_three (s : ℝ) : foGain s ≤ 3 :=
  (foGain_lt_three s).le

/-- Strict contraction $g(s) < s$ for all $s > 0$. -/
theorem foGain_lt_self {s : ℝ} (hs : 0 < s) : foGain s < s := by
  by_cases hs1 : s ≤ 1
  · rwa [foGain_eq_zero_of_le_one hs1]
  · push Not at hs1
    set u : ℝ := s - 1
    have hu : 0 < u := sub_pos.mpr hs1
    have hmax : max (s - 1) 0 = u := max_eq_left hu.le
    rw [foGain_apply, hmax]
    have h1u : 0 < 1 + u := by linarith
    have hs_eq : s = 1 + u := by ring
    rw [hs_eq]
    have hdiv : u / (1 + u) < (1 + u) / 3 := by
      rw [div_lt_div_iff₀ h1u (by norm_num : (0 : ℝ) < 3)]
      nlinarith [sq_nonneg (u - 1 / 2)]
    linarith

private lemma foGain_three : foGain 3 = 2 := by
  rw [foGain_apply]
  norm_num

private lemma foGain_two : foGain 2 = 3 / 2 := by
  rw [foGain_apply]
  norm_num

private lemma foGain_three_halves : foGain (3 / 2) = 1 := by
  rw [foGain_apply]
  norm_num

/-- Exact five-step extinction $g^5(s) = 0$ for all $s \in \mathbb{R}$. -/
theorem foGain_iterate_five (s : ℝ) : foGain^[5] s = 0 := by
  have h1 : foGain s ≤ 3 := foGain_le_three s
  have h2 : foGain (foGain s) ≤ 2 := by
    calc foGain (foGain s) ≤ foGain 3 := foGain_monotone h1
      _ = 2 := foGain_three
  have h3 : foGain (foGain (foGain s)) ≤ 3 / 2 := by
    calc foGain (foGain (foGain s)) ≤ foGain 2 := foGain_monotone h2
      _ = 3 / 2 := foGain_two
  have h4 : foGain (foGain (foGain (foGain s))) ≤ 1 := by
    calc foGain (foGain (foGain (foGain s))) ≤ foGain (3 / 2) := foGain_monotone h3
      _ = 1 := foGain_three_halves
  change foGain (foGain (foGain (foGain (foGain s)))) = 0
  exact foGain_eq_zero_of_le_one h4

/-- The monotone envelope of $\psi(s) = s - g(s)$ equals $g(s)$ on $[0, \infty)$. -/
theorem monotoneEnvelope_sub_foGain {s : ℝ} (hs : 0 ≤ s) :
    monotoneEnvelope (fun r ↦ r - foGain r) s = foGain s := by
  have hgap : ∀ r : ℝ, posPartGap (fun t ↦ t - foGain t) r = foGain r := fun r ↦ by
    rw [posPartGap_apply, sub_sub_cancel, max_eq_left (foGain_nonneg r)]
  have hgap_mono : MonotoneOn (posPartGap (fun t ↦ t - foGain t)) (Ici 0) :=
    fun a ha b hb hab ↦ by
      rw [hgap a, hgap b]
      exact foGain_monotoneOn ha hb hab
  rw [monotoneEnvelope_eq_posPartGap_of_monotoneOn hgap_mono hs, hgap s]

/-- Iterates of the monotone envelope of $\psi(s) = s - g(s)$ coincide with iterates of $g$ on
$[0, \infty)$. -/
theorem iterate_monotoneEnvelope_sub_foGain (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (monotoneEnvelope (fun r ↦ r - foGain r))^[k] s = foGain^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      monotoneEnvelope_sub_foGain hs, ih (foGain_nonneg s)]

/-- Membership $\psi(s) = s - g(s) \in \mathcal{E}_{\mathrm{FxT}}^5$. -/
theorem foGain_memFxTExtinction_five : MemFxTExtinction 5 (fun s ↦ s - foGain s) := by
  refine memFxTExtinction_iff.mpr ⟨by omega, ?_, fun s hs ↦ ?_⟩
  · exact ⟨continuousOn_id.sub foGain_continuousOn, by simp,
      fun s hs ↦ sub_pos.mpr (foGain_lt_self hs)⟩
  · rw [iterate_monotoneEnvelope_sub_foGain 5 hs]
    exact foGain_iterate_five s

/-! ## Feedback Optimization Loop and Interconnected Error Dynamics -/

/-- Nominal next optimizer reference $\bar z^+ = G^{-1}(g(\max\{\|y - z\|, \|G(z)\|\}) \vartheta)$.
-/
noncomputable def foNominalRef {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Ginv (foGain (max ‖y - z‖ ‖G z‖) • ϑ)

theorem foNominalRef_def {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) :
    foNominalRef Ginv G ϑ y z = Ginv (foGain (max ‖y - z‖ ‖G z‖) • ϑ) := by rfl

@[simp]
theorem foNominalRef_apply {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) :
    foNominalRef Ginv G ϑ y z = Ginv (foGain (max ‖y - z‖ ‖G z‖) • ϑ) := by rfl

/-- Plant feedback controller $v = \bar z^+ + g(\max\{\|y - z\|, \|G(z)\|\}) \vartheta$. -/
noncomputable def foController {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  foNominalRef Ginv G ϑ y z + foGain (max ‖y - z‖ ‖G z‖) • ϑ

theorem foController_def {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) :
    foController Ginv G ϑ y z =
      foNominalRef Ginv G ϑ y z + foGain (max ‖y - z‖ ‖G z‖) • ϑ := by rfl

@[simp]
theorem foController_apply {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ y z : EuclideanSpace ℝ (Fin n)) :
    foController Ginv G ϑ y z =
      foNominalRef Ginv G ϑ y z + foGain (max ‖y - z‖ ‖G z‖) • ϑ := by rfl

/-- Closed-loop plant-optimizer dynamics $(y^+, z^+) = (v(y, z) + d_p, \bar z^+(y, z) + d_o)$ on
the $\ell^2$-product space `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`. -/
noncomputable def foLoopMap {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 (foController Ginv G ϑ x.fst x.snd + d.fst,
    foNominalRef Ginv G ϑ x.fst x.snd + d.snd)

theorem foLoopMap_def {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    foLoopMap Ginv G ϑ x d =
      WithLp.toLp 2 (foController Ginv G ϑ x.fst x.snd + d.fst,
        foNominalRef Ginv G ϑ x.fst x.snd + d.snd) := by rfl

@[simp]
theorem foLoopMap_fst {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foLoopMap Ginv G ϑ x d).fst = foController Ginv G ϑ x.fst x.snd + d.fst := by rfl

@[simp]
theorem foLoopMap_snd {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foLoopMap Ginv G ϑ x d).snd = foNominalRef Ginv G ϑ x.fst x.snd + d.snd := by rfl

/-- Plant tracking error update $e_p^+ = g(\max\{\|e_p\|, \|e_o\|\}) \vartheta + u_p$. -/
noncomputable def foPlantErrMap {n : ℕ} (ϑ ep eo up : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  foGain (max ‖ep‖ ‖eo‖) • ϑ + up

theorem foPlantErrMap_def {n : ℕ} (ϑ ep eo up : EuclideanSpace ℝ (Fin n)) :
    foPlantErrMap ϑ ep eo up = foGain (max ‖ep‖ ‖eo‖) • ϑ + up := by rfl

@[simp]
theorem foPlantErrMap_apply {n : ℕ} (ϑ ep eo up : EuclideanSpace ℝ (Fin n)) :
    foPlantErrMap ϑ ep eo up = foGain (max ‖ep‖ ‖eo‖) • ϑ + up := by rfl

/-- Optimizer gradient-coordinate error update
$e_o^+ = G(G^{-1}(g(\max\{\|e_p\|, \|e_o\|\}) \vartheta) + u_o)$, ordered as `(eo, ep, uo)` to
match `interconnectedMap`. -/
noncomputable def foOptErrMap {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ eo ep uo : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  G (Ginv (foGain (max ‖ep‖ ‖eo‖) • ϑ) + uo)

theorem foOptErrMap_def {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ eo ep uo : EuclideanSpace ℝ (Fin n)) :
    foOptErrMap Ginv G ϑ eo ep uo =
      G (Ginv (foGain (max ‖ep‖ ‖eo‖) • ϑ) + uo) := by rfl

@[simp]
theorem foOptErrMap_apply {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ eo ep uo : EuclideanSpace ℝ (Fin n)) :
    foOptErrMap Ginv G ϑ eo ep uo =
      G (Ginv (foGain (max ‖ep‖ ‖eo‖) • ϑ) + uo) := by rfl

/-- Error coordinate transformation $(y, z) \mapsto (y - z, G(z))$. -/
def foErrorCoord {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 (x.fst - x.snd, G x.snd)

theorem foErrorCoord_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    foErrorCoord G x = WithLp.toLp 2 (x.fst - x.snd, G x.snd) := by rfl

@[simp]
theorem foErrorCoord_fst {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foErrorCoord G x).fst = x.fst - x.snd := by rfl

@[simp]
theorem foErrorCoord_snd {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foErrorCoord G x).snd = G x.snd := by rfl

/-- Linear disturbance transformation $(d_p, d_o) \mapsto (d_p - d_o, d_o)$. -/
def foDistMap {n : ℕ}
    (d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2 (d.fst - d.snd, d.snd)

theorem foDistMap_def {n : ℕ}
    (d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    foDistMap d = WithLp.toLp 2 (d.fst - d.snd, d.snd) := by rfl

@[simp]
theorem foDistMap_fst {n : ℕ}
    (d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foDistMap d).fst = d.fst - d.snd := by rfl

@[simp]
theorem foDistMap_snd {n : ℕ}
    (d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (foDistMap d).snd = d.snd := by rfl

/-- One-step conjugacy between the closed-loop plant-optimizer dynamics and the interconnected
error dynamics under `foErrorCoord` and `foDistMap`. -/
theorem foErrorCoord_foLoopMap {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    foErrorCoord G (foLoopMap Ginv G ϑ x d) =
      interconnectedMap (foPlantErrMap ϑ) (foOptErrMap Ginv G ϑ)
        (foErrorCoord G x) (foDistMap d) := by
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change (foErrorCoord G (foLoopMap Ginv G ϑ x d)).fst =
      (interconnectedMap (foPlantErrMap ϑ) (foOptErrMap Ginv G ϑ)
        (foErrorCoord G x) (foDistMap d)).fst
    rw [foErrorCoord_fst, foLoopMap_fst, foLoopMap_snd, foController_apply,
      interconnectedMap_fst, foPlantErrMap_apply, foErrorCoord_fst, foErrorCoord_snd,
      foDistMap_fst]
    abel
  · change (foErrorCoord G (foLoopMap Ginv G ϑ x d)).snd =
      (interconnectedMap (foPlantErrMap ϑ) (foOptErrMap Ginv G ϑ)
        (foErrorCoord G x) (foDistMap d)).snd
    rw [foErrorCoord_snd, foLoopMap_snd, foNominalRef_apply,
      interconnectedMap_snd, foOptErrMap_apply, foErrorCoord_fst, foErrorCoord_snd,
      foDistMap_snd]

/-- Trajectory-level conjugacy between the closed-loop plant-optimizer system and the
interconnected error dynamics. -/
theorem foErrorCoord_discreteTraj {n : ℕ}
    (Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin n))
    (x₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (d : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (j : ℕ) :
    foErrorCoord G (discreteTraj (foLoopMap Ginv G ϑ) x₀ d j) =
      discreteTraj (interconnectedMap (foPlantErrMap ϑ) (foOptErrMap Ginv G ϑ))
        (foErrorCoord G x₀) (fun k ↦ foDistMap (d k)) j := by
  induction j with
  | zero => rw [discreteTraj_zero, discreteTraj_zero]
  | succ j ih =>
    rw [discreteTraj_succ, discreteTraj_succ, foErrorCoord_foLoopMap, ih]

/-! ## Subsystem Dissipation Inequalities and Small-Gain FxT-ISS -/

/-- Plant-error subsystem extinction-based dissipation inequality with $V_p(e_p) = \|e_p\|$,
$\psi_p(s) = s - g(s)$, $\gamma_{po} = g$, and $\chi_p = \mathrm{id}$. -/
theorem foPlantErrMap_diss {n : ℕ} {ϑ : EuclideanSpace ℝ (Fin n)} (hϑ : ‖ϑ‖ = 1)
    (ep eo up : EuclideanSpace ℝ (Fin n)) :
    ‖foPlantErrMap ϑ ep eo up‖ - ‖ep‖ ≤
      max (-min (‖ep‖ - foGain ‖ep‖) ‖ep‖) (foGain ‖eo‖ - ‖ep‖) + ‖up‖ := by
  refine (subsystem_gain_iff_max_form ‖foPlantErrMap ϑ ep eo up‖ ‖ep‖
    (‖ep‖ - foGain ‖ep‖) (foGain ‖eo‖) ‖up‖).mpr ?_
  have hgap : max (‖ep‖ - (‖ep‖ - foGain ‖ep‖)) 0 = foGain ‖ep‖ := by
    rw [sub_sub_cancel, max_eq_left (foGain_nonneg ‖ep‖)]
  rw [hgap, ← foGain_max, foPlantErrMap_apply]
  calc ‖foGain (max ‖ep‖ ‖eo‖) • ϑ + up‖
      ≤ ‖foGain (max ‖ep‖ ‖eo‖) • ϑ‖ + ‖up‖ := norm_add_le _ _
    _ = foGain (max ‖ep‖ ‖eo‖) + ‖up‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (foGain_nonneg _), hϑ, mul_one]

/-- Optimizer-error subsystem extinction-based dissipation inequality with $V_o(e_o) = \|e_o\|$,
$\psi_o(s) = s - g(s)$, $\gamma_{op} = g$, and $\chi_o(s) = L s$. -/
theorem foOptErrMap_diss {n : ℕ}
    {Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϑ : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hϑ : ‖ϑ‖ = 1)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGinv : Function.RightInverse Ginv G)
    (eo ep uo : EuclideanSpace ℝ (Fin n)) :
    ‖foOptErrMap Ginv G ϑ eo ep uo‖ - ‖eo‖ ≤
      max (-min (‖eo‖ - foGain ‖eo‖) ‖eo‖) (foGain ‖ep‖ - ‖eo‖) + L * ‖uo‖ := by
  refine (subsystem_gain_iff_max_form ‖foOptErrMap Ginv G ϑ eo ep uo‖ ‖eo‖
    (‖eo‖ - foGain ‖eo‖) (foGain ‖ep‖) (L * ‖uo‖)).mpr ?_
  have hgap : max (‖eo‖ - (‖eo‖ - foGain ‖eo‖)) 0 = foGain ‖eo‖ := by
    rw [sub_sub_cancel, max_eq_left (foGain_nonneg ‖eo‖)]
  set q : ℝ := foGain (max ‖ep‖ ‖eo‖)
  set z : EuclideanSpace ℝ (Fin n) := Ginv (q • ϑ)
  have hGz : G z = q • ϑ := hGinv (q • ϑ)
  have htri : ‖G (z + uo)‖ ≤ ‖G (z + uo) - G z‖ + ‖G z‖ := by
    have h := norm_add_le (G (z + uo) - G z) (G z)
    simpa [sub_add_cancel] using h
  have hlip : ‖G (z + uo) - G z‖ ≤ L * ‖uo‖ := by
    simpa [add_sub_cancel_left] using hGLip (z + uo) z
  have hnorm_Gz : ‖G z‖ = q := by
    rw [hGz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (foGain_nonneg _), hϑ, mul_one]
  have hq_eq : q = max (foGain ‖eo‖) (foGain ‖ep‖) := by
    dsimp only [q]
    rw [max_comm, foGain_max]
  rw [hgap, foOptErrMap_apply]
  change ‖G (z + uo)‖ ≤ max (foGain ‖eo‖) (foGain ‖ep‖) + L * ‖uo‖
  linarith

/-- The interconnected feedback-optimization error dynamics render $\{0\}$ fixed-time
input-to-state stable, proved via the extinction-based fixed-time small-gain theorem. -/
theorem foErrorDynamics_isFxTISS {n : ℕ}
    {Ginv G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ϑ : EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : 0 < L)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGinv : Function.RightInverse Ginv G)
    (hϑ : ‖ϑ‖ = 1) :
    IsFxTISS (interconnectedMap (foPlantErrMap ϑ) (foOptErrMap Ginv G ϑ))
      ({0} : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) := by
  have hscaled : ∀ s : ℝ, scaledGain id ODE.isClassKInf_id foGain id s = foGain s := fun s ↦ by
    rw [scaledGain_apply]
    exact Dynamics.invClassKInf_apply ODE.isClassKInf_id (foGain_nonneg s)
  exact isFxTISS_interconnected_of_smallGain
    (V₁ := fun ep : EuclideanSpace ℝ (Fin n) ↦ ‖ep‖)
    (V₂ := fun eo : EuclideanSpace ℝ (Fin n) ↦ ‖eo‖)
    continuous_norm continuous_norm
    (α₁_lo := id) (α₁_hi := id) (σ₁ := id) (χ₁ := id) (ψ₁ := fun s ↦ s - foGain s)
    (α₂_lo := id) (α₂_hi := id) (σ₂ := id) (χ₂ := fun s ↦ L * s) (ψ₂ := fun s ↦ s - foGain s)
    (γ₁₂ := foGain) (γ₂₁ := foGain)
    ODE.isClassKInf_id ODE.isClassKInf_id ODE.isClassKInf_id ODE.isClassKInf_id
    foGain_memFxTExtinction_five
    ODE.isClassKInf_id ODE.isClassKInf_id ODE.isClassKInf_id (ODE.isClassKInf_mul_left hL)
    foGain_memFxTExtinction_five
    foGain_continuousOn foGain_monotoneOn foGain_zero
    foGain_continuousOn foGain_monotoneOn foGain_zero
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    (foPlantErrMap_diss hϑ) (foOptErrMap_diss hϑ hGLip hGinv)
    (B₁₂ := 3) (B₂₁ := 3)
    (fun s _ ↦ by rw [hscaled]; exact foGain_le_three s)
    (fun s _ ↦ by rw [hscaled]; exact foGain_le_three s)
    (ε₁₂ := 1) (ε₂₁ := 1) zero_lt_one zero_lt_one
    (fun s _ hs1 ↦ by rw [hscaled]; exact foGain_eq_zero_of_le_one hs1)
    (fun s _ hs1 ↦ by rw [hscaled]; exact foGain_eq_zero_of_le_one hs1)
    (fun s hs ↦ by rw [hscaled]; exact foGain_lt_self hs)
    (fun s hs ↦ by rw [hscaled]; exact foGain_lt_self hs)

/-! ## Coordinate Equivalence, Disturbance Bound, and Loop FxT-ISS -/

/-- Under strong convexity, the error coordinate `(y - z, G z)` vanishes if and only if
`(y, z) = (y⋆, y⋆)`. -/
theorem foErrorCoord_eq_zero_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {ystar : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hystar : IsMinOn f Set.univ ystar)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    foErrorCoord G x = 0 ↔ x = WithLp.toLp 2 (ystar, ystar) := by
  have hconv : ConvexOn ℝ Set.univ f := by
    refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mpr fun a _ b _ ↦ ?_
    have h := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mp hf a trivial b trivial
    exact (mul_nonneg hμ.le (sq_nonneg _)).trans h
  have hGystar : G ystar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv hG ystar).mp hystar
  obtain ⟨⟨hGinj, _⟩, _, _, _, _⟩ := grad_bijective_and_inv_lipschitz hμ hf hG
  constructor
  · intro h0
    have hfst : x.fst - x.snd = 0 := congrArg (fun p ↦ p.fst) h0
    have hsnd : G x.snd = 0 := congrArg (fun p ↦ p.snd) h0
    have hz : x.snd = ystar := hGinj (hsnd.trans hGystar.symm)
    have hy : x.fst = ystar := (sub_eq_zero.mp hfst).trans hz
    apply (WithLp.ofLp_injective 2)
    ext i
    · exact congrFun (congrArg WithLp.ofLp hy) i
    · exact congrFun (congrArg WithLp.ofLp hz) i
  · rintro rfl
    apply (WithLp.ofLp_injective 2)
    ext i
    · change (ystar - ystar) i = (0 : EuclideanSpace ℝ (Fin n)) i
      simp
    · change (G ystar) i = (0 : EuclideanSpace ℝ (Fin n)) i
      simp [hGystar]

/-- Explicit bi-Lipschitz equivalence between `‖foErrorCoord G x‖` and the distance to the
optimal equilibrium `{(y⋆, y⋆)}`. -/
theorem foErrorCoord_norm_bounds {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ L : ℝ} {ystar : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hystar : IsMinOn f Set.univ ystar)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (μ / Real.sqrt (2 * μ ^ 2 + 3)) * infDist x {WithLp.toLp 2 (ystar, ystar)} ≤
        ‖foErrorCoord G x‖ ∧
      ‖foErrorCoord G x‖ ≤
        Real.sqrt (2 + L ^ 2) * infDist x {WithLp.toLp 2 (ystar, ystar)} := by
  set a : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 (ystar, ystar)
  rw [Metric.infDist_singleton, dist_eq_norm]
  have hconv : ConvexOn ℝ Set.univ f := by
    refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mpr fun p _ q _ ↦ ?_
    have h := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mp hf p trivial q trivial
    exact (mul_nonneg hμ.le (sq_nonneg _)).trans h
  have hGystar : G ystar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv hG ystar).mp hystar
  have hG_lo : μ * ‖x.snd - ystar‖ ≤ ‖G x.snd‖ :=
    mul_norm_sub_le_norm_of_strongConvexOn_of_isMinOn hf hG hystar x.snd
  have hG_hi : ‖G x.snd‖ ≤ L * ‖x.snd - ystar‖ := by
    simpa [hGystar] using hGLip x.snd ystar
  have hxa_sq : ‖x - a‖ ^ 2 = ‖x.fst - ystar‖ ^ 2 + ‖x.snd - ystar‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (x - a)
  have he_sq : ‖foErrorCoord G x‖ ^ 2 = ‖x.fst - x.snd‖ ^ 2 + ‖G x.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (foErrorCoord G x)
  constructor
  · have htri : ‖x.fst - ystar‖ ≤ ‖x.fst - x.snd‖ + ‖x.snd - ystar‖ := by
      have h := norm_add_le (x.fst - x.snd) (x.snd - ystar)
      simpa [sub_add_sub_cancel] using h
    have htri_sq : ‖x.fst - ystar‖ ^ 2 ≤ 2 * ‖x.fst - x.snd‖ ^ 2 + 2 * ‖x.snd - ystar‖ ^ 2 := by
      nlinarith [norm_nonneg (x.fst - ystar), norm_nonneg (x.fst - x.snd),
        norm_nonneg (x.snd - ystar), sq_nonneg (‖x.fst - x.snd‖ - ‖x.snd - ystar‖)]
    have hG_lo_sq : (μ * ‖x.snd - ystar‖) ^ 2 ≤ ‖G x.snd‖ ^ 2 := by
      nlinarith [mul_nonneg hμ.le (norm_nonneg (x.snd - ystar)), norm_nonneg (G x.snd)]
    have hden_pos : 0 < 2 * μ ^ 2 + 3 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * μ ^ 2 + 3) := Real.sqrt_pos.mpr hden_pos
    have hmul_sq : μ ^ 2 * ‖x - a‖ ^ 2 ≤ (2 * μ ^ 2 + 3) * ‖foErrorCoord G x‖ ^ 2 := by
      rw [hxa_sq, he_sq]
      nlinarith [sq_nonneg μ, sq_nonneg ‖x.fst - x.snd‖, sq_nonneg ‖G x.snd‖]
    have hc₁_sq : ((μ / Real.sqrt (2 * μ ^ 2 + 3)) * ‖x - a‖) ^ 2 ≤ ‖foErrorCoord G x‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le, div_mul_eq_mul_div,
        div_le_iff₀ hden_pos]
      linarith
    have hc₁_nonneg : 0 ≤ (μ / Real.sqrt (2 * μ ^ 2 + 3)) * ‖x - a‖ :=
      mul_nonneg (div_nonneg hμ.le hsqrt_pos.le) (norm_nonneg _)
    nlinarith [norm_nonneg (foErrorCoord G x)]
  · have htri : ‖x.fst - x.snd‖ ≤ ‖x.fst - ystar‖ + ‖x.snd - ystar‖ := by
      have h := norm_sub_le (x.fst - ystar) (x.snd - ystar)
      simpa [sub_sub_sub_cancel_right] using h
    have htri_sq : ‖x.fst - x.snd‖ ^ 2 ≤ 2 * ‖x.fst - ystar‖ ^ 2 + 2 * ‖x.snd - ystar‖ ^ 2 := by
      nlinarith [norm_nonneg (x.fst - x.snd), norm_nonneg (x.fst - ystar),
        norm_nonneg (x.snd - ystar), sq_nonneg (‖x.fst - ystar‖ - ‖x.snd - ystar‖)]
    have hG_hi_sq : ‖G x.snd‖ ^ 2 ≤ L ^ 2 * ‖x.snd - ystar‖ ^ 2 := by
      nlinarith [norm_nonneg (G x.snd), mul_nonneg hL.le (norm_nonneg (x.snd - ystar))]
    have hc₂_pos : 0 < 2 + L ^ 2 := by positivity
    have hsq : ‖foErrorCoord G x‖ ^ 2 ≤ (Real.sqrt (2 + L ^ 2) * ‖x - a‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₂_pos.le, hxa_sq, he_sq]
      nlinarith [sq_nonneg L, sq_nonneg ‖x.fst - ystar‖]
    have hrhs_nonneg : 0 ≤ Real.sqrt (2 + L ^ 2) * ‖x - a‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (foErrorCoord G x)]

/-- Explicit operator-norm bound $\| (d_p - d_o, d_o) \|_2 \le \sqrt{3}\, \| (d_p, d_o) \|_2$. -/
theorem norm_foDistMap_le {n : ℕ}
    (d : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ‖foDistMap d‖ ≤ Real.sqrt 3 * ‖d‖ := by
  have htri : ‖d.fst - d.snd‖ ≤ ‖d.fst‖ + ‖d.snd‖ := norm_sub_le d.fst d.snd
  have htri_sq : ‖d.fst - d.snd‖ ^ 2 ≤ 2 * ‖d.fst‖ ^ 2 + 2 * ‖d.snd‖ ^ 2 := by
    nlinarith [norm_nonneg (d.fst - d.snd), norm_nonneg d.fst, norm_nonneg d.snd,
      sq_nonneg (‖d.fst‖ - ‖d.snd‖)]
  have hsq : ‖foDistMap d‖ ^ 2 ≤ (Real.sqrt 3 * ‖d‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 (foDistMap d), foDistMap_fst, foDistMap_snd,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), WithLp.prod_norm_sq_eq_of_L2 d]
    nlinarith [sq_nonneg ‖d.fst‖, sq_nonneg ‖d.snd‖]
  nlinarith [norm_nonneg (foDistMap d), mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg d)]

/-- Fixed-time input-to-state stability of the closed-loop feedback-optimization system relative to
the optimal equilibrium $\{(y^\star, y^\star)\}$. -/
theorem foLoop_isFxTISS {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G Ginv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ L : ℝ} {ystar ϑ : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGinv : Function.RightInverse Ginv G)
    (hystar : IsMinOn f Set.univ ystar)
    (hϑ : ‖ϑ‖ = 1) :
    IsFxTISS (foLoopMap Ginv G ϑ)
      ({WithLp.toLp 2 (ystar, ystar)} :
        Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ :=
    isFxTISS_iff_forall_input.mp (foErrorDynamics_isFxTISS hL hGLip hGinv hϑ)
  set c₁ : ℝ := μ / Real.sqrt (2 * μ ^ 2 + 3)
  set c₂ : ℝ := Real.sqrt (2 + L ^ 2)
  set c_u : ℝ := Real.sqrt 3
  have hc₁_pos : 0 < c₁ := div_pos hμ (Real.sqrt_pos.mpr (by positivity))
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
  have hc_u_pos : 0 < c_u := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < 1 / c₁ := div_pos zero_lt_one hc₁_pos
  have hβ' : IsClassKLFxT (fun r k ↦ (1 / c₁) * β (c₂ * r) k) :=
    hβ.scale hinv_pos hc₂_pos
  have hγ' : ODE.IsClassK (fun r ↦ (1 / c₁) * γ (c_u * r)) := by
    have hcomp := hγ.comp (ODE.isClassK_mul_left hc_u_pos)
    simpa [Function.comp_def] using hcomp.const_mul hinv_pos
  obtain ⟨_, _, hreg, _, _, _⟩ := isClassKLFxT_iff.mp hβ
  refine isFxTISS_iff_forall_input.mpr ⟨_, _, hβ', hγ', fun x₀ d j ↦ ?_⟩
  have hconj := foErrorCoord_discreteTraj Ginv G ϑ x₀ d j
  have hlo := (foErrorCoord_norm_bounds hμ hL hf hG hGLip hystar
    (discreteTraj (foLoopMap Ginv G ϑ) x₀ d j)).1
  have hhi := (foErrorCoord_norm_bounds hμ hL hf hG hGLip hystar x₀).2
  have herr := hbound (foErrorCoord G x₀) (fun k ↦ foDistMap (d k)) j
  rw [Metric.infDist_singleton, dist_zero_right, Metric.infDist_singleton, dist_zero_right,
    ← hconj] at herr
  have hsup : inputSupNorm (fun k ↦ foDistMap (d k)) j ≤ c_u * inputSupNorm d j := by
    refine inputSupNorm_le_of_forall_le (mul_nonneg hc_u_pos.le (inputSupNorm_nonneg d j))
      fun k hk ↦ ?_
    exact (norm_foDistMap_le (d k)).trans
      (mul_le_mul_of_nonneg_left (norm_le_inputSupNorm d hk) hc_u_pos.le)
  have hβ_mono : β ‖foErrorCoord G x₀‖ j ≤
      β (c₂ * infDist x₀ {WithLp.toLp 2 (ystar, ystar)}) j :=
    (hreg j).2.1 (norm_nonneg _)
      (mul_nonneg hc₂_pos.le Metric.infDist_nonneg) hhi
  have hγ_mono : γ (inputSupNorm (fun k ↦ foDistMap (d k)) j) ≤ γ (c_u * inputSupNorm d j) :=
    hγ.monotoneOn (inputSupNorm_nonneg _ j)
      (mul_nonneg hc_u_pos.le (inputSupNorm_nonneg d j)) hsup
  have hcomb : c₁ * infDist (discreteTraj (foLoopMap Ginv G ϑ) x₀ d j)
        {WithLp.toLp 2 (ystar, ystar)} ≤
      max (β (c₂ * infDist x₀ {WithLp.toLp 2 (ystar, ystar)}) j)
        (γ (c_u * inputSupNorm d j)) :=
    hlo.trans (herr.trans (max_le_max hβ_mono hγ_mono))
  calc infDist (discreteTraj (foLoopMap Ginv G ϑ) x₀ d j) {WithLp.toLp 2 (ystar, ystar)}
      = (1 / c₁) * (c₁ * infDist (discreteTraj (foLoopMap Ginv G ϑ) x₀ d j)
          {WithLp.toLp 2 (ystar, ystar)}) := by
        field_simp [hc₁_pos.ne']
    _ ≤ (1 / c₁) * max (β (c₂ * infDist x₀ {WithLp.toLp 2 (ystar, ystar)}) j)
          (γ (c_u * inputSupNorm d j)) :=
        mul_le_mul_of_nonneg_left hcomb hinv_pos.le
    _ = max ((1 / c₁) * β (c₂ * infDist x₀ {WithLp.toLp 2 (ystar, ystar)}) j)
          ((1 / c₁) * γ (c_u * inputSupNorm d j)) :=
        mul_max_of_nonneg _ _ hinv_pos.le

/-- Fixed-time input-to-state stability of the feedback-optimization loop using the canonical
gradient inverse `gradInv G` obtained from strong convexity. -/
theorem foLoop_gradInv_isFxTISS {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ L : ℝ} {ystar ϑ : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hystar : IsMinOn f Set.univ ystar)
    (hϑ : ‖ϑ‖ = 1) :
    IsFxTISS (foLoopMap (gradInv G) G ϑ)
      ({WithLp.toLp 2 (ystar, ystar)} :
        Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨_, _, hright, _, _⟩ := grad_bijective_and_inv_lipschitz hμ hf hG
  exact foLoop_isFxTISS hμ hL hf hG hGLip hright hystar hϑ

/-- Existence and uniqueness of the global minimizer $y^\star$ together with FxT-ISS of the
canonical feedback-optimization loop relative to $\{(y^\star, y^\star)\}$. -/
theorem existsUnique_minimizer_and_foLoop_gradInv_isFxTISS {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ L : ℝ} {ϑ : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f)
    (hG : ∀ x, HasGradientAt f (G x) x)
    (hGLip : ∀ x y : EuclideanSpace ℝ (Fin n), ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hϑ : ‖ϑ‖ = 1) :
    ∃ ystar : EuclideanSpace ℝ (Fin n),
      (∀ y, IsMinOn f Set.univ y ↔ y = ystar) ∧
      IsFxTISS (foLoopMap (gradInv G) G ϑ)
        ({WithLp.toLp 2 (ystar, ystar)} :
          Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨ystar, hystar, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hf
  refine ⟨ystar, fun y ↦ ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hystar⟩,
    foLoop_gradInv_isFxTISS hμ hL hf hG hGLip hystar hϑ⟩

/-! ## Concrete 2D Intended-Domain Witness -/

/-- Concrete non-vacuity witness on $\mathbb{R}^2$: for the strongly convex quadratic objective
$f(x) = \frac{1}{2} \|x\|^2$ ($\mu = L = 1$, $G = G^{-1} = \mathrm{id}$, $y^\star = 0$) and unit
direction $\vartheta = e_1$, the feedback-optimization closed loop renders $\{0\}$ fixed-time
input-to-state stable. -/
theorem feedbackOptimization_quadratic_witness :
    IsFxTISS
      (foLoopMap (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) id
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      ({0} : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hG : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt f (id x) x := fun x ↦ by
    simpa [f] using hasGradientAt_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 2)) x
  have hf : StrongConvexOn Set.univ (1 : ℝ) f := by
    refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hG z)).mpr fun x _ y _ ↦ ?_
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hGLip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖id x - id y‖ ≤ (1 : ℝ) * ‖x - y‖ :=
    fun _ _ ↦ by simp
  have hGinv : Function.RightInverse
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) id := fun _ ↦ rfl
  have hystar : IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [isMinOn_iff]
    intro x _
    simp only [f, norm_zero, sq, mul_zero]
    positivity
  have hϑ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hzero : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) =
      (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) := rfl
  rw [← hzero]
  exact foLoop_isFxTISS zero_lt_one zero_lt_one hf hG hGLip hGinv hystar hϑ

end Papers.arxiv_2610_00657
