module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adrian Göß,
"Clash of MINLP Relaxations: Piecewise Linear vs. Global Parabolic",
arXiv:2603.16505 (v1), https://arxiv.org/abs/2603.16505v1.
Original paper copyright (c) 2026 Adrian Göß, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2603_16505.InnerLoop
public import Papers.arxiv_2603_16505.ParabolaBounds
public import Papers.arxiv_2603_16505.Relaxations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Outer-Loop Parabolic Partitioning, Existence Theory, and Epigraph Relaxations

Formalization of the outer-loop domain partitioning procedure, global Lipschitz existence theory
for local parabolic subproblems, finite-termination guarantees under convex-combination boundary
shifts, end-to-end inner-outer loop composition, binary-free parabolic MINLP epigraph relaxations,
and trigonometric instantiation from Adrian Göß, *Clash of MINLP Relaxations: Piecewise Linear vs.
Global Parabolic* (`arXiv:2603.16505v1`), verified under standard Lean axioms.

## Main declarations and source correspondence

- **Derivative bounds & Lipschitz continuity**:
  `Papers.arxiv_2603_16505.lipschitzOnWith_Icc_of_hasDerivWithinAt_le`,
  `Papers.arxiv_2603_16505.lipschitzOn_abs_sub_le`.
- **Local parabolic existence on Lipschitz subintervals**:
  `Papers.arxiv_2603_16505.sub_eps_le_pinnedParabola_neg_four_mul_div`,
  `Papers.arxiv_2603_16505.pinnedParabola_neg_four_mul_div_le_on_local`,
  `Papers.arxiv_2603_16505.pinnedParabola_neg_four_mul_div_lt_outside`,
  `Papers.arxiv_2603_16505.isLocalParaSolution_pinnedParabola_neg_four_mul_div`,
  `Papers.arxiv_2603_16505.lowerQuadBoundEReal_le_upperQuadBoundEReal_of_lipschitzOnWith`.
- **Uniform outer-loop partition correctness**: `Papers.arxiv_2603_16505.correctness_outer_loop`,
  `Papers.arxiv_2603_16505.exists_uniform_paraEnvelope_of_lipschitzOnWith`.
- **Iterative outer-loop procedure, inner-outer composition & finite termination**:
  `Papers.arxiv_2603_16505.convexShift`, `Papers.arxiv_2603_16505.outerNextRight`,
  `Papers.arxiv_2603_16505.outerStepParabola_spec`,
  `Papers.arxiv_2603_16505.outerNextRight_eq_or_sub_gt`,
  `Papers.arxiv_2603_16505.outerLoopSubdivision`, `Papers.arxiv_2603_16505.outerLoopParabolas`,
  `Papers.arxiv_2603_16505.correctness_method_outerLoop`,
  `Papers.arxiv_2603_16505.InnerLoopOutcome.parabola?`,
  `Papers.arxiv_2603_16505.innerLoopRun_parabola?_spec`,
  `Papers.arxiv_2603_16505.outerLoop_innerLoopRun_correctness`.
- **Binary-free global parabolic MINLP epigraph relaxation & sine instantiation**:
  `Papers.arxiv_2603_16505.UnivariateMINLP.isRelaxFeasible_paraEnvelope_iff`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.para_minimizer_approx_and_lower_bound`,
  `Papers.arxiv_2603_16505.UnivariateMINLP.subdivision_para_minimizer_approx_and_lower_bound`,
  `Papers.arxiv_2603_16505.sin_uniform_paraEnvelope_on_zero_pi`,
  `Papers.arxiv_2603_16505.sin_outerLoop_on_zero_pi`,
  `Papers.arxiv_2603_16505.sin_minlp_para_relaxation_nonvacuous`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2603_16505

/-! ### Bounded Derivatives and Lipschitz Continuity on Closed Intervals -/

/-- A function `f` on `[xLb, xUb]` whose within-interval derivative is bounded in absolute value
by `L ≥ 0` satisfies `LipschitzOnWith ⟨L, hL⟩ f (Set.Icc xLb xUb)`. -/
theorem lipschitzOnWith_Icc_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {xLb xUb L : ℝ} (hL : 0 ≤ L)
    (hf' : ∀ x ∈ Set.Icc xLb xUb, HasDerivWithinAt f (f' x) (Set.Icc xLb xUb) x)
    (hbdd : ∀ x ∈ Set.Icc xLb xUb, |f' x| ≤ L) : LipschitzOnWith ⟨L, hL⟩ f (Set.Icc xLb xUb) :=
  Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := ⟨L, hL⟩) (convex_Icc xLb xUb) hf'
    fun x hx ↦ NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.norm_eq_abs]; exact hbdd x hx)
/-- Pointwise bound `|f x - f y| ≤ L * |x - y|` for a `LipschitzOnWith` map on `s`. -/
theorem lipschitzOn_abs_sub_le {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : LipschitzOnWith ⟨L, hL⟩ f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ L * |x - y| := by
  have h := hf.dist_le_mul x hx y hy; rwa [Real.dist_eq, Real.dist_eq] at h
/-- Two-sided signed difference bounds `-(L * |x - y|) ≤ f x - f y ≤ L * |x - y|` on `s`. -/
theorem lipschitzOn_sub_bounds {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : LipschitzOnWith ⟨L, hL⟩ f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    -(L * |x - y|) ≤ f x - f y ∧ f x - f y ≤ L * |x - y| :=
  abs_le.mp (lipschitzOn_abs_sub_le hL hf hx hy)

/-! ### Local Parabolic Existence Proof on Subintervals of Lipschitz Functions -/

section SubintervalExistence
variable {f : ℝ → ℝ} {xLb xUb tLb tUb L ε : ℝ}

private lemma slope_bounds_of_lipschitzOnWith (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb)
    (hLip_pos : 0 < L) (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) :
    -L ≤ (f tUb - f tLb) / (tUb - tLb) ∧ (f tUb - f tLb) / (tUb - tLb) ≤ L := by
  have hΔ : 0 < tUb - tLb := sub_pos.mpr ht
  obtain ⟨hlo, hhi⟩ :=
    lipschitzOn_sub_bounds hLip_pos.le hf ⟨hL.trans ht.le, hU⟩ ⟨hL, ht.le.trans hU⟩
  rw [abs_of_pos hΔ] at hlo hhi
  exact ⟨(le_div_iff₀ hΔ).mpr (by linarith), (div_le_iff₀ hΔ).mpr hhi⟩

/-- For `x ∈ (tLb, (tLb + tUb) / 2]` on `[tLb, tUb] ⊆ [xLb, xUb]`, Lipschitz continuity of `f`
with `L > 0` implies `-4 * L / (tUb - tLb) ≤ quadBoundB f tLb tUb x`. -/
theorem neg_four_mul_div_le_quadBoundB_left (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb)
    (hLip_pos : 0 < L) (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb))
    {x : ℝ} (hx : x ∈ Set.Ioc tLb ((tLb + tUb) / 2)) :
    -4 * L / (tUb - tLb) ≤ quadBoundB f tLb tUb x := by
  have hΔ : 0 < tUb - tLb := sub_pos.mpr ht
  have hx_gt : 0 < x - tLb := sub_pos.mpr hx.1
  have hx_lt : x - tUb < 0 := by linarith [hx.2]
  have hfx : f x - f tLb ≤ L * (x - tLb) := by
    have h := (lipschitzOn_sub_bounds hLip_pos.le hf
      ⟨hL.trans hx.1.le, by linarith [hx.2, hU]⟩ ⟨hL, ht.le.trans hU⟩).2
    rwa [abs_of_pos hx_gt] at h
  have hterm1 : L / (x - tUb) ≤ (f x - f tLb) / ((x - tLb) * (x - tUb)) := by
    have hdiv := div_le_div_of_nonpos_of_le (mul_neg_of_pos_of_neg hx_gt hx_lt).le hfx
    rwa [show L * (x - tLb) / ((x - tLb) * (x - tUb)) = L / (x - tUb) by
      field_simp [hx_gt.ne', hx_lt.ne]] at hdiv
  have hterm2 : (f tUb - f tLb) / ((tUb - tLb) * (x - tUb)) ≤ -L / (x - tUb) := by
    rw [← div_div]; exact div_le_div_of_nonpos_of_le hx_lt.le
      (slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf).1
  have hle : 2 * L / (tUb - x) ≤ 2 * L / ((tUb - tLb) / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hx.2])
  have heq1 : L / (x - tUb) - -L / (x - tUb) = -(2 * L / (tUb - x)) := by
    field_simp [(show tUb - x ≠ 0 by linarith), hx_lt.ne]; ring
  have heq2 : -(2 * L / ((tUb - tLb) / 2)) = -4 * L / (tUb - tLb) := by field_simp [hΔ.ne']; ring
  rw [quadBoundB_def]; linarith
/-- For `x ∈ [(tLb + tUb) / 2, tUb)` on `[tLb, tUb] ⊆ [xLb, xUb]`, Lipschitz continuity of `f`
with `L > 0` implies `-4 * L / (tUb - tLb) ≤ quadBoundB f tLb tUb x`. -/
theorem neg_four_mul_div_le_quadBoundB_right (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb)
    (hLip_pos : 0 < L) (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb))
    {x : ℝ} (hx : x ∈ Set.Ico ((tLb + tUb) / 2) tUb) :
    -4 * L / (tUb - tLb) ≤ quadBoundB f tLb tUb x := by
  have hΔ : 0 < tUb - tLb := sub_pos.mpr ht
  have hx_gt : 0 < x - tLb := by linarith [hx.1]
  have hx_lt : x - tUb < 0 := sub_neg.mpr hx.2
  have hfx : f x - f tUb ≤ -L * (x - tUb) := by
    have h := (lipschitzOn_sub_bounds hLip_pos.le hf
      ⟨by linarith [hL, hx.1, ht], hx.2.le.trans hU⟩ ⟨hL.trans ht.le, hU⟩).2
    rw [abs_of_neg hx_lt] at h; linarith
  have hterm1 : -L / (x - tLb) ≤ (f x - f tUb) / ((x - tLb) * (x - tUb)) := by
    have hdiv := div_le_div_of_nonpos_of_le (mul_neg_of_pos_of_neg hx_gt hx_lt).le hfx
    rwa [show -L * (x - tUb) / ((x - tLb) * (x - tUb)) = -L / (x - tLb) by
      field_simp [hx_gt.ne', hx_lt.ne]] at hdiv
  have hterm2 : (f tUb - f tLb) / ((tUb - tLb) * (x - tLb)) ≤ L / (x - tLb) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right
      (slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf).2 hx_gt.le
  have hle : 2 * L / (x - tLb) ≤ 2 * L / ((tUb - tLb) / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hx.1])
  have heq : -(2 * L / ((tUb - tLb) / 2)) = -4 * L / (tUb - tLb) := by field_simp [hΔ.ne']; ring
  have hcomb : -(2 * L / (x - tLb)) = -L / (x - tLb) - L / (x - tLb) := by ring
  rw [quadBoundB_eq_right f ht.ne (by linarith) hx.2.ne]; linarith
/-- On any subinterval `[tLb, tUb] ⊆ [xLb, xUb]` of a Lipschitz `f` with `L > 0`, the pinned
parabola with `a = -4 * L / (tUb - tLb)` satisfies `f x - ε ≤ p.eval x` on `[tLb, tUb]`. -/
theorem sub_eps_le_pinnedParabola_neg_four_mul_div (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) (ε : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc tLb tUb) :
    f x - ε ≤ (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x := by
  have hpin := endpointPinned_pinnedParabola f ht.ne ε (-4 * L / (tUb - tLb))
  obtain ⟨_, _⟩ := (endpointPinned_iff _ _ _ _ _).mp hpin
  rcases eq_or_lt_of_le hx.1 with rfl | hxL; · linarith
  rcases eq_or_lt_of_le hx.2 with rfl | hxU; · linarith
  refine (sub_eps_le_eval_interior_iff_a_le_quadBoundB ht hpin ⟨hxL, hxU⟩).mpr ?_
  rw [pinnedParabola_a]
  rcases le_total x ((tLb + tUb) / 2) with hmid | hmid
  · exact neg_four_mul_div_le_quadBoundB_left hL ht hU hLip_pos hf ⟨hxL, hmid⟩
  · exact neg_four_mul_div_le_quadBoundB_right hL ht hU hLip_pos hf ⟨hmid, hxU⟩

private lemma half_cell_est {Δ d w s fEnd fx : ℝ} (hΔ : 0 < Δ) (hL : 0 < L) (h3 : 3 * L * Δ ≤ ε)
    (hd0 : 0 ≤ d) (hd : d ≤ Δ / 2) (hw : w ≤ Δ) (hs : s ≤ L) (hfE : fEnd ≤ fx + L * (Δ / 2)) :
    d * (s + (4 * L / Δ) * w) + fEnd - ε ≤ fx := by
  have hinner : s + (4 * L / Δ) * w ≤ 5 * L := by
    have := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4 * L / Δ by positivity)
    linarith [div_mul_cancel₀ (4 * L) hΔ.ne']
  have hprod := (mul_le_mul_of_nonneg_left hinner hd0).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  linarith

/-- When `tUb - tLb ≤ ε / (3 * L)` on `[tLb, tUb] ⊆ [xLb, xUb]`, the endpoint-pinned parabola
with quadratic coefficient `-4 * L / (tUb - tLb)` underestimates `f` across `[tLb, tUb]`. -/
theorem pinnedParabola_neg_four_mul_div_le_on_local (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L) (hΔ : tUb - tLb ≤ ε / (3 * L))
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb))
    {x : ℝ} (hx : x ∈ Set.Icc tLb tUb) :
    (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x ≤ f x := by
  set Δ : ℝ := tUb - tLb
  have h3LΔ : 3 * L * Δ ≤ ε := by
    linarith [(le_div_iff₀ (show (0 : ℝ) < 3 * L by positivity)).mp hΔ]
  have hx_mem : x ∈ Set.Icc xLb xUb := Set.Icc_subset_Icc hL hU hx
  obtain ⟨_, hslope_hi⟩ := slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf
  rcases le_total x ((tLb + tUb) / 2) with hmid | hmid
  · have hx_lo : 0 ≤ x - tLb := sub_nonneg.mpr hx.1
    have hftL : f tLb ≤ f x + L * (Δ / 2) := by
      have h := (lipschitzOn_sub_bounds hLip_pos.le hf ⟨hL, ht.le.trans hU⟩ hx_mem).2
      rw [abs_sub_comm, abs_of_nonneg hx_lo] at h; dsimp [Δ]; nlinarith
    rw [show (pinnedParabola f tLb tUb ε (-4 * L / Δ)).eval x =
        (x - tLb) * ((f tUb - f tLb) / Δ + (4 * L / Δ) * (tUb - x)) + f tLb - ε by
      rw [pinnedParabola_eval_eq_left]; dsimp [Δ]; ring]
    exact half_cell_est (sub_pos.mpr ht) hLip_pos h3LΔ hx_lo (by dsimp [Δ]; linarith)
      (by dsimp [Δ]; linarith [hx.1]) hslope_hi hftL
  · have hux_lo : 0 ≤ tUb - x := sub_nonneg.mpr hx.2
    have hftU : f tUb ≤ f x + L * (Δ / 2) := by
      have h := (lipschitzOn_sub_bounds hLip_pos.le hf ⟨hL.trans ht.le, hU⟩ hx_mem).2
      rw [abs_of_nonneg hux_lo] at h; dsimp [Δ]; nlinarith
    obtain ⟨hslope_lo, _⟩ := slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf
    rw [show (pinnedParabola f tLb tUb ε (-4 * L / Δ)).eval x =
        (tUb - x) * (-((f tUb - f tLb) / Δ) + (4 * L / Δ) * (x - tLb)) + f tUb - ε by
      rw [pinnedParabola_eval_eq_right f ht.ne]; dsimp [Δ]; ring]
    exact half_cell_est (sub_pos.mpr ht) hLip_pos h3LΔ hux_lo (by dsimp [Δ]; linarith)
      (by dsimp [Δ]; linarith [hx.2]) (by linarith) hftU
/-- For `tLb < tUb` and `0 < L`, the pinned parabola with `a = -4 * L / (tUb - tLb)` is
strictly concave on `ℝ`. -/
theorem strictConcaveOn_pinnedParabola_neg_four_mul_div (f : ℝ → ℝ) (ht : tLb < tUb)
    (hLip_pos : 0 < L) (ε : ℝ) :
    StrictConcaveOn ℝ Set.univ (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval :=
  Parabola.strictConcaveOn_eval_of_neg <| by
    rw [pinnedParabola_a]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht)
/-- At `tUb`, the derivative of the `-4 * L / (tUb - tLb)` pinned parabola is `≤ -3 * L`. -/
theorem deriv_pinnedParabola_neg_four_mul_div_tUb_le (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) (ε : ℝ) :
    deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval tUb ≤ -3 * L := by
  have hderiv : deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval tUb =
      -4 * L + (f tUb - f tLb) / (tUb - tLb) := by
    rw [Parabola.deriv_eval, pinnedParabola_a, pinnedParabola_b]
    field_simp [(sub_pos.mpr ht).ne']; ring
  linarith [(slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf).2]
/-- For `x ≥ tUb`, the derivative of the `-4 * L / (tUb - tLb)` pinned parabola is `≤ -3 * L`. -/
theorem deriv_pinnedParabola_neg_four_mul_div_le_of_tUb_le (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) (ε : ℝ) {x : ℝ} (hx : tUb ≤ x) :
    deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x ≤ -3 * L := by
  have hbase := deriv_pinnedParabola_neg_four_mul_div_tUb_le hL ht hU hLip_pos hf ε
  have ha : -4 * L / (tUb - tLb) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht)
  rw [Parabola.deriv_eval, pinnedParabola_a] at hbase ⊢; nlinarith
/-- At `tLb`, the derivative of the `-4 * L / (tUb - tLb)` pinned parabola is `≥ 3 * L`. -/
theorem le_deriv_pinnedParabola_neg_four_mul_div_tLb (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) (ε : ℝ) :
    3 * L ≤ deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval tLb := by
  have hderiv : deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval tLb =
      4 * L + (f tUb - f tLb) / (tUb - tLb) := by
    rw [Parabola.deriv_eval, pinnedParabola_a, pinnedParabola_b]
    field_simp [(sub_pos.mpr ht).ne']; ring
  linarith [(slope_bounds_of_lipschitzOnWith hL ht hU hLip_pos hf).1]
/-- For `x ≤ tLb`, the derivative of the `-4 * L / (tUb - tLb)` pinned parabola is `≥ 3 * L`. -/
theorem le_deriv_pinnedParabola_neg_four_mul_div_of_le_tLb (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) (ε : ℝ) {x : ℝ} (hx : x ≤ tLb) :
    3 * L ≤ deriv (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x := by
  have hbase := le_deriv_pinnedParabola_neg_four_mul_div_tLb hL ht hU hLip_pos hf ε
  have ha : -4 * L / (tUb - tLb) < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht)
  rw [Parabola.deriv_eval, pinnedParabola_a] at hbase ⊢; nlinarith
private lemma parabola_eval_taylor (p : Parabola) (x₀ x : ℝ) :
    p.eval x = p.eval x₀ + deriv p.eval x₀ * (x - x₀) + p.a * (x - x₀) ^ 2 := by
  rw [Parabola.eval_apply, Parabola.eval_apply, Parabola.deriv_eval]; ring
/-- Outside `[tLb, tUb]` within `[xLb, xUb]`, for any `ε > 0` and Lipschitz `f` with `L > 0`, the
pinned parabola with quadratic coefficient `-4 * L / (tUb - tLb)` strictly underestimates `f`. -/
theorem pinnedParabola_neg_four_mul_div_lt_outside (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L) (hε : 0 < ε)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb))
    {x : ℝ} (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) :
    (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x < f x := by
  set p := pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))
  obtain ⟨hpinL, hpinU⟩ := (endpointPinned_iff _ _ _ _ _).mp
    (endpointPinned_pinnedParabola f ht.ne ε (-4 * L / (tUb - tLb)))
  have ha : p.a < 0 := by
    rw [pinnedParabola_a]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht)
  have hxNot := hx.2; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxNot
  rcases hxNot with hx_lt | hx_gt
  · have hftL := (lipschitzOn_sub_bounds hLip_pos.le hf ⟨hL, ht.le.trans hU⟩ hx.1).2
    rw [abs_of_pos (sub_pos.mpr hx_lt)] at hftL
    have hlin := mul_le_mul_of_nonpos_right
      (le_deriv_pinnedParabola_neg_four_mul_div_tLb hL ht hU hLip_pos hf ε) (sub_neg.mpr hx_lt).le
    have hsq := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x - tLb))
    rw [parabola_eval_taylor p tLb x, hpinL]; nlinarith
  · have hftU := (lipschitzOn_sub_bounds hLip_pos.le hf ⟨hL.trans ht.le, hU⟩ hx.1).2
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx_gt)] at hftU
    have hlin := mul_le_mul_of_nonneg_right
      (deriv_pinnedParabola_neg_four_mul_div_tUb_le hL ht hU hLip_pos hf ε) (sub_pos.mpr hx_gt).le
    have hsq := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x - tUb))
    rw [parabola_eval_taylor p tUb x, hpinU]; nlinarith
/-- Outside `[tLb, tUb]` within `[xLb, xUb]`, for `ε > 0` and Lipschitz `f` with `L > 0`, the
pinned parabola with `a = -4 * L / (tUb - tLb)` underestimates `f`. -/
theorem pinnedParabola_neg_four_mul_div_le_outside (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L) (hε : 0 < ε)
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb))
    {x : ℝ} (hx : x ∈ Set.Icc xLb xUb \ Set.Icc tLb tUb) :
    (pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))).eval x ≤ f x :=
  (pinnedParabola_neg_four_mul_div_lt_outside hL ht hU hLip_pos hε hf hx).le
/-- Combined local existence guarantee: on `[tLb, tUb] ⊆ [xLb, xUb]` of length
`tUb - tLb ≤ ε / (3 * L)` for Lipschitz `f` (`L > 0`, `ε > 0`), the pinned parabola with
`a = -4 * L / (tUb - tLb)` is an endpoint-pinned local parabolic solution. -/
theorem isLocalParaSolution_pinnedParabola_neg_four_mul_div (hL : xLb ≤ tLb) (ht : tLb < tUb)
    (hU : tUb ≤ xUb) (hLip_pos : 0 < L) (hε : 0 < ε) (hΔ : tUb - tLb ≤ ε / (3 * L))
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) :
    let p := pinnedParabola f tLb tUb ε (-4 * L / (tUb - tLb))
    p.a = -4 * L / (tUb - tLb) ∧
      EndpointPinned f tLb tUb ε p ∧ IsLocalParaSolution f xLb xUb tLb tUb ε p := by
  refine ⟨pinnedParabola_a _ _ _ _ _,
    endpointPinned_pinnedParabola f ht.ne ε (-4 * L / (tUb - tLb)),
    (isLocalParaSolution_iff _ _ _ _ _ _ _).mpr
      ⟨fun x hx ↦ sub_eps_le_pinnedParabola_neg_four_mul_div hL ht hU hLip_pos hf ε hx,
        fun x hx ↦ ?_⟩⟩
  by_cases hx_loc : x ∈ Set.Icc tLb tUb
  · exact pinnedParabola_neg_four_mul_div_le_on_local hL ht hU hLip_pos hΔ hf hx_loc
  · exact pinnedParabola_neg_four_mul_div_le_outside hL ht hU hLip_pos hε hf ⟨hx, hx_loc⟩
/-- Saddle-bound consequence on short subintervals `tUb - tLb ≤ ε / (3 * L)` of Lipschitz `f`:
`lowerQuadBoundEReal f tLb tUb ε ≤ upperQuadBoundEReal f xLb xUb tLb tUb ε`. -/
theorem lowerQuadBoundEReal_le_upperQuadBoundEReal_of_lipschitzOnWith (hL : xLb ≤ tLb)
    (ht : tLb < tUb) (hU : tUb ≤ xUb) (hLip_pos : 0 < L) (hε : 0 < ε)
    (hΔ : tUb - tLb ≤ ε / (3 * L))
    (hf : LipschitzOnWith ⟨L, hLip_pos.le⟩ f (Set.Icc xLb xUb)) :
    lowerQuadBoundEReal f tLb tUb ε ≤ upperQuadBoundEReal f xLb xUb tLb tUb ε := by
  obtain ⟨_, hpin, hsol⟩ :=
    isLocalParaSolution_pinnedParabola_neg_four_mul_div hL ht hU hLip_pos hε hΔ hf
  exact (exists_localParaSolution_endpointPinned_iff hL ht hU hε hf.continuousOn).mp
    ⟨_, hsol, hpin⟩
end SubintervalExistence

/-! ### Uniform Outer-Loop Partition Correctness and Unconditional Parabolic Envelopes -/
/-- Uniform-partition existence guarantee: for `[xLb, xUb]` (`0 < intervalLen xLb xUb`), `L > 0`,
`LipschitzOnWith ⟨L, _⟩ f (Set.Icc xLb xUb)`, `ε > 0`, and `0 < Δ ≤ ε / (3 * L)` dividing
`[xLb, xUb]` into `K > 0` equal cells (`intervalLen xLb xUb / Δ = K`), the uniform subdivision
has cell length `Δ`, covers `[xLb, xUb]`, and admits `K` pinned parabolas with `a = -4 * L / Δ`
whose `paraEnvelope` is an `ε`-underestimator on `[xLb, xUb]`. -/
theorem correctness_outer_loop {f : ℝ → ℝ} {xLb xUb L ε Δ : ℝ} {K : ℕ}
    (hdom : xLb ≤ xUb) (hlen : 0 < intervalLen xLb xUb) (hL : 0 < L)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) (hε : 0 < ε) (hΔ_pos : 0 < Δ)
    (hΔ : Δ ≤ ε / (3 * L)) (hK : 0 < K) (hdiv : intervalLen xLb xUb / Δ = (K : ℝ)) :
    let P := IntervalSubdivision.uniform hdom K hK
    (∀ k : Fin K, intervalLen (P.pts k.castSucc) (P.pts k.succ) = Δ) ∧
      (⋃ k : Fin K, Set.Icc (P.pts k.castSucc) (P.pts k.succ)) = Set.Icc xLb xUb ∧
      ∃ p : Fin K → Parabola,
        (∀ k : Fin K,
          (p k).a = -4 * L / Δ ∧ EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
            (∀ x ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ), f x - ε ≤ (p k).eval x) ∧
            (∀ x ∈ Set.Icc xLb xUb, (p k).eval x ≤ f x)) ∧
        IsEpsUnderestimatorOn f (paraEnvelope hK p) (Set.Icc xLb xUb) ε := by
  have hlt : xLb < xUb := by rw [intervalLen_of_le hdom] at hlen; linarith
  have hstep : (xUb - xLb) / (K : ℝ) = Δ := by
    rw [intervalLen_of_le hdom, div_eq_iff hΔ_pos.ne'] at hdiv
    rw [hdiv, mul_div_cancel_left₀ Δ (Nat.cast_ne_zero.mpr hK.ne')]
  let P := IntervalSubdivision.uniform hdom K hK
  have hcell_sub : ∀ k : Fin K, P.pts k.succ - P.pts k.castSucc = Δ := fun k ↦ by
    dsimp [P]; rw [IntervalSubdivision.uniform_pts, IntervalSubdivision.uniform_pts, hstep,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hcell_lt : ∀ k : Fin K, P.pts k.castSucc < P.pts k.succ :=
    fun k ↦ IntervalSubdivision.strictMono_uniform hlt K hK k.castSucc_lt_succ
  refine ⟨fun k ↦ by rw [intervalLen_of_le (hcell_lt k).le, hcell_sub k], P.iUnion_Icc, ?_⟩
  let p : Fin K → Parabola := fun k ↦
    pinnedParabola f (P.pts k.castSucc) (P.pts k.succ) ε (-4 * L / Δ)
  have hp_props : ∀ k : Fin K,
      (p k).a = -4 * L / Δ ∧ EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
        (∀ x ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ), f x - ε ≤ (p k).eval x) ∧
        (∀ x ∈ Set.Icc xLb xUb, (p k).eval x ≤ f x) := fun k ↦ by
    obtain ⟨ha_k, hpin_k, hsol_k⟩ := isLocalParaSolution_pinnedParabola_neg_four_mul_div
      (P.pts_mem_Icc k.castSucc).1 (hcell_lt k) (P.pts_mem_Icc k.succ).2 hL hε
      ((hcell_sub k).trans_le hΔ) hf
    rw [hcell_sub k] at ha_k hpin_k hsol_k; rw [isLocalParaSolution_iff] at hsol_k
    exact ⟨ha_k, hpin_k, hsol_k.1, hsol_k.2⟩
  exact ⟨p, hp_props, (isEpsUnderestimatorOn_iff _ _ _ _).mpr <|
    paraEnvelope_bounds_of_cover hK p f (Set.Icc xLb xUb)
      (fun k ↦ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) ε P.iUnion_Icc
      (fun k x hx ↦ (hp_props k).2.2.1 x hx) (fun k x hx ↦ (hp_props k).2.2.2 x hx)⟩
/-- Unconditional uniform-envelope existence: for `xLb < xUb`, `L > 0`, `ε > 0`, and Lipschitz `f`
on `[xLb, xUb]`, setting `K = max 1 ⌈3 * L * (xUb - xLb) / ε⌉₊` yields `K` endpoint-pinned local
parabolic solutions whose `paraEnvelope` is an `ε`-underestimator on `Set.Icc xLb xUb`. -/
theorem exists_uniform_paraEnvelope_of_lipschitzOnWith {f : ℝ → ℝ} {xLb xUb L ε : ℝ}
    (hlt : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    let K : ℕ := max 1 ⌈3 * L * (xUb - xLb) / ε⌉₊
    have hK : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    let P := IntervalSubdivision.uniform hlt.le K hK
    ∃ p : Fin K → Parabola,
      (∀ k : Fin K,
        (p k).a = -4 * L / ((xUb - xLb) / (K : ℝ)) ∧
          EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
          IsLocalParaSolution f xLb xUb (P.pts k.castSucc) (P.pts k.succ) ε (p k)) ∧
      IsEpsUnderestimatorOn f (paraEnvelope hK p) (Set.Icc xLb xUb) ε := by
  intro K hK P
  have hsub_pos : 0 < xUb - xLb := sub_pos.mpr hlt
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set Δ : ℝ := (xUb - xLb) / (K : ℝ)
  have hceil : 3 * L * (xUb - xLb) / ε ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hΔ_le : Δ ≤ ε / (3 * L) := by
    rw [div_le_div_iff₀ hK_pos (by positivity)]; linarith [(div_le_iff₀ hε).mp hceil]
  have hdiv : intervalLen xLb xUb / Δ = (K : ℝ) := by
    rw [intervalLen_of_le hlt.le]; dsimp [Δ]; field_simp [hsub_pos.ne', hK_pos.ne']
  obtain ⟨_, _, p, hp, hunder⟩ := correctness_outer_loop hlt.le (intervalLen_pos_of_lt hlt) hL hf
    hε (div_pos hsub_pos hK_pos) hΔ_le hK hdiv
  exact ⟨p, fun k ↦ ⟨(hp k).1, (hp k).2.1, (isLocalParaSolution_iff _ _ _ _ _ _ _).mpr
    ⟨(hp k).2.2.1, (hp k).2.2.2⟩⟩, hunder⟩

/-! ### Iterative Outer-Loop Boundary Shifting and Finite Termination -/
/-- Convex-combination boundary shift `lam * tLeft + (1 - lam) * tRight` toward `tLeft`. -/
def convexShift (lam tLeft tRight : ℝ) : ℝ := lam * tLeft + (1 - lam) * tRight
theorem convexShift_def :
    convexShift = fun lam tLeft tRight ↦ lam * tLeft + (1 - lam) * tRight := by rfl
@[simp, grind =] theorem convexShift_apply (lam tLeft tRight : ℝ) :
    convexShift lam tLeft tRight = lam * tLeft + (1 - lam) * tRight := by rfl
/-- For `tLeft < tRight` and `lam ∈ (0, 1)`, `convexShift` lies strictly in `(tLeft, tRight)`. -/
theorem lt_convexShift_and_lt {lam tLeft tRight : ℝ} (ht : tLeft < tRight)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    tLeft < convexShift lam tLeft tRight ∧ convexShift lam tLeft tRight < tRight := by
  rw [convexShift_apply]; exact ⟨by nlinarith [hlam.1, hlam.2], by nlinarith [hlam.1, hlam.2]⟩
/-- Closed-form formula for `r` iterated convex-combination shifts of `tRight` toward `tLeft`. -/
theorem iterate_convexShift (lam tLeft tRight : ℝ) (r : ℕ) :
    (convexShift lam tLeft)^[r] tRight = tLeft + (1 - lam) ^ r * (tRight - tLeft) := by
  induction r with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, convexShift_apply]; ring
private lemma lt_iterate_convexShift {lam tLeft tRight : ℝ} (ht : tLeft < tRight)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) : tLeft < (convexShift lam tLeft)^[r] tRight := by
  rw [iterate_convexShift]
  linarith [mul_pos (pow_pos (show 0 < 1 - lam by linarith [hlam.2]) r) (sub_pos.mpr ht)]
private lemma iterate_convexShift_le_right {lam tLeft tRight : ℝ} (ht : tLeft ≤ tRight)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) : (convexShift lam tLeft)^[r] tRight ≤ tRight := by
  rw [iterate_convexShift]
  have hpow : (1 - lam) ^ r ≤ 1 := pow_le_one₀ (by linarith [hlam.2]) (by linarith [hlam.1])
  nlinarith
/-- For `tLeft ∈ [xLb, xUb)` and Lipschitz `f` on `[xLb, xUb]`, sufficiently many shifts of `xUb`
toward `tLeft` yield a subinterval admitting an endpoint-pinned local parabolic solution. -/
theorem exists_iterate_convexShift_localParaSolution {f : ℝ → ℝ} {xLb xUb L ε lam tLeft : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) (htLeft : tLeft ∈ Set.Ico xLb xUb) :
    ∃ r : ℕ, ∃ p : Parabola,
      IsLocalParaSolution f xLb xUb tLeft ((convexShift lam tLeft)^[r] xUb) ε p ∧
        EndpointPinned f tLeft ((convexShift lam tLeft)^[r] xUb) ε p := by
  have hlim : Filter.Tendsto (fun r : ℕ ↦ (1 - lam) ^ r * (xUb - tLeft))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hlam.2])
      (by linarith [hlam.1])).mul_const (xUb - tLeft)
  obtain ⟨r, hr⟩ :=
    (hlim.eventually (Iic_mem_nhds (show (0 : ℝ) < ε / (3 * L) by positivity))).exists
  obtain ⟨_, hpin, hsol⟩ := isLocalParaSolution_pinnedParabola_neg_four_mul_div htLeft.1
    (lt_iterate_convexShift htLeft.2 hlam r) (iterate_convexShift_le_right htLeft.2.le hlam r)
    hL hε (by rw [iterate_convexShift]; linarith) hf
  exact ⟨r, _, hsol, hpin⟩
/-- Minimal number of convex-combination shifts of `xUb` toward `tLeft` needed for an
endpoint-pinned local parabolic solution to exist (defaulting to `0` if none exists). -/
noncomputable def outerShiftCount (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ p : Parabola,
    IsLocalParaSolution f xLb xUb tLeft ((convexShift lam tLeft)^[r] xUb) ε p ∧
      EndpointPinned f tLeft ((convexShift lam tLeft)^[r] xUb) ε p}
theorem outerShiftCount_def (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) :
    outerShiftCount f xLb xUb ε lam tLeft = sInf {r : ℕ | ∃ p : Parabola,
      IsLocalParaSolution f xLb xUb tLeft ((convexShift lam tLeft)^[r] xUb) ε p ∧
        EndpointPinned f tLeft ((convexShift lam tLeft)^[r] xUb) ε p} := by rfl
/-- Next right breakpoint selected by one outer-loop iteration starting at `tLeft`. -/
noncomputable def outerNextRight (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) : ℝ :=
  (convexShift lam tLeft)^[outerShiftCount f xLb xUb ε lam tLeft] xUb
theorem outerNextRight_def (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) :
    outerNextRight f xLb xUb ε lam tLeft =
      (convexShift lam tLeft)^[outerShiftCount f xLb xUb ε lam tLeft] xUb := by rfl
@[simp, grind =] theorem outerNextRight_apply (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) :
    outerNextRight f xLb xUb ε lam tLeft =
      (convexShift lam tLeft)^[outerShiftCount f xLb xUb ε lam tLeft] xUb := by rfl
/-- Endpoint-pinned local parabolic solution selected on `[tLeft, outerNextRight ... tLeft]`. -/
noncomputable def outerStepParabola (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) : Parabola :=
  @Classical.epsilon Parabola ⟨⟨0, 0, 0⟩⟩ fun p ↦
    IsLocalParaSolution f xLb xUb tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p ∧
      EndpointPinned f tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p
theorem outerStepParabola_def (f : ℝ → ℝ) (xLb xUb ε lam tLeft : ℝ) :
    outerStepParabola f xLb xUb ε lam tLeft = @Classical.epsilon Parabola ⟨⟨0, 0, 0⟩⟩ fun p ↦
      IsLocalParaSolution f xLb xUb tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p ∧
        EndpointPinned f tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p := by rfl
/-- On `[tLeft, outerNextRight ... tLeft]` for `tLeft ∈ [xLb, xUb)`, `outerNextRight` lies in
`(tLeft, xUb]` and `outerStepParabola` is an endpoint-pinned local parabolic solution. -/
theorem outerStepParabola_spec {f : ℝ → ℝ} {xLb xUb L ε lam tLeft : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) (htLeft : tLeft ∈ Set.Ico xLb xUb) :
    tLeft < outerNextRight f xLb xUb ε lam tLeft ∧ outerNextRight f xLb xUb ε lam tLeft ≤ xUb ∧
      IsLocalParaSolution f xLb xUb tLeft (outerNextRight f xLb xUb ε lam tLeft) ε
        (outerStepParabola f xLb xUb ε lam tLeft) ∧
      EndpointPinned f tLeft (outerNextRight f xLb xUb ε lam tLeft) ε
        (outerStepParabola f xLb xUb ε lam tLeft) := by
  obtain ⟨r, hr⟩ := exists_iterate_convexShift_localParaSolution hL hε hlam hf htLeft
  let S : Set ℕ := {r : ℕ | ∃ p : Parabola,
    IsLocalParaSolution f xLb xUb tLeft ((convexShift lam tLeft)^[r] xUb) ε p ∧
      EndpointPinned f tLeft ((convexShift lam tLeft)^[r] xUb) ε p}
  have hp_ex : ∃ p : Parabola,
      IsLocalParaSolution f xLb xUb tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p ∧
        EndpointPinned f tLeft (outerNextRight f xLb xUb ε lam tLeft) ε p := by
    rw [outerNextRight_apply, outerShiftCount_def]; exact Nat.sInf_mem (s := S) ⟨r, hr⟩
  exact ⟨lt_iterate_convexShift htLeft.2 hlam _, iterate_convexShift_le_right htLeft.2.le hlam _,
    by rw [outerStepParabola_def]; exact Classical.epsilon_spec hp_ex⟩
/-- Uniform step-progress lower bound: for `tLeft ∈ [xLb, xUb)`, `outerNextRight` either hits
`xUb` or advances past `tLeft` by strictly more than `(1 - lam) * (ε / (3 * L))`. -/
theorem outerNextRight_eq_or_sub_gt {f : ℝ → ℝ} {xLb xUb L ε lam tLeft : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) (htLeft : tLeft ∈ Set.Ico xLb xUb) :
    outerNextRight f xLb xUb ε lam tLeft = xUb ∨
      (1 - lam) * (ε / (3 * L)) < outerNextRight f xLb xUb ε lam tLeft - tLeft := by
  set rStar : ℕ := outerShiftCount f xLb xUb ε lam tLeft with hrStar
  rcases Nat.eq_zero_or_pos rStar with hr0 | hr_pos
  · exact Or.inl (by rw [outerNextRight_apply, ← hrStar, hr0, Function.iterate_zero_apply])
  · right
    have hprev_gt : ε / (3 * L) < (1 - lam) ^ (rStar - 1) * (xUb - tLeft) := by
      by_contra hnot; push Not at hnot
      obtain ⟨_, hpin, hsol⟩ := isLocalParaSolution_pinnedParabola_neg_four_mul_div htLeft.1
        (lt_iterate_convexShift htLeft.2 hlam (rStar - 1))
        (iterate_convexShift_le_right htLeft.2.le hlam (rStar - 1)) hL hε
        (by rw [iterate_convexShift]; linarith) hf
      have hle : rStar ≤ rStar - 1 := by
        rw [hrStar, outerShiftCount_def]; exact Nat.sInf_le ⟨_, hsol, hpin⟩
      omega
    have hmul := mul_lt_mul_of_pos_left hprev_gt (show 0 < 1 - lam by linarith [hlam.2])
    have hpow : (1 - lam) * ((1 - lam) ^ (rStar - 1) * (xUb - tLeft)) =
        (1 - lam) ^ rStar * (xUb - tLeft) := by
      conv_rhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
      ring
    rw [outerNextRight_apply, ← hrStar, iterate_convexShift]; linarith
/-- Iterative breakpoint sequence generated by the outer loop starting from `t_0 = xLb` and
applying `outerNextRight` while `t_i < xUb` (stabilizing at `xUb` once reached). -/
noncomputable def outerLoopNode (f : ℝ → ℝ) (xLb xUb ε lam : ℝ) : ℕ → ℝ
  | 0 => xLb
  | i + 1 =>
    let t := outerLoopNode f xLb xUb ε lam i
    if t < xUb then outerNextRight f xLb xUb ε lam t else xUb
@[simp, grind =] theorem outerLoopNode_zero (f : ℝ → ℝ) (xLb xUb ε lam : ℝ) :
    outerLoopNode f xLb xUb ε lam 0 = xLb := by rfl
@[simp, grind =] theorem outerLoopNode_succ (f : ℝ → ℝ) (xLb xUb ε lam : ℝ) (i : ℕ) :
    outerLoopNode f xLb xUb ε lam (i + 1) =
      if outerLoopNode f xLb xUb ε lam i < xUb
      then outerNextRight f xLb xUb ε lam (outerLoopNode f xLb xUb ε lam i) else xUb := by rfl

section OuterLoopTermination
variable {f : ℝ → ℝ} {xLb xUb L ε lam : ℝ}
private lemma outerLoopNode_mem_Icc (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb))
    (i : ℕ) : outerLoopNode f xLb xUb ε lam i ∈ Set.Icc xLb xUb := by
  induction i with
  | zero => exact ⟨le_rfl, hdom.le⟩
  | succ n ih =>
    rw [outerLoopNode_succ]; split_ifs with hlt
    · obtain ⟨h1, h2, _, _⟩ := outerStepParabola_spec hL hε hlam hf ⟨ih.1, hlt⟩
      exact ⟨ih.1.trans h1.le, h2⟩
    · exact ⟨hdom.le, le_rfl⟩
private lemma outerLoopNode_monotone (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    Monotone (outerLoopNode f xLb xUb ε lam) :=
  monotone_nat_of_le_succ fun i ↦ by
    have hmem := outerLoopNode_mem_Icc hdom hL hε hlam hf i
    rw [outerLoopNode_succ]; split_ifs with hlt
    · exact (outerStepParabola_spec hL hε hlam hf ⟨hmem.1, hlt⟩).1.le
    · exact hmem.2
private lemma outerLoopNode_progress_of_lt (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) {m : ℕ}
    (hm : outerLoopNode f xLb xUb ε lam m < xUb) :
    (m : ℝ) * ((1 - lam) * (ε / (3 * L))) ≤ outerLoopNode f xLb xUb ε lam m - xLb := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hn_lt := (outerLoopNode_monotone hdom hL hε hlam hf (Nat.le_succ n)).trans_lt hm
    have hih := ih hn_lt
    have hn_mem := outerLoopNode_mem_Icc hdom hL hε hlam hf n
    have hsucc : outerLoopNode f xLb xUb ε lam (n + 1) =
        outerNextRight f xLb xUb ε lam (outerLoopNode f xLb xUb ε lam n) := by
      rw [outerLoopNode_succ, ite_eq_left_iff.mpr fun h ↦ absurd hn_lt h]
    rcases outerNextRight_eq_or_sub_gt hL hε hlam hf ⟨hn_mem.1, hn_lt⟩ with heq | hgt
    · rw [hsucc, heq] at hm; exact absurd hm (lt_irrefl xUb)
    · rw [hsucc, Nat.cast_add, Nat.cast_one, add_one_mul]; linarith
private lemma outerLoopNode_ceil_eq_xUb (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    outerLoopNode f xLb xUb ε lam ⌈(xUb - xLb) / ((1 - lam) * (ε / (3 * L)))⌉₊ = xUb := by
  set δ : ℝ := (1 - lam) * (ε / (3 * L))
  have hδ_pos : 0 < δ := mul_pos (by linarith [hlam.2]) (by positivity)
  set M : ℕ := ⌈(xUb - xLb) / δ⌉₊
  by_contra hne
  have hlt := lt_of_le_of_ne (outerLoopNode_mem_Icc hdom hL hε hlam hf M).2 hne
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hdom) hδ_pos)
  have hprev_lt := (outerLoopNode_monotone hdom hL hε hlam hf (Nat.sub_le M 1)).trans_lt hlt
  have hprog := outerLoopNode_progress_of_lt hdom hL hε hlam hf hprev_lt
  have hn_mem := outerLoopNode_mem_Icc hdom hL hε hlam hf (M - 1)
  have hsucc : outerLoopNode f xLb xUb ε lam M =
      outerNextRight f xLb xUb ε lam (outerLoopNode f xLb xUb ε lam (M - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM_pos, outerLoopNode_succ]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hprev_lt h
  rcases outerNextRight_eq_or_sub_gt hL hε hlam hf ⟨hn_mem.1, hprev_lt⟩ with heq | hgt
  · exact hne (hsucc.trans heq)
  · have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
    have hMδ : (M : ℝ) * δ = ((M - 1 : ℕ) : ℝ) * δ + δ := by rw [← hcast]; ring
    linarith [(div_le_iff₀ hδ_pos).mp (Nat.le_ceil ((xUb - xLb) / δ)), hprog, hsucc, hgt, hlt]
/-- Finite interval subdivision produced by running the iterative outer loop until `t_K = xUb`. -/
noncomputable def outerLoopSubdivision (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) : IntervalSubdivision xLb xUb :=
  let S : Set ℕ := {K : ℕ | outerLoopNode f xLb xUb ε lam K = xUb}
  have hK_eq : outerLoopNode f xLb xUb ε lam (sInf S) = xUb :=
    Nat.sInf_mem (s := S) ⟨_, outerLoopNode_ceil_eq_xUb hdom hL hε hlam hf⟩
  { n := sInf S
    hn := Nat.pos_of_ne_zero fun h0 ↦ hdom.ne ((outerLoopNode_zero f xLb xUb ε lam).symm.trans
      (h0 ▸ hK_eq))
    pts := fun i ↦ outerLoopNode f xLb xUb ε lam i
    monotone := fun _ _ hij ↦ outerLoopNode_monotone hdom hL hε hlam hf hij
    pts_zero := outerLoopNode_zero f xLb xUb ε lam, pts_last := hK_eq }
@[simp, grind =] theorem outerLoopSubdivision_pts (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb))
    (i : Fin ((outerLoopSubdivision hdom hL hε hlam hf).n + 1)) :
    (outerLoopSubdivision hdom hL hε hlam hf).pts i = outerLoopNode f xLb xUb ε lam i := by rfl
/-- Endpoint-pinned local parabolic solutions computed by the outer loop on each cell. -/
noncomputable def outerLoopParabolas (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    Fin (outerLoopSubdivision hdom hL hε hlam hf).n → Parabola := fun k ↦
  outerStepParabola f xLb xUb ε lam ((outerLoopSubdivision hdom hL hε hlam hf).pts k.castSucc)
theorem outerLoopParabolas_def (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    outerLoopParabolas hdom hL hε hlam hf = fun k ↦ outerStepParabola f xLb xUb ε lam
      ((outerLoopSubdivision hdom hL hε hlam hf).pts k.castSucc) := by rfl
@[simp, grind =] theorem outerLoopParabolas_apply (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb))
    (k : Fin (outerLoopSubdivision hdom hL hε hlam hf).n) :
    outerLoopParabolas hdom hL hε hlam hf k = outerStepParabola f xLb xUb ε lam
      ((outerLoopSubdivision hdom hL hε hlam hf).pts k.castSucc) := by rfl
/-- Finite-termination and global-correctness guarantee for the iterative outer loop: it stops in
at most `⌈(xUb - xLb) / ((1 - lam) * (ε / (3 * L)))⌉₊` steps with strictly increasing breakpoints
covering `[xLb, xUb]`, endpoint-pinned local parabolic solutions, and an `ε`-underestimator. -/
theorem correctness_method_outerLoop (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hf : LipschitzOnWith ⟨L, hL.le⟩ f (Set.Icc xLb xUb)) :
    let P := outerLoopSubdivision hdom hL hε hlam hf
    let p := outerLoopParabolas hdom hL hε hlam hf
    StrictMono P.pts ∧ P.n ≤ ⌈(xUb - xLb) / ((1 - lam) * (ε / (3 * L)))⌉₊ ∧
      (⋃ k : Fin P.n, Set.Icc (P.pts k.castSucc) (P.pts k.succ)) = Set.Icc xLb xUb ∧
      (∀ k : Fin P.n, P.pts k.succ = outerNextRight f xLb xUb ε lam (P.pts k.castSucc)) ∧
      (∀ k : Fin P.n,
        IsLocalParaSolution f xLb xUb (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
          EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k)) ∧
      IsEpsUnderestimatorOn f (paraEnvelope P.hn p) (Set.Icc xLb xUb) ε := by
  set P := outerLoopSubdivision hdom hL hε hlam hf
  set p := outerLoopParabolas hdom hL hε hlam hf
  have hk_node_lt : ∀ k : Fin P.n, outerLoopNode f xLb xUb ε lam k < xUb := fun k ↦
    lt_of_le_of_ne (outerLoopNode_mem_Icc hdom hL hε hlam hf k).2
      fun heq ↦ k.isLt.not_ge (Nat.sInf_le (s := {K | outerLoopNode f xLb xUb ε lam K = xUb}) heq)
  have hk_lt_xUb : ∀ k : Fin P.n, P.pts k.castSucc < xUb := fun k ↦ by
    rw [outerLoopSubdivision_pts, Fin.val_castSucc]; exact hk_node_lt k
  have hstep_eq : ∀ k : Fin P.n,
      P.pts k.succ = outerNextRight f xLb xUb ε lam (P.pts k.castSucc) := fun k ↦ by
    rw [outerLoopSubdivision_pts, Fin.val_succ, outerLoopNode_succ,
      ite_eq_left_iff.mpr fun h ↦ absurd (hk_node_lt k) h, outerLoopSubdivision_pts,
      Fin.val_castSucc]
  have hstep_lt : ∀ k : Fin P.n, P.pts k.castSucc < P.pts k.succ := fun k ↦ by
    rw [hstep_eq k]
    exact (outerStepParabola_spec hL hε hlam hf ⟨(P.pts_mem_Icc k.castSucc).1, hk_lt_xUb k⟩).1
  have hp_spec : ∀ k : Fin P.n,
      IsLocalParaSolution f xLb xUb (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
        EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k) := fun k ↦ by
    have hspec := outerStepParabola_spec hL hε hlam hf ⟨(P.pts_mem_Icc k.castSucc).1, hk_lt_xUb k⟩
    dsimp [p]; rw [outerLoopParabolas_apply, hstep_eq k]; exact ⟨hspec.2.2.1, hspec.2.2.2⟩
  refine ⟨Fin.strictMono_iff_lt_succ.mpr hstep_lt,
    Nat.sInf_le (s := {K | outerLoopNode f xLb xUb ε lam K = xUb})
      (outerLoopNode_ceil_eq_xUb hdom hL hε hlam hf),
    P.iUnion_Icc, hstep_eq, hp_spec, (isEpsUnderestimatorOn_iff _ _ _ _).mpr ?_⟩
  exact paraEnvelope_bounds_of_cover P.hn p f (Set.Icc xLb xUb)
    (fun k ↦ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) ε P.iUnion_Icc
    (fun k x hx ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hp_spec k).1).1 x hx)
    (fun k x hx ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hp_spec k).1).2 x hx)
end OuterLoopTermination

/-! ### End-to-End Composition of the Outer Loop with the Inner-Loop Subroutine -/

/-- Extracts the computed or limiting parabola from `InnerLoopOutcome`, or `none` if infeasible. -/
def InnerLoopOutcome.parabola? : InnerLoopOutcome → Option Parabola
  | .returned _ p => some p
  | .converged p => some p
  | .infeasible _ => none
@[simp, grind =] theorem InnerLoopOutcome.parabola?_returned (l : ℕ) (p : Parabola) :
    (InnerLoopOutcome.returned l p).parabola? = some p := by rfl
@[simp, grind =] theorem InnerLoopOutcome.parabola?_converged (p : Parabola) :
    (InnerLoopOutcome.converged p).parabola? = some p := by rfl
@[simp, grind =] theorem InnerLoopOutcome.parabola?_infeasible (l : ℕ) :
    (InnerLoopOutcome.infeasible l).parabola? = none := by rfl

/-- Exact specification of `(innerLoopRun ...).parabola?`: it returns `none` iff no endpoint-pinned
local parabolic solution exists, and every `some p` is an endpoint-pinned local solution. -/
theorem innerLoopRun_parabola?_spec {f : ℝ → ℝ} {f'Lb f'Ub xLb xUb tLb tUb ε : ℝ}
    (hL : xLb ≤ tLb) (ht : tLb < tUb) (hU : tUb ≤ xUb) (hε : 0 < ε)
    (hf : ContinuousOn f (Set.Icc xLb xUb))
    (hf'Lb : HasDerivWithinAt f f'Lb (Set.Icc tLb tUb) tLb)
    (hf'Ub : HasDerivWithinAt f f'Ub (Set.Icc tLb tUb) tUb) :
    ((innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε).parabola? = none ↔
      ¬ ∃ p, IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) ∧
    (∀ p : Parabola, (innerLoopRun f f'Lb f'Ub xLb xUb tLb tUb ε).parabola? = some p →
      IsLocalParaSolution f xLb xUb tLb tUb ε p ∧ EndpointPinned f tLb tUb ε p) := by
  obtain ⟨hfeas, hinfeas⟩ := correctness_inner_loop hL ht hU hε hf hf'Lb hf'Ub
  refine ⟨⟨fun hnone hex ↦ ?_, fun hno ↦ ?_⟩, fun p hsome ↦ ?_⟩
  · rcases hfeas hex with ⟨_, _, hret, _⟩ | ⟨_, hconv, _⟩
    · simp [hret] at hnone
    · simp [hconv] at hnone
  · obtain ⟨_, hl, _⟩ := hinfeas hno; simp [hl]
  · by_cases hex : ∃ q, IsLocalParaSolution f xLb xUb tLb tUb ε q ∧ EndpointPinned f tLb tUb ε q
    · rcases hfeas hex with ⟨_, q, hret, _, _, hsol, hpin⟩ | ⟨q, hconv, hsol, hpin, _⟩
      · rw [hret, InnerLoopOutcome.parabola?_returned, Option.some.injEq] at hsome
        exact hsome ▸ ⟨hsol, hpin⟩
      · rw [hconv, InnerLoopOutcome.parabola?_converged, Option.some.injEq] at hsome
        exact hsome ▸ ⟨hsol, hpin⟩
    · obtain ⟨_, hl, _⟩ := hinfeas hex; simp [hl] at hsome

/-- End-to-end correctness of the combined inner-outer parabolic relaxation method on `[xLb, xUb]`
for differentiable `f` with derivative bounded by `L > 0`: the outer loop rejects each shift
`r < outerShiftCount` via `innerLoopRun = .infeasible _` and extracts valid parabolas directly from
`innerLoopRun` on each cell of `outerLoopSubdivision` yielding an `ε`-underestimator envelope. -/
theorem outerLoop_innerLoopRun_correctness {f f' : ℝ → ℝ} {xLb xUb L ε lam : ℝ}
    (hdom : xLb < xUb) (hL : 0 < L) (hε : 0 < ε) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hf' : ∀ x ∈ Set.Icc xLb xUb, HasDerivWithinAt f (f' x) (Set.Icc xLb xUb) x)
    (hbdd : ∀ x ∈ Set.Icc xLb xUb, |f' x| ≤ L) :
    let hf := lipschitzOnWith_Icc_of_hasDerivWithinAt_le hL.le hf' hbdd
    let P := outerLoopSubdivision hdom hL hε hlam hf
    (∀ tLeft ∈ Set.Ico xLb xUb, ∀ r < outerShiftCount f xLb xUb ε lam tLeft,
      let tRight := (convexShift lam tLeft)^[r] xUb
      (innerLoopRun f (f' tLeft) (f' tRight) xLb xUb tLeft tRight ε).parabola? = none) ∧
    ∃ p : Fin P.n → Parabola,
      (∀ k : Fin P.n,
        (innerLoopRun f (f' (P.pts k.castSucc)) (f' (P.pts k.succ)) xLb xUb
          (P.pts k.castSucc) (P.pts k.succ) ε).parabola? = some (p k) ∧
        IsLocalParaSolution f xLb xUb (P.pts k.castSucc) (P.pts k.succ) ε (p k) ∧
        EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε (p k)) ∧
      IsEpsUnderestimatorOn f (paraEnvelope P.hn p) (Set.Icc xLb xUb) ε := by
  intro hf P
  obtain ⟨hstrict, _, hcover, _, hp_ex, _⟩ := correctness_method_outerLoop hdom hL hε hlam hf
  refine ⟨fun tLeft htLeft r hr ↦ ?_, ?_⟩
  · set tRight := (convexShift lam tLeft)^[r] xUb
    have ht_lt : tLeft < tRight := lt_iterate_convexShift htLeft.2 hlam r
    have ht_le : tRight ≤ xUb := iterate_convexShift_le_right htLeft.2.le hlam r
    have hsub : Set.Icc tLeft tRight ⊆ Set.Icc xLb xUb := Set.Icc_subset_Icc htLeft.1 ht_le
    refine (innerLoopRun_parabola?_spec htLeft.1 ht_lt ht_le hε hf.continuousOn
      ((hf' tLeft ⟨htLeft.1, htLeft.2.le⟩).mono hsub)
      ((hf' tRight ⟨htLeft.1.trans ht_lt.le, ht_le⟩).mono hsub)).1.mpr fun hex ↦ ?_
    exact hr.not_ge (Nat.sInf_le hex)
  · have hcell : ∀ k : Fin P.n, ∃ q : Parabola,
        (innerLoopRun f (f' (P.pts k.castSucc)) (f' (P.pts k.succ)) xLb xUb
          (P.pts k.castSucc) (P.pts k.succ) ε).parabola? = some q ∧
        IsLocalParaSolution f xLb xUb (P.pts k.castSucc) (P.pts k.succ) ε q ∧
        EndpointPinned f (P.pts k.castSucc) (P.pts k.succ) ε q := fun k ↦ by
      have hL_k := (P.pts_mem_Icc k.castSucc).1
      have hU_k := (P.pts_mem_Icc k.succ).2
      have ht_k := hstrict k.castSucc_lt_succ
      have hsub : Set.Icc (P.pts k.castSucc) (P.pts k.succ) ⊆ Set.Icc xLb xUb :=
        Set.Icc_subset_Icc hL_k hU_k
      obtain ⟨hnone_iff, hsome_spec⟩ := innerLoopRun_parabola?_spec hL_k ht_k hU_k hε
        hf.continuousOn ((hf' _ (P.pts_mem_Icc k.castSucc)).mono hsub)
        ((hf' _ (P.pts_mem_Icc k.succ)).mono hsub)
      cases hopt : (innerLoopRun f (f' (P.pts k.castSucc)) (f' (P.pts k.succ)) xLb xUb
          (P.pts k.castSucc) (P.pts k.succ) ε).parabola? with
      | none => exact absurd ⟨_, hp_ex k⟩ (hnone_iff.mp hopt)
      | some q => exact ⟨q, rfl, hsome_spec q hopt⟩
    choose p hp using hcell
    refine ⟨p, hp, (isEpsUnderestimatorOn_iff _ _ _ _).mpr ?_⟩
    exact paraEnvelope_bounds_of_cover P.hn p f (Set.Icc xLb xUb)
      (fun k ↦ Set.Icc (P.pts k.castSucc) (P.pts k.succ)) ε hcover
      (fun k x hx ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hp k).2.1).1 x hx)
      (fun k x hx ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hp k).2.1).2 x hx)

/-! ### Global Parabolic MINLP Epigraph Relaxations -/
/-- Binary-free epigraph characterization of `IsRelaxFeasible` under `paraEnvelope` surrogates
as the finite quadratic system `(parabolas j k).eval (x (P.varIdx j)) ≤ y j` over `(x, y) ∈ Ω`. -/
theorem UnivariateMINLP.isRelaxFeasible_paraEnvelope_iff {n m : ℕ} (P : UnivariateMINLP n m)
    {K : Fin m → ℕ} (hK : ∀ j, 0 < K j) (parabolas : ∀ j, Fin (K j) → Parabola)
    (Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    P.IsRelaxFeasible (fun j ↦ paraEnvelope (hK j) (parabolas j)) Ω x y ↔
      (∀ j, ∀ k : Fin (K j), (parabolas j k).eval (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω := by
  simp only [UnivariateMINLP.isRelaxFeasible_iff, paraEnvelope_le_iff]
/-- Any global minimizer `(xStar, yStar)` of the binary-free quadratic epigraph relaxation from
`ε`-underestimating `paraEnvelope` surrogates is `ε`-approximately feasible and lower-bounds the
exact MINLP optimum. -/
theorem UnivariateMINLP.para_minimizer_approx_and_lower_bound {n m : ℕ} (P : UnivariateMINLP n m)
    {K : Fin m → ℕ} (hK : ∀ j, 0 < K j) (parabolas : ∀ j, Fin (K j) → Parabola)
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {D : Fin m → Set ℝ} {ε : ℝ}
    {xStar : Fin n → ℝ} {yStar : Fin m → ℝ} (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ D j)
    (hunder : ∀ j, IsEpsUnderestimatorOn (P.nlCon j) (paraEnvelope (hK j) (parabolas j)) (D j) ε)
    (hfeas : (∀ j (k : Fin (K j)), (parabolas j k).eval (xStar (P.varIdx j)) ≤ yStar j) ∧
      (xStar, yStar) ∈ Ω)
    (hopt : ∀ x y,
      ((∀ j (k : Fin (K j)), (parabolas j k).eval (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω) →
      P.obj xStar ≤ P.obj x) :
    (xStar, yStar) ∈ P.approxFeasibleSet Ω ε ∧
      ∀ z ∈ P.exactFeasibleSet Ω, P.obj xStar ≤ P.obj z.1 :=
  P.relax_minimizer_approx_and_lower_bound (fHat := fun j ↦ paraEnvelope (hK j) (parabolas j))
    hdom hunder
    (by rwa [UnivariateMINLP.mem_relaxFeasibleSet_iff, P.isRelaxFeasible_paraEnvelope_iff])
    fun z hz ↦ hopt z.1 z.2
      (by rwa [UnivariateMINLP.mem_relaxFeasibleSet_iff, P.isRelaxFeasible_paraEnvelope_iff] at hz)
/-- End-to-end soundness of binary-free parabolic MINLP relaxations built from local parabolic
solutions across subdivisions `[xLb j, xUb j]`. -/
theorem UnivariateMINLP.subdivision_para_minimizer_approx_and_lower_bound {n m : ℕ}
    (P : UnivariateMINLP n m) {xLb xUb : Fin m → ℝ}
    (S : ∀ j, IntervalSubdivision (xLb j) (xUb j)) (parabolas : ∀ j, Fin (S j).n → Parabola)
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {ε : ℝ} {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hdom : ∀ z ∈ Ω, ∀ j, z.1 (P.varIdx j) ∈ Set.Icc (xLb j) (xUb j))
    (hsol : ∀ j (k : Fin (S j).n), IsLocalParaSolution (P.nlCon j) (xLb j) (xUb j)
      ((S j).pts k.castSucc) ((S j).pts k.succ) ε (parabolas j k))
    (hfeas : (∀ j (k : Fin (S j).n), (parabolas j k).eval (xStar (P.varIdx j)) ≤ yStar j) ∧
      (xStar, yStar) ∈ Ω)
    (hopt : ∀ x y,
      ((∀ j (k : Fin (S j).n), (parabolas j k).eval (x (P.varIdx j)) ≤ y j) ∧ (x, y) ∈ Ω) →
      P.obj xStar ≤ P.obj x) :
    (xStar, yStar) ∈ P.approxFeasibleSet Ω ε ∧
      ∀ z ∈ P.exactFeasibleSet Ω, P.obj xStar ≤ P.obj z.1 := by
  have hunder : ∀ j, IsEpsUnderestimatorOn (P.nlCon j)
      (paraEnvelope (S j).hn (parabolas j)) (Set.Icc (xLb j) (xUb j)) ε := fun j ↦
    (isEpsUnderestimatorOn_iff _ _ _ _).mpr <|
      paraEnvelope_bounds_of_cover (S j).hn (parabolas j) (P.nlCon j) (Set.Icc (xLb j) (xUb j))
        (fun k ↦ Set.Icc ((S j).pts k.castSucc) ((S j).pts k.succ)) ε (S j).iUnion_Icc
        (fun k t ht ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hsol j k)).1 t ht)
        (fun k t ht ↦ ((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hsol j k)).2 t ht)
  exact P.para_minimizer_approx_and_lower_bound (fun j ↦ (S j).hn) parabolas hdom hunder hfeas hopt

/-! ### Trigonometric Benchmark Instantiation on `[0, π]` -/
/-- `Real.sin` is `1`-Lipschitz on `[0, π]`, witnessed via its bounded derivative `Real.cos`. -/
theorem lipschitzOnWith_sin_Icc_zero_pi : LipschitzOnWith 1 Real.sin (Set.Icc 0 Real.pi) :=
  lipschitzOnWith_Icc_of_hasDerivWithinAt_le (f' := Real.cos) zero_le_one
    (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt) (fun x _ ↦ Real.abs_cos_le_one x)
/-- Instantiation of the uniform outer-loop partition theorem on `Real.sin` over `[0, π]` with
`L = 1`, tolerance `ε = 1 / 10`, and `K = 120` subintervals of length `Δ = π / 120 ≤ 1 / 30`. -/
theorem sin_uniform_paraEnvelope_on_zero_pi :
    let P := IntervalSubdivision.uniform Real.pi_pos.le 120 (by decide)
    (∀ k : Fin 120, intervalLen (P.pts k.castSucc) (P.pts k.succ) = Real.pi / 120) ∧
      (⋃ k : Fin 120, Set.Icc (P.pts k.castSucc) (P.pts k.succ)) = Set.Icc 0 Real.pi ∧
      ∃ p : Fin 120 → Parabola,
        (∀ k : Fin 120, (p k).a = -4 * 1 / (Real.pi / 120) ∧
          EndpointPinned Real.sin (P.pts k.castSucc) (P.pts k.succ) (1 / 10) (p k) ∧
          (∀ x ∈ Set.Icc (P.pts k.castSucc) (P.pts k.succ), Real.sin x - 1 / 10 ≤ (p k).eval x) ∧
          (∀ x ∈ Set.Icc 0 Real.pi, (p k).eval x ≤ Real.sin x)) ∧
        IsEpsUnderestimatorOn Real.sin (paraEnvelope (by decide) p) (Set.Icc 0 Real.pi)
          (1 / 10) := by
  have hdiv : intervalLen 0 Real.pi / (Real.pi / 120) = ((120 : ℕ) : ℝ) := by
    rw [intervalLen_of_le Real.pi_pos.le]; field_simp [Real.pi_pos.ne']; norm_num
  exact correctness_outer_loop Real.pi_pos.le (intervalLen_pos_of_lt Real.pi_pos) zero_lt_one
    lipschitzOnWith_sin_Icc_zero_pi (by norm_num) (div_pos Real.pi_pos (by norm_num))
    (by linarith [Real.pi_lt_four]) (by decide) hdiv
/-- Instantiation of the iterative outer loop on `Real.sin` over `[0, π]` with `L = 1`,
`ε = 1 / 10`, and `lam = 1 / 10`, terminating in at most `134` subintervals. -/
theorem sin_outerLoop_on_zero_pi :
    let hlam : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let P := outerLoopSubdivision Real.pi_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) hlam
      lipschitzOnWith_sin_Icc_zero_pi
    let p := outerLoopParabolas Real.pi_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) hlam
      lipschitzOnWith_sin_Icc_zero_pi
    StrictMono P.pts ∧ P.n ≤ 134 ∧
      (∀ k : Fin P.n,
        IsLocalParaSolution Real.sin 0 Real.pi (P.pts k.castSucc) (P.pts k.succ) (1 / 10) (p k) ∧
          EndpointPinned Real.sin (P.pts k.castSucc) (P.pts k.succ) (1 / 10) (p k)) ∧
      IsEpsUnderestimatorOn Real.sin (paraEnvelope P.hn p) (Set.Icc 0 Real.pi) (1 / 10) := by
  intro hlam P p
  obtain ⟨hstrict, hbound, _, _, hp, hunder⟩ :=
    correctness_method_outerLoop Real.pi_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) hlam
      lipschitzOnWith_sin_Icc_zero_pi
  have hceil : ⌈(Real.pi - 0) / ((1 - (1 / 10 : ℝ)) * ((1 / 10 : ℝ) / (3 * 1)))⌉₊ ≤ 134 := by
    refine Nat.ceil_le.mpr ?_; norm_num; linarith [Real.pi_lt_four]
  exact ⟨hstrict, hbound.trans hceil, hp, hunder⟩
/-- Concrete non-vacuity of the parabolic MINLP relaxation for `Real.sin` on `[0, π]`
(`ε = 1 / 10`, `lam = 1 / 10`) with global minimizer `(π / 2, 1)` and sandwiched infimum. -/
theorem sin_minlp_para_relaxation_nonvacuous :
    let hlam : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let S := outerLoopSubdivision Real.pi_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) hlam
      lipschitzOnWith_sin_Icc_zero_pi
    let p := outerLoopParabolas Real.pi_pos zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) hlam
      lipschitzOnWith_sin_Icc_zero_pi
    let M : UnivariateMINLP 1 1 :=
      { obj := fun x ↦ (x 0 - Real.pi / 2) ^ 2, varIdx := fun _ ↦ 0, nlCon := fun _ ↦ Real.sin }
    let Ω : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {z | z.1 0 ∈ Set.Icc 0 Real.pi ∧ z.2 0 ≤ 1}
    let fHat : Fin 1 → ℝ → ℝ := fun _ ↦ paraEnvelope S.hn p
    ((fun _ ↦ Real.pi / 2, fun _ ↦ 1) ∈ M.approxFeasibleSet Ω (1 / 10) ∧
      ∀ z ∈ M.exactFeasibleSet Ω, M.obj (fun _ ↦ Real.pi / 2) ≤ M.obj z.1) ∧
      sInf ((fun z ↦ M.obj z.1) '' M.approxFeasibleSet Ω (1 / 10)) ≤
        sInf ((fun z ↦ M.obj z.1) '' M.relaxFeasibleSet fHat Ω) ∧
      sInf ((fun z ↦ M.obj z.1) '' M.relaxFeasibleSet fHat Ω) ≤
        sInf ((fun z ↦ M.obj z.1) '' M.exactFeasibleSet Ω) := by
  intro hlam S p M Ω fHat; obtain ⟨_, _, hp, hunder⟩ := sin_outerLoop_on_zero_pi
  have hdom_Ω : ∀ z ∈ Ω, ∀ j : Fin 1, z.1 (M.varIdx j) ∈ Set.Icc 0 Real.pi := fun _ hz _ ↦ hz.1
  have hpi_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hexact_pt : (fun _ : Fin 1 ↦ Real.pi / 2, fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      M.exactFeasibleSet Ω := by
    rw [UnivariateMINLP.mem_exactFeasibleSet_iff, UnivariateMINLP.isExactFeasible_iff]
    exact ⟨fun _ ↦ by simp [M, Real.sin_pi_div_two], hpi_mem, le_rfl⟩
  have hfeas_quad : (∀ j (k : Fin S.n), (p k).eval ((fun _ : Fin 1 ↦ Real.pi / 2) (M.varIdx j)) ≤
      (fun _ : Fin 1 ↦ (1 : ℝ)) j) ∧
      ((fun _ : Fin 1 ↦ Real.pi / 2, fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Ω) :=
    ⟨fun _ k ↦ (((isLocalParaSolution_iff _ _ _ _ _ _ _).mp (hp k).1).2 _ hpi_mem).trans
      (by simp [Real.sin_pi_div_two]), hpi_mem, le_rfl⟩
  have hmin := M.subdivision_para_minimizer_approx_and_lower_bound
    (xStar := fun _ ↦ Real.pi / 2) (yStar := fun _ ↦ 1) (fun _ ↦ S) (fun _ ↦ p) hdom_Ω
    (fun _ k ↦ (hp k).1) hfeas_quad fun x _ _ ↦ by simpa [M] using sq_nonneg (x 0 - Real.pi / 2)
  have hbdd : BddBelow ((fun z ↦ M.obj z.1) '' M.approxFeasibleSet Ω (1 / 10)) :=
    ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ sq_nonneg (z.1 0 - Real.pi / 2)⟩
  exact ⟨hmin, M.sInf_approx_le_sInf_relax hdom_Ω (fun _ ↦ hunder) ⟨_, hexact_pt⟩ hbdd,
    M.sInf_relax_le_sInf_exact hdom_Ω (fun _ ↦ hunder) ⟨_, hexact_pt⟩ hbdd⟩
end Papers.arxiv_2603_16505
