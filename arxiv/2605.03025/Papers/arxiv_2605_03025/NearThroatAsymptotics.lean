module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix A Near-Throat Approximation and Exact Unapproximated ODE Asymptotics

Formalizes Appendix A (`\label{app-A}`, `main.tex:392–419`) of Shauvik Biswas, *"Can wormholes
have vanishing Love numbers?"*, `arXiv:2605.03025v2`: `diffOpONear`, `sqrt_one_sub_two_div_eq`,
`sqrt_one_sub_two_div_lt`, `sourceSNearPaper`, `h01NearPaper`, `tendsto_deriv_h01NearPaper_iff`,
`h01NearPaper_eq_laurent`, `exactSolution1`/`2`, throat regularity vs. `homH1`, and large-`x`
asymptotics (`exactLove1 > 1`, `exactLove2 > 1 / 2`, un-cancellable `(ln x) / x^2`).
Source notes: `\label{source-near-thraor-1}` (`main.tex:403–405`) uses `1 - M/r + M^2/r^2`
(`diffOpONear_h01NearPaper`); App. A (`main.tex:418–419`) claims no `1/r^2` term in the exact
large-`r` expansion (`no_laurent_cancel_exactSolution1`/`2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_03025
open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Local Static `ℓ = 2` Axial Operator and Wronskian Factorization -/
/-- Local `ℓ = 2` static axial operator `(1 - 2M/r) h''(r) + (4M/r³ - 6/r²) h(r)`. -/
@[expose] def diffOpONear (M : ℝ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * deriv (deriv h) r + (4 * M / r ^ 3 - 6 / r ^ 2) * h r
/-- Definitional unfolding lemma for `diffOpONear`. -/
theorem diffOpONear_def (M : ℝ) (h : ℝ → ℝ) (r : ℝ) : diffOpONear M h r =
    (1 - 2 * M / r) * deriv (deriv h) r + (4 * M / r ^ 3 - 6 / r ^ 2) * h r := rfl
private lemma deriv_deriv_eq {f f' : ℝ → ℝ} {x f'' : ℝ} (hf1 : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t)
    (hf2 : HasDerivAt f' f'' x) : deriv (deriv f) x = f'' :=
  (Filter.EventuallyEq.deriv_eq (hf1.mono fun _t ht ↦ ht.deriv)).trans hf2.deriv
private lemma diffOpONear_congr {M : ℝ} {f g : ℝ → ℝ} {r : ℝ} (heq : f =ᶠ[𝓝 r] g) :
    diffOpONear M f r = diffOpONear M g r := by
  rw [diffOpONear_def, diffOpONear_def, heq.deriv.deriv_eq, heq.eq_of_nhds]
private lemma tendsto_nhdsGT_eq {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousAt f a) (hab : f a = b) :
    Tendsto f (𝓝[>] a) (𝓝 b) := hab ▸ hf.tendsto.mono_left nhdsWithin_le_nhds
private lemma hasDerivAt_poly3 (f : ℝ → ℝ) (a b c d x : ℝ) (hf : ∀ t, f t = a * t ^ 3 + b * t ^ 2
    + c * t + d) : HasDerivAt f (3 * a * x ^ 2 + 2 * b * x + c) x := (((((hasDerivAt_pow 3
  x).const_mul a).fun_add ((hasDerivAt_pow 2 x).const_mul b)).fun_add ((hasDerivAt_id'
  x).const_mul c)).add_const d).congr_of_eventuallyEq (Eventually.of_forall hf) |>.congr_deriv
  (by norm_num; ring)
private lemma hasDerivAt_poly2 (f : ℝ → ℝ) (a b c x : ℝ) (hf : ∀ t, f t = a * t ^ 2 + b * t + c) :
    HasDerivAt f (2 * a * x + b) x :=
  (hasDerivAt_poly3 f 0 a b c x fun t ↦ by rw [hf t]; ring).congr_deriv (by ring)
private lemma hasDerivAt_div_id (a : ℝ) {r : ℝ} (hr0 : r ≠ 0) : HasDerivAt (fun t : ℝ ↦ a / t)
    (-a / r ^ 2) r := ((hasDerivAt_const r a).fun_div (hasDerivAt_id' r) hr0).congr_deriv (by ring)
private lemma hasDerivAt_div_sq (a : ℝ) {r : ℝ} (hr0 : r ≠ 0) : HasDerivAt (fun t : ℝ ↦ a / t ^ 2)
    (-2 * a / r ^ 3) r := ((hasDerivAt_const r a).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2
  hr0)).congr_deriv (by field_simp [hr0]; ring)
private lemma abs_poly3_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c0 c1 c2 c3 : ℝ) :
    |c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3| ≤ |c0| + |c1| + |c2| + |c3| := by
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le
    _ _) le_rfl)) le_rfl)).trans ?_; simp only [abs_mul, abs_pow, abs_of_nonneg hu0]
  nlinarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg c3, pow_le_one₀ (n := 2) hu0 hu1,
    pow_le_one₀ (n := 3) hu0 hu1]
private lemma c2_hasDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f t) t) ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ⟨(hf.eventually (by norm_num)).mono fun _t ht ↦ (ht.differentiableAt (by norm_num)).hasDerivAt,
    ((hf.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt⟩

/-- Dimensionless radial rescaling `t ↦ c * H (t / M)` for `diffOpONear` when `M ≠ 0`. -/
theorem diffOpONear_comp_div {M c r : ℝ} (hM : M ≠ 0) {H : ℝ → ℝ} (hH : ContDiffAt ℝ 2 H (r / M)) :
    diffOpONear M (fun t ↦ c * H (t / M)) r = (c / M ^ 2) * diffOpONear 1 H (r / M) := by
  obtain ⟨hH1, hH2⟩ := c2_hasDeriv hH
  have hd_in : ∀ᶠ t in 𝓝 r, HasDerivAt (fun s ↦ c * H (s / M)) (c * (deriv H (t / M) * (1 / M)))
      t := ((continuous_id.div_const M).continuousAt.eventually hH1).mono fun t ht ↦ by
    simpa [Function.comp_def] using (ht.comp t ((hasDerivAt_id' t).div_const M)).const_mul c
  rw [diffOpONear_def, diffOpONear_def, deriv_deriv_eq hd_in (by simpa [Function.comp_def] using
    ((hH2.comp r ((hasDerivAt_id' r).div_const M)).mul_const (1 / M)).const_mul c)]; field_simp [hM]

/-- Homogeneous growing `ℓ = 2` solution `homH0 x = x² (x - 2)` in `x = r / M`. -/
@[expose] def homH0 (x : ℝ) : ℝ := x ^ 2 * (x - 2)
/-- Definitional unfolding lemma for `homH0`. -/
theorem homH0_def (x : ℝ) : homH0 x = x ^ 2 * (x - 2) := rfl
private lemma homH0_pos {x : ℝ} (hx : 2 < x) : 0 < homH0 x := by
  rw [homH0_def]; exact mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
private lemma contDiff_homH0 : ContDiff ℝ ∞ homH0 := by unfold homH0; fun_prop
private lemma hasDerivAt_homH0 (x : ℝ) : HasDerivAt homH0 (3 * x ^ 2 - 4 * x) x :=
  (((hasDerivAt_pow 2 x).fun_mul ((hasDerivAt_id' x).sub_const 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (homH0_def t).symm)).congr_deriv (by norm_num; ring)
/-- `homH0` lies in the kernel of `diffOpONear 1` away from `x = 0`. -/
theorem diffOpONear_homH0 {x : ℝ} (hx : x ≠ 0) : diffOpONear 1 homH0 x = 0 := by
  rw [diffOpONear_def, (hasDerivAt_poly2 (deriv homH0) 3 (-4) 0 x fun t ↦ by
    rw [(hasDerivAt_homH0 t).deriv]; ring).deriv, homH0_def]; field_simp [hx]; ring
/-- Exact Wronskian factorization of `diffOpONear 1 (homH0 * u)` for `C²` `u` at `x > 2`. -/
theorem diffOpONear_homH0_mul {u : ℝ → ℝ} {x : ℝ} (hx : 2 < x) (hu : ContDiffAt ℝ 2 u x) :
    diffOpONear 1 (fun t ↦ homH0 t * u t) x =
      (1 / x ^ 3) * deriv (fun t ↦ homH0 t ^ 2 * deriv u t) x := by
  obtain ⟨hu1, hu2⟩ := c2_hasDeriv hu
  have hsq : HasDerivAt (fun t ↦ homH0 t ^ 2) (2 * homH0 x * (3 * x ^ 2 - 4 * x)) x := by
    simpa [Pi.pow_def] using (hasDerivAt_homH0 x).pow 2
  rw [diffOpONear_def, deriv_deriv_eq (hu1.mono fun t ht ↦ (hasDerivAt_homH0 t).fun_mul ht)
    (((hasDerivAt_poly2 (fun t : ℝ ↦ 3 * t ^ 2 - 4 * t) 3 (-4) 0 x fun _t ↦ by ring).fun_mul
      hu1.self_of_nhds).fun_add ((hasDerivAt_homH0 x).fun_mul hu2)), (hsq.fun_mul hu2).deriv,
    homH0_def]; field_simp [show x ≠ 0 by linarith]; ring

/-! ### 2. Near-Throat Approximation (`\label{Key-approximation-1}`–`\label{regularity-near}`) -/
/-- Exact algebraic identity `√(1 - 2M/r) = √((1 - M/r)² - M²/r²)` (`\label{Key-approximation-1}`,
`main.tex:395`). -/
theorem sqrt_one_sub_two_div_eq (M r : ℝ) :
    Real.sqrt (1 - 2 * M / r) = Real.sqrt ((1 - M / r) ^ 2 - M ^ 2 / r ^ 2) := by congr 1; ring
/-- Surrogate upper bound for `0 < M` and `2 * M < r`: `Real.sqrt (1 - 2 * M / r) < 1 - M / r`. -/
theorem sqrt_one_sub_two_div_lt {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    Real.sqrt (1 - 2 * M / r) < 1 - M / r := by
  rw [Real.sqrt_lt' (by rw [sub_pos, div_lt_one (by linarith)]; linarith), show 1 - 2 * M / r =
    (1 - M / r) ^ 2 - M ^ 2 / r ^ 2 by ring]
  exact sub_lt_self _ (div_pos (pow_pos hM 2) (pow_pos (by linarith) 2))
/-- Near-throat approximated source term `sourceSNearPaper`. -/
@[expose] def sourceSNearPaper (A M r : ℝ) : ℝ :=
  A * M * (1 - 4 * M / r) * (1 - M / r + M ^ 2 / r ^ 2)
/-- Definitional unfolding lemma for `sourceSNearPaper`. -/
theorem sourceSNearPaper_def (A M r : ℝ) :
    sourceSNearPaper A M r = A * M * (1 - 4 * M / r) * (1 - M / r + M ^ 2 / r ^ 2) := rfl
/-- Near-throat approximated particular-plus-homogeneous solution `h01NearPaper`. -/
@[expose] def h01NearPaper (A M c1 c2 r : ℝ) : ℝ := c1 * r ^ 3 * (1 - 2 * M / r) +
  (39 * A / 72 - 3 * c2 / (24 * M ^ 5)) * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r) +
  c2 / (24 * r * M ^ 5) * (4 * M ^ 4 + 4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) +
  (A / 72) * (58 * r ^ 3 - 56 * M * r ^ 2 - 18 * M ^ 2 * r - 72 * M ^ 3)
/-- Definitional unfolding lemma for `h01NearPaper`. -/
theorem h01NearPaper_def (A M c1 c2 r : ℝ) : h01NearPaper A M c1 c2 r =
    c1 * r ^ 3 * (1 - 2 * M / r) + (39 * A / 72 - 3 * c2 / (24 * M ^ 5)) * r ^ 3 *
      (1 - 2 * M / r) * Real.log (1 - 2 * M / r) + c2 / (24 * r * M ^ 5) * (4 * M ^ 4 +
      4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) + (A / 72) * (58 * r ^ 3 -
      56 * M * r ^ 2 - 18 * M ^ 2 * r - 72 * M ^ 3) := rfl
private lemma hasDerivAt_log_one_sub_two_div {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun t ↦ Real.log (1 - 2 * M / t)) (2 * M / (r * (r - 2 * M))) r := by
  refine (((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_div_id (2 * M) (by linarith))).log
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr hr)).ne').congr_deriv ?_
  field_simp [show r ≠ 0 by linarith, show r - 2 * M ≠ 0 by linarith]; ring
private def logPoly (M K a3 a2 a1 a0 am1 t : ℝ) : ℝ := K * (t ^ 3 - 2 * M * t ^ 2) *
  Real.log (1 - 2 * M / t) + (a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) + am1 / t
private lemma hasDerivAt_logPoly (M K a3 a2 a1 a0 am1 : ℝ) {r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (logPoly M K a3 a2 a1 a0 am1) (K * ((3 * r ^ 2 - 4 * M * r) * Real.log (1 - 2 * M
      / r) + 2 * M * r) + (3 * a3 * r ^ 2 + 2 * a2 * r + a1 - am1 / r ^ 2)) r := by
  have hr0 : r ≠ 0 := by linarith
  exact ((((((hasDerivAt_poly3 _ 1 (-2 * M) 0 0 r fun _t ↦ rfl).fun_mul
    (hasDerivAt_log_one_sub_two_div hM hr)).const_mul K).fun_add (hasDerivAt_poly3 _ a3 a2 a1
    a0 r fun _t ↦ rfl)).fun_add (hasDerivAt_div_id am1 hr0)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp [logPoly]; ring)).congr_deriv
    (by field_simp [hr0, show r - 2 * M ≠ 0 by linarith]; ring)
private lemma diffOpONear_logPoly (M K a3 a2 a1 a0 am1 : ℝ) {r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    diffOpONear M (logPoly M K a3 a2 a1 a0 am1) r = (1 - 2 * M / r) * (K * ((3 * r ^ 2 - 4 * M * r)
      * (2 * M / (r * (r - 2 * M))) + 2 * M) + (6 * a3 * r + 2 * a2 + 2 * am1 / r ^ 3)) +
      (4 * M / r ^ 3 - 6 / r ^ 2) * (a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 + am1 / r) := by
  have hr0 : r ≠ 0 := by linarith
  have hd2 := ((((hasDerivAt_poly2 _ 3 (-4 * M) 0 r fun _t ↦ rfl).fun_mul
    (hasDerivAt_log_one_sub_two_div hM hr)).fun_add ((hasDerivAt_id' r).const_mul
    (2 * M))).const_mul K).fun_add ((hasDerivAt_poly2 _ (3 * a3) (2 * a2) a1 r fun _t ↦
    rfl).fun_sub (hasDerivAt_div_sq am1 hr0))
  rw [diffOpONear_def, deriv_deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _t ht ↦
    hasDerivAt_logPoly M K a3 a2 a1 a0 am1 hM ht) (hd2.congr_of_eventuallyEq (Eventually.of_forall
    fun _t ↦ by ring)), logPoly]; field_simp [hr0, show r - 2 * M ≠ 0 by linarith]; ring
private lemma h01NearPaper_eq_logPoly {A M c1 c2 r : ℝ} (hM : M ≠ 0) (hr : r ≠ 0) :
    h01NearPaper A M c1 c2 r = logPoly M (39 * A / 72 - 3 * c2 / (24 * M ^ 5)) (c1 + 58 * A / 72)
      (-2 * c1 * M - c2 / (4 * M ^ 4) - 56 * A * M / 72) (c2 / (4 * M ^ 3) - 18 * A * M ^ 2 / 72)
      (c2 / (6 * M ^ 2) - A * M ^ 3) (c2 / (6 * M)) r := by
  rw [h01NearPaper_def, logPoly]; field_simp [hM, hr]; ring
/-- Exact verification that `h01NearPaper` solves `diffOpONear M h r = sourceSNearPaper A M r`. -/
theorem diffOpONear_h01NearPaper {A M c1 c2 r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    diffOpONear M (h01NearPaper A M c1 c2) r = sourceSNearPaper A M r := by
  have hr0 : r ≠ 0 := by linarith
  rw [diffOpONear_congr ((eventually_ne_nhds hr0).mono fun _t ht ↦ h01NearPaper_eq_logPoly hM.ne'
    ht), diffOpONear_logPoly _ _ _ _ _ _ _ hM hr, sourceSNearPaper_def]
  field_simp [hM.ne', hr0, show r - 2 * M ≠ 0 by linarith]; ring

/-- Under `39 * A * M ^ 5 = 9 * c2`, `h01NearPaper` has zero `r ^ (-2)` Love-number coefficient. -/
theorem h01NearPaper_eq_laurent {A M c1 c2 r : ℝ} (hM : 0 < M) (hr : r ≠ 0)
    (hreg : 39 * A * M ^ 5 = 9 * c2) : h01NearPaper A M c1 c2 r = (c1 + 29 * A / 36) * r ^ 3 -
      (2 * c1 + 67 * A / 36) * M * r ^ 2 + (5 * A / 6) * M ^ 2 * r - (5 * A / 18) * M ^ 3 +
      (13 * A / 18) * M ^ 4 / r := by
  rw [h01NearPaper_def, show c2 = 13 / 3 * A * M ^ 5 by linarith]; field_simp [hM.ne', hr]; ring
private lemma not_tendsto_mul_log_one_sub_two_div {M : ℝ} (hM : 0 < M) {f rest coef : ℝ → ℝ}
    {C : ℝ} (hC : C ≠ 0) (hev : ∀ᶠ r in 𝓝[>] (2 * M), f r = coef r * Real.log (1 - 2 * M / r) +
      rest r) (hcoef : Tendsto coef (𝓝[>] (2 * M)) (𝓝 C)) (hrest : ∃ R : ℝ, Tendsto rest
      (𝓝[>] (2 * M)) (𝓝 R)) : ¬ ∃ L : ℝ, Tendsto f (𝓝[>] (2 * M)) (𝓝 L) := by
  rintro ⟨L, hL⟩; rcases hrest with ⟨R, hR⟩
  exact not_tendsto_atTop_of_tendsto_nhds ((hL.sub hR).abs.congr' (hev.mono fun r hr ↦ by
    dsimp only [Function.comp_def]; rw [hr, add_sub_cancel_right, abs_mul])) (Tendsto.pos_mul_atTop
    (abs_pos.mpr hC) hcoef.abs (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_eq (by fun_prop (disch := positivity))
      (by rw [div_self (by linarith), sub_self]), eventually_of_mem self_mem_nhdsWithin
      fun r (hr : 2 * M < r) ↦ by rw [mem_Ioi, sub_pos, div_lt_one (by linarith)]; exact hr⟩))))

/-- Throat derivative regularity characterization: `deriv (h01NearPaper A M c1 c2)` has a finite
right-hand limit as `r → (2 * M)+` iff `39 * A * M ^ 5 = 9 * c2`. -/
theorem tendsto_deriv_h01NearPaper_iff {A M c1 c2 : ℝ} (hM : 0 < M) :
    (∃ L : ℝ, Tendsto (deriv (h01NearPaper A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) ↔
      39 * A * M ^ 5 = 9 * c2 := by
  let K := 39 * A / 72 - 3 * c2 / (24 * M ^ 5); let a3 := c1 + 58 * A / 72
  let a2 := -2 * c1 * M - c2 / (4 * M ^ 4) - 56 * A * M / 72
  let a1 := c2 / (4 * M ^ 3) - 18 * A * M ^ 2 / 72; let am1 := c2 / (6 * M)
  let rest (r : ℝ) := K * (2 * M * r) + (3 * a3 * r ^ 2 + 2 * a2 * r + a1 - am1 / r ^ 2)
  have hpoly : Tendsto rest (𝓝[>] (2 * M)) (𝓝 (rest (2 * M))) :=
    tendsto_nhdsGT_eq (by dsimp [rest]; fun_prop (disch := positivity)) rfl
  have hev : ∀ᶠ r in 𝓝[>] (2 * M), deriv (h01NearPaper A M c1 c2) r =
      (K * (3 * r ^ 2 - 4 * M * r)) * Real.log (1 - 2 * M / r) + rest r :=
    eventually_of_mem self_mem_nhdsWithin fun r (hr : 2 * M < r) ↦ by
      rw [((hasDerivAt_logPoly M K a3 a2 a1 (c2 / (6 * M ^ 2) - A * M ^ 3) am1 hM
        hr).congr_of_eventuallyEq ((eventually_ne_nhds (by linarith : r ≠ 0)).mono
          fun _t ht ↦ h01NearPaper_eq_logPoly hM.ne' ht)).deriv]; dsimp [rest]; ring
  have hK : K = 0 ↔ 39 * A * M ^ 5 = 9 * c2 := by
    dsimp [K]; constructor <;> intro h <;> field_simp [pow_ne_zero 5 hM.ne'] at h ⊢ <;> linarith
  refine ⟨fun hex ↦ by_contra fun hne ↦ not_tendsto_mul_log_one_sub_two_div hM
    (mul_ne_zero (mt hK.mp hne) (by positivity : 4 * M ^ 2 ≠ 0)) hev (tendsto_nhdsGT_eq
    (show ContinuousAt (fun r : ℝ ↦ K * (3 * r ^ 2 - 4 * M * r)) (2 * M) by fun_prop) (by ring))
    ⟨_, hpoly⟩ hex, fun hreg ↦ ⟨_, hpoly.congr' (hev.mono fun r hr ↦ by simp [hr, hK.mpr hreg])⟩⟩

/-! ### 3. Exact Unapproximated Variation-of-Parameters Solution -/
/-- Exact second independent homogeneous mode `homH1` of `diffOpONear 1`. -/
@[expose] def homH1 (x : ℝ) : ℝ :=
  homH0 x * Real.log (1 - 2 / x) - (4 + 4 * x + 6 * x ^ 2 - 6 * x ^ 3) / (3 * x)
/-- Definitional unfolding lemma for `homH1`. -/
theorem homH1_def (x : ℝ) :
    homH1 x = homH0 x * Real.log (1 - 2 / x) - (4 + 4 * x + 6 * x ^ 2 - 6 * x ^ 3) / (3 * x) := rfl
private lemma homH1_eq_logPoly {x : ℝ} (hx0 : x ≠ 0) :
    homH1 x = logPoly 1 1 0 2 (-2) (-4 / 3) (-4 / 3) x := by
  rw [homH1_def, homH0_def, logPoly]; field_simp [hx0]; ring
private lemma hasDerivAt_homH1 {x : ℝ} (hx : 2 < x) : HasDerivAt homH1 ((3 * x ^ 2 - 4 * x) *
    Real.log (1 - 2 / x) + 6 * x + 4 / (3 * x ^ 2) - 2) x := ((hasDerivAt_logPoly 1 1 0 2 (-2)
  (-4 / 3) (-4 / 3) one_pos (by linarith)).congr_of_eventuallyEq ((eventually_ne_nhds (show x ≠ 0
  by linarith)).mono fun _t ht ↦ homH1_eq_logPoly ht)).congr_deriv (by norm_num; ring)
/-- `homH1` lies in the kernel of `diffOpONear 1` for `x > 2`. -/
theorem diffOpONear_homH1 {x : ℝ} (hx : 2 < x) : diffOpONear 1 homH1 x = 0 := by
  rw [diffOpONear_congr ((eventually_ne_nhds (show x ≠ 0 by linarith)).mono fun _t ht ↦
    homH1_eq_logPoly ht), diffOpONear_logPoly 1 1 0 2 (-2) (-4 / 3) (-4 / 3) one_pos
    (by linarith)]; field_simp [show x ≠ 0 by linarith, show x - 2 ≠ 0 by linarith]; ring
/-- Exact Wronskian derivative identity for `homH1 / homH0` on `x > 2`. -/
theorem hasDerivAt_homH1_div_homH0 {x : ℝ} (hx : 2 < x) :
    HasDerivAt (fun t ↦ homH1 t / homH0 t) (-8 / homH0 x ^ 2) x := by
  refine ((hasDerivAt_homH1 hx).fun_div (hasDerivAt_homH0 x) (homH0_pos hx).ne').congr_deriv ?_
  rw [homH1_def, homH0_def]; field_simp [show x ≠ 0 by linarith, show x - 2 ≠ 0 by linarith]; ring
/-- Exact inner antiderivative `exactInnerG1` for the fluid source on `s ∈ (0, 1)`. -/
def exactInnerG1 (s : ℝ) : ℝ := (-83 * s + 219 * s ^ 3 - 165 * s ^ 5 + 45 * s ^ 7) /
  (4 * (1 - s ^ 2) ^ 4) - (45 / 8) * Real.log ((1 + s) / (1 - s))
/-- Definitional unfolding lemma for `exactInnerG1`. -/
theorem exactInnerG1_def (s : ℝ) : exactInnerG1 s = (-83 * s + 219 * s ^ 3 - 165 * s ^ 5 +
  45 * s ^ 7) / (4 * (1 - s ^ 2) ^ 4) - (45 / 8) * Real.log ((1 + s) / (1 - s)) := by rfl
/-- Exact inner antiderivative `exactInnerG2` for the hypersurface-orthogonal source. -/
def exactInnerG2 (s : ℝ) : ℝ := (-279 * s + 511 * s ^ 3 - 385 * s ^ 5 + 105 * s ^ 7) /
  (12 * (1 - s ^ 2) ^ 4) - (35 / 8) * Real.log ((1 + s) / (1 - s))
/-- Definitional unfolding lemma for `exactInnerG2`. -/
theorem exactInnerG2_def (s : ℝ) : exactInnerG2 s = (-279 * s + 511 * s ^ 3 - 385 * s ^ 5 +
  105 * s ^ 7) / (12 * (1 - s ^ 2) ^ 4) - (35 / 8) * Real.log ((1 + s) / (1 - s)) := by rfl
private def innerG (a1 a3 a5 a7 d cLog s : ℝ) : ℝ := (a1 * s + a3 * s ^ 3 + a5 * s ^ 5 +
  a7 * s ^ 7) / (d * (1 - s ^ 2) ^ 4) - cLog * Real.log ((1 + s) / (1 - s))
private lemma exactInnerG1_eq : exactInnerG1 = innerG (-83) 219 (-165) 45 4 (45 / 8) :=
  funext fun s ↦ by rw [exactInnerG1_def, innerG]; ring
private lemma exactInnerG2_eq : exactInnerG2 = innerG (-279) 511 (-385) 105 12 (35 / 8) :=
  funext fun s ↦ by rw [exactInnerG2_def, innerG]; ring
private lemma sqrt_one_sub_two_div_mem_Ioo {x : ℝ} (hx : 2 < x) : Real.sqrt (1 - 2 / x) ∈ Ioo 0 1 :=
  ⟨Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (by linarith)]; exact hx),
    by rw [Real.sqrt_lt' one_pos, one_pow]; exact sub_lt_self 1 (div_pos two_pos (by linarith))⟩
private lemma sq_sqrt_one_sub_two_div {t : ℝ} (ht : 2 < t) :
    (Real.sqrt (1 - 2 / t)) ^ 2 = 1 - 2 / t :=
  Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by linarith)).mpr ht.le))
private lemma hasDerivAt_innerG_comp {x : ℝ} (hx : 2 < x) (a1 a3 a5 a7 d cLog num : ℝ)
    (hd : d ≠ 0) (hid : ∀ r : ℝ, r = 1 - 2 / x → x ^ 3 * (a1 + 3 * a3 * r + 5 * a5 * r ^ 2 +
      7 * a7 * r ^ 3) + 4 * r * x ^ 4 * (a1 + a3 * r + a5 * r ^ 2 + a7 * r ^ 3) -
      16 * d * cLog = 16 * d * x * num) : HasDerivAt (fun t ↦ innerG a1 a3 a5 a7 d cLog
      (Real.sqrt (1 - 2 / t))) (num / Real.sqrt (1 - 2 / x)) x := by
  set s := Real.sqrt (1 - 2 / x) with hs_def; have hs := sqrt_one_sub_two_div_mem_Ioo hx
  have ⟨h1ms, hs_sq, hx0⟩ : 0 < 1 - s ∧ s ^ 2 = 1 - 2 / x ∧ x ≠ 0 :=
    ⟨sub_pos.mpr hs.2, sq_sqrt_one_sub_two_div hx, by linarith⟩
  have h1ms2 : 1 - s ^ 2 = 2 / x := by rw [hs_sq]; ring
  have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by rw [h1ms2]; positivity
  have hnum : HasDerivAt (fun i ↦ a1 * i + a3 * i ^ 3 + a5 * i ^ 5 + a7 * i ^ 7)
      (a1 + 3 * a3 * s ^ 2 + 5 * a5 * s ^ 4 + 7 * a7 * s ^ 6) s :=
    (((((hasDerivAt_id' s).const_mul a1).fun_add ((hasDerivAt_pow 3 s).const_mul a3)).fun_add
      ((hasDerivAt_pow 5 s).const_mul a5)).fun_add ((hasDerivAt_pow 7 s).const_mul
      a7)).congr_deriv (by norm_num; ring)
  have hden : HasDerivAt (fun i ↦ d * (1 - i ^ 2) ^ 4) (-8 * d * s * (1 - s ^ 2) ^ 3) s :=
    ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).pow 4).const_mul
      d).congr_deriv (by norm_num; ring)
  have hlog : HasDerivAt (fun u ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
    refine (((((hasDerivAt_id' s).const_add 1).fun_div ((hasDerivAt_const s (1 : ℝ)).fun_sub
      (hasDerivAt_id' s)) h1ms.ne')).log (div_pos (by linarith [hs.1]) h1ms).ne').congr_deriv ?_
    field_simp [h1ms.ne', (show 1 + s ≠ 0 by linarith [hs.1]), h1ms2_ne]; ring
  have hsr : HasDerivAt (fun t ↦ Real.sqrt (1 - 2 / t)) (1 / (x ^ 2 * s)) x :=
    (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_div_id 2 hx0)).sqrt (sub_pos.mpr
      ((div_lt_one (by linarith)).mpr hx)).ne').congr_deriv (by
        rw [← hs_def]; field_simp [hx0, hs.1.ne']; ring)
  refine (((hnum.fun_div hden (mul_ne_zero hd (pow_ne_zero 4 h1ms2_ne))).fun_sub
    (hlog.const_mul cLog)).comp x hsr).congr_deriv ?_
  rw [h1ms2, show (2 : ℝ) / (2 / x) = x by field_simp,
    show (2 / x : ℝ) ^ 3 = 8 / x ^ 3 by ring, show (2 / x : ℝ) ^ 4 = 16 / x ^ 4 by ring]
  field_simp [show s ≠ 0 from hs.1.ne', hd, hx0]; linear_combination 16 * hid (s ^ 2) hs_sq
/-- Derivative of `t ↦ exactInnerG1 (√(1 - 2 / t))` for `x > 2`. -/
theorem hasDerivAt_exactInnerG1 {x : ℝ} (hx : 2 < x) : HasDerivAt (fun t ↦ exactInnerG1
    (Real.sqrt (1 - 2 / t))) (x ^ 3 * (1 - 4 / x) / Real.sqrt (1 - 2 / x)) x :=
  exactInnerG1_eq ▸ hasDerivAt_innerG_comp hx (-83) 219 (-165) 45 4 (45 / 8) _ (by norm_num)
    fun r hr ↦ by rw [hr]; field_simp [show x ≠ 0 by linarith]; ring
/-- Derivative of `t ↦ exactInnerG2 (√(1 - 2 / t))` for `x > 2`. -/
theorem hasDerivAt_exactInnerG2 {x : ℝ} (hx : 2 < x) : HasDerivAt (fun t ↦ exactInnerG2
    (Real.sqrt (1 - 2 / t))) (-x ^ 3 / Real.sqrt (1 - 2 / x)) x :=
  exactInnerG2_eq ▸ hasDerivAt_innerG_comp hx (-279) 511 (-385) 105 12 (35 / 8) _ (by norm_num)
    fun r hr ↦ by rw [hr]; field_simp [show x ≠ 0 by linarith]; ring
/-- Outer variation-of-parameters integral `- ∫ t in Ioi x, G (√(1 - 2 / t)) / (homH0 t) ^ 2`. -/
def exactOuterF (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  - ∫ t in Ioi x, G (Real.sqrt (1 - 2 / t)) / (homH0 t) ^ 2
/-- Definitional unfolding lemma for `exactOuterF`. -/
theorem exactOuterF_def (G : ℝ → ℝ) (x : ℝ) :
    exactOuterF G x = - ∫ t in Ioi x, G (Real.sqrt (1 - 2 / t)) / (homH0 t) ^ 2 := by rfl
private lemma homH0_sq_ge_div4 {t : ℝ} (ht : 4 ≤ t) : t ^ 6 / 4 ≤ homH0 t ^ 2 := by
  rw [homH0_def]; nlinarith [show t ^ 3 / 2 ≤ t ^ 2 * (t - 2) by nlinarith [sq_nonneg t],
    sq_nonneg (t ^ 3 / 2)]
private lemma continuousOn_innerG (a1 a3 a5 a7 d cLog : ℝ) (hd : d ≠ 0) :
    ContinuousOn (innerG a1 a3 a5 a7 d cLog) (Ioo 0 1) := fun s hs ↦ by
  have ⟨h1, h2⟩ : 1 - s ≠ 0 ∧ 1 - s ^ 2 ≠ 0 := ⟨(sub_pos.mpr hs.2).ne', by nlinarith [hs.1, hs.2]⟩
  unfold innerG; fun_prop (disch := first | exact h1 | exact mul_ne_zero hd (pow_ne_zero 4 h2) |
    exact (div_pos (by linarith [hs.1]) (sub_pos.mpr hs.2)).ne')
private lemma cont_G1 : ContinuousOn exactInnerG1 (Ioo 0 1) :=
  exactInnerG1_eq ▸ continuousOn_innerG _ _ _ _ _ _ (by norm_num)
private lemma cont_G2 : ContinuousOn exactInnerG2 (Ioo 0 1) :=
  exactInnerG2_eq ▸ continuousOn_innerG _ _ _ _ _ _ (by norm_num)
private lemma continuousOn_exactOuter_integrand {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo 0 1)) :
    ContinuousOn (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2) (Ioi 2) := fun t ht ↦
  ((ContinuousAt.comp (g := G) (f := fun u ↦ Real.sqrt (1 - 2 / u)) (hG.continuousAt
    (isOpen_Ioo.mem_nhds (sqrt_one_sub_two_div_mem_Ioo ht))) (by fun_prop (disch := exact
    (show t ≠ 0 by linarith [mem_Ioi.mp ht])))).div (contDiff_homH0.continuous.continuousAt.pow 2)
    (pow_ne_zero 2 (homH0_pos ht).ne')).continuousWithinAt
private lemma abs_innerG_le {a1 a3 a5 a7 d cLog t : ℝ} (hd : 0 < d) (hc : 0 ≤ cLog) (ht : 2 < t) :
    |innerG a1 a3 a5 a7 d cLog (Real.sqrt (1 - 2 / t))| ≤ (((|a1| + |a3| + |a5| + |a7|) /
      (16 * d)) * t ^ 4 + 2 * cLog * t) * Real.sqrt (1 - 2 / t) := by
  set s := Real.sqrt (1 - 2 / t); have hs : s ∈ Ioo 0 1 := sqrt_one_sub_two_div_mem_Ioo ht
  have ⟨h1ms, h1ms2⟩ : 0 < 1 - s ∧ 1 - s ^ 2 = 2 / t :=
    ⟨sub_pos.mpr hs.2, by rw [sq_sqrt_one_sub_two_div ht]; ring⟩
  have hrat_le : |(a1 * s + a3 * s ^ 3 + a5 * s ^ 5 + a7 * s ^ 7) / (d * (1 - s ^ 2) ^ 4)| ≤
      ((|a1| + |a3| + |a5| + |a7|) / (16 * d)) * t ^ 4 * s := by
    rw [show a1 * s + a3 * s ^ 3 + a5 * s ^ 5 + a7 * s ^ 7 = s * (a1 + a3 * s ^ 2 +
        a5 * (s ^ 2) ^ 2 + a7 * (s ^ 2) ^ 3) by ring, abs_div, abs_mul, abs_of_nonneg hs.1.le,
      show d * (1 - s ^ 2) ^ 4 = 16 * d / t ^ 4 by rw [h1ms2]; ring, abs_of_pos
      (by positivity : 0 < 16 * d / t ^ 4), div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_poly3_le (sq_nonneg s)
      (pow_le_one₀ hs.1.le hs.2.le) a1 a3 a5 a7) hs.1.le) (by positivity)).trans_eq
      (by field_simp [hd.ne'])
  have hlog_le : Real.log ((1 + s) / (1 - s)) ≤ 2 * t * s := by
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith [hs.1]) h1ms)).trans ?_
    rw [show (1 + s) / (1 - s) - 1 = (1 + s) * (2 * s) / (1 - s ^ 2) by
        field_simp [h1ms.ne', (show 1 - s ^ 2 ≠ 0 by rw [h1ms2]; positivity)]; ring, h1ms2,
      show (1 + s) * (2 * s) / (2 / t) = (1 + s) * (t * s) by field_simp [show t ≠ 0 by linarith]]
    nlinarith [hs.1, hs.2, show 0 ≤ t * s by positivity]
  rw [innerG]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hc,
    abs_of_nonneg (Real.log_nonneg (by rw [le_div_iff₀ h1ms]; linarith [hs.1]))]; nlinarith
private lemma integrableOn_innerG {x : ℝ} (hx : 2 < x) (a1 a3 a5 a7 d cLog : ℝ) (hd : 0 < d)
    (hc : 0 ≤ cLog) : IntegrableOn (fun t ↦ innerG a1 a3 a5 a7 d cLog (Real.sqrt (1 - 2 / t)) /
      homH0 t ^ 2) (Ioi x) := by
  set K := (|a1| + |a3| + |a5| + |a7|) / (16 * d) + 2 * cLog; set c := 1 - 2 / x
  have hc0 : 0 < c := sub_pos.mpr ((div_lt_one (by linarith)).mpr hx)
  refine ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (show (0 : ℝ) < x by
    linarith)).const_mul (K / c ^ 2)).mono' (((continuousOn_exactOuter_integrand
    (continuousOn_innerG a1 a3 a5 a7 d cLog hd.ne')).mono (Ioi_subset_Ioi
    hx.le)).aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht ↦ ?_)
  have ⟨ht2, ht0⟩ : 2 < t ∧ 0 < t := ⟨hx.trans (mem_Ioi.mp ht), by linarith [mem_Ioi.mp ht]⟩
  have hG_abs : |innerG a1 a3 a5 a7 d cLog (Real.sqrt (1 - 2 / t))| ≤ K * t ^ 4 :=
    (abs_innerG_le hd hc ht2).trans ((mul_le_of_le_one_right (by positivity)
      (sqrt_one_sub_two_div_mem_Ioo ht2).2.le).trans (by
        dsimp [K]; nlinarith [le_self_pow₀ (show 1 ≤ t by linarith) (show 4 ≠ 0 by norm_num)]))
  have hc_le : c * t ≤ t - 2 := by
    rw [show (t - 2 : ℝ) = (1 - 2 / t) * t by field_simp [ht0.ne']]; dsimp [c]
    nlinarith [div_le_div_of_nonneg_left zero_le_two (show 0 < x by linarith) (mem_Ioi.mp ht).le]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (homH0_pos ht2) 2)]
  refine (div_le_div₀ (by positivity) hG_abs (by positivity) (show c ^ 2 * t ^ 6 ≤ homH0 t ^ 2 by
    rw [show c ^ 2 * t ^ 6 = (c * t ^ 3) ^ 2 by ring, homH0_def]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg t]) 2)).trans_eq ?_
  rw [Real.rpow_neg ht0.le]; norm_num; field_simp [hc0.ne', ht0.ne']
/-- Integrability of `exactInnerG1 (√(1 - 2 / t)) / homH0 t ^ 2` on `Ioi x` for `x > 2`. -/
theorem integrableOn_exactInnerG1 {x : ℝ} (hx : 2 < x) :
    IntegrableOn (fun t ↦ exactInnerG1 (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2) (Ioi x) :=
  exactInnerG1_eq ▸ integrableOn_innerG hx _ _ _ _ _ _ (by norm_num) (by norm_num)
/-- Integrability of `exactInnerG2 (√(1 - 2 / t)) / homH0 t ^ 2` on `Ioi x` for `x > 2`. -/
theorem integrableOn_exactInnerG2 {x : ℝ} (hx : 2 < x) :
    IntegrableOn (fun t ↦ exactInnerG2 (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2) (Ioi x) :=
  exactInnerG2_eq ▸ integrableOn_innerG hx _ _ _ _ _ _ (by norm_num) (by norm_num)

/-- Derivative of the variation-of-parameters outer integral `exactOuterF G` on `x > 2`. -/
theorem hasDerivAt_exactOuterF {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Ioo 0 1)) (hG_int : ∀ y : ℝ,
      2 < y → IntegrableOn (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2) (Ioi y)) {x : ℝ}
    (hx : 2 < x) : HasDerivAt (exactOuterF G) (G (Real.sqrt (1 - 2 / x)) / homH0 x ^ 2) x := by
  set y : ℝ := (2 + x) / 2; set f := fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2
  have ⟨hy2, hyx⟩ : 2 < y ∧ y < x := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  refine ((intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx.le).mpr ((hG_int y hy2).mono_set
      Ioc_subset_Ioi_self)) (isOpen_Ioi.nhdsWithin_eq (mem_Ioi.mpr hx) ▸
      (continuousOn_exactOuter_integrand hG_cont).stronglyMeasurableAtFilter_nhdsWithin
      measurableSet_Ioi x) ((continuousOn_exactOuter_integrand hG_cont).continuousAt
      (isOpen_Ioi.mem_nhds hx))).sub_const (∫ t in Ioi y, f t)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hyx) fun z hz ↦ by
      have := intervalIntegral.integral_interval_add_Ioi (hG_int y hy2) (hG_int z (hy2.trans hz))
      change -∫ t in Ioi z, f t = (∫ t in y..z, f t) - ∫ t in Ioi y, f t; linarith)

/-- Exact unapproximated solution `exactSolution1` for the fluid source. -/
@[expose] def exactSolution1 (A M c1 r : ℝ) : ℝ :=
  A * M ^ 3 * (c1 * homH0 (r / M) + homH0 (r / M) * exactOuterF exactInnerG1 (r / M))
/-- Definitional unfolding lemma for `exactSolution1`. -/
theorem exactSolution1_def (A M c1 r : ℝ) : exactSolution1 A M c1 r =
    A * M ^ 3 * (c1 * homH0 (r / M) + homH0 (r / M) * exactOuterF exactInnerG1 (r / M)) := rfl
/-- Exact unapproximated solution `exactSolution2` for the hypersurface-orthogonal source. -/
@[expose] def exactSolution2 (A M c1 r : ℝ) : ℝ :=
  A * M ^ 3 * (c1 * homH0 (r / M) + homH0 (r / M) * exactOuterF exactInnerG2 (r / M))
/-- Definitional unfolding lemma for `exactSolution2`. -/
theorem exactSolution2_def (A M c1 r : ℝ) : exactSolution2 A M c1 r =
    A * M ^ 3 * (c1 * homH0 (r / M) + homH0 (r / M) * exactOuterF exactInnerG2 (r / M)) := rfl
private lemma diffOpONear_exactSolution_core (G : ℝ → ℝ) (p3 p2 A M c1 r : ℝ) (hM : 0 < M)
    (hr : 2 * M < r) (hG_c : ContinuousOn G (Ioo 0 1)) (hG_i : ∀ y : ℝ, 2 < y → IntegrableOn
      (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2) (Ioi y)) (hG_deriv : ∀ t : ℝ, 2 < t →
      HasDerivAt (fun u ↦ G (Real.sqrt (1 - 2 / u))) (t ^ 3 * (p3 + p2 / t) /
        Real.sqrt (1 - 2 / t)) t) : diffOpONear M (fun t ↦ A * M ^ 3 * (c1 * homH0 (t / M) +
      homH0 (t / M) * exactOuterF G (t / M))) r = A * M * (p3 + p2 * M / r) /
      Real.sqrt (1 - 2 * M / r) := by
  have hx : 2 < r / M := (lt_div_iff₀ hM).mpr hr
  have hF_c2 : ContDiffAt ℝ 2 (exactOuterF G) (r / M) := ((show (2 : ℕ∞ω) = 1 + 1 by rfl) ▸
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr ⟨fun t ht ↦ (hasDerivAt_exactOuterF hG_c
      hG_i ht).differentiableAt.differentiableWithinAt, by simp, (((contDiffOn_one_iff_derivWithin
      isOpen_Ioi.uniqueDiffOn).mpr ⟨fun t ht ↦
        (hG_deriv t ht).differentiableAt.differentiableWithinAt,
      (show ContinuousOn (fun t : ℝ ↦ t ^ 3 * (p3 + p2 / t) / Real.sqrt (1 - 2 / t)) (Ioi 2) from
        fun t ht ↦ by
          fun_prop (disch := first | exact (by linarith [mem_Ioi.mp ht]) |
            exact (sqrt_one_sub_two_div_mem_Ioo ht).1.ne')).congr fun t ht ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioi ht, (hG_deriv t ht).deriv]⟩).div
      ((contDiff_homH0.pow 2).contDiffOn.of_le (by simp)) fun t ht ↦ pow_ne_zero 2
      (homH0_pos ht).ne').congr fun t ht ↦ (hasDerivAt_exactOuterF hG_c hG_i ht).deriv⟩).contDiffAt
    (isOpen_Ioi.mem_nhds hx)
  have hev_in : (fun t ↦ homH0 t ^ 2 * deriv (fun s ↦ c1 + exactOuterF G s) t) =ᶠ[𝓝 (r / M)]
      fun t ↦ G (Real.sqrt (1 - 2 / t)) := Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
    dsimp only; rw [deriv_const_add, (hasDerivAt_exactOuterF hG_c hG_i ht).deriv,
      mul_div_cancel₀ _ (pow_ne_zero 2 (homH0_pos ht).ne')]
  rw [show (fun t ↦ A * M ^ 3 * (c1 * homH0 (t / M) + homH0 (t / M) * exactOuterF G (t / M))) =
    fun t ↦ (A * M ^ 3) * (fun s ↦ homH0 s * (c1 + exactOuterF G s)) (t / M) from funext fun t ↦
    by ring, diffOpONear_comp_div hM.ne' (((contDiff_homH0.of_le (by simp)).contDiffAt).mul
    (contDiffAt_const.add hF_c2)), diffOpONear_homH0_mul hx (contDiffAt_const.add hF_c2),
    hev_in.deriv_eq, (hG_deriv (r / M) hx).deriv, show 1 - 2 / (r / M) = 1 - 2 * M / r by
    field_simp [hM.ne']]; field_simp [hM.ne', show r ≠ 0 by linarith]
/-- Exact unapproximated ODE theorem for `exactSolution1`. -/
theorem diffOpONear_exactSolution1 {A M c1 r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    diffOpONear M (exactSolution1 A M c1) r = A * M * (1 - 4 * M / r) /
      Real.sqrt (1 - 2 * M / r) :=
  (diffOpONear_exactSolution_core exactInnerG1 1 (-4) A M c1 r hM hr cont_G1
    (fun _y ↦ integrableOn_exactInnerG1) fun t ht ↦
      (hasDerivAt_exactInnerG1 ht).congr_deriv (by ring)).trans (by ring)
/-- Exact unapproximated ODE theorem for `exactSolution2`. -/
theorem diffOpONear_exactSolution2 {A M c1 r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    diffOpONear M (exactSolution2 A M c1) r = -A * M / Real.sqrt (1 - 2 * M / r) :=
  (diffOpONear_exactSolution_core exactInnerG2 (-1) 0 A M c1 r hM hr cont_G2
    (fun _y ↦ integrableOn_exactInnerG2) fun t ht ↦
      (hasDerivAt_exactInnerG2 ht).congr_deriv (by ring)).trans (by ring)

/-! ### 4. Throat Regularity and Zero-Flux Uniqueness (`x → 2+`) -/
/-- Exact vanishing of `exactInnerG1` at the wormhole throat `s = 0`. -/
theorem exactInnerG1_zero : exactInnerG1 0 = 0 := by simp [exactInnerG1_def]
/-- Exact vanishing of `exactInnerG2` at the wormhole throat `s = 0`. -/
theorem exactInnerG2_zero : exactInnerG2 0 = 0 := by simp [exactInnerG2_def]
private lemma innerG_throat_bound {a1 a3 a5 a7 d cLog t : ℝ} (hd : 0 < d) (hc : 0 ≤ cLog)
    (ht2 : 2 < t) (ht3 : t ≤ 3) : |innerG a1 a3 a5 a7 d cLog (Real.sqrt (1 - 2 / t))| ≤
      ((|a1| + |a3| + |a5| + |a7|) / (d * (2 / 3) ^ 4) + 6 * cLog) * Real.sqrt (t - 2) := by
  refine (abs_innerG_le hd hc ht2).trans (mul_le_mul ?_ (Real.sqrt_le_sqrt
    ((show 1 - 2 / t = (t - 2) / t by field_simp [show t ≠ 0 by linarith]) ▸
      div_le_self (by linarith) (by linarith))) (Real.sqrt_nonneg _) (by positivity))
  rw [show (|a1| + |a3| + |a5| + |a7|) / (d * (2 / 3) ^ 4) = (|a1| + |a3| + |a5| + |a7|) /
    (16 * d) * 81 by field_simp [hd.ne']; ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [show t ^ 2 ≤ 9 by nlinarith])
    (by positivity)) (by nlinarith)
private abbrev throatSpec (G : ℝ → ℝ) : Prop :=
  (fun x ↦ homH0 x * exactOuterF G x) =O[𝓝[>] 2] (fun x ↦ Real.sqrt (x - 2)) ∧
    Tendsto (fun x ↦ homH0 x * exactOuterF G x) (𝓝[>] 2) (𝓝 0) ∧ (fun x ↦ Real.sqrt (x - 2) *
      deriv (fun t ↦ homH0 t * exactOuterF G t) x) =O[𝓝[>] 2] (fun _x ↦ (1 : ℝ))
private lemma throat_regularity_of_innerG (a1 a3 a5 a7 d cLog : ℝ) (hd : 0 < d) (hc : 0 ≤ cLog) :
    throatSpec (innerG a1 a3 a5 a7 d cLog) := by
  set G := innerG a1 a3 a5 a7 d cLog; set Cs := (|a1| + |a3| + |a5| + |a7|) / (d * (2 / 3) ^ 4) +
    6 * cLog; set M3 : ℝ := |∫ t in Ioi (3 : ℝ), G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2|
  have hCs0 : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hG_i : ∀ y : ℝ, 2 < y → IntegrableOn (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2)
      (Ioi y) := fun _y hy ↦ integrableOn_innerG hy a1 a3 a5 a7 d cLog hd hc
  have hsrF : ∀ x ∈ Ioo (2 : ℝ) 3, Real.sqrt (x - 2) * |exactOuterF G x| ≤ M3 + Cs / 8 := by
    intro x ⟨hx2, hx3⟩; set g := fun t : ℝ ↦ (Cs / 16) / (Real.sqrt (t - 2) * (t - 2))
    have hg_d : ∀ t ∈ uIcc x 3, HasDerivAt (fun u : ℝ ↦ -(Cs / 8) / Real.sqrt (u - 2)) (g t) t :=
      fun t ht ↦ by
        have h2p : 0 < t - 2 := by rw [uIcc_of_le hx3.le] at ht; linarith [hx2.trans_le ht.1]
        refine ((hasDerivAt_const t _).fun_div (((hasDerivAt_id' t).sub_const 2).sqrt h2p.ne')
          (Real.sqrt_pos.mpr h2p).ne').congr_deriv ?_
        dsimp [g]; field_simp [(Real.sqrt_pos.mpr h2p).ne', h2p.ne']; rw [Real.sq_sqrt h2p.le]; ring
    have hg_ii : IntervalIntegrable g volume x 3 := ContinuousOn.intervalIntegrable_of_Icc hx3.le
      fun t ht ↦ by
        have h2p : 0 < t - 2 := by linarith [hx2.trans_le ht.1]
        dsimp [g]; fun_prop (disch := positivity)
    have hint_bd : |∫ t in x..3, G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2| ≤
        (Cs / 8) / Real.sqrt (x - 2) := by
      rw [← Real.norm_eq_abs]; refine ((intervalIntegral.norm_integral_le_of_norm_le hx3.le
        (Eventually.of_forall fun t ht ↦ ?_) hg_ii).trans_eq
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hg_d hg_ii)).trans (by
          rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.sqrt_one, div_one, neg_div]; linarith [hCs0])
      have ⟨ht2, h2p⟩ : 2 < t ∧ 0 < t - 2 := ⟨hx2.trans ht.1, by linarith [hx2.trans ht.1]⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (homH0_pos ht2) 2)]
      refine (div_le_div₀ (by positivity) (innerG_throat_bound hd hc ht2 ht.2) (by positivity)
        (show 16 * (t - 2) ^ 2 ≤ homH0 t ^ 2 by
          rw [homH0_def, mul_pow]; exact mul_le_mul_of_nonneg_right
            (by nlinarith [show 4 ≤ t ^ 2 by nlinarith]) (sq_nonneg _))).trans_eq (by
        dsimp [g, Cs]; field_simp [hd.ne', Real.sqrt_ne_zero'.mpr h2p, h2p.ne']
        rw [Real.sq_sqrt h2p.le])
    have hsr_pos : 0 < Real.sqrt (x - 2) := Real.sqrt_pos.mpr (by linarith)
    rw [exactOuterF_def, abs_neg, ← intervalIntegral.integral_interval_add_Ioi (hG_i x hx2)
      (hG_i 3 (by norm_num))]
    refine ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hint_bd le_rfl))
      hsr_pos.le).trans_eq (by rw [mul_add, mul_div_cancel₀ _ hsr_pos.ne', add_comm])).trans
      (add_le_add (mul_le_of_le_one_left (by positivity) (by rw [Real.sqrt_le_one]; linarith))
        le_rfl)
  have hIoo : Ioo (2 : ℝ) 3 ∈ 𝓝[>] 2 := Ioo_mem_nhdsGT (by norm_num)
  have h1 : (fun x ↦ homH0 x * exactOuterF G x) =O[𝓝[>] 2] (fun x ↦ Real.sqrt (x - 2)) :=
    IsBigO.of_bound (9 * (M3 + Cs / 8)) (eventually_of_mem hIoo fun x hx ↦ by
      have hx2p : 0 < x - 2 := by linarith [hx.1]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hx2p),
        abs_of_pos (homH0_pos hx.1)]
      nlinarith [hsrF x hx, Real.mul_self_sqrt hx2p.le, Real.sqrt_nonneg (x - 2),
        abs_nonneg (exactOuterF G x), show homH0 x ≤ 9 * (x - 2) by
          rw [homH0_def]; exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) hx2p.le])
  refine ⟨h1, h1.trans_tendsto (tendsto_nhdsGT_eq (by fun_prop) (by norm_num)), IsBigO.of_bound
    (15 * (M3 + Cs / 8) + Cs / 4) (eventually_of_mem hIoo fun x hx ↦ ?_)⟩
  have ⟨hx2p, hsr_pos, hH0_pos⟩ : 0 < x - 2 ∧ 0 < Real.sqrt (x - 2) ∧ 0 < homH0 x :=
    ⟨by linarith [hx.1], Real.sqrt_pos.mpr (by linarith [hx.1]), homH0_pos hx.1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, ((hasDerivAt_homH0 x).fun_mul
    (hasDerivAt_exactOuterF (continuousOn_innerG a1 a3 a5 a7 d cLog hd.ne') hG_i hx.1)).deriv,
    show Real.sqrt (x - 2) * ((3 * x ^ 2 - 4 * x) * exactOuterF G x + homH0 x * (G (Real.sqrt
    (1 - 2 / x)) / homH0 x ^ 2)) = (3 * x ^ 2 - 4 * x) * (Real.sqrt (x - 2) * exactOuterF G x)
    + Real.sqrt (x - 2) * (G (Real.sqrt (1 - 2 / x)) / homH0 x) by field_simp [hH0_pos.ne']]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_pos hsr_pos]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith [hx.1, hx.2],
      by nlinarith [hx.1, hx.2]⟩) (by positivity)).trans (mul_le_mul_of_nonneg_left (hsrF x hx) (by
        norm_num))
  · rw [abs_mul, abs_div, abs_of_pos hsr_pos, abs_of_pos hH0_pos]
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (innerG_throat_bound hd hc hx.1
      hx.2.le) (by positivity) (show 4 * (x - 2) ≤ homH0 x by
        rw [homH0_def]; exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1]) hx2p.le))
      hsr_pos.le).trans_eq (by
        dsimp [Cs]; field_simp [hx2p.ne', hd.ne']; rw [Real.sq_sqrt hx2p.le])
private lemma throat_G1 : throatSpec exactInnerG1 := exactInnerG1_eq ▸
  throat_regularity_of_innerG (-83) 219 (-165) 45 4 (45 / 8) (by norm_num) (by norm_num)
private lemma throat_G2 : throatSpec exactInnerG2 := exactInnerG2_eq ▸
  throat_regularity_of_innerG (-279) 511 (-385) 105 12 (35 / 8) (by norm_num) (by norm_num)
/-- `homH0 x * exactOuterF exactInnerG1 x` is `O(√(x - 2))` as `x → 2+`. -/
theorem homH0_mul_exactOuterF_exactInnerG1_isBigO_sqrt : (fun x ↦ homH0 x *
    exactOuterF exactInnerG1 x) =O[𝓝[>] 2] (fun x ↦ Real.sqrt (x - 2)) := throat_G1.1
/-- `homH0 x * exactOuterF exactInnerG2 x` is `O(√(x - 2))` as `x → 2+`. -/
theorem homH0_mul_exactOuterF_exactInnerG2_isBigO_sqrt : (fun x ↦ homH0 x *
    exactOuterF exactInnerG2 x) =O[𝓝[>] 2] (fun x ↦ Real.sqrt (x - 2)) := throat_G2.1
/-- `homH0 x * exactOuterF exactInnerG1 x → 0` as `x → 2+` (throat continuity). -/
theorem tendsto_homH0_mul_exactOuterF_exactInnerG1 :
    Tendsto (fun x ↦ homH0 x * exactOuterF exactInnerG1 x) (𝓝[>] 2) (𝓝 0) := throat_G1.2.1
/-- `homH0 x * exactOuterF exactInnerG2 x → 0` as `x → 2+` (throat continuity). -/
theorem tendsto_homH0_mul_exactOuterF_exactInnerG2 :
    Tendsto (fun x ↦ homH0 x * exactOuterF exactInnerG2 x) (𝓝[>] 2) (𝓝 0) := throat_G2.2.1
/-- Proper-coordinate derivative bound for `exactOuterF exactInnerG1` as `x → 2+`. -/
theorem sqrt_mul_deriv_homH0_mul_exactOuterF_exactInnerG1_isBounded : (fun x ↦ Real.sqrt (x - 2) *
    deriv (fun t ↦ homH0 t * exactOuterF exactInnerG1 t) x) =O[𝓝[>] 2] (fun _x ↦ (1 : ℝ)) :=
  throat_G1.2.2
/-- Proper-coordinate derivative bound for `exactOuterF exactInnerG2` as `x → 2+`. -/
theorem sqrt_mul_deriv_homH0_mul_exactOuterF_exactInnerG2_isBounded : (fun x ↦ Real.sqrt (x - 2) *
    deriv (fun t ↦ homH0 t * exactOuterF exactInnerG2 t) x) =O[𝓝[>] 2] (fun _x ↦ (1 : ℝ)) :=
  throat_G2.2.2

/-- Throat limit of the second homogeneous mode: `homH1 x → 2` as `x → 2+`. -/
theorem tendsto_homH1_nhdsGT_two : Tendsto homH1 (𝓝[>] 2) (𝓝 2) := by
  have hlog : Tendsto (fun x : ℝ ↦ (x - 2) * Real.log (x - 2)) (𝓝[>] 2) (𝓝 0) := by
    simpa [Function.comp_def, mul_comm, Real.rpow_one] using (tendsto_log_mul_rpow_nhdsGT_zero
      one_pos).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_eq (by fun_prop) (by norm_num),
      eventually_of_mem self_mem_nhdsWithin fun _x hx ↦ sub_pos.mpr hx⟩)
  have hrest := tendsto_nhdsGT_eq (a := 2) (b := 2) (show ContinuousAt (fun x : ℝ ↦
    -(x ^ 2 * (x - 2) * Real.log x) - (4 + 4 * x + 6 * x ^ 2 - 6 * x ^ 3) / (3 * x)) 2 by
    fun_prop (disch := norm_num)) (by norm_num)
  simpa using (((tendsto_nhdsGT_eq (f := fun x : ℝ ↦ x ^ 2) (a := 2) (b := 4) (by fun_prop)
    (by norm_num)).mul hlog).add hrest).congr' (eventually_of_mem self_mem_nhdsWithin fun x
    (hx : 2 < x) ↦ by
      rw [homH1_def, homH0_def, show 1 - 2 / x = (x - 2) / x by
        field_simp [show x ≠ 0 by linarith], Real.log_div (by linarith) (by linarith)]; ring)
/-- Non-regularity of `homH1` at the throat: `deriv homH1` has no finite limit as `x → 2+`. -/
theorem not_tendsto_deriv_homH1_nhdsGT_two : ¬ ∃ L : ℝ, Tendsto (deriv homH1) (𝓝[>] 2) (𝓝 L) := by
  rw [show (2 : ℝ) = 2 * 1 by norm_num]
  exact not_tendsto_mul_log_one_sub_two_div one_pos
    (coef := fun x ↦ 3 * x ^ 2 - 4 * x) (rest := fun x ↦ 6 * x + 4 / (3 * x ^ 2) - 2) (C := 4)
    (by norm_num) (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
      rw [mul_one] at hx ⊢; rw [(hasDerivAt_homH1 hx).deriv]; ring)
    (tendsto_nhdsGT_eq (by fun_prop) (by norm_num))
    ⟨31 / 3, tendsto_nhdsGT_eq (by fun_prop (disch := norm_num)) (by norm_num)⟩
private lemma throat_regular_iff_flux_zero_core {G : ℝ → ℝ} (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG_int : ∀ y : ℝ, 2 < y → IntegrableOn (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2)
      (Ioi y)) (hF_lim : Tendsto (fun x ↦ homH0 x * exactOuterF G x) (𝓝[>] 2) (𝓝 0))
    {u : ℝ → ℝ} {C : ℝ} (hu : ∀ x : ℝ, 2 < x → HasDerivAt u ((G (Real.sqrt (1 - 2 / x)) + C) /
      homH0 x ^ 2) x) : (∃ c1 : ℝ, ∀ x : ℝ, 2 < x → homH0 x * u x = c1 * homH0 x + homH0 x *
      exactOuterF G x - (C / 8) * homH1 x) ∧ Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 (-C / 4))
      ∧ (Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 0) ↔ C = 0) := by
  have hw : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt (fun t ↦ u t - exactOuterF G t + (C / 8) * (homH1 t /
      homH0 t)) 0 x := fun x hx ↦ (((hu x hx).fun_sub (hasDerivAt_exactOuterF hG_cont hG_int
    hx)).fun_add ((hasDerivAt_homH1_div_homH0 hx).const_mul (C / 8))).congr_deriv (by ring)
  obtain ⟨c1, hc1⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 2).isPreconnected
    (fun x hx ↦ (hw x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hw x hx).deriv)
  have hsol : ∀ x : ℝ, 2 < x → homH0 x * u x = c1 * homH0 x + homH0 x * exactOuterF G x -
      (C / 8) * homH1 x := fun x hx ↦ by
    rw [show u x = c1 + exactOuterF G x - (C / 8) * (homH1 x / homH0 x) by linarith [hc1 x hx]]
    field_simp [(homH0_pos hx).ne']
  have hlim : Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 (-C / 4)) := by
    rw [show (-C / 4 : ℝ) = 0 + 0 - (C / 8) * 2 by ring]
    exact (((tendsto_nhdsGT_eq (contDiff_homH0.continuous.continuousAt.const_mul c1) (by
      simp [homH0_def])).add hF_lim).sub (tendsto_homH1_nhdsGT_two.const_mul (C / 8))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hsol x hx).symm)
  exact ⟨⟨c1, hsol⟩, hlim, ⟨fun h0 ↦ by linarith [tendsto_nhds_unique hlim h0],
    fun hC ↦ by subst hC; simpa using hlim⟩⟩
/-- Zero-flux throat regularity for `exactInnerG1`: `homH0 * u → 0` as `x → 2+` iff `C = 0`. -/
theorem tendsto_throat_regular_iff_flux_zero_exactInnerG1 {u : ℝ → ℝ} {C : ℝ} (hu : ∀ x : ℝ, 2 < x →
      HasDerivAt u ((exactInnerG1 (Real.sqrt (1 - 2 / x)) + C) / homH0 x ^ 2) x) :
    (∃ c1 : ℝ, ∀ x : ℝ, 2 < x → homH0 x * u x = c1 * homH0 x + homH0 x * exactOuterF
      exactInnerG1 x - (C / 8) * homH1 x) ∧ Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2)
      (𝓝 (-C / 4)) ∧ (Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 0) ↔ C = 0) :=
  throat_regular_iff_flux_zero_core cont_G1 (fun _y ↦ integrableOn_exactInnerG1)
    tendsto_homH0_mul_exactOuterF_exactInnerG1 hu
/-- Zero-flux throat regularity for `exactInnerG2`: `homH0 * u → 0` as `x → 2+` iff `C = 0`. -/
theorem tendsto_throat_regular_iff_flux_zero_exactInnerG2 {u : ℝ → ℝ} {C : ℝ} (hu : ∀ x : ℝ, 2 < x →
      HasDerivAt u ((exactInnerG2 (Real.sqrt (1 - 2 / x)) + C) / homH0 x ^ 2) x) :
    (∃ c1 : ℝ, ∀ x : ℝ, 2 < x → homH0 x * u x = c1 * homH0 x + homH0 x * exactOuterF
      exactInnerG2 x - (C / 8) * homH1 x) ∧ Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2)
      (𝓝 (-C / 4)) ∧ (Tendsto (fun x ↦ homH0 x * u x) (𝓝[>] 2) (𝓝 0) ↔ C = 0) :=
  throat_regular_iff_flux_zero_core cont_G2 (fun _y ↦ integrableOn_exactInnerG2)
    tendsto_homH0_mul_exactOuterF_exactInnerG2 hu

/-! ### 5. Large-`x` Asymptotics, Nonzero Love Coefficients, and Non-Cancellation -/
/-- Exact asymptotic constant `exactC1 = 217 / 32 - (45 / 8) * Real.log 2` for `exactSolution1`. -/
@[expose] def exactC1 : ℝ := 217 / 32 - (45 / 8) * Real.log 2
/-- Definitional unfolding lemma for `exactC1`. -/
theorem exactC1_def : exactC1 = 217 / 32 - (45 / 8) * Real.log 2 := rfl
/-- Exact asymptotic constant `exactC2 = 533 / 96 - (35 / 8) * Real.log 2` for `exactSolution2`. -/
@[expose] def exactC2 : ℝ := 533 / 96 - (35 / 8) * Real.log 2
/-- Definitional unfolding lemma for `exactC2`. -/
theorem exactC2_def : exactC2 = 533 / 96 - (35 / 8) * Real.log 2 := rfl
/-- Exact `1 / x^2` Love-number coefficient `exactLove1 = 87 / 40 - exactC1 / 5`. -/
@[expose] def exactLove1 : ℝ := 87 / 40 - exactC1 / 5
/-- Definitional unfolding lemma for `exactLove1`. -/
theorem exactLove1_def : exactLove1 = 87 / 40 - exactC1 / 5 := rfl
/-- Exact `1 / x^2` Love-number coefficient `exactLove2 = 163 / 120 - exactC2 / 5`. -/
@[expose] def exactLove2 : ℝ := 163 / 120 - exactC2 / 5
/-- Definitional unfolding lemma for `exactLove2`. -/
theorem exactLove2_def : exactLove2 = 163 / 120 - exactC2 / 5 := rfl
/-- Strict lower bound `1 < exactLove1`. -/
theorem one_lt_exactLove1 : 1 < exactLove1 := by
  rw [exactLove1_def, exactC1_def]; linarith [Real.log_two_gt_d9]
/-- Nonvanishing of the throat-regular `1 / x^2` Love-number coefficient `exactLove1`. -/
theorem exactLove1_ne_zero : exactLove1 ≠ 0 := by linarith [one_lt_exactLove1]
/-- Strict lower bound `1 / 2 < exactLove2`. -/
theorem one_half_lt_exactLove2 : 1 / 2 < exactLove2 := by
  rw [exactLove2_def, exactC2_def]; linarith [Real.log_two_gt_d9]
/-- Nonvanishing of the throat-regular `1 / x^2` Love-number coefficient `exactLove2`. -/
theorem exactLove2_ne_zero : exactLove2 ≠ 0 := by linarith [one_half_lt_exactLove2]

private lemma innerG_large_x_approx (a1 a3 a5 a7 d cLog b0 b1 b2 b3 c4 c3 c2 c1 c0 r0 r1 r2 : ℝ)
    (hd : 0 < d) (hc : 0 ≤ cLog) (hB : ∀ u : ℝ, a1 + a3 * (1 - 2 * u) + a5 * (1 - 2 * u) ^ 2 +
      a7 * (1 - 2 * u) ^ 3 = b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3) (hQB : ∀ u : ℝ,
      (1 - u - u ^ 2 / 2 - u ^ 3 / 2 - 5 * u ^ 4 / 8) * (b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3) -
      16 * d * (c4 + c3 * u + c2 * u ^ 2 + c1 * u ^ 3 + c0 * u ^ 4) =
      u ^ 5 * (r0 + r1 * u + r2 * u ^ 2)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 4 ≤ t →
      |innerG a1 a3 a5 a7 d cLog (Real.sqrt (1 - 2 / t)) - (c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 +
        c1 * t + c0 - cLog * Real.log t - cLog * Real.log 2)| ≤ C / t := by
  set CB := |b0| + |b1| + |b2| + |b3|; set CR := |r0| + |r1| + |r2|
  refine ⟨CB / (4 * d) + CR / (16 * d) + 4 * cLog, by positivity, fun t ht ↦ ?_⟩
  set u := 1 / t; set s := Real.sqrt (1 - 2 * u); set R := r0 + r1 * u + r2 * u ^ 2
  set q := 1 - u - u ^ 2 / 2 - u ^ 3 / 2 - 5 * u ^ 4 / 8
  set P := b0 + b1 * u + b2 * u ^ 2 + b3 * u ^ 3
  set Q4 := c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0
  have ⟨hu0, hu4, ht0⟩ : 0 < u ∧ u ≤ 1 / 4 ∧ t ≠ 0 :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) ht, by linarith⟩
  have ⟨hs_sq, hs0, hs_lt⟩ : s ^ 2 = 1 - 2 * u ∧ 0 ≤ s ∧ s < 1 :=
    ⟨Real.sq_sqrt (by linarith), Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos]; linarith⟩
  have hsq_pos : 1 ≤ s + q := by
    nlinarith [show 1 / 2 ≤ q by dsimp [q]; nlinarith [sq_nonneg u, pow_nonneg hu0.le 3],
      show 1 / 2 ≤ s by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact
        Real.sqrt_le_sqrt (by linarith)]
  have hsq_bd : |s - q| ≤ 4 * u ^ 5 := by
    have hp := (abs_poly3_le hu0.le (by linarith) (-7 / 4) (-7 / 8) (-5 / 8) (-25 / 64)).trans
      (by norm_num : |(-7 : ℝ) / 4| + |-7 / 8| + |-5 / 8| + |-25 / 64| ≤ 4)
    rw [show s - q = (s ^ 2 - q ^ 2) / (s + q) by
        field_simp [(show 0 < s + q by linarith).ne']; ring,
      abs_div, abs_of_pos (by linarith : 0 < s + q), show s ^ 2 - q ^ 2 = u ^ 5 * (-7 / 4 +
      (-7 / 8) * u + (-5 / 8) * u ^ 2 + (-25 / 64) * u ^ 3) by rw [hs_sq]; dsimp [q]; ring,
      abs_mul, abs_of_nonneg (pow_nonneg hu0.le 5)]
    exact (div_le_self (by positivity) hsq_pos).trans (by nlinarith [pow_nonneg hu0.le 5])
  set Frat := (a1 * s + a3 * s ^ 3 + a5 * s ^ 5 + a7 * s ^ 7) / (d * (1 - s ^ 2) ^ 4)
  have hrat_bd : |Frat - Q4| ≤ (CB / (4 * d) + CR / (16 * d)) * u := by
    have hdiff : Frat - Q4 = ((s - q) * P + u ^ 5 * R) / (16 * d * u ^ 4) := by
      dsimp [Frat, P, Q4]; rw [show t = 1 / u from (one_div_one_div t).symm,
        show a1 * s + a3 * s ^ 3 + a5 * s ^ 5 + a7 * s ^ 7 = s * P by
          dsimp [P]; rw [← hB u, ← hs_sq]; ring,
        show d * (1 - s ^ 2) ^ 4 = 16 * d * u ^ 4 by rw [hs_sq]; ring]
      field_simp [hd.ne', hu0.ne']; linear_combination hQB u
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 16 * d * u ^ 4)]
    refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (show |(s - q) * P| +
        |u ^ 5 * R| ≤ 4 * u ^ 5 * CB + u ^ 5 * CR by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0.le 5)]
      nlinarith [hsq_bd, abs_poly3_le hu0.le (by linarith) b0 b1 b2 b3,
        (show |R| ≤ CR by simpa [CR] using abs_poly3_le hu0.le (by linarith) r0 r1 r2 0),
        abs_nonneg P, abs_nonneg R, abs_nonneg (s - q), pow_nonneg hu0.le 5]))
      (by positivity)).trans_eq (by field_simp [hd.ne', hu0.ne']; ring)
  set Flog := cLog * Real.log ((1 + s) / (1 - s))
  have hlog_bd : |Flog - (cLog * Real.log t + cLog * Real.log 2)| ≤ 4 * cLog * u := by
    have hq : (1 + s) / (1 - s) = ((1 + s) / 2) ^ 2 * (2 * t) := by
      have h2t : (1 - s ^ 2) * t = 2 := by rw [hs_sq]; dsimp [u]; field_simp [ht0]; ring
      rw [div_eq_iff (show 1 - s ≠ 0 by linarith)]; linear_combination -((1 + s) / 2) * h2t
    have hlin : |Real.log ((1 + s) / 2)| ≤ 2 * u := by
      rw [abs_of_nonpos (Real.log_nonpos (by linarith) (by linarith)), ← Real.log_inv, inv_div]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [show 2 / (1 + s) - 1 = (1 - s ^ 2) / (1 + s) ^ 2 by
        field_simp [show 1 + s ≠ 0 by linarith]; ring, hs_sq, show 1 - (1 - 2 * u) = 2 * u by
        ring]; exact div_le_self (by positivity) (by nlinarith)
    rw [show Flog - (cLog * Real.log t + cLog * Real.log 2) = cLog * (2 * Real.log ((1 + s) / 2))
        by dsimp [Flog]; rw [hq, Real.log_mul (pow_ne_zero 2 (by linarith)) (by positivity),
          Real.log_pow, Real.log_mul (by norm_num) (by linarith)]; norm_num; ring,
      abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
  rw [show 2 / t = 2 * u by dsimp [u]; ring, show innerG a1 a3 a5 a7 d cLog s - (Q4 - cLog *
    Real.log t - cLog * Real.log 2) = (Frat - Q4) - (Flog - (cLog * Real.log t + cLog * Real.log 2))
    by dsimp [innerG, Frat, Flog]; ring]
  exact ((abs_sub _ _).trans (add_le_add hrat_bd hlog_bd)).trans_eq (by dsimp [u]; ring)
private lemma one_lt_log_of_four_le {t : ℝ} (ht : 4 ≤ t) : 1 < Real.log t := by
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
private lemma isLittleO_log_pow {k : ℕ} (hk : 1 ≤ k) : Real.log =o[atTop] (fun x : ℝ ↦ x ^ k) :=
  Real.isLittleO_log_id_atTop.trans_isBigO (IsBigO.of_bound 1 ((eventually_ge_atTop (1 : ℝ)).mono
    fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using
      le_self_pow₀ hx (by omega)))
private lemma integrableOn_log_div_pow_seven {x : ℝ} (hx4 : 4 ≤ x) : IntegrableOn (fun t ↦
    Real.log t / t ^ 7) (Ioi x) ∧ ∫ t in Ioi x, Real.log t / t ^ 7 = Real.log x / (6 * x ^ 6) +
      1 / (36 * x ^ 6) := by
  set g := fun t : ℝ ↦ -(Real.log t / (6 * t ^ 6) + 1 / (36 * t ^ 6))
  have hg_d : ∀ t ∈ Ici x, HasDerivAt g (Real.log t / t ^ 7) t := fun t ht ↦ by
    have htp : 0 < t := by linarith [hx4.trans (mem_Ici.mp ht)]
    exact (((Real.hasDerivAt_log htp.ne').fun_div ((hasDerivAt_pow 6 t).const_mul 6)
      (by positivity)).fun_add ((hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_pow 6 t
      ).const_mul 36) (by positivity))).neg.congr_deriv (by field_simp [htp.ne']; ring)
  have hg_t : Tendsto g atTop (𝓝 0) := by
    simpa using (((isLittleO_log_pow (k := 6) (by norm_num)).tendsto_div_nhds_zero.div_const 6).add
      ((tendsto_inv_atTop_zero.pow 6).div_const 36)).neg.congr' ((eventually_gt_atTop (0 : ℝ)
      ).mono fun t ht ↦ by dsimp [g]; field_simp [ht.ne'])
  have hnn : ∀ t ∈ Ioi x, 0 ≤ Real.log t / t ^ 7 := fun t ht ↦ div_nonneg (Real.log_nonneg
    (by linarith [hx4.trans (mem_Ioi.mp ht).le])) (pow_nonneg (by linarith [hx4.trans ht.le]) 7)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hg_d hnn hg_t,
    by simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hg_d hnn hg_t⟩
private lemma exactOuterF_asymptotic_core {G G₀ : ℝ → ℝ} (hG_cont : ContinuousOn G (Ioo 0 1))
    (hG_int : ∀ y : ℝ, 2 < y → IntegrableOn (fun t ↦ G (Real.sqrt (1 - 2 / t)) / homH0 t ^ 2)
      (Ioi y)) (b2 b1 b0 bm1 logC loveC : ℝ) (hG_approx : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ t : ℝ, 4 ≤ t →
      |G (Real.sqrt (1 - 2 / t)) - G₀ t| ≤ CG / t) (hcancel : ∀ t : ℝ, t ≠ 0 → (t ^ 3 - 2 * t ^ 2)
      * (2 * b2 * t + b1 - bm1 / t ^ 2 + logC * (1 - 2 * Real.log t) / t ^ 3 - 2 * loveC / t ^ 3)
      - (3 * t ^ 2 - 4 * t) * (b2 * t ^ 2 + b1 * t + b0 + bm1 / t + logC * Real.log t / t ^ 2 +
        loveC / t ^ 2) - G₀ t = (8 * logC * Real.log t + (8 * loveC - 2 * logC)) / t) :
    (fun x ↦ homH0 x * exactOuterF G x - (b2 * x ^ 2 + b1 * x + b0 + bm1 / x +
      logC * Real.log x / x ^ 2 + loveC / x ^ 2)) =O[atTop] (fun x ↦ Real.log x / x ^ 3) := by
  rcases hG_approx with ⟨CG, hCG0, hCG⟩
  let A (t : ℝ) := b2 * t ^ 2 + b1 * t + b0 + bm1 / t + logC * Real.log t / t ^ 2 + loveC / t ^ 2
  let A' (t : ℝ) := 2 * b2 * t + b1 - bm1 / t ^ 2 + logC * (1 - 2 * Real.log t) / t ^ 3 -
    2 * loveC / t ^ 3; let V (t : ℝ) := A t / homH0 t
  set Gs := fun t : ℝ ↦ G (Real.sqrt (1 - 2 / t))
  let V' (t : ℝ) := (homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t) / homH0 t ^ 2
  have hV_deriv : ∀ t : ℝ, 2 < t → HasDerivAt V (V' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith
    have hA' : HasDerivAt A (A' t) t := (((((hasDerivAt_poly2 _ b2 b1 b0 t fun _t ↦ rfl).fun_add
      (hasDerivAt_div_id bm1 ht0)).fun_add (((Real.hasDerivAt_log ht0).const_mul logC).fun_div
      (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0))).fun_add (hasDerivAt_div_sq loveC ht0)).congr_deriv
      (by dsimp [A']; field_simp [ht0]; ring))
    exact (hA'.fun_div (hasDerivAt_homH0 t) (homH0_pos ht).ne').congr_deriv (by dsimp [V']; ring)
  set M := 8 * |logC| + |8 * loveC - 2 * logC| + CG
  have hdiff_bd : ∀ t : ℝ, 4 ≤ t → |V' t - Gs t / homH0 t ^ 2| ≤ 4 * M * (Real.log t / t ^ 7) :=
    fun t ht ↦ by
      have ⟨ht0p, hlog1⟩ : 0 < t ∧ 1 ≤ Real.log t := ⟨by linarith, (one_lt_log_of_four_le ht).le⟩
      have hH0_pos : 0 < homH0 t ^ 2 := pow_pos (homH0_pos (by linarith)) 2
      have hnum : |homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - Gs t| ≤ M * Real.log t / t := by
        rw [show homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - Gs t = (8 * logC * Real.log t +
          (8 * loveC - 2 * logC)) / t - (Gs t - G₀ t) by
          rw [homH0_def]; dsimp [A, A', Gs]; linarith [hcancel t ht0p.ne']]
        refine ((abs_sub _ _).trans (add_le_add ((div_le_div_of_nonneg_right (abs_add_le _ _)
          ht0p.le).trans_eq' (by rw [abs_div, abs_of_pos ht0p])) (hCG t ht))).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_nonneg (zero_le_one.trans hlog1), ← add_div]
        refine div_le_div_of_nonneg_right (by
          dsimp [M]
          nlinarith [le_mul_of_one_le_right (abs_nonneg (8 * loveC - 2 * logC)) hlog1,
            le_mul_of_one_le_right hCG0 hlog1]) ht0p.le
      rw [show V' t - Gs t / homH0 t ^ 2 = (homH0 t * A' t - (3 * t ^ 2 - 4 * t) * A t - Gs t) /
        homH0 t ^ 2 by dsimp [V']; ring, abs_div, abs_of_pos hH0_pos, div_le_iff₀ hH0_pos]
      exact hnum.trans ((mul_le_mul_of_nonneg_left (homH0_sq_ge_div4 ht) (by positivity)).trans_eq'
        (by field_simp [ht0p.ne']))
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    have hi (k : ℕ) : Tendsto (fun t : ℝ ↦ 1 / t ^ (k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero k))
    simpa using (((((((((hi 0).const_mul b2).add ((hi 1).const_mul b1)).add ((hi 2).const_mul b0)
      ).add ((hi 3).const_mul bm1)).add ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul
      (hi 3)).const_mul logC)).add ((hi 4).const_mul loveC)).mul ((tendsto_const_nhds (x :=
      (1 : ℝ)).sub ((hi 0).const_mul 2)).inv₀ (by norm_num))).congr' ((eventually_gt_atTop (2 : ℝ)
      ).mono fun t ht ↦ by
        dsimp [V, A]; rw [homH0_def]
        field_simp [show t ≠ 0 by linarith, show t - 2 ≠ 0 by linarith]))
  refine IsBigO.of_bound (4 * M * (1 / 6 + 1 / 36)) ((eventually_ge_atTop (4 : ℝ)).mono
    fun x hx4' ↦ ?_)
  have ⟨hx0, hlog1⟩ : 0 < x ∧ 1 ≤ Real.log x := ⟨by linarith, (one_lt_log_of_four_le hx4').le⟩
  have hlog_int := integrableOn_log_div_pow_seven hx4'
  have hdiff_ae : ∀ᵐ t ∂volume.restrict (Ioi x), ‖V' t - Gs t / homH0 t ^ 2‖ ≤
      4 * M * (Real.log t / t ^ 7) := (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
    rw [Real.norm_eq_abs]; exact hdiff_bd t (hx4'.trans (mem_Ioi.mp ht).le)
  have hV'_int : IntegrableOn V' (Ioi x) := by
    have hV'_c : ContinuousOn V' (Ioi 2) := fun t ht ↦ by
      have ⟨ht0p, ht2p⟩ : 0 < t ∧ 0 < t - 2 := ⟨lt_trans two_pos ht, sub_pos.mpr ht⟩
      dsimp only [V', A, A']; simp only [homH0_def]
      exact (show ContinuousAt _ t by fun_prop (disch := positivity)).continuousWithinAt
    rw [show V' = fun t ↦ (V' t - Gs t / homH0 t ^ 2) + Gs t / homH0 t ^ 2 by ext; ring]
    exact ((hlog_int.1.const_mul (4 * M)).mono' (((hV'_c.sub (continuousOn_exactOuter_integrand
      hG_cont)).mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi)
      hdiff_ae).add (hG_int x (by linarith))
  have hsub : exactOuterF G x - V x = ∫ t in Ioi x, (V' t - Gs t / homH0 t ^ 2) := by
    rw [integral_sub hV'_int (hG_int x (by linarith)), show ∫ t in Ioi x, V' t = -V x by
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht ↦ hV_deriv t
        (by linarith [hx4'.trans ht])) hV'_int hV_tend, exactOuterF_def]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (zero_le_one.trans hlog1) (pow_nonneg hx0.le 3)),
    show homH0 x * exactOuterF G x - A x = homH0 x * (exactOuterF G x - V x) by
      dsimp [V]; field_simp [(homH0_pos (show 2 < x by linarith)).ne'],
    abs_mul, abs_of_pos (homH0_pos (show 2 < x by linarith)), hsub, ← Real.norm_eq_abs]
  refine (mul_le_mul (show homH0 x ≤ x ^ 3 by rw [homH0_def]; nlinarith [sq_nonneg x])
    ((norm_integral_le_of_norm_le (hlog_int.1.const_mul (4 * M)) hdiff_ae).trans_eq
      (by rw [integral_const_mul, hlog_int.2])) (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hlog1 (by positivity : (0 : ℝ) ≤ 36 * x ^ 6)))
      (by dsimp [M]; positivity)) (pow_nonneg hx0.le 3)).trans_eq (by field_simp [hx0.ne']))
/-- Large-`x` asymptotic expansion of `homH0 x * exactOuterF exactInnerG1 x` (`O(ln x / x^3)`). -/
theorem exactOuterF_exactInnerG1_asymptotic : (fun x ↦ homH0 x * exactOuterF exactInnerG1 x -
    (-(1 / 4) * x ^ 2 + (1 / 2) * x + 3 / 4 + (13 / 8) / x + (9 / 8) * Real.log x / x ^ 2 +
      exactLove1 / x ^ 2)) =O[atTop] (fun x ↦ Real.log x / x ^ 3) :=
  exactOuterF_asymptotic_core cont_G1 (fun _y ↦ integrableOn_exactInnerG1) (-(1 / 4)) (1 / 2)
    (3 / 4) (13 / 8) (9 / 8) exactLove1
    (exactInnerG1_eq ▸ innerG_large_x_approx (-83) 219 (-165) 45 4 (45 / 8) 16 (-48) (-120) (-360)
      (1 / 4) (-1) (-(5 / 4)) (-(7 / 2)) (217 / 32) 270 255 225 (by norm_num) (by norm_num)
      (fun _t ↦ by ring) (fun _t ↦ by ring))
    (fun _t ht ↦ by rw [exactLove1_def, exactC1_def]; field_simp [ht]; ring)
/-- Large-`x` asymptotic expansion of `homH0 x * exactOuterF exactInnerG2 x` (`O(ln x / x^3)`). -/
theorem exactOuterF_exactInnerG2_asymptotic : (fun x ↦ homH0 x * exactOuterF exactInnerG2 x -
    ((1 / 4) * x ^ 2 + (1 / 6) * x + 13 / 36 + (71 / 72) / x + (7 / 8) * Real.log x / x ^ 2 +
      exactLove2 / x ^ 2)) =O[atTop] (fun x ↦ Real.log x / x ^ 3) :=
  exactOuterF_asymptotic_core cont_G2 (fun _y ↦ integrableOn_exactInnerG2) (1 / 4) (1 / 6)
    (13 / 36) (71 / 72) (7 / 8) exactLove2
    (exactInnerG2_eq ▸ innerG_large_x_approx (-279) 511 (-385) 105 12 (35 / 8) (-48) (-112)
      (-280) (-840) (-(1 / 4)) (-(1 / 3)) (-(3 / 4)) (-(5 / 2)) (533 / 96) 630 595 525 (by norm_num)
      (by norm_num) (fun _t ↦ by ring) (fun _t ↦ by ring))
    (fun _t ht ↦ by rw [exactLove2_def, exactC2_def]; field_simp [ht]; ring)

/-- Large-`x` decay of the second homogeneous mode: `homH1 =O[atTop] (fun x ↦ 1 / x ^ 2)`. -/
theorem homH1_isBigO_inv_sq : homH1 =O[atTop] (fun x ↦ 1 / x ^ 2) := by
  refine IsBigO.of_bound 72 ((eventually_ge_atTop (4 : ℝ)).mono fun x hx4 ↦ ?_)
  have hx0 : 0 < x := by linarith
  have hlog_bd : |Real.log (1 - 2 / x) + (2 / x + 2 / x ^ 2 + 8 / (3 * x ^ 3) + 4 / x ^ 4)| ≤
      64 / x ^ 5 := by
    have hlog := Real.abs_log_sub_add_sum_range_le
      (by rw [abs_of_pos (by positivity : 0 < 2 / x), div_lt_one hx0]; linarith) 4
    rw [add_comm, show ∑ i ∈ Finset.range 4, (2 / x) ^ (i + 1) / (i + 1 : ℝ) = 2 / x + 2 / x ^ 2 +
      8 / (3 * x ^ 3) + 4 / x ^ 4 by simp [Finset.sum_range_succ]; ring] at hlog
    refine hlog.trans ?_; rw [abs_of_pos (by positivity : 0 < 2 / x)]
    exact (div_le_div₀ (by positivity) le_rfl (by norm_num) (show (1 : ℝ) / 2 ≤ 1 - 2 / x by
      rw [le_sub_comm, div_le_iff₀ hx0]; linarith)).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / x ^ 2), show homH1 x =
    homH0 x * (Real.log (1 - 2 / x) + (2 / x + 2 / x ^ 2 + 8 / (3 * x ^ 3) + 4 / x ^ 4)) +
    8 / x ^ 2 by rw [homH1_def, homH0_def]; field_simp [hx0.ne']; ring]
  have hbd : |homH0 x * (Real.log (1 - 2 / x) + (2 / x + 2 / x ^ 2 + 8 / (3 * x ^ 3) +
      4 / x ^ 4))| + |8 / x ^ 2| ≤ x ^ 3 * (64 / x ^ 5) + 8 / x ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 / x ^ 2)]
    exact add_le_add (mul_le_mul (show |homH0 x| ≤ x ^ 3 by
      rw [homH0_def, abs_of_nonneg (mul_nonneg (sq_nonneg x) (by linarith))]
      nlinarith [sq_nonneg x]) hlog_bd (abs_nonneg _) (by positivity)) le_rfl
  exact ((abs_add_le _ _).trans hbd).trans_eq (by field_simp [hx0.ne']; ring)
private lemma not_isLittleO_sum_pow_add_log : ∀ (n : ℕ) (a : ℕ → ℝ) {cLog : ℝ}, cLog ≠ 0 →
    ¬ ((fun x ↦ (∑ i ∈ Finset.range n, a i * x ^ i) + cLog * Real.log x) =o[atTop] Real.log)
  | 0, _a, _c, hc, h => by
    rcases ((isLittleO_iff.mp (by simpa using h) (half_pos (abs_pos.mpr hc))).and
      (Ici_mem_atTop (4 : ℝ))).exists with ⟨x, hbd, hx4⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by linarith [one_lt_log_of_four_le hx4] : 0 < Real.log x)] at hbd
    nlinarith [one_lt_log_of_four_le hx4, abs_pos.mpr hc]
  | 1, a, _c, hc, h => not_isLittleO_sum_pow_add_log 0 a hc
    (by simpa using h.sub ((isLittleO_const_id_atTop (a 0)).comp_tendsto Real.tendsto_log_atTop))
  | n + 2, a, cLog, hc, h => by
    have hsplit : (fun x ↦ a (n + 1) * x ^ (n + 1) + ((∑ i ∈ Finset.range (n + 1), a i * x ^ i)
        + cLog * Real.log x)) =o[atTop] Real.log := h.congr' (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Finset.sum_range_succ]; ring) .rfl
    have hsum : (fun x : ℝ ↦ ∑ i ∈ Finset.range (n + 1), a i * x ^ i) =o[atTop]
        (fun x : ℝ ↦ x ^ (n + 1)) := (IsLittleO.sum fun i hi ↦ (isLittleO_pow_pow_atTop_of_lt
      (Finset.mem_range.mp hi)).const_mul_left (a i)).congr' (Eventually.of_forall fun _t ↦
      by simp) .rfl
    have hpow : (fun x : ℝ ↦ a (n + 1) * x ^ (n + 1)) =o[atTop] (fun x : ℝ ↦ x ^ (n + 1)) := by
      simpa using (hsplit.trans (isLittleO_log_pow (Nat.succ_pos n))).sub
        (hsum.add ((isLittleO_log_pow (Nat.succ_pos n)).const_mul_left cLog))
    have han : a (n + 1) = 0 := tendsto_const_nhds_iff.mp (hpow.tendsto_div_nhds_zero.congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
        mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) (by linarith))))
    exact not_isLittleO_sum_pow_add_log (n + 1) a hc (hsplit.congr' (Eventually.of_forall fun x ↦
      by dsimp only; rw [han, zero_mul, zero_add]) .rfl)
private lemma no_laurent_cancel_core {G : ℝ → ℝ} {b2 b1 b0 bm1 logC loveC : ℝ} (hcLog : logC ≠ 0)
    (hasymp : (fun x ↦ homH0 x * exactOuterF G x - (b2 * x ^ 2 + b1 * x + b0 + bm1 / x +
      logC * Real.log x / x ^ 2 + loveC / x ^ 2)) =O[atTop] (fun x ↦ Real.log x / x ^ 3))
    (c1 c2 a3 a2 a1 a0 am1 am2 : ℝ) : ¬ ((fun x ↦ c1 * homH0 x + c2 * homH1 x + homH0 x *
      exactOuterF G x - (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
      (fun x ↦ Real.log x / x ^ 2)) := by
  intro hcand
  have hasymp_o : (fun x ↦ homH0 x * exactOuterF G x - (b2 * x ^ 2 + b1 * x + b0 + bm1 / x +
      logC * Real.log x / x ^ 2 + loveC / x ^ 2)) =o[atTop] (fun x ↦ Real.log x / x ^ 2) :=
    hasymp.trans_isLittleO (((isBigO_refl (fun x : ℝ ↦ Real.log x / x ^ 3) atTop).mul_isLittleO
      (isLittleO_const_id_atTop (1 : ℝ))).congr' (Eventually.of_forall fun _t ↦ by simp)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        simp only [id_eq]; field_simp [show x ≠ 0 by linarith]))
  have hH1_o : (fun x ↦ c2 * homH1 x) =o[atTop] (fun x ↦ Real.log x / x ^ 2) :=
    ((homH1_isBigO_inv_sq.const_mul_left c2).mul_isLittleO ((isLittleO_const_id_atTop
      (1 : ℝ)).comp_tendsto Real.tendsto_log_atTop)).congr' (Eventually.of_forall fun _t ↦ by simp)
      (Eventually.of_forall fun _t ↦ by simp only [Function.comp_def, id_eq]; ring)
  let coef : ℕ → ℝ := fun
    | 0 => loveC - am2 | 1 => bm1 - am1 | 2 => b0 - a0
    | 3 => b1 - a1 | 4 => -2 * c1 + b2 - a2 | 5 => c1 - a3 | _ + 6 => 0
  exact not_isLittleO_sum_pow_add_log 6 coef hcLog (((isBigO_refl (fun x : ℝ ↦ x ^ 2)
    atTop).mul_isLittleO ((hcand.sub hasymp_o).sub hH1_o)).congr' ((eventually_ge_atTop
    (1 : ℝ)).mono fun x hx ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [coef]; rw [homH0_def]; field_simp [show x ≠ 0 by linarith]; ring)
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by field_simp [show x ≠ 0 by linarith]))
/-- Non-cancellation of `(9 / 8) * Real.log x / x ^ 2` for `exactSolution1`. -/
theorem no_laurent_cancel_exactSolution1 (c1 c2 a3 a2 a1 a0 am1 am2 : ℝ) :
    ¬ ((fun x ↦ c1 * homH0 x + c2 * homH1 x + homH0 x * exactOuterF exactInnerG1 x -
        (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
        (fun x ↦ Real.log x / x ^ 2)) :=
  no_laurent_cancel_core (by norm_num) exactOuterF_exactInnerG1_asymptotic c1 c2 a3 a2 a1 a0 am1 am2
/-- Non-cancellation of `(7 / 8) * Real.log x / x ^ 2` for `exactSolution2`. -/
theorem no_laurent_cancel_exactSolution2 (c1 c2 a3 a2 a1 a0 am1 am2 : ℝ) :
    ¬ ((fun x ↦ c1 * homH0 x + c2 * homH1 x + homH0 x * exactOuterF exactInnerG2 x -
        (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 + am1 / x + am2 / x ^ 2)) =o[atTop]
        (fun x ↦ Real.log x / x ^ 2)) :=
  no_laurent_cancel_core (by norm_num) exactOuterF_exactInnerG2_asymptotic c1 c2 a3 a2 a1 a0 am1 am2

end Papers.arxiv_2605_03025
end
end
