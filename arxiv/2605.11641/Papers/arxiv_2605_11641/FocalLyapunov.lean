module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11641.DesingularizedSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quartic Poincaré–Lyapunov Function and Nonexistence of Periodic Orbits

This module formalizes the nonlinear stability analysis around the critical equilibria
`P₁ = (1 / √3, π / 6)` and `P₂ = (-1 / √3, -π / 6)` of `desingularizedVec` from Section 2 of
Rafael López, *"The Newton's problem assuming non-constant density of the fluid"*
(`arXiv:2605.11641`).

Although the linearization of `desingularizedVec` at `P₁` and `P₂` is a linear center, the quartic
Poincaré–Lyapunov function `focalLyapunovPos` in `u = √3 x - 1` and `v = θ - π / 6` has Lie
derivative `-(√3 / 12) (u² + 8 v²)² + O(‖(u, v)‖⁵) < 0` on a punctured neighborhood of `P₁` (and
symmetrically via `focalLyapunovNeg` near `P₂`), ruling out nontrivial closed periodic orbits near
`P₁` and `P₂`.

## Main declarations

* `Papers.«arxiv-2605.11641».focalLyapunovPos`, `Papers.«arxiv-2605.11641».focalLyapunovNeg`:
  quartic Poincaré–Lyapunov functions centered at `P₁` and `P₂`.
* `Papers.«arxiv-2605.11641».exists_fderiv_focalLyapunovPos_remainder_bound`,
  `Papers.«arxiv-2605.11641».exists_ball_fderiv_focalLyapunovPos_neg`,
  `Papers.«arxiv-2605.11641».exists_ball_fderiv_focalLyapunovNeg_neg`:
  quartic remainder bound and strict negative-definiteness of the Lie derivative on punctured balls.
* `Papers.«arxiv-2605.11641».no_periodic_orbit_desingularizedVec_pos`,
  `Papers.«arxiv-2605.11641».no_periodic_orbit_desingularizedVec_neg`:
  strict decrease of `focalLyapunovPos` and `focalLyapunovNeg` along nonconstant trajectories and
  nonexistence of closed periodic orbits near `P₁` and `P₂`.
* `Papers.«arxiv-2605.11641».no_periodic_orbit_isPhasePlaneSolOn_pos`,
  `Papers.«arxiv-2605.11641».no_periodic_orbit_isPhasePlaneSolOn_neg`:
  strict monotonicity of `x(s)` and nonexistence of nontrivial periodic orbits of `phasePlaneVec`
  (`IsPhasePlaneSolOn`) near `P₁` and `P₂`.

## Source correspondence

* Section 2 (lines 231–233 of `arXiv:2605.11641v1`): nonlinear behavior around `P₁` and `P₂`.

## Formalization notes

* **Nonlinear focus vs. topological circles near `P₁` and `P₂`**: In `arXiv:2605.11641v1`, the
  center linearization at `P₁` and `P₂` is used to assert that the surrounding flow consists of
  topological circles. Expanding `focalLyapunovPos` shows negative quartic Lie derivative
  `-(√3 / 12) (u² + 8 v²)² + O(‖(u, v)‖⁵) < 0` near `P₁` (and symmetrically near `P₂`), so `P₁`
  and `P₂` are asymptotically stable weak foci with no nontrivial closed periodic orbits nearby.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! #### Quartic Poincaré–Lyapunov Function and Nonexistence of Periodic Orbits -/

private lemma nonneg_of_zero_and_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x ≥ 0, 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x).deriv.symm ▸ hnn x (interior_subset hx))
  simpa [hf0] using hm self_mem_Ici ht ht

private lemma cos_sin_taylor_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.cos t - (1 - t ^ 2 / 2) ∧ 0 ≤ Real.sin t - (t - t ^ 3 / 6) ∧
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t ∧
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
  have hf₀ : ∀ x ≥ 0, 0 ≤ x - Real.sin x := fun x hx ↦
    nonneg_of_zero_and_deriv (f' := fun y ↦ 1 - Real.cos y) (by simp)
      (fun y ↦ ((hasDerivAt_id y).fun_sub (Real.hasDerivAt_sin y)).congr_deriv
        (by dsimp only [id_eq]))
      (fun y _ ↦ sub_nonneg.2 (Real.cos_le_one y)) hx
  have hf₁ : ∀ x ≥ 0, 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := fun x hx ↦
    nonneg_of_zero_and_deriv (f' := fun y ↦ y - Real.sin y) (by simp)
      (fun y ↦ ((Real.hasDerivAt_cos y).fun_sub
        ((hasDerivAt_const y (1 : ℝ)).fun_sub
          (((hasDerivAt_id y).pow 2).div_const 2))).congr_deriv
        (by dsimp only [id_eq]; ring))
      hf₀ hx
  have hf₂ : ∀ x ≥ 0, 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx ↦
    nonneg_of_zero_and_deriv (by simp) (fun y ↦ ((Real.hasDerivAt_sin y).sub
      ((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6))).congr_deriv
      (by dsimp only [id_eq]; ring)) hf₁ hx
  have hf₃ : ∀ x ≥ 0, 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := fun x hx ↦
    nonneg_of_zero_and_deriv (by simp) (fun y ↦ ((((hasDerivAt_const y (1 : ℝ)).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).add
      (((hasDerivAt_id y).pow 4).div_const 24)).sub (Real.hasDerivAt_cos y)).congr_deriv
      (by dsimp only [id_eq]; ring)) hf₂ hx
  have hf₄ : ∀ x ≥ 0, 0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := fun x hx ↦
    nonneg_of_zero_and_deriv (by simp) (fun y ↦ ((((hasDerivAt_id y).sub
      (((hasDerivAt_id y).pow 3).div_const 6)).add
      (((hasDerivAt_id y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)).congr_deriv
      (by dsimp only [id_eq]; ring)) hf₃ hx
  exact ⟨hf₁ t ht, hf₂ t ht, hf₃ t ht, hf₄ t ht⟩

private lemma abs_cos_sub_quad_le (z : ℝ) : |Real.cos z - (1 - z ^ 2 / 2)| ≤ z ^ 4 / 24 := by
  have h := cos_sin_taylor_nonneg (abs_nonneg z)
  have hcos : Real.cos |z| = Real.cos z := by
    rcases le_or_gt 0 z with hz | hz <;> simp [abs_of_nonneg, abs_of_neg, Real.cos_neg, *]
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  have h4 : |z| ^ 4 = z ^ 4 := by linear_combination (|z| ^ 2 + z ^ 2) * h2
  rw [hcos, h2, h4] at h
  exact abs_le.2 ⟨by linarith [h.1, sq_nonneg (z ^ 2)], by linarith [h.2.2.1]⟩

private lemma abs_sin_sub_cubic_le (z : ℝ) : |Real.sin z - (z - z ^ 3 / 6)| ≤ |z| ^ 5 / 120 := by
  rcases le_or_gt 0 z with hz | hz
  · have h := cos_sin_taylor_nonneg hz; rw [abs_of_nonneg hz]
    exact abs_le.2 ⟨by linarith [h.2.1, pow_nonneg hz 5], by linarith [h.2.2.2]⟩
  · have h := cos_sin_taylor_nonneg (neg_nonneg.2 hz.le)
    rw [abs_of_neg hz, show Real.sin z - (z - z ^ 3 / 6) =
      -(Real.sin (-z) - (-z - (-z) ^ 3 / 6)) by rw [Real.sin_neg]; ring, abs_neg]
    exact abs_le.2 ⟨by linarith [h.2.1, pow_nonneg (neg_nonneg.2 hz.le) 5], by linarith [h.2.2.2]⟩

/-- Quartic Poincaré–Lyapunov function around `P₁ = (1 / √3, π / 6)` in coordinates
`u = √3 x - 1` and `v = θ - π / 6`. -/
def focalLyapunovPos (p : ℝ × ℝ) : ℝ :=
  let u := Real.sqrt 3 * p.1 - 1; let v := p.2 - Real.pi / 6
  u ^ 2 + 8 * v ^ 2 - (2 / 9) * u ^ 3 + (16 / 3) * u * v ^ 2 -
    (16 * Real.sqrt 3 / 9) * v ^ 3 + (11 / 72) * u ^ 4 -
    (Real.sqrt 3 / 9) * u ^ 3 * v - (2 / 9) * u ^ 2 * v ^ 2 - (8 * Real.sqrt 3 / 3) * u * v ^ 3

theorem focalLyapunovPos_def (p : ℝ × ℝ) :
    focalLyapunovPos p =
      let u := Real.sqrt 3 * p.1 - 1; let v := p.2 - Real.pi / 6
      u ^ 2 + 8 * v ^ 2 - (2 / 9) * u ^ 3 + (16 / 3) * u * v ^ 2 -
        (16 * Real.sqrt 3 / 9) * v ^ 3 + (11 / 72) * u ^ 4 -
        (Real.sqrt 3 / 9) * u ^ 3 * v - (2 / 9) * u ^ 2 * v ^ 2 -
        (8 * Real.sqrt 3 / 3) * u * v ^ 3 := rfl

/-- Symmetric quartic Poincaré–Lyapunov function `focalLyapunovPos (-p)` around `P₂`. -/
def focalLyapunovNeg (p : ℝ × ℝ) : ℝ := focalLyapunovPos (-p)

theorem focalLyapunovNeg_def (p : ℝ × ℝ) : focalLyapunovNeg p = focalLyapunovPos (-p) := rfl

theorem contDiff_focalLyapunovPos : ContDiff ℝ (⊤ : ℕ∞) focalLyapunovPos := by
  rw [show focalLyapunovPos = fun p : ℝ × ℝ ↦
    let u := Real.sqrt 3 * p.1 - 1; let v := p.2 - Real.pi / 6
    u ^ 2 + 8 * v ^ 2 - (2 / 9) * u ^ 3 + (16 / 3) * u * v ^ 2 -
      (16 * Real.sqrt 3 / 9) * v ^ 3 + (11 / 72) * u ^ 4 - (Real.sqrt 3 / 9) * u ^ 3 * v -
      (2 / 9) * u ^ 2 * v ^ 2 - (8 * Real.sqrt 3 / 3) * u * v ^ 3 from rfl]
  dsimp only; fun_prop

theorem contDiff_focalLyapunovNeg : ContDiff ℝ (⊤ : ℕ∞) focalLyapunovNeg :=
  contDiff_focalLyapunovPos.comp contDiff_neg

@[simp, grind =]
theorem focalLyapunovPos_criticalPointPos : focalLyapunovPos criticalPointPos = 0 := by
  have h1 : Real.sqrt 3 * criticalSlope - 1 = 0 := by
    rw [criticalSlope_def, mul_one_div_cancel (by positivity), sub_self]
  simp [focalLyapunovPos_def, criticalPointPos_def, h1]

@[simp, grind =]
theorem focalLyapunovNeg_criticalPointNeg : focalLyapunovNeg criticalPointNeg = 0 := by
  rw [focalLyapunovNeg_def, criticalPointNeg_eq_neg, neg_neg, focalLyapunovPos_criticalPointPos]

private def dlyap_du (u v : ℝ) : ℝ :=
  2 * u - (2 / 3) * u ^ 2 + (16 / 3) * v ^ 2 + (11 / 18) * u ^ 3 -
    (Real.sqrt 3 / 3) * u ^ 2 * v - (4 / 9) * u * v ^ 2 - (8 * Real.sqrt 3 / 3) * v ^ 3

private def dlyap_dv (u v : ℝ) : ℝ :=
  16 * v + (32 / 3) * u * v - (16 * Real.sqrt 3 / 3) * v ^ 2 -
    (Real.sqrt 3 / 9) * u ^ 3 - (4 / 9) * u ^ 2 * v - 8 * Real.sqrt 3 * u * v ^ 2

private lemma fderiv_focalLyapunovPos_apply (p w : ℝ × ℝ) :
    fderiv ℝ focalLyapunovPos p w =
      dlyap_du (Real.sqrt 3 * p.1 - 1) (p.2 - Real.pi / 6) * (Real.sqrt 3 * w.1) +
        dlyap_dv (Real.sqrt 3 * p.1 - 1) (p.2 - Real.pi / 6) * w.2 := by
  set u := Real.sqrt 3 * p.1 - 1; set v := p.2 - Real.pi / 6
  set du := Real.sqrt 3 * w.1; set dv := w.2
  let g : ℝ → ℝ × ℝ := fun t ↦ p + t • w
  have hg : HasDerivAt g w 0 := ((hasDerivAt_const (0 : ℝ) p).add
    ((hasDerivAt_id (0 : ℝ)).smul_const w)).congr_deriv (by simp)
  have hdf : HasFDerivAt focalLyapunovPos (fderiv ℝ focalLyapunovPos p) (g 0) := by
    simpa only [g, zero_smul, add_zero] using
      ((contDiff_focalLyapunovPos.differentiable (by norm_num)) p).hasFDerivAt
  have hline1 : HasDerivAt (fun t ↦ focalLyapunovPos (g t)) (fderiv ℝ focalLyapunovPos p w) 0 :=
    hdf.comp_hasDerivAt 0 hg
  let Q : ℝ → ℝ := fun t ↦
    (du ^ 2 + 8 * dv ^ 2 - (2 / 3) * u * du ^ 2 + (16 / 3) * du * (2 * v * dv) +
        (16 / 3) * u * dv ^ 2 - (16 * Real.sqrt 3 / 3) * v * dv ^ 2 +
        (11 / 12) * u ^ 2 * du ^ 2 - (Real.sqrt 3 / 3) * u * du ^ 2 * v -
        (Real.sqrt 3 / 3) * u ^ 2 * du * dv - (2 / 9) * du ^ 2 * v ^ 2 -
        (8 / 9) * u * du * v * dv - (2 / 9) * u ^ 2 * dv ^ 2 -
        8 * Real.sqrt 3 * u * v * dv ^ 2 - 8 * Real.sqrt 3 * du * v ^ 2 * dv) +
      t * (-(2 / 9) * du ^ 3 + (16 / 3) * du * dv ^ 2 - (16 * Real.sqrt 3 / 9) * dv ^ 3 +
        (11 / 18) * u * du ^ 3 - (Real.sqrt 3 / 9) * du ^ 3 * v -
        (Real.sqrt 3 / 3) * u * du ^ 2 * dv - (4 / 9) * du ^ 2 * v * dv -
        (4 / 9) * u * du * dv ^ 2 - 8 * Real.sqrt 3 * du * v * dv ^ 2 -
        (8 * Real.sqrt 3 / 3) * u * dv ^ 3) +
      t ^ 2 * ((11 / 72) * du ^ 4 - (Real.sqrt 3 / 9) * du ^ 3 * dv -
        (2 / 9) * du ^ 2 * dv ^ 2 - (8 * Real.sqrt 3 / 3) * du * dv ^ 3)
  let L₀ : ℝ := dlyap_du u v * du + dlyap_dv u v * dv
  have hpoly : ∀ t : ℝ,
      focalLyapunovPos (p + t • w) - focalLyapunovPos p = t * (L₀ + t * Q t) := fun t ↦ by
    simp only [focalLyapunovPos_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, L₀, Q, dlyap_du, dlyap_dv, u, v, du, dv]; ring
  have hline2 : HasDerivAt (fun t ↦ focalLyapunovPos (g t)) L₀ 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous fun t : ℝ ↦ L₀ + t * Q t := by dsimp [Q]; fun_prop
    have ht0 : Tendsto (fun t : ℝ ↦ L₀ + t * Q t) (𝓝[≠] 0) (𝓝 L₀) := by
      simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht_ne : t ≠ 0)
    simp only [g, zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [hpoly t, inv_mul_cancel_left₀ ht_ne]
  exact hline1.unique hline2

private lemma abs_monomial_le {u v ρ : ℝ} (hu : |u| ≤ ρ) (hv : |v| ≤ ρ) (hρ : 0 ≤ ρ)
    (i j : ℕ) : |u ^ i * v ^ j| ≤ ρ ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg u) hu i)
    (pow_le_pow_left₀ (abs_nonneg v) hv j) (by positivity) (by positivity)

private lemma abs_monomial_le_ρ {u v ρ : ℝ} (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1)
    (hu : |u| ≤ ρ) (hv : |v| ≤ ρ) (hρ : 0 ≤ ρ) {i j : ℕ} (hij : 1 ≤ i + j) :
    |u ^ i * v ^ j| ≤ ρ := by
  rcases i with _ | i'
  · rcases j with _ | j'
    · omega
    · rw [pow_zero, one_mul, pow_succ', abs_mul, abs_pow]
      exact (mul_le_mul hv (pow_le_one₀ (abs_nonneg v) hv1) (by positivity) hρ).trans (mul_one ρ).le
  · rw [pow_succ', mul_assoc, abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 : |u| ^ i' * |v| ^ j ≤ 1 := (mul_le_mul (pow_le_one₀ (abs_nonneg u) hu1)
      (pow_le_one₀ (abs_nonneg v) hv1) (by positivity) zero_le_one).trans (one_mul 1).le
    exact (mul_le_mul hu h1 (by positivity) hρ).trans (mul_one ρ).le

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  have h4 : (2 : ℝ) = Real.sqrt 4 := by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private lemma dlyap_du_bound {u v ρ : ℝ} (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1)
    (hu : |u| ≤ ρ) (hv : |v| ≤ ρ) (hρ : 0 ≤ ρ) :
    |dlyap_du u v| ≤ 25 * ρ := by
  have b10 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 1) (j := 0) (by omega))
  have b20 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 2) (j := 0) (by omega))
  have b02 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 0) (j := 2) (by omega))
  have b30 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 3) (j := 0) (by omega))
  have b21 := abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 2) (j := 1) (by omega)
  have b12 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 1) (j := 2) (by omega))
  have b03 := abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 0) (j := 3) (by omega)
  simp only [pow_zero, pow_one, one_mul, mul_one] at b10 b20 b02 b30 b21 b12 b03
  have hs2 : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have h21 : |(Real.sqrt 3 / 3) * (u ^ 2 * v)| ≤ 1 * ρ :=
    abs_mul_bound (by rw [abs_of_nonneg (by positivity)]; linarith) b21
  have h03 : |(8 * Real.sqrt 3 / 3) * v ^ 3| ≤ 6 * ρ :=
    abs_mul_bound (by rw [abs_of_nonneg (by positivity)]; linarith) b03
  have hb21 := abs_le.1 h21; have hb03 := abs_le.1 h03
  rw [show dlyap_du u v = 2 * u - (2 / 3) * u ^ 2 + (16 / 3) * v ^ 2 + (11 / 18) * u ^ 3 -
      (Real.sqrt 3 / 3) * (u ^ 2 * v) - (4 / 9) * (u * v ^ 2) - (8 * Real.sqrt 3 / 3) * v ^ 3 by
    dsimp [dlyap_du]; ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma dlyap_dv_bound {u v ρ : ℝ} (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1)
    (hu : |u| ≤ ρ) (hv : |v| ≤ ρ) (hρ : 0 ≤ ρ) :
    |dlyap_dv u v| ≤ 60 * ρ := by
  have b01 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 0) (j := 1) (by omega))
  have b11 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 1) (j := 1) (by omega))
  have b02 := abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 0) (j := 2) (by omega)
  have b30 := abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 3) (j := 0) (by omega)
  have b21 := abs_le.1 (abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 2) (j := 1) (by omega))
  have b12 := abs_monomial_le_ρ hu1 hv1 hu hv hρ (i := 1) (j := 2) (by omega)
  simp only [pow_zero, pow_one, one_mul, mul_one] at b01 b11 b02 b30 b21 b12
  have hs2 : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have h02 : |(16 * Real.sqrt 3 / 3) * v ^ 2| ≤ 11 * ρ :=
    abs_mul_bound (by rw [abs_of_nonneg (by positivity)]; linarith) b02
  have h30 : |(Real.sqrt 3 / 9) * u ^ 3| ≤ 1 * ρ :=
    abs_mul_bound (by rw [abs_of_nonneg (by positivity)]; linarith) b30
  have h12 : |(8 * Real.sqrt 3) * (u * v ^ 2)| ≤ 16 * ρ :=
    abs_mul_bound (by rw [abs_of_nonneg (by positivity)]; linarith) b12
  have hb02 := abs_le.1 h02; have hb30 := abs_le.1 h30; have hb12 := abs_le.1 h12
  rw [show dlyap_dv u v = 16 * v + (32 / 3) * (u * v) - (16 * Real.sqrt 3 / 3) * v ^ 2 -
      (Real.sqrt 3 / 9) * u ^ 3 - (4 / 9) * (u ^ 2 * v) - (8 * Real.sqrt 3) * (u * v ^ 2) by
    dsimp [dlyap_dv]; ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma sqrt_three_le_nine_fifths : Real.sqrt 3 ≤ 9 / 5 := by
  have h : (9 / 5 : ℝ) = Real.sqrt ((9 / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma lyap_poly_ident_bound {u v ρ : ℝ} (hu : |u| ≤ ρ) (hv : |v| ≤ ρ)
    (hρ : 0 ≤ ρ) (hρ3 : ρ ≤ 3) :
    |dlyap_du u v * (-6 * v - 6 * u * v + 9 * v ^ 3) +
        dlyap_dv u v * ((3 / 4) * u + (Real.sqrt 3 / 4) * u * v + 2 * v ^ 2 -
          (3 / 8) * u * v ^ 2 - (2 * Real.sqrt 3 / 3) * v ^ 3) -
        (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2)| ≤ 350 * ρ ^ 5 := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_le : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hid : dlyap_du u v * (-6 * v - 6 * u * v + 9 * v ^ 3) +
      dlyap_dv u v * ((3 / 4) * u + (Real.sqrt 3 / 4) * u * v + 2 * v ^ 2 -
        (3 / 8) * u * v ^ 2 - (2 * Real.sqrt 3 / 3) * v ^ 3) -
      (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2) =
      -(15 / 4) * (u ^ 4 * v) + (5 * Real.sqrt 3 / 3) * (u ^ 3 * v ^ 2) -
        (128 / 9) * (u ^ 2 * v ^ 3) - (46 * Real.sqrt 3 / 9) * (u * v ^ 4) +
        (176 / 3) * v ^ 5 + (Real.sqrt 3 / 24) * (u ^ 4 * v ^ 2) +
        (53 / 9) * (u ^ 3 * v ^ 3) + (8 * Real.sqrt 3 / 27) * (u ^ 2 * v ^ 4) +
        12 * (u * v ^ 5) - (24 * Real.sqrt 3) * v ^ 6 := by
    dsimp [dlyap_du, dlyap_dv]; ring_nf; simp only [hs2]; ring
  rw [hid]
  have h6_3 : ρ ^ 6 ≤ 3 * ρ ^ 5 := by
    calc ρ ^ 6 = ρ * ρ ^ 5 := by ring
      _ ≤ 3 * ρ ^ 5 := mul_le_mul_of_nonneg_right hρ3 (by positivity)
  have m41 : |u ^ 4 * v| ≤ ρ ^ 5 := by simpa using abs_monomial_le hu hv hρ 4 1
  have m32 : |u ^ 3 * v ^ 2| ≤ ρ ^ 5 := by simpa using abs_monomial_le hu hv hρ 3 2
  have m23 : |u ^ 2 * v ^ 3| ≤ ρ ^ 5 := by simpa using abs_monomial_le hu hv hρ 2 3
  have m14 : |u * v ^ 4| ≤ ρ ^ 5 := by simpa using abs_monomial_le hu hv hρ 1 4
  have m05 : |v ^ 5| ≤ ρ ^ 5 := by simpa using abs_monomial_le hu hv hρ 0 5
  have m42 := (abs_monomial_le hu hv hρ 4 2).trans h6_3
  have m33 := (abs_monomial_le hu hv hρ 3 3).trans h6_3
  have m24 := (abs_monomial_le hu hv hρ 2 4).trans h6_3
  have m15 := (abs_monomial_le hu hv hρ 1 5).trans h6_3
  have m06 := (abs_monomial_le hu hv hρ 0 6).trans h6_3
  simp only [pow_zero, pow_one, one_mul] at m42 m33 m24 m15 m06
  have k32 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |5 * Real.sqrt 3 / 3| ≤ 4) m32)
  have k14 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |46 * Real.sqrt 3 / 9| ≤ 11) m14)
  have k42 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |Real.sqrt 3 / 24| ≤ 1) m42)
  have k24 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |8 * Real.sqrt 3 / 27| ≤ 2) m24)
  have k06 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |24 * Real.sqrt 3| ≤ 48) m06)
  have hm41 := abs_le.1 m41; have hm23 := abs_le.1 m23; have hm05 := abs_le.1 m05
  have hm33 := abs_le.1 m33; have hm15 := abs_le.1 m15
  have hp5 := pow_nonneg hρ 5
  exact abs_le.2 ⟨by linarith, by linarith⟩

private noncomputable def c1Poly (v : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * (1 - v ^ 2 / 2) - (1 / 2) * (v - v ^ 3 / 6)

private noncomputable def c2Poly (v : ℝ) : ℝ :=
  (1 / 2) * (1 - 2 * v ^ 2) - (Real.sqrt 3 / 2) * (2 * v - 4 * v ^ 3 / 3)

private noncomputable def s2Poly (v : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * (1 - 2 * v ^ 2) + (1 / 2) * (2 * v - 4 * v ^ 3 / 3)

private noncomputable def f1Cubic (u v : ℝ) : ℝ :=
  -6 * v - 6 * u * v + 9 * v ^ 3

private noncomputable def f2Cubic (u v : ℝ) : ℝ :=
  (3 / 4) * u + (Real.sqrt 3 / 4) * u * v + 2 * v ^ 2 - (3 / 8) * u * v ^ 2 -
    (2 * Real.sqrt 3 / 3) * v ^ 3

private lemma trig_poly_err_bounds {v ρ : ℝ} (hv1 : |v| ≤ 1) (hvρ : |v| ≤ ρ) :
    |Real.cos (Real.pi / 6 + v) - c1Poly v| ≤ 2 * ρ ^ 4 ∧
      |Real.cos (2 * (Real.pi / 6 + v)) - c2Poly v| ≤ 2 * ρ ^ 4 ∧
      |Real.sin (2 * (Real.pi / 6 + v)) - s2Poly v| ≤ 2 * ρ ^ 4 := by
  have hs2 : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hv4_nn : 0 ≤ v ^ 4 := by positivity
  have hv5_le : |v| ^ 5 ≤ v ^ 4 := by
    calc |v| ^ 5 = (|v| ^ 2) ^ 2 * |v| := by ring
      _ = v ^ 4 * |v| := by rw [sq_abs]; ring
      _ ≤ v ^ 4 * 1 := mul_le_mul_of_nonneg_left hv1 hv4_nn
      _ = v ^ 4 := mul_one _
  have hv4_ρ4 : v ^ 4 ≤ ρ ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hvρ 4
    rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ v ^ 4)] at h
  have hrc1 : |Real.cos v - (1 - v ^ 2 / 2)| ≤ ρ ^ 4 :=
    (abs_cos_sub_quad_le v).trans (by linarith)
  have hrs1 : |Real.sin v - (v - v ^ 3 / 6)| ≤ ρ ^ 4 :=
    (abs_sin_sub_cubic_le v).trans (by linarith [pow_nonneg (abs_nonneg v) 5])
  have hrc2 : |Real.cos (2 * v) - (1 - 2 * v ^ 2)| ≤ ρ ^ 4 := by
    have h := abs_cos_sub_quad_le (2 * v)
    rw [show (2 * v) ^ 2 / 2 = 2 * v ^ 2 by ring,
      show (2 * v) ^ 4 / 24 = (2 / 3) * v ^ 4 by ring] at h
    exact h.trans (by linarith)
  have hrs2 : |Real.sin (2 * v) - (2 * v - 4 * v ^ 3 / 3)| ≤ ρ ^ 4 := by
    have h := abs_sin_sub_cubic_le (2 * v)
    rw [show (2 * v) ^ 3 / 6 = 4 * v ^ 3 / 3 by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 * |v|) ^ 5 / 120 = (4 / 15) * |v| ^ 5 by ring] at h
    exact h.trans (by linarith [pow_nonneg (abs_nonneg v) 5])
  have hc1_eq : Real.cos (Real.pi / 6 + v) - c1Poly v =
      (Real.sqrt 3 / 2) * (Real.cos v - (1 - v ^ 2 / 2)) -
        (1 / 2) * (Real.sin v - (v - v ^ 3 / 6)) := by
    rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; dsimp [c1Poly]; ring
  have hc2_eq : Real.cos (2 * (Real.pi / 6 + v)) - c2Poly v =
      (1 / 2) * (Real.cos (2 * v) - (1 - 2 * v ^ 2)) -
        (Real.sqrt 3 / 2) * (Real.sin (2 * v) - (2 * v - 4 * v ^ 3 / 3)) := by
    rw [show 2 * (Real.pi / 6 + v) = Real.pi / 3 + 2 * v by ring,
      Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; dsimp [c2Poly]; ring
  have hs2_eq : Real.sin (2 * (Real.pi / 6 + v)) - s2Poly v =
      (Real.sqrt 3 / 2) * (Real.cos (2 * v) - (1 - 2 * v ^ 2)) +
        (1 / 2) * (Real.sin (2 * v) - (2 * v - 4 * v ^ 3 / 3)) := by
    rw [show 2 * (Real.pi / 6 + v) = Real.pi / 3 + 2 * v by ring,
      Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; dsimp [s2Poly]; ring
  have hs_bd : |Real.sqrt 3 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hh_bd : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have a1 := abs_le.1 (abs_mul_bound hs_bd hrc1)
    have a2 := abs_le.1 (abs_mul_bound hh_bd hrs1)
    rw [hc1_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a1 := abs_le.1 (abs_mul_bound hh_bd hrc2)
    have a2 := abs_le.1 (abs_mul_bound hs_bd hrs2)
    rw [hc2_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a1 := abs_le.1 (abs_mul_bound hs_bd hrc2)
    have a2 := abs_le.1 (abs_mul_bound hh_bd hrs2)
    rw [hs2_eq]; exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma f1_rem_bound {p : ℝ × ℝ} {u v ρ : ℝ}
    (hu_def : u = Real.sqrt 3 * p.1 - 1) (hv_def : v = p.2 - Real.pi / 6)
    (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1) (huρ : |u| ≤ ρ) (hvρ : |v| ≤ ρ) (hρ : 0 ≤ ρ) :
    |Real.sqrt 3 * (desingularizedVec p).1 - f1Cubic u v| ≤ 110 * ρ ^ 4 := by
  have hs_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_le_2 : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hs_le_95 : Real.sqrt 3 ≤ 9 / 5 := sqrt_three_le_nine_fifths
  have hp1 : p.1 = (1 + u) * Real.sqrt 3 / 3 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    calc p.1 = (Real.sqrt 3 * p.1) * Real.sqrt 3 / Real.sqrt 3 ^ 2 := by field_simp [hne]
      _ = (1 + u) * Real.sqrt 3 / 3 := by rw [show Real.sqrt 3 * p.1 = 1 + u by linarith, hs2]
  have hp2 : p.2 = Real.pi / 6 + v := by linarith
  obtain ⟨hec1, hec2, _⟩ := trig_poly_err_bounds hv1 hvρ
  rw [← hp2] at hec1 hec2
  have hv_le := abs_le.1 hv1; have hu_le := abs_le.1 hu1
  have hv2_1 : v ^ 2 ≤ 1 := by nlinarith
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3_1 : |v ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg v) hv1
  have hv3_le := abs_le.1 hv3_1
  have huv3 : |u * v ^ 3| ≤ ρ ^ 4 := by simpa using abs_monomial_le huρ hvρ hρ 1 3
  have hv4_ρ4 : v ^ 4 ≤ ρ ^ 4 := by
    have h := abs_monomial_le huρ hvρ hρ 0 4
    rwa [pow_zero, one_mul, zero_add, abs_pow,
      show |v| ^ 4 = v ^ 4 by linear_combination (|v| ^ 2 + v ^ 2) * sq_abs v] at h
  have hcos1 : Real.cos p.2 = c1Poly v + (Real.cos p.2 - c1Poly v) := by ring
  have hcos2 : Real.cos (2 * p.2) = c2Poly v + (Real.cos (2 * p.2) - c2Poly v) := by ring
  have hdiff : Real.sqrt 3 * (desingularizedVec p).1 - f1Cubic u v =
      9 * (u * v ^ 3) +
        2 * (1 + u) * v ^ 4 * (-(Real.sqrt 3 / 3) - (7 / 6) * v + (Real.sqrt 3 / 9) * v ^ 2) +
        2 * (1 + u) * ((2 * c2Poly v - 1) * (Real.cos p.2 - c1Poly v) +
          2 * (Real.cos (2 * p.2) - c2Poly v) * Real.cos p.2) := by
    rw [desingularizedVec_fst, hp1,
      show Real.sqrt 3 * (2 * ((1 + u) * Real.sqrt 3 / 3) *
        (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2) =
        2 * (1 + u) * (Real.sqrt 3 ^ 2 / 3) * (2 * Real.cos (2 * p.2) - 1) * Real.cos p.2 by
        ring, hs2, show (3 : ℝ) / 3 = 1 by norm_num, mul_one]
    nth_rw 1 [hcos2]
    rw [show 2 * (c2Poly v + (Real.cos (2 * p.2) - c2Poly v)) - 1 =
        (2 * c2Poly v - 1) + 2 * (Real.cos (2 * p.2) - c2Poly v) by ring,
      show 2 * (1 + u) * ((2 * c2Poly v - 1) + 2 * (Real.cos (2 * p.2) - c2Poly v)) *
          Real.cos p.2 =
        2 * (1 + u) * (2 * c2Poly v - 1) * Real.cos p.2 +
          2 * (1 + u) * (2 * (Real.cos (2 * p.2) - c2Poly v) * Real.cos p.2) by ring]
    nth_rw 1 [hcos1]; dsimp [f1Cubic, c1Poly, c2Poly]; ring_nf; simp only [hs2]; ring
  rw [hdiff]
  have h1 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |2 * Real.sqrt 3| ≤ 18 / 5) hv1)
  have h2 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |(4 / 3) * Real.sqrt 3| ≤ 12 / 5) hv3_1)
  have hc2_le : |2 * c2Poly v - 1| ≤ 8 := by
    rw [show 2 * c2Poly v - 1 =
      -2 * v ^ 2 - (2 * Real.sqrt 3) * v + ((4 / 3) * Real.sqrt 3) * v ^ 3 by
      dsimp [c2Poly]; ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := abs_le.1 (abs_mul_bound
    (by rw [abs_of_nonneg (by positivity)]; linarith : |Real.sqrt 3 / 9| ≤ 1)
    (by rw [abs_of_nonneg hv2_nn]; exact hv2_1 : |v ^ 2| ≤ 1))
  have hp_le : |-(Real.sqrt 3 / 3) - (7 / 6) * v + (Real.sqrt 3 / 9) * v ^ 2| ≤ 3 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h1u : 0 ≤ 2 * (1 + u) ∧ 2 * (1 + u) ≤ 4 := ⟨by linarith, by linarith⟩
  have h_mid : |2 * (1 + u) * v ^ 4 *
      (-(Real.sqrt 3 / 3) - (7 / 6) * v + (Real.sqrt 3 / 9) * v ^ 2)| ≤ 12 * ρ ^ 4 := by
    have hpre := abs_mul_bound
      (by rw [abs_of_nonneg h1u.1]; exact h1u.2 : |2 * (1 + u)| ≤ 4)
      (by rw [abs_of_nonneg (by positivity : 0 ≤ v ^ 4)]; exact hv4_ρ4 : |v ^ 4| ≤ ρ ^ 4)
    have := abs_mul_bound hpre hp_le; linarith
  have h_err : |2 * (1 + u) * ((2 * c2Poly v - 1) * (Real.cos p.2 - c1Poly v) +
      2 * (Real.cos (2 * p.2) - c2Poly v) * Real.cos p.2)| ≤ 80 * ρ ^ 4 := by
    have ha := abs_le.1 (abs_mul_bound hc2_le hec1)
    have hb := abs_le.1 (abs_mul_bound
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith :
        |2 * (Real.cos (2 * p.2) - c2Poly v)| ≤ 4 * ρ ^ 4)
      (Real.abs_cos_le_one p.2))
    have hsum : |(2 * c2Poly v - 1) * (Real.cos p.2 - c1Poly v) +
        2 * (Real.cos (2 * p.2) - c2Poly v) * Real.cos p.2| ≤ 20 * ρ ^ 4 := by
      rw [show 2 * (Real.cos (2 * p.2) - c2Poly v) * Real.cos p.2 =
        (2 * (Real.cos (2 * p.2) - c2Poly v)) * Real.cos p.2 by ring]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have := abs_mul_bound
      (by rw [abs_of_nonneg h1u.1]; exact h1u.2 : |2 * (1 + u)| ≤ 4) hsum
    linarith
  have hm := abs_le.1 huv3; have hm2 := abs_le.1 h_mid; have hm3 := abs_le.1 h_err
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma f2_rem_bound {p : ℝ × ℝ} {u v ρ : ℝ}
    (hu_def : u = Real.sqrt 3 * p.1 - 1) (hv_def : v = p.2 - Real.pi / 6)
    (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1) (huρ : |u| ≤ ρ) (hvρ : |v| ≤ ρ) (hρ : 0 ≤ ρ) :
    |(desingularizedVec p).2 - f2Cubic u v| ≤ 40 * ρ ^ 4 := by
  have hs_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hs2]
  have hs_le_2 : Real.sqrt 3 ≤ 2 := sqrt_three_le_two
  have hp1 : p.1 = (1 + u) * Real.sqrt 3 / 3 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    calc p.1 = (Real.sqrt 3 * p.1) * Real.sqrt 3 / Real.sqrt 3 ^ 2 := by field_simp [hne]
      _ = (1 + u) * Real.sqrt 3 / 3 := by rw [show Real.sqrt 3 * p.1 = 1 + u by linarith, hs2]
  have hp2 : p.2 = Real.pi / 6 + v := by linarith
  obtain ⟨hec1, hec2, hes2⟩ := trig_poly_err_bounds hv1 hvρ
  rw [← hp2] at hec1 hec2 hes2
  have hv_le := abs_le.1 hv1; have hu_le := abs_le.1 hu1
  have hv2_1 : v ^ 2 ≤ 1 := by nlinarith
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have huv3 : |u * v ^ 3| ≤ ρ ^ 4 := by simpa using abs_monomial_le huρ hvρ hρ 1 3
  have hv4_ρ4 : v ^ 4 ≤ ρ ^ 4 := by
    have h := abs_monomial_le huρ hvρ hρ 0 4
    rwa [pow_zero, one_mul, zero_add, abs_pow,
      show |v| ^ 4 = v ^ 4 by linear_combination (|v| ^ 2 + v ^ 2) * sq_abs v] at h
  set ec1 := Real.cos p.2 - c1Poly v
  set ec2 := Real.cos (2 * p.2) - c2Poly v
  set es2 := Real.sin (2 * p.2) - s2Poly v
  have hcos1 : Real.cos p.2 = c1Poly v + ec1 := by dsimp [ec1]; ring
  have hcos2 : Real.cos (2 * p.2) = c2Poly v + ec2 := by dsimp [ec2]; ring
  have hsin2 : Real.sin (2 * p.2) = s2Poly v + es2 := by dsimp [es2]; ring
  have hdiff : (desingularizedVec p).2 - f2Cubic u v =
      -(17 * Real.sqrt 3 / 24) * (u * v ^ 3) +
        v ^ 4 * (-1 + (Real.sqrt 3 / 9) * v +
          u * ((1 / 6) + (7 * Real.sqrt 3 / 36) * v - (1 / 18) * v ^ 2)) +
        ec1 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2)) +
        c1Poly v * (-p.1 * ec2 - es2) := by
    rw [desingularizedVec_snd, hcos1, add_mul]
    have hinner : c1Poly v * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2)) =
        c1Poly v * (((1 + u) * Real.sqrt 3 / 3) * (2 - c2Poly v) - s2Poly v) +
          c1Poly v * (-p.1 * ec2 - es2) := by
      calc c1Poly v * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2))
          = c1Poly v * (p.1 * (2 - (c2Poly v + ec2)) - (s2Poly v + es2)) := by rw [hcos2, hsin2]
        _ = c1Poly v * (p.1 * (2 - c2Poly v) - s2Poly v) + c1Poly v * (-p.1 * ec2 - es2) := by
            ring
        _ = c1Poly v * (((1 + u) * Real.sqrt 3 / 3) * (2 - c2Poly v) - s2Poly v) +
              c1Poly v * (-p.1 * ec2 - es2) := by rw [← hp1]
    rw [hinner]
    have halg : c1Poly v * (((1 + u) * Real.sqrt 3 / 3) * (2 - c2Poly v) - s2Poly v) -
          f2Cubic u v =
        -(17 * Real.sqrt 3 / 24) * (u * v ^ 3) +
          v ^ 4 * (-1 + (Real.sqrt 3 / 9) * v +
            u * ((1 / 6) + (7 * Real.sqrt 3 / 36) * v - (1 / 18) * v ^ 2)) := by
      dsimp [f2Cubic, c1Poly, c2Poly, s2Poly]; ring_nf; simp only [hs3, hs2]; ring
    linear_combination halg
  rw [hdiff]
  have hp1_le : |p.1| ≤ 2 := by
    rw [hp1, show (1 + u) * Real.sqrt 3 / 3 = (1 + u) * (Real.sqrt 3 / 3) by ring]
    have := abs_mul_bound (abs_le.2 ⟨by linarith, by linarith⟩ : |1 + u| ≤ 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith : |Real.sqrt 3 / 3| ≤ 1)
    linarith
  have hc1_le : |c1Poly v| ≤ 2 := by
    have hc1a := abs_le.1 (abs_mul_bound
      (by rw [abs_of_nonneg (by positivity)]; linarith : |Real.sqrt 3 / 2| ≤ 1)
      (abs_le.2 ⟨by linarith, by linarith⟩ : |1 - v ^ 2 / 2| ≤ 1))
    have hc1b := abs_le.1 (abs_mul_bound
      (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩ : |v - v ^ 3 / 6| ≤ 2))
    dsimp [c1Poly]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hq_le : |-1 + (Real.sqrt 3 / 9) * v +
      u * ((1 / 6) + (7 * Real.sqrt 3 / 36) * v - (1 / 18) * v ^ 2)| ≤ 3 := by
    have h_a := abs_le.1 (abs_mul_bound
      (by rw [abs_of_nonneg (by positivity)]; linarith : |7 * Real.sqrt 3 / 36| ≤ 1 / 2) hv1)
    have h_b := abs_le.1 (abs_mul_bound
      (by rw [abs_of_nonneg (by positivity)]; linarith : |Real.sqrt 3 / 9| ≤ 1 / 3) hv1)
    have h_in : |(1 / 6) + (7 * Real.sqrt 3 / 36) * v - (1 / 18) * v ^ 2| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_uv := abs_le.1 (abs_mul_bound hu1 h_in)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h_mid : |v ^ 4 * (-1 + (Real.sqrt 3 / 9) * v +
      u * ((1 / 6) + (7 * Real.sqrt 3 / 36) * v - (1 / 18) * v ^ 2))| ≤ 3 * ρ ^ 4 := by
    have := abs_mul_bound
      (by rw [abs_of_nonneg (by positivity : 0 ≤ v ^ 4)]; exact hv4_ρ4 : |v ^ 4| ≤ ρ ^ 4) hq_le
    linarith
  have h_e1 : |ec1 * (p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2))| ≤ 14 * ρ ^ 4 := by
    have hc := abs_le.1 (Real.abs_cos_le_one (2 * p.2))
    have hs_in := abs_le.1 (Real.abs_sin_le_one (2 * p.2))
    have hp_prod := abs_le.1 (abs_mul_bound hp1_le
      (abs_le.2 ⟨by linarith, by linarith⟩ : |2 - Real.cos (2 * p.2)| ≤ 3))
    have := abs_mul_bound hec1 (abs_le.2 ⟨by linarith, by linarith⟩ :
      |p.1 * (2 - Real.cos (2 * p.2)) - Real.sin (2 * p.2)| ≤ 7)
    linarith
  have h_e2 : |c1Poly v * (-p.1 * ec2 - es2)| ≤ 12 * ρ ^ 4 := by
    have hp_ec := abs_le.1 (abs_mul_bound (by rw [abs_neg]; exact hp1_le : |-p.1| ≤ 2) hec2)
    have hes2' := abs_le.1 hes2
    have := abs_mul_bound hc1_le (abs_le.2 ⟨by linarith, by linarith⟩ :
      |-p.1 * ec2 - es2| ≤ 6 * ρ ^ 4)
    linarith
  have h_uv3 : |-(17 * Real.sqrt 3 / 24) * (u * v ^ 3)| ≤ 2 * ρ ^ 4 := by
    have := abs_mul_bound (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith :
      |-(17 * Real.sqrt 3 / 24)| ≤ 2) huv3
    linarith
  have h1 := abs_le.1 h_uv3; have h2 := abs_le.1 h_mid
  have h3 := abs_le.1 h_e1; have h4 := abs_le.1 h_e2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Quartic Lie-derivative expansion of `focalLyapunovPos` along `desingularizedVec`:
on `{p | |√3 x - 1| ≤ 1 ∧ |θ - π / 6| ≤ 1}`,
`fderiv ℝ focalLyapunovPos p (desingularizedVec p) = -(√3 / 12) (u² + 8 v²)² + R₅` with
`|R₅| ≤ C * (√(u² + 8 v²))⁵`. -/
theorem exists_fderiv_focalLyapunovPos_remainder_bound :
    ∃ C > 0, ∀ p : ℝ × ℝ,
      let u := Real.sqrt 3 * p.1 - 1; let v := p.2 - Real.pi / 6
      |u| ≤ 1 → |v| ≤ 1 →
        |fderiv ℝ focalLyapunovPos p (desingularizedVec p) -
            (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2)| ≤
          C * Real.sqrt (u ^ 2 + 8 * v ^ 2) ^ 5 := by
  refine ⟨10000, by norm_num, fun p hu hv ↦ ?_⟩
  set u := Real.sqrt 3 * p.1 - 1
  set v := p.2 - Real.pi / 6
  set ρ := Real.sqrt (u ^ 2 + 8 * v ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hu_ρ : |u| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v])
  have hv_ρ : |v| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u, sq_nonneg v])
  have hρ_3 : ρ ≤ 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [h9]; exact Real.sqrt_le_sqrt (by nlinarith [abs_le.1 hu, abs_le.1 hv])
  have hdu_b := dlyap_du_bound hu hv hu_ρ hv_ρ hρ_nn
  have hdv_b := dlyap_dv_bound hu hv hu_ρ hv_ρ hρ_nn
  have hF1_b := f1_rem_bound rfl rfl hu hv hu_ρ hv_ρ hρ_nn
  have hF2_b := f2_rem_bound rfl rfl hu hv hu_ρ hv_ρ hρ_nn
  have hP_b : |dlyap_du u v * f1Cubic u v + dlyap_dv u v * f2Cubic u v -
      (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2)| ≤ 350 * ρ ^ 5 := by
    simpa [f1Cubic, f2Cubic] using lyap_poly_ident_bound hu_ρ hv_ρ hρ_nn hρ_3
  rw [fderiv_focalLyapunovPos_apply,
    show dlyap_du u v * (Real.sqrt 3 * (desingularizedVec p).1) +
          dlyap_dv u v * (desingularizedVec p).2 -
          (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2) =
        (dlyap_du u v * f1Cubic u v + dlyap_dv u v * f2Cubic u v -
          (-(Real.sqrt 3 / 12) * (u ^ 2 + 8 * v ^ 2) ^ 2)) +
          dlyap_du u v * (Real.sqrt 3 * (desingularizedVec p).1 - f1Cubic u v) +
          dlyap_dv u v * ((desingularizedVec p).2 - f2Cubic u v) by ring]
  have hprod1 : |dlyap_du u v * (Real.sqrt 3 * (desingularizedVec p).1 - f1Cubic u v)| ≤
      2750 * ρ ^ 5 := by
    have := abs_mul_bound hdu_b hF1_b; linarith
  have hprod2 : |dlyap_dv u v * ((desingularizedVec p).2 - f2Cubic u v)| ≤ 2400 * ρ ^ 5 := by
    have := abs_mul_bound hdv_b hF2_b; linarith
  have hb1 := abs_le.1 hP_b; have hb2 := abs_le.1 hprod1; have hb3 := abs_le.1 hprod2
  have hp5 := pow_nonneg hρ_nn 5
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Strict negativity of the Lie derivative of `focalLyapunovPos` along `desingularizedVec` on a
punctured open ball around `P₁`. -/
theorem exists_ball_fderiv_focalLyapunovPos_neg :
    ∃ δ > 0, ∀ p ∈ ball criticalPointPos δ, p ≠ criticalPointPos →
      fderiv ℝ focalLyapunovPos p (desingularizedVec p) < 0 := by
  obtain ⟨C, hC_pos, hrem⟩ := exists_fderiv_focalLyapunovPos_remainder_bound
  set δ := min (1 / 2) ((1 / 4) * ((Real.sqrt 3 / 24) / (C + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ_pos, fun p hp hne ↦ ?_⟩
  rw [mem_ball, Prod.dist_eq] at hp
  have hx_lt : |p.1 - criticalSlope| < δ := (le_max_left _ _).trans_lt hp
  have hv_lt : |p.2 - Real.pi / 6| < δ := (le_max_right _ _).trans_lt hp
  set u := Real.sqrt 3 * p.1 - 1; set v := p.2 - Real.pi / 6
  have hu_eq : u = Real.sqrt 3 * (p.1 - criticalSlope) := by
    dsimp [u]; rw [criticalSlope_def]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  have hs_le_2 : Real.sqrt 3 ≤ 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
  have hu_lt : |u| < 2 * δ := by
    rw [hu_eq, abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg (p.1 - criticalSlope)]
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hu_le_1 : |u| ≤ 1 := by linarith
  have hv_le_1 : |v| ≤ 1 := by linarith
  have hq_pos : 0 < u ^ 2 + 8 * v ^ 2 := by
    by_contra hle; push Not at hle
    have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    apply hne; ext
    · rw [hu_eq, mul_eq_zero] at hu0
      exact sub_eq_zero.1 (hu0.resolve_left (by positivity))
    · exact sub_eq_zero.1 hv0
  set ρ := Real.sqrt (u ^ 2 + 8 * v ^ 2)
  have hρ4 : (u ^ 2 + 8 * v ^ 2) ^ 2 = ρ ^ 4 := by rw [← Real.sq_sqrt hq_pos.le]; ring
  have hρ_lt : ρ < 4 * δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * δ)]
    exact Real.sqrt_lt_sqrt hq_pos.le
      (by nlinarith [sq_abs u, abs_nonneg u, sq_abs v, abs_nonneg v])
  have hCρ : C * ρ < Real.sqrt 3 / 24 := by
    have hmin : δ ≤ (1 / 4) * ((Real.sqrt 3 / 24) / (C + 1)) := min_le_right _ _
    have h4δ : 4 * δ ≤ (Real.sqrt 3 / 24) / (C + 1) := by linarith
    have h1 := mul_lt_mul_of_pos_left (hρ_lt.trans_le h4δ) (by positivity : 0 < C + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    nlinarith [Real.sqrt_pos.2 hq_pos]
  have hb := (abs_le.1 (hrem p hu_le_1 hv_le_1)).2
  rw [hρ4] at hb
  have hρ4_pos : 0 < ρ ^ 4 := pow_pos (Real.sqrt_pos.2 hq_pos) 4
  have hneg : -(Real.sqrt 3 / 12) * ρ ^ 4 + C * ρ ^ 5 < 0 := by
    calc -(Real.sqrt 3 / 12) * ρ ^ 4 + C * ρ ^ 5 = ρ ^ 4 * (-(Real.sqrt 3 / 12) + C * ρ) := by ring
      _ < ρ ^ 4 * (-(Real.sqrt 3 / 24)) := mul_lt_mul_of_pos_left (by linarith) hρ4_pos
      _ < 0 := mul_neg_of_pos_of_neg hρ4_pos (neg_lt_zero.2 (by positivity))
  linarith

/-- Symmetric strict negativity of the Lie derivative of `focalLyapunovNeg` around `P₂`. -/
theorem exists_ball_fderiv_focalLyapunovNeg_neg :
    ∃ δ > 0, ∀ p ∈ ball criticalPointNeg δ, p ≠ criticalPointNeg →
      fderiv ℝ focalLyapunovNeg p (desingularizedVec p) < 0 := by
  obtain ⟨δ, hδ, hpos⟩ := exists_ball_fderiv_focalLyapunovPos_neg
  refine ⟨δ, hδ, fun p hp hne ↦ ?_⟩
  have hmp_ball : -p ∈ ball criticalPointPos δ := by
    rwa [mem_ball, ← dist_neg_neg, neg_neg, ← criticalPointNeg_eq_neg]
  have hmp_ne : -p ≠ criticalPointPos := fun h ↦
    hne (by rw [criticalPointNeg_eq_neg, ← h, neg_neg])
  have hd_neg : HasFDerivAt focalLyapunovNeg
      ((fderiv ℝ focalLyapunovPos (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    ((contDiff_focalLyapunovPos.differentiable (by norm_num) (-p)).hasFDerivAt.comp p
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt)
  rw [hd_neg.fderiv, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    ← desingularizedVec_neg]
  exact hpos (-p) hmp_ball hmp_ne

/-- Along any nonconstant trajectory `γ` of `desingularizedVec` on `[0, T]` (`T > 0`) contained in
the Lyapunov ball `ball criticalPointPos δ` (`γ 0 ≠ P₁`), `focalLyapunovPos` strictly decreases:
`focalLyapunovPos (γ T) < focalLyapunovPos (γ 0)`, ruling out nontrivial periodic orbits. -/
theorem no_periodic_orbit_desingularizedVec_pos :
    ∃ δ > 0, ∀ {T : ℝ}, 0 < T → ∀ {γ : ℝ → ℝ × ℝ},
      (∀ t ∈ Icc 0 T, γ t ∈ ball criticalPointPos δ ∧
        HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 T) t) →
      γ 0 ≠ criticalPointPos →
      focalLyapunovPos (γ T) < focalLyapunovPos (γ 0) ∧ γ T ≠ γ 0 := by
  obtain ⟨δ, hδ, hdot⟩ := exists_ball_fderiv_focalLyapunovPos_neg
  refine ⟨δ, hδ, fun {T} hT {γ} hγ hne0 ↦ ?_⟩
  suffices hlt : focalLyapunovPos (γ T) < focalLyapunovPos (γ 0) from
    ⟨hlt, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩
  let h : ℝ → ℝ := fun t ↦ focalLyapunovPos (γ t)
  have hd_within : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt h (fderiv ℝ focalLyapunovPos (γ t) (desingularizedVec (γ t))) (Icc 0 T) t :=
    fun t ht ↦ ((contDiff_focalLyapunovPos.differentiable (by norm_num) (γ t)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hγ t ht).2)
  have hd_nonpos : ∀ t ∈ Icc 0 T,
      fderiv ℝ focalLyapunovPos (γ t) (desingularizedVec (γ t)) ≤ 0 := fun t ht ↦ by
    by_cases heq : γ t = criticalPointPos
    · rw [heq, desingularizedVec_criticalPointPos, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    · exact (hdot (γ t) (hγ t ht).1 heq).le
  have hd0_neg : fderiv ℝ focalLyapunovPos (γ 0) (desingularizedVec (γ 0)) < 0 :=
    hdot (γ 0) (hγ 0 ⟨le_rfl, hT.le⟩).1 hne0
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 (hd_within 0 ⟨le_rfl, hT.le⟩)).mono_left
    (nhdsWithin_mono 0 (show Ioc 0 T ⊆ Icc 0 T \ {0} from fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩))
  have : (𝓝[Ioc 0 T] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hT]; infer_instance
  obtain ⟨t₁, ht₁_slope, ht₁_mem⟩ := Filter.nonempty_of_mem
    (inter_mem (hslope.eventually (gt_mem_nhds hd0_neg)) self_mem_nhdsWithin)
  change slope h 0 t₁ < 0 at ht₁_slope
  rw [slope_def_field, sub_zero] at ht₁_slope
  have ht₁_lt : h t₁ < h 0 := by
    have := (div_neg_iff.1 ht₁_slope).resolve_left (fun ⟨_, hn⟩ ↦ by linarith [ht₁_mem.1])
    linarith [this.1]
  rcases eq_or_lt_of_le ht₁_mem.2 with rfl | ht₁T
  · exact ht₁_lt
  · have hanti : AntitoneOn h (Icc t₁ T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ T)
        ((HasDerivWithinAt.continuousOn hd_within).mono (Icc_subset_Icc_left ht₁_mem.1.le)) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact ((hd_within t ⟨ht₁_mem.1.le.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (ht₁_mem.1.trans ht.1) ht.2)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [((hd_within t ⟨ht₁_mem.1.le.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (ht₁_mem.1.trans ht.1) ht.2)).deriv]
        exact hd_nonpos t ⟨ht₁_mem.1.le.trans ht.1.le, ht.2.le⟩
    exact (hanti ⟨le_rfl, ht₁T.le⟩ ⟨ht₁T.le, le_rfl⟩ ht₁T.le).trans_lt ht₁_lt

/-- Symmetric strict decrease of `focalLyapunovNeg` and nonexistence of nontrivial closed periodic
orbits of `desingularizedVec` near `P₂ = -P₁`. -/
theorem no_periodic_orbit_desingularizedVec_neg :
    ∃ δ > 0, ∀ {T : ℝ}, 0 < T → ∀ {γ : ℝ → ℝ × ℝ},
      (∀ t ∈ Icc 0 T, γ t ∈ ball criticalPointNeg δ ∧
        HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 T) t) →
      γ 0 ≠ criticalPointNeg →
      focalLyapunovNeg (γ T) < focalLyapunovNeg (γ 0) ∧ γ T ≠ γ 0 := by
  obtain ⟨δ, hδ, hpos⟩ := no_periodic_orbit_desingularizedVec_pos
  refine ⟨δ, hδ, fun {T} hT {γ} hγ hne0 ↦ ?_⟩
  have hneg_traj : ∀ t ∈ Icc 0 T, -γ t ∈ ball criticalPointPos δ ∧
      HasDerivWithinAt (fun s ↦ -γ s) (desingularizedVec (-γ t)) (Icc 0 T) t := fun t ht ↦
    ⟨by rw [mem_ball, ← dist_neg_neg, neg_neg, ← criticalPointNeg_eq_neg]; exact (hγ t ht).1,
      by rw [desingularizedVec_neg]; exact (hγ t ht).2.neg⟩
  obtain ⟨hlt, _⟩ := hpos hT hneg_traj fun h ↦
    hne0 (by rw [criticalPointNeg_eq_neg, ← h, neg_neg])
  exact ⟨hlt, fun heq ↦ lt_irrefl _ (by rw [heq] at hlt; exact hlt)⟩

private lemma isPhasePlaneSolOn_fst_lt_of_mem_Ioo {T : ℝ} (hT : 0 < T) {α : ℝ → ℝ × ℝ}
    (hα : IsPhasePlaneSolOn (Icc 0 T) α)
    (hθ : ∀ s ∈ Icc 0 T, (α s).2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (α 0).1 < (α T).1 ∧ α T ≠ α 0 := by
  obtain ⟨hα_c1, hα_pt⟩ := isPhasePlaneSolOn_iff.1 hα
  have hf_cont : ContinuousOn (fun s ↦ (α s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn' hα_c1.continuousOn
  have hf_mono : StrictMonoOn (fun s ↦ (α s).1) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) hf_cont fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have hd_pair : HasDerivWithinAt α (phasePlaneVec (α s)) (Icc 0 T) s :=
      (hα_pt s hs_mem).2 ▸ (hα_c1.differentiableOn one_ne_zero s hs_mem).hasDerivWithinAt
    have hd_fst : HasDerivWithinAt (fun t ↦ (α t).1) (Real.cos (α s).2) (Icc 0 T) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd_pair
    rw [(hd_fst.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
    exact Real.cos_pos_of_mem_Ioo (hθ s hs_mem)
  have hlt : (α 0).1 < (α T).1 := hf_mono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  exact ⟨hlt, fun heq ↦ lt_irrefl _ (by rw [heq] at hlt; exact hlt)⟩

/-- Along any trajectory `α` of `phasePlaneVec` on `[0, T]` (`T > 0`) contained in
`ball criticalPointPos (π / 6)`, the angle satisfies `θ(s) ∈ (0, π / 3) ⊆ (-π / 2, π / 2)`, so
`x'(s) = cos(θ(s)) > 0` and `(α 0).1 < (α T).1`, ruling out nontrivial periodic orbits near
`P₁`. -/
theorem no_periodic_orbit_isPhasePlaneSolOn_pos :
    ∃ δ > 0, ∀ {T : ℝ}, 0 < T → ∀ {α : ℝ → ℝ × ℝ},
      IsPhasePlaneSolOn (Icc 0 T) α →
      (∀ s ∈ Icc 0 T, α s ∈ ball criticalPointPos δ) →
      (α 0).1 < (α T).1 ∧ α T ≠ α 0 := by
  refine ⟨Real.pi / 6, by positivity, fun {T} hT {α} hα hball ↦ ?_⟩
  refine isPhasePlaneSolOn_fst_lt_of_mem_Ioo hT hα fun s hs ↦ ?_
  have hs_ball := hball s hs
  rw [mem_ball, Prod.dist_eq] at hs_ball
  have hθ_lt : dist (α s).2 criticalPointPos.2 < Real.pi / 6 :=
    (le_max_right _ _).trans_lt hs_ball
  rw [Real.dist_eq, criticalPointPos_snd] at hθ_lt
  exact ⟨by linarith [(abs_lt.1 hθ_lt).1, Real.pi_pos],
    by linarith [(abs_lt.1 hθ_lt).2, Real.pi_pos]⟩

/-- Along any trajectory `α` of `phasePlaneVec` on `[0, T]` (`T > 0`) contained in
`ball criticalPointNeg (π / 6)`, the angle satisfies `θ(s) ∈ (-π / 3, 0) ⊆ (-π / 2, π / 2)`, so
`x'(s) = cos(θ(s)) > 0` and `(α 0).1 < (α T).1`, ruling out nontrivial periodic orbits near
`P₂`. -/
theorem no_periodic_orbit_isPhasePlaneSolOn_neg :
    ∃ δ > 0, ∀ {T : ℝ}, 0 < T → ∀ {α : ℝ → ℝ × ℝ},
      IsPhasePlaneSolOn (Icc 0 T) α →
      (∀ s ∈ Icc 0 T, α s ∈ ball criticalPointNeg δ) →
      (α 0).1 < (α T).1 ∧ α T ≠ α 0 := by
  refine ⟨Real.pi / 6, by positivity, fun {T} hT {α} hα hball ↦ ?_⟩
  refine isPhasePlaneSolOn_fst_lt_of_mem_Ioo hT hα fun s hs ↦ ?_
  have hs_ball := hball s hs
  rw [mem_ball, Prod.dist_eq] at hs_ball
  have hθ_lt : dist (α s).2 criticalPointNeg.2 < Real.pi / 6 :=
    (le_max_right _ _).trans_lt hs_ball
  rw [Real.dist_eq, criticalPointNeg_snd] at hθ_lt
  exact ⟨by linarith [(abs_lt.1 hθ_lt).1, Real.pi_pos],
    by linarith [(abs_lt.1 hθ_lt).2, Real.pi_pos]⟩

end Papers.arxiv_2605_11641
