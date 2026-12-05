module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.RadialTrackingAndFTL

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Dimensional Small-Slack FTL Regret Bound

Formalization of `lem:scalar-potential` and `cor:ftl-low-dim` from Jack J. Mayo,
*Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls*
(`arXiv:2610.36097v1`, `olo_paper_p_dependence.tex:311-524`), under standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_36097

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Bounded Scalar Potential (`lem:scalar-potential`) -/

section ScalarPotential

/-- Bounded coordinate potential $\varpi_r(x) = \min\{|x|, 1\}^r$. -/
def scalarPotentialVarpi (r x : ℝ) : ℝ := (min |x| 1) ^ r

/-- Function-level unfolding of `scalarPotentialVarpi`. -/
theorem scalarPotentialVarpi_def (r : ℝ) :
    scalarPotentialVarpi r = fun x ↦ (min |x| 1) ^ r := by rfl

/-- Pointwise unfolding of `scalarPotentialVarpi`. -/
@[simp]
theorem scalarPotentialVarpi_apply (r x : ℝ) :
    scalarPotentialVarpi r x = (min |x| 1) ^ r := by rfl

/-- Nonnegativity of `scalarPotentialVarpi`. -/
theorem scalarPotentialVarpi_nonneg (r x : ℝ) : 0 ≤ scalarPotentialVarpi r x :=
  Real.rpow_nonneg (le_min (abs_nonneg x) zero_le_one) r

/-- Upper bound `scalarPotentialVarpi r x ≤ 1` for `0 ≤ r`. -/
theorem scalarPotentialVarpi_le_one {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    scalarPotentialVarpi r x ≤ 1 :=
  Real.rpow_le_one (le_min (abs_nonneg x) zero_le_one) (min_le_right _ _) hr

/-- Evenness of `scalarPotentialVarpi`. -/
theorem scalarPotentialVarpi_neg (r x : ℝ) :
    scalarPotentialVarpi r (-x) = scalarPotentialVarpi r x := by simp [scalarPotentialVarpi_apply]

private lemma dualExp_sub_one_eq {p : ℝ} (hp : 1 < p) : dualExp p - 1 = 1 / (p - 1) := by
  rw [dualExp_apply]; field_simp [sub_ne_zero.2 hp.ne']; ring

private lemma exists_rpow_sub_eq_slope {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, b ^ q - a ^ q = q * c ^ (q - 1) * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ ↦ w ^ q)
    (fun w ↦ q * w ^ (q - 1)) hab (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).continuousOn
    fun w hw ↦ by
      simpa using (hasDerivAt_id' w).rpow_const (p := q) (Or.inl (ha.trans_lt hw.1).ne')
  exact ⟨c, hc, by rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hab).ne']⟩

private lemma rpow_sub_mvt_bounds {ν a b : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (ha : 0 < a)
    (hab : a < b) :
    ν * b ^ (ν - 1) * (b - a) ≤ b ^ ν - a ^ ν ∧ b ^ ν - a ^ ν ≤ ν * a ^ (ν - 1) * (b - a) := by
  obtain ⟨c, hc, hEq⟩ := exists_rpow_sub_eq_slope hν0 ha.le hab
  have hlo := Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith : ν - 1 ≤ 0)
  have hhi := Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith : ν - 1 ≤ 0)
  rw [hEq]; exact ⟨by gcongr, by gcongr⟩

private lemma integral_chord_eq {a b : ℝ} (hab : a < b) (fa fb : ℝ) :
    ∫ τ in a..b, ((1 - (τ - a) / (b - a)) * fa + ((τ - a) / (b - a)) * fb) =
      (b - a) * (fa + fb) / 2 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hlin : (fun τ : ℝ ↦ (1 - (τ - a) / (b - a)) * fa + ((τ - a) / (b - a)) * fb) =
      fun τ ↦ fa + (fb - fa) / (b - a) * (τ - a) := funext fun τ ↦ by field_simp [hba]; ring
  have hd : ∀ τ ∈ Set.uIcc a b, HasDerivAt
      (fun w : ℝ ↦ fa * w + (fb - fa) / (b - a) * (w - a) ^ 2 / 2)
      (fa + (fb - fa) / (b - a) * (τ - a)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ fa * w) fa τ := by simpa using (hasDerivAt_id' τ).const_mul fa
    have h2 := (((hasDerivAt_id' τ).sub_const a).fun_pow 2).const_mul ((fb - fa) / (b - a))
    convert h1.fun_add (h2.div_const 2) using 1; ring
  have hc : Continuous fun τ : ℝ ↦ fa + (fb - fa) / (b - a) * (τ - a) := by fun_prop
  rw [hlin, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
  field_simp [hba]; ring

private lemma lpPowerBregman_neg_neg {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    Convex.lpPowerBregman r (-a) (-b) = Convex.lpPowerBregman r a b := by
  simpa [neg_one_mul, abs_neg, abs_one, Real.one_rpow, one_mul] using
    Convex.lpPowerBregman_smul hr (-1) a b

private def spG (r u v τ : ℝ) : ℝ :=
  (v - u) * (Convex.lpPowerDeriv r (u + τ * (v - u)) - Convex.lpPowerDeriv r u)

private lemma spG_continuous {r : ℝ} (hr1 : 1 < r) (u v : ℝ) : Continuous (spG r u v) :=
  continuous_const.mul (((Convex.continuous_lpPowerDeriv hr1).comp
    (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const)

private lemma spG_mono {r : ℝ} (hr1 : 1 < r) (u v : ℝ) : Monotone (spG r u v) := by
  intro τ₁ τ₂ hτ; have hm := (Convex.strictMono_lpPowerDeriv hr1).monotone; dsimp only [spG]
  rcases le_or_gt u v with h | h
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hm (by nlinarith)) _) (sub_nonneg.2 h)
  · exact mul_le_mul_of_nonpos_left (sub_le_sub_right (hm (by nlinarith)) _) (sub_nonpos.2 h.le)

private lemma spG_nonneg {r : ℝ} (hr1 : 1 < r) {u v τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ spG r u v τ := by
  rw [← show spG r u v 0 = 0 by simp [spG]]; exact spG_mono hr1 u v hτ

private lemma integral_spG_eq {r : ℝ} (hr1 : 1 < r) (u v a : ℝ) :
    ∫ τ in (0 : ℝ)..a, spG r u v τ = Convex.lpPowerBregman r (u + a * (v - u)) u := by
  let F : ℝ → ℝ := fun τ ↦ Convex.lpPowerBregman r (u + τ * (v - u)) u
  have hF : ∀ τ ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F (spG r u v τ) τ := fun τ _ ↦ by
    have h1 := ((hasDerivAt_id' τ).mul_const (v - u)).const_add u
    have h2 := (Convex.hasDerivAt_lpPower hr1 _).comp τ h1
    have h3 := ((hasDerivAt_id' τ).mul_const (v - u)).const_mul (Convex.lpPowerDeriv r u)
    rw [show F = fun s : ℝ ↦ Convex.lpPower r (u + s * (v - u)) - Convex.lpPower r u -
        Convex.lpPowerDeriv r u * (s * (v - u)) from
      funext fun s ↦ by simp only [F, Convex.lpPowerBregman_apply, add_sub_cancel_left]]
    exact ((h2.sub_const (Convex.lpPower r u)).fun_sub h3).congr_deriv (by dsimp only [spG]; ring)
  simpa [F, show F 0 = 0 by simp [F]] using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((spG_continuous hr1 u v).intervalIntegrable 0 a)

private lemma spG_E_split {r R s u v : ℝ} (hr1 : 1 < r) (hR : 0 < R) (hs : 0 < s) :
    let t := s / (R + s)
    17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
        16 * s * Convex.lpPowerBregman r v u =
      s * ((17 - 16 * t) / t * (∫ τ in (0 : ℝ)..t, spG r u v τ) -
        16 * (∫ τ in t..1, spG r u v τ)) := by
  intro t; have hRs : 0 < R + s := add_pos hR hs; have ht_pos : 0 < t := div_pos hs hRs
  have ht_int : Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u =
      ∫ τ in (0 : ℝ)..t, spG r u v τ := by
    rw [← show u + t * (v - u) = (R * u + s * v) / (R + s) by
      dsimp only [t]; field_simp [hRs.ne']; ring]
    exact (integral_spG_eq hr1 u v t).symm
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((spG_continuous hr1 u v).intervalIntegrable 0 t)
    ((spG_continuous hr1 u v).intervalIntegrable t 1)).symm
  rw [ht_int, show Convex.lpPowerBregman r v u = ∫ τ in (0 : ℝ)..1, spG r u v τ by
      simpa using (integral_spG_eq hr1 u v 1).symm,
    hsplit, show R + s = s / t by dsimp only [t]; field_simp [hs.ne', hRs.ne']]
  field_simp [ht_pos.ne']; ring

private lemma spG_int_t_le {r : ℝ} (hr1 : 1 < r) (u v : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, spG r u v τ ≤ t * spG r u v t := by
  simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := volume) ht ((spG_continuous hr1 u v).intervalIntegrable
      0 t) intervalIntegrable_const fun _ hτ ↦ spG_mono hr1 u v hτ.2

private lemma spG_int_tail_ge {r : ℝ} (hr1 : 1 < r) (u v : ℝ) {t : ℝ} (ht : t ≤ 1) :
    (1 - t) * spG r u v t ≤ ∫ τ in t..1, spG r u v τ := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
      ((spG_continuous hr1 u v).intervalIntegrable t 1) fun _ hτ ↦ spG_mono hr1 u v hτ.1

private lemma lpPowerDeriv_of_nonneg {r x : ℝ} (hr1 : 1 < r) (hx : 0 ≤ x) :
    Convex.lpPowerDeriv r x = x ^ (r - 1) := by
  rcases hx.eq_or_lt with rfl | h; · simp [(sub_pos.2 hr1).ne']
  · exact Convex.lpPowerDeriv_of_pos h

private lemma spG_chord_integral_ineq {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) {u v a b : ℝ}
    (hab : a < b) (hxa : 0 ≤ u + a * (v - u)) (hxb : 0 ≤ u + b * (v - u)) :
    (u ≤ v → (b - a) * (spG r u v a + spG r u v b) / 2 ≤ ∫ τ in a..b, spG r u v τ) ∧
      (v ≤ u → ∫ τ in a..b, spG r u v τ ≤ (b - a) * (spG r u v a + spG r u v b) / 2) := by
  have hba : 0 < b - a := sub_pos.2 hab
  let fL : ℝ → ℝ := fun τ ↦
    (1 - (τ - a) / (b - a)) * spG r u v a + ((τ - a) / (b - a)) * spG r u v b
  have hconc : ∀ τ ∈ Set.Icc a b,
      (1 - (τ - a) / (b - a)) * (u + a * (v - u)) ^ (r - 1) +
        ((τ - a) / (b - a)) * (u + b * (v - u)) ^ (r - 1) ≤ (u + τ * (v - u)) ^ (r - 1) ∧
      0 ≤ u + τ * (v - u) := fun τ hτ ↦ by
    set α := (τ - a) / (b - a); have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 hτ.1) hba.le
    have hα1 : α ≤ 1 := (div_le_one hba).2 (by linarith [hτ.2])
    have hx : (1 - α) * (u + a * (v - u)) + α * (u + b * (v - u)) = u + τ * (v - u) := by
      dsimp only [α]; field_simp [hba.ne']; ring
    have h1 := (Real.concaveOn_rpow (sub_nonneg.2 hr1.le) (by linarith)).2 hxa hxb
      (sub_nonneg.2 hα1) hα0 (by ring)
    simp only [smul_eq_mul] at h1; rw [hx] at h1
    exact ⟨h1, by rw [← hx]; nlinarith [hxa, hxb, hα0, hα1]⟩
  have hLf : ∀ τ, fL τ = (v - u) * ((1 - (τ - a) / (b - a)) * (u + a * (v - u)) ^ (r - 1) +
      ((τ - a) / (b - a)) * (u + b * (v - u)) ^ (r - 1) - Convex.lpPowerDeriv r u) := fun τ ↦ by
    dsimp only [fL, spG]; rw [lpPowerDeriv_of_nonneg hr1 hxa, lpPowerDeriv_of_nonneg hr1 hxb]; ring
  have hcont : Continuous fL := by fun_prop
  refine ⟨fun huv ↦ ?_, fun hvu ↦ ?_⟩
  · have hm := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (hcont.intervalIntegrable a b) ((spG_continuous hr1 u v).intervalIntegrable a b) fun τ hτ ↦
      by rw [hLf]; dsimp only [spG]; rw [lpPowerDeriv_of_nonneg hr1 (hconc τ hτ).2]; exact
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hconc τ hτ).1 _) (sub_nonneg.2 huv)
    dsimp only [fL] at hm; rwa [integral_chord_eq hab] at hm
  · have hm := intervalIntegral.integral_mono_on (μ := volume) hab.le
      ((spG_continuous hr1 u v).intervalIntegrable a b) (hcont.intervalIntegrable a b) fun τ hτ ↦
      by rw [hLf]; dsimp only [spG]; rw [lpPowerDeriv_of_nonneg hr1 (hconc τ hτ).2]; exact
        mul_le_mul_of_nonpos_left (sub_le_sub_right (hconc τ hτ).1 _) (sub_nonpos.2 hvu)
    dsimp only [fL] at hm; rwa [integral_chord_eq hab] at hm

private lemma scalar_potential_increasing_small {r R s u v : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hR : 1 ≤ R) (hs0 : 0 < s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hRu : R * u ≤ 1 / 2) :
    17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤
      2 * (min |R * u + s * v| 1 ^ r - min |R * u| 1 ^ r) := by
  set t := s / (R + s); set ν := r - 1; have hν0 : 0 < ν := sub_pos.2 hr1
  have ht_pos : 0 < t := div_pos hs0 (by linarith)
  have ht_le_half : t ≤ 1 / 2 := (div_le_iff₀ (by linarith : 0 < R + s)).2 (by linarith)
  have hE_gt : 17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤ s * spG r u v t := by
    rw [spG_E_split hr1 (by linarith) hs0]; refine mul_le_mul_of_nonneg_left ?_ hs0.le
    calc (17 - 16 * t) / t * (∫ τ in (0 : ℝ)..t, spG r u v τ) - 16 * (∫ τ in t..1, spG r u v τ)
        ≤ (17 - 16 * t) / t * (t * spG r u v t) - 16 * ((1 - t) * spG r u v t) :=
          sub_le_sub (mul_le_mul_of_nonneg_left (spG_int_t_le hr1 u v ht_pos.le)
            (div_nonneg (by linarith) ht_pos.le))
            (mul_le_mul_of_nonneg_left (spG_int_tail_ge hr1 u v (by linarith)) (by norm_num))
      _ = spG r u v t := by field_simp [ht_pos.ne']; ring
  have hv_pos : 0 < v := hu0.trans_lt huv
  have hgt : spG r u v t ≤ t ^ ν * (v - u) ^ r := by
    have hsub := Real.rpow_add_le_add_rpow hu0 (mul_nonneg ht_pos.le (sub_pos.2 huv).le)
      hν0.le (by linarith)
    have hpow : (t * (v - u)) ^ ν * (v - u) = t ^ ν * (v - u) ^ r := by
      rw [Real.mul_rpow ht_pos.le (sub_pos.2 huv).le, mul_assoc,
        ← Real.rpow_add_one (sub_pos.2 huv).ne']; congr 2; dsimp only [ν]; ring
    dsimp only [spG]; rw [lpPowerDeriv_of_nonneg hr1 (by nlinarith [sub_pos.2 huv]),
      lpPowerDeriv_of_nonneg hr1 hu0, mul_comm (v - u)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (sub_pos.2 huv).le).trans_eq hpow
  have hE_le : 17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤ (s * v) ^ r := by
    have h1 : s * spG r u v t ≤ s * (s ^ ν * v ^ r) := mul_le_mul_of_nonneg_left
      (hgt.trans (by gcongr <;> linarith [(div_le_self hs0.le (by linarith) : t ≤ s)])) hs0.le
    rw [← mul_assoc, ← Real.rpow_one_add' hs0.le (by dsimp only [ν]; linarith : 1 + ν ≠ 0),
      show 1 + ν = r by dsimp only [ν]; ring, ← Real.mul_rpow hs0.le hv_pos.le] at h1
    exact hE_gt.trans h1
  have hsv1 : (s * v) ^ r ≤ 1 := Real.rpow_le_one (by positivity) (by nlinarith) (by linarith)
  have hRu_nn : 0 ≤ R * u := mul_nonneg (zero_le_one.trans hR) hu0
  have hsv_nn : 0 ≤ s * v := mul_nonneg hs0.le hv_pos.le
  rw [abs_of_nonneg (add_nonneg hRu_nn hsv_nn), abs_of_nonneg hRu_nn,
    show min (R * u) 1 = R * u from min_eq_left (by linarith)]
  rcases le_or_gt (R * u + s * v) 1 with hsum1 | hsum1
  · rw [min_eq_left hsum1]
    linarith only [hE_le, Real.add_rpow_le_rpow_add hRu_nn hsv_nn hr1.le, Real.rpow_nonneg hsv_nn r]
  · rw [min_eq_right hsum1.le, Real.one_rpow]
    have hhalf : (R * u) ^ r ≤ 1 / 2 := (Real.rpow_le_rpow hRu_nn hRu (by linarith)).trans
      ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr1.le).trans_eq (by norm_num))
    linarith only [hE_le, hsv1, hhalf]

private lemma scalar_potential_increasing_large {r R s u v : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hR : 1 ≤ R) (hs0 : 0 < s) (hs1 : s ≤ 1) (huv : u < v) (hv1 : v ≤ 1)
    (hRu : 1 / 2 < R * u) :
    17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤
      2 * (min |R * u + s * v| 1 ^ r - min |R * u| 1 ^ r) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR; have hu_pos : 0 < u := by nlinarith
  have hv_pos : 0 < v := hu_pos.trans huv; set ν := r - 1; have hν0 : 0 < ν := sub_pos.2 hr1
  refine le_trans ?_ (mul_nonneg zero_le_two (sub_nonneg.2 (by
    gcongr; linarith [mul_pos hs0 hv_pos])))
  set t := s / (R + s); set x_t := u + t * (v - u)
  have ht_pos : 0 < t := div_pos hs0 (by linarith)
  have ht_lt1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hxt_gt : u < x_t := by dsimp only [x_t]; nlinarith [sub_pos.2 huv]
  have hxt_lt : x_t < v := by dsimp only [x_t]; nlinarith [sub_pos.2 huv]
  have hxt_pos : 0 < x_t := hu_pos.trans hxt_gt
  have hdu := Convex.lpPowerDeriv_of_pos (r := r) hu_pos
  have hdt := Convex.lpPowerDeriv_of_pos (r := r) hxt_pos
  have hint_1 := (spG_chord_integral_ineq hr1 hr2 ht_lt1 hxt_pos.le
    (by simpa using hv_pos.le)).1 huv.le
  have hgt_mvt : spG r u v t ≤ ν * u ^ (ν - 1) * t * (v - u) ^ 2 := by
    have hm := (rpow_sub_mvt_bounds hν0 (by linarith) hu_pos hxt_gt).2
    rw [show x_t - u = t * (v - u) by dsimp only [x_t]; ring] at hm
    dsimp only [spG]; change (v - u) * (Convex.lpPowerDeriv r x_t - Convex.lpPowerDeriv r u) ≤ _
    rw [hdt, hdu]; exact (mul_le_mul_of_nonneg_left hm (sub_pos.2 huv).le).trans_eq (by ring)
  have hg1_mvt : ν * v ^ (ν - 1) * (1 - t) * (v - u) ^ 2 ≤ spG r u v 1 - spG r u v t := by
    have hm := (rpow_sub_mvt_bounds hν0 (by linarith) hxt_pos hxt_lt).1
    rw [show v - x_t = (1 - t) * (v - u) by dsimp only [x_t]; ring] at hm
    rw [show spG r u v 1 - spG r u v t = (v - u) * (v ^ ν - x_t ^ ν) by
      dsimp only [spG]; change (v - u) * (Convex.lpPowerDeriv r (u + 1 * (v - u)) - _) -
        (v - u) * (Convex.lpPowerDeriv r x_t - _) = _
      rw [show Convex.lpPowerDeriv r (u + 1 * (v - u)) = v ^ ν by
        simpa using Convex.lpPowerDeriv_of_pos (r := r) hv_pos, hdt]; ring]
    exact (by ring : ν * v ^ (ν - 1) * (1 - t) * (v - u) ^ 2 =
      (v - u) * (ν * v ^ (ν - 1) * ((1 - t) * (v - u)))).trans_le
      (mul_le_mul_of_nonneg_left hm (sub_pos.2 huv).le)
  have hratio_bd : u ^ (ν - 1) * t ≤ 8 * (1 - t) ^ 2 * v ^ (ν - 1) := by
    have hpow_vu : (v / u) ^ (1 - ν) ≤ v / u := by
      simpa using Real.rpow_le_rpow_of_exponent_le ((one_le_div hu_pos).2 huv.le)
        (by linarith : 1 - ν ≤ 1)
    have hprod : t * (v / u) ^ (1 - ν) ≤ (s * v) / (R * u) :=
      (mul_le_mul (div_le_div_of_nonneg_left hs0.le hR_pos (by linarith)) hpow_vu
        (by positivity) (by positivity)).trans_eq (by ring)
    have hsv_lt : (s * v) / (R * u) < 2 := by rw [div_lt_iff₀ (mul_pos hR_pos hu_pos)]; nlinarith
    have ht_le_half : t ≤ 1 / 2 := (div_le_iff₀ (by linarith : 0 < R + s)).2 (by linarith)
    rw [show u ^ (ν - 1) = (v / u) ^ (1 - ν) * v ^ (ν - 1) by
      rw [show (1 - ν : ℝ) = -(ν - 1) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div, ← Real.mul_rpow (by positivity) hv_pos.le,
        div_mul_cancel₀ _ hv_pos.ne']]
    rw [mul_right_comm, mul_comm ((v / u) ^ (1 - ν)) t]
    exact mul_le_mul_of_nonneg_right (hprod.trans (hsv_lt.le.trans (by nlinarith))) (by positivity)
  have hgt_le_g1 : spG r u v t ≤ 8 * (1 - t) * (spG r u v 1 - spG r u v t) := by
    linarith only [hgt_mvt, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_bd hν0.le)
      (sq_nonneg (v - u)), mul_le_mul_of_nonneg_left hg1_mvt (by linarith : 0 ≤ 8 * (1 - t))]
  rw [spG_E_split hr1 hR_pos hs0]; refine mul_nonpos_of_nonneg_of_nonpos hs0.le ?_
  calc (17 - 16 * t) / t * (∫ τ in (0 : ℝ)..t, spG r u v τ) - 16 * (∫ τ in t..1, spG r u v τ)
      ≤ (17 - 16 * t) / t * (t * spG r u v t) - 16 * ((1 - t) * (spG r u v t + spG r u v 1) / 2) :=
        sub_le_sub (mul_le_mul_of_nonneg_left (spG_int_t_le hr1 u v ht_pos.le)
          (div_nonneg (by linarith) ht_pos.le)) (by linarith only [hint_1])
    _ = spG r u v t - 8 * (1 - t) * (spG r u v 1 - spG r u v t) := by field_simp [ht_pos.ne']; ring
    _ ≤ 0 := by linarith only [hgt_le_g1]

private lemma scalarPotentialVarpi_sub_le {r : ℝ} (hr1 : 1 < r) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    scalarPotentialVarpi r b - scalarPotentialVarpi r a ≤ r * b ^ (r - 1) * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [scalarPotentialVarpi_apply, scalarPotentialVarpi_apply, abs_of_nonneg ha, abs_of_nonneg hb]
  set x := min a 1; set y := min b 1
  have hx0 : 0 ≤ x := le_min ha zero_le_one; have hxy : x ≤ y := min_le_min_right 1 hab
  have hdiff : y - x ≤ b - a := by simp only [x, y, min_def]; split_ifs <;> linarith
  rcases hxy.eq_or_lt with hxy_eq | hxy_lt
  · rw [hxy_eq, sub_self]; positivity
  · obtain ⟨c, hc, hEq⟩ := exists_rpow_sub_eq_slope (by linarith : 0 < r) hx0 hxy_lt
    have hc_le : c ^ (r - 1) ≤ b ^ (r - 1) := Real.rpow_le_rpow (hx0.trans hc.1.le)
      (hc.2.le.trans (min_le_left _ _)) (sub_nonneg.2 hr1.le)
    rw [hEq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by linarith)) hdiff
      (sub_nonneg.2 hxy_lt.le) (by positivity)

private lemma scalar_potential_decreasing_nonneg {r R s u v : ℝ} (hr1 : 1 < r)
    (hr_le : r ≤ 21 / 20) (hR : 1 ≤ R) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hRs : (R + s) ^ (r - 1) ≤ 11 / 10) (hu0 : 0 < u) (hvu : v < u) (hRuv : 0 ≤ R * u + s * v) :
    17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤
      2 * (min |R * u + s * v| 1 ^ r - min |R * u| 1 ^ r) := by
  set ν := r - 1; set t := s / (R + s); have hν0 : 0 < ν := sub_pos.2 hr1
  have ht_pos : 0 < t := div_pos hs0 (by linarith)
  have ht_le_half : t ≤ 1 / 2 := (div_le_iff₀ (by linarith : 0 < R + s)).2 (by linarith)
  have hint_t_half : ∫ τ in (0 : ℝ)..t, spG r u v τ ≤ (t / 2) * spG r u v t := by
    have hx_t : 0 ≤ u + t * (v - u) := by
      rw [show u + t * (v - u) = (R * u + s * v) / (R + s) by
        dsimp only [t]; field_simp [(by linarith : R + s ≠ 0)]; ring]
      exact div_nonneg hRuv (by linarith)
    have h0 := (spG_chord_integral_ineq hr1 (by linarith) ht_pos
      (by simpa using hu0.le) hx_t).2 hvu.le
    rw [sub_zero, show spG r u v 0 = 0 by simp [spG], zero_add] at h0; linarith only [h0]
  have hE_int : 17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤ -7 * s * (∫ τ in t..1, spG r u v τ) := by
    have ha := (mul_le_mul_of_nonneg_left hint_t_half
      (div_nonneg (by linarith) ht_pos.le)).trans_eq (by field_simp [ht_pos.ne'] :
        (17 - 16 * t) / t * (t / 2 * spG r u v t) = ((17 - 16 * t) / 2) * spG r u v t)
    have hb : ((17 - 16 * t) / 2) * spG r u v t ≤ 9 * ((1 - t) * spG r u v t) := by
      nlinarith only [spG_nonneg hr1 (u := u) (v := v) ht_pos.le, ht_le_half]
    have h4 : (17 - 16 * t) / t * (∫ τ in (0 : ℝ)..t, spG r u v τ) -
        16 * (∫ τ in t..1, spG r u v τ) ≤ -7 * (∫ τ in t..1, spG r u v τ) := by
      linarith only [ha, hb, spG_int_tail_ge hr1 u v (by linarith : t ≤ 1)]
    rw [spG_E_split hr1 (by linarith) hs0]
    exact (mul_le_mul_of_nonneg_left h4 hs0.le).trans_eq (by ring)
  rcases le_or_gt 0 v with hv0 | hv0
  · have hint_nn : 0 ≤ ∫ τ in t..1, spG r u v τ := intervalIntegral.integral_nonneg
      (by linarith : t ≤ 1) fun τ hτ ↦ spG_nonneg hr1 (ht_pos.le.trans hτ.1)
    have h2 : min |R * u| 1 ^ r ≤ min |R * u + s * v| 1 ^ r := by gcongr; nlinarith
    linarith only [hE_int.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hint_nn), h2]
  · set τ₀ := u / (u - v); have huv_pos : 0 < u - v := sub_pos.2 hvu
    have hτ₀_lt1 : τ₀ < 1 := (div_lt_one huv_pos).2 (by linarith)
    have ht_le_τ₀ : t ≤ τ₀ := by
      dsimp only [t, τ₀]; rw [div_le_div_iff₀ (by linarith) huv_pos]; nlinarith only [hRuv]
    have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((spG_continuous hr1 u v).intervalIntegrable t τ₀)
      ((spG_continuous hr1 u v).intervalIntegrable τ₀ 1)).symm
    have hint1_nn : 0 ≤ ∫ τ in t..τ₀, spG r u v τ :=
      intervalIntegral.integral_nonneg ht_le_τ₀ fun τ hτ ↦ spG_nonneg hr1 (ht_pos.le.trans hτ.1)
    have hint2_ge : (-v) * u ^ ν ≤ ∫ τ in τ₀..1, spG r u v τ := by
      have hbd : ∀ τ ∈ Set.Icc τ₀ 1, (u - v) * u ^ ν ≤ spG r u v τ := fun τ hτ ↦ by
        have h0 : u + τ₀ * (v - u) = 0 := by dsimp only [τ₀]; field_simp [huv_pos.ne']; ring
        have harg_le0 : u + τ * (v - u) ≤ 0 := by nlinarith [hτ.1]
        have h1 : Convex.lpPowerDeriv r (u + τ * (v - u)) - Convex.lpPowerDeriv r u ≤ -u ^ ν := by
          have hd0 := (Convex.strictMono_lpPowerDeriv hr1).monotone harg_le0
          rw [Convex.lpPowerDeriv_zero] at hd0; rw [Convex.lpPowerDeriv_of_pos hu0]; linarith
        dsimp only [spG]; exact (by ring : (u - v) * u ^ ν = (v - u) * (-u ^ ν)).trans_le
          (mul_le_mul_of_nonpos_left h1 (sub_neg.2 hvu).le)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hτ₀_lt1.le
        intervalIntegrable_const ((spG_continuous hr1 u v).intervalIntegrable τ₀ 1) hbd
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (1 - τ₀) * ((u - v) * u ^ ν) = (-v) * u ^ ν by
          dsimp only [τ₀]; field_simp [huv_pos.ne']; ring] at hmono; exact hmono
    have hE_le : 17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
        16 * s * Convex.lpPowerBregman r v u ≤ -7 * s * ((-v) * u ^ ν) :=
      hE_int.trans (by nlinarith only [hsplit_int, hint1_nn, hint2_ge, hs0])
    have h2rR : 2 * r * R ^ ν ≤ 7 := by
      have hRp := (Real.rpow_le_rpow (by linarith) (le_add_of_nonneg_right hs0.le) hν0.le).trans hRs
      nlinarith [hr1, hr_le, Real.rpow_pos_of_pos (by linarith : 0 < R) ν]
    have hvarpi := scalarPotentialVarpi_sub_le hr1 hRuv
      (by nlinarith [hs0, hv0] : R * u + s * v ≤ R * u)
    have hstep1 : -7 * s * ((-v) * u ^ ν) ≤ -2 * r * (R * u) ^ ν * (s * (-v)) := by
      rw [Real.mul_rpow (by linarith) hu0.le]
      linarith only [mul_le_mul_of_nonneg_right h2rR (mul_nonneg
        (mul_nonneg hs0.le (neg_nonneg.2 hv0.le)) (Real.rpow_nonneg hu0.le ν))]
    rw [show R * u - (R * u + s * v) = s * (-v) by ring] at hvarpi
    simp only [scalarPotentialVarpi_apply] at hvarpi; linarith only [hE_le, hstep1, hvarpi]

private lemma scalar_potential_crossing_zero {r R s u v : ℝ} (hr1 : 1 < r) (hr_le : r ≤ 21 / 20)
    (hv : -1 ≤ v) (hR : 1 ≤ R) (hs0 : 0 < s) (hs1 : s ≤ 1) (hu0 : 0 < u)
    (hRuv : R * u + s * v < 0) :
    17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u ≤
      2 * (min |R * u + s * v| 1 ^ r - min |R * u| 1 ^ r) := by
  set ν := r - 1; have hν0 : 0 < ν := sub_pos.2 hr1; have hν_le : ν ≤ 1 / 20 := by linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1; have hRs_pos : 0 < R + s := by linarith
  have hv0 : v < 0 := by nlinarith
  set x := R * u; set y := -(R * u + s * v)
  have hy_pos : 0 < y := neg_pos.2 hRuv; have hx_pos : 0 < x := by positivity
  have hxy_eq : x + y = s * (-v) := by dsimp only [x, y]; ring
  have hxy_le1 : x + y ≤ 1 := by rw [hxy_eq]; nlinarith
  rw [show 2 * (min |R * u + s * v| 1 ^ r - min |R * u| 1 ^ r) = 2 * (y ^ r - x ^ r) by
    rw [abs_of_neg hRuv, abs_of_pos hx_pos,
      min_eq_left (by linarith : y ≤ 1), min_eq_left (by linarith : x ≤ 1)]]
  have hdu : Convex.lpPowerDeriv r u = u ^ ν := Convex.lpPowerDeriv_of_pos hu0
  have hu_r : u ^ ν * u = u ^ r := by rw [← Real.rpow_add_one hu0.ne', sub_add_cancel]
  have hbreg1 : r * ((R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u) =
      y ^ r / (R + s) ^ ν + ν * (R + s) * u ^ r + r * u ^ ν * y := by
    have hRs_pow : (R + s) * (y ^ r / (R + s) ^ r) = y ^ r / (R + s) ^ ν := by
      rw [show r = ν + 1 by dsimp only [ν]; ring, Real.rpow_add_one hRs_pos.ne', mul_comm]
      field_simp [hRs_pos.ne', (Real.rpow_pos_of_pos hRs_pos ν).ne']
    rw [Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply, hdu,
      show (R * u + s * v) / (R + s) = -(y / (R + s)) by dsimp only [y]; ring, abs_neg,
      abs_of_pos (div_pos hy_pos hRs_pos), abs_of_pos hu0, Real.div_rpow hy_pos.le hRs_pos.le,
      mul_sub, mul_sub, show r * ((R + s) * (y ^ r / (R + s) ^ r / r - u ^ r / r)) =
        (R + s) * (y ^ r / (R + s) ^ r) - (R + s) * u ^ r by field_simp [hr_pos.ne'], hRs_pow,
      show (R + s) * (u ^ ν * (-(y / (R + s)) - u)) = -u ^ ν * y - (R + s) * u ^ r by
        calc _ = -u ^ ν * ((R + s) * (y / (R + s))) - (R + s) * (u ^ ν * u) := by ring
          _ = -u ^ ν * y - (R + s) * u ^ r := by rw [mul_div_cancel₀ _ hRs_pos.ne', hu_r]]
    ring
  have hbreg2 : r * (s * Convex.lpPowerBregman r v u) =
      s * (-v) ^ r + ν * s * u ^ r + r * u ^ ν * (x + y) := by
    rw [Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply, hdu,
      abs_of_neg hv0, abs_of_pos hu0, mul_sub, mul_sub,
      show s * (u ^ ν * (v - u)) = -u ^ ν * (x + y) - s * u ^ r by rw [hxy_eq, ← hu_r]; ring]
    field_simp [hr_pos.ne']; ring
  have hrE_eq : r * (17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u) =
      17 * (y ^ r / (R + s) ^ ν) - 16 * (s * (-v) ^ r) +
        (ν * s - (16 - ν) * R) * u ^ r + r * u ^ ν * y := by
    have hux : u ^ ν * x = R * u ^ r := by dsimp only [x]; rw [mul_left_comm, hu_r]
    rw [show r * (17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
        16 * s * Convex.lpPowerBregman r v u) =
      17 * (r * ((R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u)) -
        16 * (r * (s * Convex.lpPowerBregman r v u)) by ring, hbreg1, hbreg2]
    linear_combination -16 * r * hux + (-16 * R * u ^ r) * (by dsimp only [ν]; ring : r - ν - 1 = 0)
  have h1 : y ^ r / (R + s) ^ ν ≤ y ^ r :=
    div_le_self (Real.rpow_nonneg hy_pos.le r) (Real.one_le_rpow (by linarith) hν0.le)
  have h2 : (x + y) ^ r ≤ s * (-v) ^ r := by
    rw [hxy_eq, Real.mul_rpow hs0.le (neg_nonneg.2 hv0.le)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hs0.le hs1 hr1.le)
      (Real.rpow_nonneg (neg_nonneg.2 hv0.le) r)
  have h3 : (ν * s - (16 - ν) * R) * u ^ r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have h4 : r * u ^ ν * y ≤ r * x ^ ν * y := by
    have hux : u ^ ν ≤ x ^ ν := Real.rpow_le_rpow hu0.le (by dsimp only [x]; nlinarith) hν0.le
    gcongr
  have hyoung : r * x ^ ν * y ≤ ν * x ^ r + y ^ r := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hν0.le hr_pos.le)
      (div_nonneg zero_le_one hr_pos.le) (Real.rpow_nonneg hx_pos.le r)
      (Real.rpow_nonneg hy_pos.le r) (by field_simp [hr_pos.ne']; dsimp only [ν]; ring)
    rw [← Real.rpow_mul hx_pos.le, mul_div_cancel₀ _ hr_pos.ne', ← Real.rpow_mul hy_pos.le,
      mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hgm
    linarith only [mul_le_mul_of_nonneg_left hgm hr_pos.le,
      (by field_simp [hr_pos.ne'] : r * (ν / r * x ^ r + 1 / r * y ^ r) = ν * x ^ r + y ^ r)]
  have hsup : x ^ r + y ^ r ≤ (x + y) ^ r := Real.add_rpow_le_rpow_add hx_pos.le hy_pos.le hr1.le
  have hy2 : 2 * y ^ r ≤ 2 * r * y ^ r := by nlinarith only [Real.rpow_nonneg hy_pos.le r, hr1]
  have hx2 : 2 * r * x ^ r ≤ (16 - ν) * x ^ r :=
    mul_le_mul_of_nonneg_right (by linarith only [hr_le, hν_le]) (by positivity)
  exact le_of_mul_le_mul_left (by linarith only [hrE_eq, h1, h2, h3, h4, hyoung, hsup, hy2, hx2] :
    r * (17 * (R + s) * Convex.lpPowerBregman r ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman r v u) ≤ r * (2 * (y ^ r - x ^ r))) hr_pos

/-- Lemma `lem:scalar-potential`: coordinatewise potential bound for `21 ≤ p`, `u, v ∈ [-1, 1]`,
`1 ≤ R`, `0 < s ≤ 1`, and `(R + s) ^ (1 / (p - 1)) ≤ 11 / 10`. -/
theorem scalar_potential_ineq {p R s u v : ℝ} (hp : 21 ≤ p)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
    (hR : 1 ≤ R) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hRs : (R + s) ^ (1 / (p - 1)) ≤ 11 / 10) :
    17 * (R + s) * Convex.lpPowerBregman (dualExp p) ((R * u + s * v) / (R + s)) u -
      16 * s * Convex.lpPowerBregman (dualExp p) v u ≤
      2 * (min |R * u + s * v| 1 ^ dualExp p - min |R * u| 1 ^ dualExp p) := by
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two (by linarith : 2 ≤ p)
  have hr0 : dualExp p ≠ 0 := (zero_lt_one.trans hr1).ne'
  wlog hu0 : 0 ≤ u generalizing u v
  · have hneg := this (u := -u) (v := -v) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by linarith)
    rwa [show (R * (-u) + s * (-v)) / (R + s) = -((R * u + s * v) / (R + s)) by ring,
      lpPowerBregman_neg_neg hr0, lpPowerBregman_neg_neg hr0 v u,
      show R * (-u) + s * (-v) = -(R * u + s * v) by ring, abs_neg,
      show R * (-u) = -(R * u) by ring, abs_neg] at hneg
  wlog huv0 : u = 0 → 0 ≤ v generalizing v
  · push Not at huv0; obtain ⟨rfl, hv_neg⟩ := huv0
    have hneg := this (v := -v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      (fun _ ↦ (neg_pos.2 hv_neg).le)
    rwa [show Convex.lpPowerBregman (dualExp p) ((R * 0 + s * (-v)) / (R + s)) 0 =
        Convex.lpPowerBregman (dualExp p) ((R * 0 + s * v) / (R + s)) 0 by
          simpa [mul_zero, zero_add, neg_div] using lpPowerBregman_neg_neg hr0 (s * v / (R + s)) 0,
      show Convex.lpPowerBregman (dualExp p) (-v) 0 = Convex.lpPowerBregman (dualExp p) v 0 by
          simpa using lpPowerBregman_neg_neg hr0 v 0,
      show R * 0 + s * (-v) = -(R * 0 + s * v) by ring, abs_neg] at hneg
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rcases le_or_gt (R * u) (1 / 2) with hRu | hRu
    · exact scalar_potential_increasing_small hr1 hr2 hR hs0 hs1 hu0 huv hv.2 hRu
    · exact scalar_potential_increasing_large hr1 hr2 hR hs0 hs1 huv hv.2 hRu
  · rw [show (R * u + s * u) / (R + s) = u by field_simp [(by linarith : R + s ≠ 0)],
      Convex.lpPowerBregman_self]
    have h2 : min |R * u| 1 ^ dualExp p ≤ min |R * u + s * u| 1 ^ dualExp p := by gcongr; nlinarith
    simp only [mul_zero, sub_self]; linarith only [h2]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 fun h0 ↦ by have := huv0 h0.symm; linarith
    have hν_eq := dualExp_sub_one_eq (by linarith : 1 < p)
    have : 1 / (p - 1) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hr_le : dualExp p ≤ 21 / 20 := by linarith
    rcases le_or_gt 0 (R * u + s * v) with hRuv | hRuv
    · exact scalar_potential_decreasing_nonneg hr1 hr_le hR hs0 hs1
        (by rwa [hν_eq]) hu_pos hvu hRuv
    · exact scalar_potential_crossing_zero hr1 hr_le hv.1 hR hs0 hs1 hu_pos hRuv

end ScalarPotential

/-! ### 2. Low-Slack FTL Regret Bound (`cor:ftl-low-dim`) -/

section FtlLowDim

private lemma slack_sub_ge_two_mul_supportFun_sub {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {j k : ℕ} (hjk : j ≤ k) :
    2 * (supportFun p (negCumLoss θ j) - supportFun p (negCumLoss θ k)) ≤
      slack p θ k - slack p θ j := by
  have hdiff : supportFun p (negCumLoss θ j - negCumLoss θ k) ≤
      cumLossNorm p θ k - cumLossNorm p θ j := by
    induction k, hjk using Nat.le_induction with
    | base => simp [supportFun_zero hp]
    | succ m _ ih =>
      rw [negCumLoss_succ, show negCumLoss θ j - (negCumLoss θ m - θ m) =
        (negCumLoss θ j - negCumLoss θ m) + θ m by abel, cumLossNorm_succ]
      exact (supportFun_add_le hp _ _).trans (by linarith)
  have h1 := supportFun_add_le hp (negCumLoss θ j - negCumLoss θ k) (negCumLoss θ k)
  rw [sub_add_cancel] at h1; rw [slack_apply, slack_apply]; linarith

private lemma low_dim_exp_bound {p : ℝ} (hp : 130 ≤ p) :
    (3 / 2 * Real.exp (Real.sqrt p) + 1) ^ (1 / (p - 1)) ≤ 11 / 10 := by
  have hp1_pos : 0 < p - 1 := by linarith
  have h100 : 100 ≤ Real.exp (Real.sqrt p) := by
    have h2 : (2 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_lt_exp one_ne_zero]) 11
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    exact (by norm_num : (100 : ℝ) ≤ 2 ^ 11).trans
      (h2.trans (Real.exp_le_exp.2 (Real.le_sqrt_of_sq_le (by linarith))))
  have hexp2 : Real.exp 2 ≤ (11 / 10 : ℝ) ^ (21 : ℕ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hsqrt : Real.exp (Real.sqrt p) ≤ (11 / 10 : ℝ) ^ (21 / 2 * Real.sqrt p) := by
    rw [show Real.exp (Real.sqrt p) = (Real.exp 2) ^ (Real.sqrt p / 2) by
      rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp]; congr 1; ring]
    exact (Real.rpow_le_rpow (Real.exp_pos 2).le hexp2 (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast _ 21, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]; ring_nf)
  have h151 : 3 / 2 * Real.exp (Real.sqrt p) + 1 ≤
      (11 / 10 : ℝ) ^ (5 + 21 / 2 * Real.sqrt p) := by
    have hmul := mul_le_mul (by norm_num : (151 / 100 : ℝ) ≤ (11 / 10 : ℝ) ^ (5 : ℝ))
      hsqrt (Real.exp_pos _).le (by norm_num)
    rw [← Real.rpow_add (by norm_num)] at hmul; linarith
  have hpm1 : 5 + 21 / 2 * Real.sqrt p ≤ p - 1 := by
    have hsq : (21 * Real.sqrt p) ^ 2 ≤ (2 * p - 12) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
    linarith [le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq]
  have hfinal := Real.rpow_le_rpow (by positivity)
    (h151.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpm1)) (one_div_nonneg.2 hp1_pos.le)
  rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp1_pos.ne', Real.rpow_one] at hfinal

private lemma bregman_eq_lpPowerSumBregman {d : ℕ} {p : ℝ} (hp : 1 < p)
    {y w : EuclideanSpace ℝ (Fin d)} (hy : 0 < supportFun p y) :
    let r := dualExp p; let u := (supportFun p y)⁻¹ • y
    supportFun p w ^ r / r - supportFun p u ^ r / r - ⟪ftlSelect p y, w - u⟫_ℝ =
      Convex.lpPowerSumBregman r w.ofLp u.ofLp := by
  intro r u; have hr : 0 < r := (dualExp_holderConjugate hp).symm.pos
  have hP (z : EuclideanSpace ℝ (Fin d)) : supportFun p z ^ r / r = Convex.lpPowerSum r z.ofLp := by
    rw [supportFun_apply, Convex.lpVecNorm_rpow hr.ne', Convex.lpPowerSum_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Convex.lpPower_apply]
  have hu : Convex.lpVecNorm r u.ofLp = 1 := by
    rw [← supportFun_apply, supportFun_smul hp, abs_of_pos (inv_pos.2 hy), inv_mul_cancel₀ hy.ne']
  have hfu : ftlSelect p y = WithLp.toLp 2 (fun i ↦ Convex.lpPowerDeriv r (u.ofLp i)) := by
    rw [← ftlSelect_smul_pos hp (inv_pos.2 hy) y, ftlSelect_apply]; ext i
    simp only [Convex.lpVecNormGrad_apply]
    change Convex.lpPowerDeriv r (u.ofLp i) / Convex.lpVecNorm r u.ofLp ^ (r - 1) = _
    rw [hu, Real.one_rpow, div_one]
  rw [hP w, hP u, hfu, PiLp.inner_apply, Convex.lpPowerSumBregman_eq_sub]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma regret_slack_step_zero {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (hθ : supportFun p (θ t) = 0) :
    ftlRegret p θ (t + 1) - ftlRegret p θ t = 0 ∧ slack p θ (t + 1) - slack p θ t = 0 := by
  have hθ0 : θ t = 0 := (supportFun_eq_zero_iff hp _).1 hθ
  simp [ftlRegret_succ hp, slack_apply, negCumLoss_succ, cumLossNorm_succ, hθ0,
    supportBregman_apply, inner_ftlSelect_self hp, supportFun_zero hp]

private lemma sub_telescope_le {f g : ℕ → ℝ} {i k : ℕ} (hik : i ≤ k)
    (hstep : ∀ t, i ≤ t → t < k → f (t + 1) - f t ≤ g (t + 1) - g t) : f k - f i ≤ g k - g i := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    linarith only [ih fun t ht1 ht2 ↦ hstep t ht1 (lt_trans ht2 (Nat.lt_succ_self m)),
      hstep m hm (Nat.lt_succ_self m)]

private lemma intermediate_step_le {d : ℕ} {p : ℝ} (hp : 21 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hR : 1 < supportFun p (negCumLoss θ t)) (hs1 : supportFun p (θ t) ≤ 1)
    (hRs : (supportFun p (negCumLoss θ t) + 1) ^ (1 / (p - 1)) ≤ 11 / 10) :
    ftlRegret p θ (t + 1) - ftlRegret p θ t - 16 * (slack p θ (t + 1) - slack p θ t) ≤
      2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) ((negCumLoss θ (t + 1)).ofLp i) -
        2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) ((negCumLoss θ t).ofLp i) := by
  have hr1 : 1 < dualExp p := (one_lt_dualExp_le_two (by linarith)).1
  have hr0 : 0 < dualExp p := zero_lt_one.trans hr1; have hp1 : 1 < p := by linarith
  rcases eq_or_lt_of_le (supportFun_nonneg p (θ t)) with hs0 | hs_pos
  · obtain ⟨hrz, hsz⟩ := regret_slack_step_zero hp1 θ t hs0.symm
    simp [hrz, hsz, negCumLoss_succ, (supportFun_eq_zero_iff hp1 _).1 hs0.symm]
  · set y := negCumLoss θ t; set R := supportFun p y; set s := supportFun p (θ t)
    set r := dualExp p; set u := R⁻¹ • y; set v := (-s⁻¹) • θ t
    set lam := s / (R + s); set m := (1 - lam) • u + lam • v
    have hfb : ∀ z, supportFun p z ≥ supportFun p y + ⟪ftlSelect p y, z - y⟫_ℝ := fun z ↦ by
      have h1 := (le_abs_self _).trans
        (abs_inner_le_primalNorm_mul_supportFun hp1 (ftlSelect p y) z)
      rw [primalNorm_ftlSelect_eq_one hp1 ((supportFun_pos_iff hp1 y).1 (by linarith)),
        one_mul] at h1
      rw [inner_sub_right, inner_ftlSelect_self hp1 y]; linarith
    have ha := norm_increment_part_a (supportFun_nonneg p) (supportFun_smul hp1) hr1.le
      (by linarith : 0 < R) hs_pos hfb
    have hb := norm_increment_part_b (supportFun_smul hp1) r (by linarith : 0 < R) hs_pos hfb
    have hbreg (w : EuclideanSpace ℝ (Fin d)) :=
      bregman_eq_lpPowerSumBregman (w := w) hp1 (by linarith : 0 < R)
    have hτ_le : ftlRegret p θ (t + 1) - ftlRegret p θ t ≤
        (R + s) * Convex.lpPowerSumBregman r m.ofLp u.ofLp := by
      rw [ftlRegret_succ hp1, negCumLoss_succ, supportBregman_apply, ha.1]
      exact ha.2.trans_eq (congrArg ((R + s) * ·) (hbreg m))
    have hδτ_eq : (slack p θ (t + 1) - slack p θ t) + (ftlRegret p θ (t + 1) - ftlRegret p θ t) =
        s * Convex.lpPowerSumBregman r v.ofLp u.ofLp := by
      rw [show slack p θ (t + 1) - slack p θ t = R + s - supportFun p (y - θ t) by
        simp only [slack_apply, cumLossNorm_succ, negCumLoss_succ]; ring,
        ftlRegret_succ hp1, negCumLoss_succ, supportBregman_apply, hb.1, hb.2.1, hb.2.2]
      exact congrArg (s * ·) (hbreg v)
    have hRs_pow : (R + s) ^ (1 / (p - 1)) ≤ 11 / 10 :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (one_div_nonneg.2 (by linarith))).trans hRs
    have hu_norm1 : Convex.lpVecNorm r u.ofLp = 1 := by
      rw [← supportFun_apply, supportFun_smul hp1, abs_of_pos (inv_pos.2 (by linarith : 0 < R)),
        inv_mul_cancel₀ (by linarith : R ≠ 0)]
    have hv_norm1 : Convex.lpVecNorm r v.ofLp = 1 := by
      rw [← supportFun_apply, supportFun_smul hp1, abs_neg, abs_of_pos (inv_pos.2 hs_pos),
        inv_mul_cancel₀ hs_pos.ne']
    have hcoord_le : 17 * (R + s) * Convex.lpPowerSumBregman r m.ofLp u.ofLp -
          16 * s * Convex.lpPowerSumBregman r v.ofLp u.ofLp ≤
        2 * ∑ i : Fin d, scalarPotentialVarpi r ((negCumLoss θ (t + 1)).ofLp i) -
          2 * ∑ i : Fin d, scalarPotentialVarpi r ((negCumLoss θ t).ofLp i) := by
      rw [Convex.lpPowerSumBregman_apply, Convex.lpPowerSumBregman_apply, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hc1 (i : Fin d) : R * u.ofLp i + s * v.ofLp i = (negCumLoss θ (t + 1)).ofLp i := by
        rw [negCumLoss_succ]; dsimp only [u, v, y]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
        field_simp [(by linarith : R ≠ 0), hs_pos.ne']; ring
      have hc2 (i : Fin d) : R * u.ofLp i = (negCumLoss θ t).ofLp i := by
        dsimp only [u, y]; simp [mul_inv_cancel_left₀ (by linarith : R ≠ 0)]
      have hsum : ∑ i : Fin d, (17 * (R + s) * Convex.lpPowerBregman r (m.ofLp i) (u.ofLp i) -
            16 * s * Convex.lpPowerBregman r (v.ofLp i) (u.ofLp i)) ≤
          ∑ i : Fin d, 2 * (min |R * u.ofLp i + s * v.ofLp i| 1 ^ r - min |R * u.ofLp i| 1 ^ r) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [show m.ofLp i = (R * u.ofLp i + s * v.ofLp i) / (R + s) by
            dsimp only [m, lam]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul]; field_simp [(by linarith : R + s ≠ 0)]; ring]
          exact scalar_potential_ineq hp
            (abs_le.1 <| by simpa [hu_norm1] using Convex.abs_le_lpVecNorm hr0 u.ofLp i)
            (abs_le.1 <| by simpa [hv_norm1] using Convex.abs_le_lpVecNorm hr0 v.ofLp i)
            (by linarith) hs_pos hs1 hRs_pow
      refine hsum.trans_eq ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, scalarPotentialVarpi_apply,
        hc1, hc2]
    linarith only [hτ_le, hδτ_eq, hcoord_le]

private lemma large_radius_step_le {d : ℕ} {p : ℝ} (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hR : Real.exp (Real.sqrt p) < supportFun p (negCumLoss θ t)) (hs1 : supportFun p (θ t) ≤ 1) :
    ftlRegret p θ (t + 1) - ftlRegret p θ t ≤
      2 * Real.sqrt p * (slack p θ (t + 1) - slack p θ t) := by
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hp1 : 1 < p := by linarith
  rcases eq_or_lt_of_le (supportFun_nonneg p (θ t)) with hs0 | hs_pos
  · obtain ⟨hrz, hsz⟩ := regret_slack_step_zero hp1 θ t hs0.symm; simp [hrz, hsz]
  · have hrad := radius_ftl_stability (by linarith : 2 ≤ p) ((Real.exp_pos _).trans hR) hs_pos
    rw [← negCumLoss_succ θ t, div_eq_mul_one_div, mul_comm _ (1 / _)] at hrad
    have hΔ_step : slack p θ (t + 1) - slack p θ t = supportFun p (negCumLoss θ t) +
        supportFun p (θ t) - supportFun p (negCumLoss θ (t + 1)) := by
      simp only [slack_apply, cumLossNorm_succ]; ring
    have hexp_pos : 0 < Real.exp (Real.sqrt p / (2 * p - 2)) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; exact div_pos hsqrt_pos (by linarith)
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le
      (le_add_of_nonneg_of_le zero_le_one ((le_div_iff₀ hs_pos).2
        ((mul_le_of_le_one_right (Real.exp_pos _).le hs1).trans hR.le) :
        Real.exp (Real.sqrt p) ≤ supportFun p (negCumLoss θ t) / supportFun p (θ t)))
      (div_nonneg zero_le_one (by linarith) : 0 ≤ 1 / (2 * p - 2))
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_one_div] at hpow
    have hinv := one_div_le_one_div_of_le hexp_pos (sub_le_sub_right hpow 1)
    have h2 : 1 / (Real.exp (Real.sqrt p / (2 * p - 2)) - 1) ≤ (2 * p - 2) / Real.sqrt p := by
      rw [one_div_le hexp_pos (div_pos (by linarith) hsqrt_pos)]
      simpa [one_div_div] using sub_le_sub_right (Real.add_one_le_exp (Real.sqrt p / (2 * p - 2))) 1
    have h3 : (2 * p - 2) / Real.sqrt p ≤ 2 * Real.sqrt p := by
      rw [div_le_iff₀ hsqrt_pos]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ p)]
    rw [ftlRegret_succ hp1, hΔ_step]
    exact hrad.trans (mul_le_mul_of_nonneg_right (hinv.trans (h2.trans h3))
      (by rw [← hΔ_step]; exact sub_nonneg.2 (slack_mono hp1 θ (Nat.le_succ t))))

/-- Corollary `cor:ftl-low-dim`: for `130 ≤ p`, if `h(θ_t) ≤ 1` for all `t < T` and
`Δ_T ≤ exp(√p)`, then `Reg_T^{FTL} ≤ 4 + 2 d + 2 √p Δ_T`. -/
theorem ftl_regret_low_dim_le {d : ℕ} {p : ℝ} (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hΔ : slack p θ T ≤ Real.exp (Real.sqrt p)) :
    ftlRegret p θ T ≤ 4 + 2 * (d : ℝ) + 2 * Real.sqrt p * slack p θ T := by
  have hr_nn : 0 ≤ dualExp p := (one_lt_dualExp_le_two (by linarith)).1.le.trans' zero_le_one
  set Rbar := Real.exp (Real.sqrt p); have hRbar : 1 ≤ Rbar := Real.one_le_exp (Real.sqrt_nonneg p)
  have hp1 : 1 < p := by linarith
  let S1 := (Finset.range (T + 1)).filter fun t ↦ supportFun p (negCumLoss θ t) ≤ 1
  let S2 := (Finset.range (T + 1)).filter fun t ↦ supportFun p (negCumLoss θ t) ≤ Rbar
  have h01 : 0 ∈ S1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos T), by
    rw [negCumLoss_zero, supportFun_zero hp1]; exact zero_le_one⟩
  have h02 : 0 ∈ S2 := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos T), by
    rw [negCumLoss_zero, supportFun_zero hp1]; linarith⟩
  let j1 := S1.max' ⟨0, h01⟩; let j2 := S2.max' ⟨0, h02⟩
  have hj1_mem := Finset.mem_filter.1 (S1.max'_mem ⟨0, h01⟩)
  have hj2_mem := Finset.mem_filter.1 (S2.max'_mem ⟨0, h02⟩)
  have hj1_le_T : j1 ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj1_mem.1)
  have hj2_le_T : j2 ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj2_mem.1)
  have hj1_le_j2 : j1 ≤ j2 := S2.le_max' j1 (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj1_le_T), hj1_mem.2.trans hRbar⟩)
  let i1 := min (j1 + 1) T; let i2 := min (j2 + 1) T
  have hi1_le_i2 : i1 ≤ i2 := min_le_min_right T (Nat.add_le_add_right hj1_le_j2 1)
  have hi2_le_T : i2 ≤ T := min_le_right _ _
  have hRi1_le : supportFun p (negCumLoss θ i1) ≤ 2 := by
    rcases eq_or_lt_of_le hj1_le_T with h | h
    · rw [show i1 = j1 by dsimp only [i1]; omega]; exact hj1_mem.2.trans one_le_two
    · rw [show i1 = j1 + 1 by dsimp only [i1]; omega, negCumLoss_succ, sub_eq_add_neg]
      have hadd := supportFun_add_le hp1 (negCumLoss θ j1) (-θ j1)
      rw [supportFun_neg] at hadd; linarith [hj1_mem.2, hθ j1 h]
  have hreg_i1 : ftlRegret p θ i1 ≤ 4 + slack p θ i1 := by
    rw [ftlRegret_apply, regret_apply, slack_apply, cumLossNorm_apply]
    have hsum_le := Finset.sum_le_sum (s := Finset.range i1) fun t _ ↦
      show ⟪ftlSeq p θ t, θ t⟫_ℝ ≤ supportFun p (θ t) by
        rw [ftlSeq_apply]; exact inner_le_supportFun_of_mem_lpBall hp1 (ftlSelect_mem_lpBall hp1 _)
    linarith only [hsum_le, hRi1_le]
  have hmid_step : ∀ t, i1 ≤ t → t < i2 →
      (ftlRegret p θ (t + 1) - 16 * slack p θ (t + 1)) - (ftlRegret p θ t - 16 * slack p θ t) ≤
        2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) ((negCumLoss θ (t + 1)).ofLp i) -
          2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) ((negCumLoss θ t).ofLp i) := by
    intro t ht1 ht2
    have ht_lt_T : t < T := lt_of_lt_of_le ht2 hi2_le_T
    have hRt_gt1 : 1 < supportFun p (negCumLoss θ t) := by_contra fun hle ↦ absurd (S1.le_max' t
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ht_lt_T.le), not_lt.1 hle⟩))
      (by dsimp only [i1] at ht1; omega)
    have hRt_le : supportFun p (negCumLoss θ t) ≤ 3 / 2 * Rbar := by
      linarith only [slack_sub_ge_two_mul_supportFun_sub hp1 θ
          (by dsimp only [i2] at ht2; omega : t ≤ j2),
        (slack_mono hp1 θ hj2_le_T).trans hΔ, slack_nonneg hp1 θ t, hj2_mem.2]
    have hRs_bd : (supportFun p (negCumLoss θ t) + 1) ^ (1 / (p - 1)) ≤ 11 / 10 :=
      (Real.rpow_le_rpow (by linarith [supportFun_nonneg p (negCumLoss θ t)])
        (by linarith) (one_div_nonneg.2 (by linarith))).trans (low_dim_exp_bound hp)
    linarith only [intermediate_step_le (by linarith : 21 ≤ p) θ t hRt_gt1 (hθ t ht_lt_T) hRs_bd]
  have hpot_bd (z : EuclideanSpace ℝ (Fin d)) :
      0 ≤ 2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) (z.ofLp i) ∧
      2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) (z.ofLp i) ≤ 2 * (d : ℝ) :=
    ⟨mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ scalarPotentialVarpi_nonneg _ _),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ ↦
        scalarPotentialVarpi_le_one hr_nn _) zero_le_two).trans_eq (by simp)⟩
  have hreg_mid : ftlRegret p θ i2 - ftlRegret p θ i1 ≤
      2 * (d : ℝ) + 16 * (slack p θ i2 - slack p θ i1) := by
    linarith only [sub_telescope_le
        (f := fun k ↦ ftlRegret p θ k - 16 * slack p θ k)
        (g := fun k ↦ 2 * ∑ i : Fin d, scalarPotentialVarpi (dualExp p) ((negCumLoss θ k).ofLp i))
        hi1_le_i2 hmid_step,
      (hpot_bd (negCumLoss θ i2)).2, (hpot_bd (negCumLoss θ i1)).1]
  have htail_step : ∀ t, i2 ≤ t → t < T →
      ftlRegret p θ (t + 1) - ftlRegret p θ t ≤
        2 * Real.sqrt p * slack p θ (t + 1) - 2 * Real.sqrt p * slack p θ t := by
    intro t ht2 htT
    have hRt_gt : Rbar < supportFun p (negCumLoss θ t) := by_contra fun hle ↦ absurd (S2.le_max' t
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le htT.le), not_lt.1 hle⟩))
      (by dsimp only [i2] at ht2; omega)
    linarith only [large_radius_step_le hp θ t hRt_gt (hθ t htT)]
  nlinarith [hreg_i1, hreg_mid, sub_telescope_le
    (f := fun k ↦ ftlRegret p θ k) (g := fun k ↦ 2 * Real.sqrt p * slack p θ k)
    hi2_le_T htail_step, Real.le_sqrt_of_sq_le (by linarith : (8 : ℝ) ^ 2 ≤ p),
    slack_nonneg hp1 θ i1, sub_nonneg.2 (slack_mono hp1 θ hi1_le_i2)]

end FtlLowDim

end Papers.arxiv_2610_36097
