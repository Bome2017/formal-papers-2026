module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33937.BerezinBoundedness
public import Papers.arxiv_2610_33937.CommutatorKernelDiff
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Commutator Integral Kernel and Pointwise Gaussian Domination

This module constructs and analyzes the integral kernel of the Berezin commutator
`𝒞_{α,β} = ℬ_α ℬ_β - ℬ_β ℬ_α` on `L²(ℂ, dA)` from Section 5 (`\eqref{C_bound}`,
lines 786–895) of Alexander Borichev, Gérard Fantolini, and El-Hassan Youssfi,
*Berezin Transform Commutators* (`arXiv:2610.33937`):

1. `commutatorKernel m α β z w = ∫ u, commutatorKernelDiff m α β z u w ∂volume`.
2. `integrable_commutatorKernelDiff`: absolute integrability of `u ↦ G_{α,β}(z, u, w)`.
3. `abs_commutatorKernel_le`: Gaussian Bergman decay estimate
   `|C_{α,β}(z, w)| ≤ C exp(-c d_α(z, w)^2) / (τ_α(z) τ_α(w))`.
4. `coeFn_berezinCommutator`: almost-everywhere kernel integral representation of
   `berezinCommutator m α β` on `L²(ℂ, dA)`.
5. Shared internal Bergman-Gaussian kernel helpers used in near-diagonal cancellation and
   operator truncation decompositions.

## Main declarations

- `Papers.«arxiv-2610.33937».commutatorKernel`
- `Papers.«arxiv-2610.33937».commutatorKernel_def`
- `Papers.«arxiv-2610.33937».integrable_commutatorKernelDiff`
- `Papers.«arxiv-2610.33937».abs_commutatorKernel_le`
- `Papers.«arxiv-2610.33937».coeFn_berezinCommutator`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Section 5 (`\eqref{C_bound}`, lines 800–895): `commutatorKernel`,
  `integrable_commutatorKernelDiff`, `abs_commutatorKernel_le`, `coeFn_berezinCommutator`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal
open Filter Function MeasureTheory Set

/-! ### 1. Commutator Kernel Definition and Shared Auxiliary Gaussian Helpers -/

public section

/-- The integral kernel
`C_{\alpha,\beta}(z, w) = \int_{\mathbb{C}} G_{\alpha,\beta}(z, u, w)\,dA(u)`
of the Berezin commutator `[\mathcal{B}_\alpha, \mathcal{B}_\beta]` (Section 5, lines 800–803). -/
def commutatorKernel (m α β : ℝ) (z w : ℂ) : ℝ :=
  ∫ u : ℂ, commutatorKernelDiff m α β z u w ∂volume

/-- Definitional unfolding of `commutatorKernel`. -/
theorem commutatorKernel_def (m α β : ℝ) (z w : ℂ) :
    commutatorKernel m α β z w = ∫ u : ℂ, commutatorKernelDiff m α β z u w ∂volume := by
  rw [commutatorKernel]

end

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (m : ℝ) : (x ^ (m / 2)) ^ 2 = x ^ m := by
  rw [← Real.rpow_natCast (x ^ (m / 2)) 2, ← Real.rpow_mul hx, Nat.cast_ofNat]; congr 1; ring

private lemma ofReal_toNNReal_eq (x : ℝ) :
    ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := by
  simp [ENNReal.ofReal]

private lemma inv_intrinsicScale_eq_comp (m α : ℝ) (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]; congr 2; ring

private lemma exists_bergmanDist_far_shell_lb {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ c₁ R_u : ℝ, 0 < c₁ ∧ 2 ≤ R_u ∧ ∀ z u : ℂ,
      2 * max 1 ‖z‖ < ‖u‖ → R_u < ‖u‖ → c₁ * ‖u‖ ^ (m / 2) ≤ bergmanDist m α z u := by
  have hm0 : 0 < m := by linarith
  obtain ⟨c₁_far, _, hc₁_far, _, hfar⟩ := bergmanDist_asymp_far_shell hm hα
  let R_u : ℝ := max 2 (((2 * m * Real.sqrt α) / c₁_far) ^ (2 / m))
  refine ⟨c₁_far / 2, R_u, by positivity, le_max_left 2 _, fun z u hnear hu_gt ↦ ?_⟩
  have hu1 : 1 ≤ ‖u‖ := by linarith [le_max_left 1 ‖z‖]
  by_cases hz1 : 1 ≤ ‖z‖
  · have hf := (hfar z u hz1 hu1 (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [le_max_right 1 ‖z‖])]
      linarith [le_max_right 1 ‖z‖])).1
    have := Real.rpow_nonneg (norm_nonneg z) (m / 2)
    have := Real.rpow_nonneg (norm_nonneg u) (m / 2)
    nlinarith
  · push Not at hz1
    have hu2 : 2 < ‖u‖ := by rwa [max_eq_left hz1.le, mul_one] at hnear
    have hf1 := (hfar 1 u (by simp) hu1 (by
      rw [norm_one, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)).1
    have hd_1z : bergmanDist m α 1 z ≤ m * Real.sqrt α := by
      have hl := bergmanDist_line_le hm hα le_rfl (by norm_num : ‖(1 : ℂ)‖ ≤ 1) hz1.le
      have hnorm : ‖z - 1‖ ≤ 2 := (norm_sub_le z 1).trans (by simp only [norm_one]; linarith)
      have hA : 0 < (m * Real.sqrt α) / 2 := by positivity
      rw [Real.one_rpow, mul_one] at hl; nlinarith [mul_le_mul_of_nonneg_left hnorm hA.le]
    have htri := bergmanDist_triangle hm0 hα 1 z u
    have hrp_pow : (((2 * m * Real.sqrt α) / c₁_far) ^ (2 / m)) ^ (m / 2) ≤ ‖u‖ ^ (m / 2) :=
      Real.rpow_le_rpow (by positivity) ((le_max_right 2 _).trans hu_gt.le) (by positivity)
    rw [← Real.rpow_mul (by positivity),
      show (2 / m) * (m / 2) = 1 by field_simp [hm0.ne'], Real.rpow_one,
      div_le_iff₀' hc₁_far] at hrp_pow
    rw [norm_one, Real.one_rpow] at hf1; nlinarith

private lemma integrable_exp_neg_mul_rpow {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ) :
    Integrable (fun w : ℂ ↦ Real.exp (-κ * ‖w‖ ^ m)) volume := by
  have _ : IsProbabilityMeasure (weightedFockMeasure m κ) :=
    isProbabilityMeasure_weightedFockMeasure hm hκ
  have hint : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (weightedFockMeasure m κ) := integrable_const 1
  rw [integrable_weightedFockMeasure_iff hm hκ] at hint
  have hkap : 0 < kappaFock m κ := kappaFock_pos hm hκ
  refine (hint.div_const (kappaFock m κ)).congr (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul, mul_one]; field_simp [hkap.ne']

public section

/-- Auxiliary Gaussian-Bergman comparison kernel
`L(z, w) = exp(-c * d_α(z, w)^2) / (τ_α(z) * τ_α(w))`. -/
def auxGaussianKernel (m α c : ℝ) (z w : ℂ) : ℝ :=
  Real.exp (-c * bergmanDist m α z w ^ 2) / (intrinsicScale m α z * intrinsicScale m α w)

/-- Definitional unfolding of `auxGaussianKernel`. -/
theorem auxGaussianKernel_def (m α c : ℝ) (z w : ℂ) :
    auxGaussianKernel m α c z w =
      Real.exp (-c * bergmanDist m α z w ^ 2) / (intrinsicScale m α z * intrinsicScale m α w) := by
  rw [auxGaussianKernel]

/-- Symmetry of `auxGaussianKernel` in `z` and `w`. -/
theorem auxGaussianKernel_symm (m α c : ℝ) (z w : ℂ) :
    auxGaussianKernel m α c z w = auxGaussianKernel m α c w z := by
  rw [auxGaussianKernel_def, auxGaussianKernel_def, bergmanDist_symm,
    mul_comm (intrinsicScale m α z)]

/-- Nonnegativity of `auxGaussianKernel` for `m > 0`, `α > 0`. -/
theorem auxGaussianKernel_nonneg {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (c : ℝ) (z w : ℂ) :
    0 ≤ auxGaussianKernel m α c z w := by
  rw [auxGaussianKernel_def]
  positivity [intrinsicScale_pos hm hα z, intrinsicScale_pos hm hα w]

/-- Joint continuity of `auxGaussianKernel` on `ℂ × ℂ` for `m > 2`, `α > 0`. -/
theorem continuous_auxGaussianKernel {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (c : ℝ) :
    Continuous (Function.uncurry (auxGaussianKernel m α c)) := by
  have hm0 : 0 < m := by linarith
  have heq : Function.uncurry (auxGaussianKernel m α c) = fun p : ℂ × ℂ ↦
      Real.exp (-c * bergmanDist m α p.1 p.2 ^ 2) /
        (intrinsicScale m α p.1 * intrinsicScale m α p.2) :=
    funext fun p ↦ auxGaussianKernel_def m α c p.1 p.2
  rw [heq]
  have hd := bergmanDist_continuous hm hα
  have hs : Continuous (intrinsicScale m α) :=
    continuous_const.mul ((continuous_const.max continuous_norm).rpow_const fun _ ↦
      Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')
  exact (Real.continuous_exp.comp (continuous_const.mul (hd.pow 2))).div
    ((hs.comp continuous_fst).mul (hs.comp continuous_snd)) fun p ↦
      (mul_pos (intrinsicScale_pos hm0 hα p.1) (intrinsicScale_pos hm0 hα p.2)).ne'

/-- Comparison of `τ_α(u)⁻¹` against `τ_α(z)⁻¹` up to an exponential factor in `d_α(z, u)^2`. -/
theorem inv_intrinsicScale_le_mul_exp {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    ∃ K > 0, ∀ z u : ℂ,
      (intrinsicScale m α u)⁻¹ ≤
        K * Real.exp (c * bergmanDist m α z u ^ 2) * (intrinsicScale m α z)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m / 2 - 1 := by linarith
  obtain ⟨c₁, R_u, hc₁, _, hfar_lb⟩ := exists_bergmanDist_far_shell_lb hm hα
  let A : ℝ := (m * Real.sqrt α) / 2; have hA : 0 < A := by positivity
  let κ : ℝ := c * c₁ ^ 2; have hκ : 0 < κ := by positivity
  let K : ℝ := max ((2 : ℝ) ^ (m / 2 - 1)) (max (R_u ^ (m / 2 - 1)) (1 / κ))
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z u ↦ ?_⟩
  have h1z : (1 : ℝ) ≤ (max 1 ‖z‖) ^ (m / 2 - 1) := Real.one_le_rpow (le_max_left 1 _) hm2.le
  have hexp1 : 1 ≤ Real.exp (c * bergmanDist m α z u ^ 2) := Real.one_le_exp (by positivity)
  rw [inv_intrinsicScale_eq_comp, inv_intrinsicScale_eq_comp]
  by_cases hnear : ‖u‖ ≤ 2 * max 1 ‖z‖
  · have hrp : (max 1 ‖u‖) ^ (m / 2 - 1) ≤ (2 : ℝ) ^ (m / 2 - 1) * (max 1 ‖z‖) ^ (m / 2 - 1) :=
      (Real.rpow_le_rpow (by positivity) (max_le (by linarith [le_max_left 1 ‖z‖]) hnear)
        hm2.le).trans_eq (Real.mul_rpow zero_le_two (by positivity))
    have hK2 : (2 : ℝ) ^ (m / 2 - 1) ≤ K := le_max_left _ _
    calc A * (max 1 ‖u‖) ^ (m / 2 - 1)
        ≤ (2 : ℝ) ^ (m / 2 - 1) * 1 * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
          nlinarith [mul_le_mul_of_nonneg_left hrp hA.le]
      _ ≤ K * Real.exp (c * bergmanDist m α z u ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
          gcongr
  · push Not at hnear
    have hu1 : 1 ≤ ‖u‖ := by linarith [le_max_left 1 ‖z‖]
    have hmax_u : max 1 ‖u‖ = ‖u‖ := max_eq_right hu1
    by_cases hu_small : ‖u‖ ≤ R_u
    · have hrp : (max 1 ‖u‖) ^ (m / 2 - 1) ≤ R_u ^ (m / 2 - 1) :=
        Real.rpow_le_rpow (by positivity) (by rw [hmax_u]; exact hu_small) hm2.le
      have hKR : R_u ^ (m / 2 - 1) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      calc A * (max 1 ‖u‖) ^ (m / 2 - 1) ≤ R_u ^ (m / 2 - 1) * 1 * (A * 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hrp hA.le]
        _ ≤ K * Real.exp (c * bergmanDist m α z u ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
            gcongr
    · push Not at hu_small
      have hdist_sq : (c₁ * ‖u‖ ^ (m / 2)) ^ 2 ≤ bergmanDist m α z u ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (bergmanDist_nonneg hm0 hα z u)]
          exact hfar_lb z u hnear hu_small)
      have hκ_le : κ * ‖u‖ ^ m ≤ c * bergmanDist m α z u ^ 2 := by
        dsimp only [κ]; rw [mul_pow, rpow_half_sq (norm_nonneg u)] at hdist_sq; nlinarith
      have hle2 : κ * ‖u‖ ^ m ≤ Real.exp (c * bergmanDist m α z u ^ 2) :=
        (by linarith [Real.add_one_le_exp (κ * ‖u‖ ^ m)] :
          κ * ‖u‖ ^ m ≤ Real.exp (κ * ‖u‖ ^ m)).trans (Real.exp_le_exp.mpr hκ_le)
      have hu_pow : ‖u‖ ^ (m / 2 - 1) ≤ (1 / κ) * Real.exp (c * bergmanDist m α z u ^ 2) := by
        have hle1 := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith : m / 2 - 1 ≤ m)
        calc ‖u‖ ^ (m / 2 - 1) = (1 / κ) * (κ * ‖u‖ ^ (m / 2 - 1)) := by field_simp [hκ.ne']
          _ ≤ (1 / κ) * (κ * ‖u‖ ^ m) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hκ.le) (by positivity)
          _ ≤ (1 / κ) * Real.exp (c * bergmanDist m α z u ^ 2) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
      have hKκ : 1 / κ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      rw [hmax_u]
      calc A * ‖u‖ ^ (m / 2 - 1) ≤ (1 / κ) * Real.exp (c * bergmanDist m α z u ^ 2) * (A * 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hu_pow hA.le]
        _ ≤ K * Real.exp (c * bergmanDist m α z u ^ 2) * (A * (max 1 ‖z‖) ^ (m / 2 - 1)) := by
            gcongr

/-- Integrability of `w ↦ auxGaussianKernel m α c z w` with respect to planar Lebesgue measure. -/
theorem integrable_auxGaussianKernel {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c)
    (z : ℂ) : Integrable (auxGaussianKernel m α c z) volume := by
  have hm0 : 0 < m := by linarith
  obtain ⟨c₁, R_u, hc₁, _, hfar_lb⟩ := exists_bergmanDist_far_shell_lb hm hα
  obtain ⟨K_sc, hK_sc, hscale⟩ := inv_intrinsicScale_le_mul_exp hm hα (by positivity : 0 < c / 2)
  let R_b : ℝ := max (2 * max 1 ‖z‖) R_u
  let B : Set ℂ := Metric.closedBall (0 : ℂ) R_b
  let κ : ℝ := (c / 2) * c₁ ^ 2; have hκ : 0 < κ := by dsimp only [κ]; positivity
  let M_b : ℝ := ((m * Real.sqrt α) / 2) * (intrinsicScale m α z)⁻¹ * (max 1 R_b) ^ (m / 2 - 1)
  have hcont : Continuous (auxGaussianKernel m α c z) := by
    have := continuous_auxGaussianKernel hm hα c; fun_prop
  have hB_fin : volume B ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  have hint_1 : Integrable (B.indicator fun _ : ℂ ↦ M_b) volume :=
    (integrableOn_const (C := M_b) (hs := hB_fin)).integrable_indicator measurableSet_closedBall
  have hint_2 : Integrable
      (fun w : ℂ ↦ (K_sc * ((intrinsicScale m α z)⁻¹) ^ 2) * Real.exp (-κ * ‖w‖ ^ m)) volume :=
    (integrable_exp_neg_mul_rpow hm0 hκ).const_mul _
  refine (hint_1.add hint_2).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (auxGaussianKernel_nonneg hm0 hα c z w), Pi.add_apply]
  by_cases hwB : w ∈ B
  · rw [Set.indicator_of_mem hwB]
    have hw_le : ‖w‖ ≤ R_b := by simpa [B] using hwB
    have hexp_le1 : Real.exp (-c * bergmanDist m α z w ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (bergmanDist m α z w)])
    have hinv_w : (intrinsicScale m α w)⁻¹ ≤
        ((m * Real.sqrt α) / 2) * (max 1 R_b) ^ (m / 2 - 1) := by
      rw [inv_intrinsicScale_eq_comp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (max_le (le_max_left 1 R_b) (hw_le.trans (le_max_right 1 R_b))) (by linarith))
        (by positivity)
    have hpos_z := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
    have hpos_w := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
    have h1 : auxGaussianKernel m α c z w ≤ M_b := by
      rw [auxGaussianKernel_def, div_eq_mul_inv, mul_inv]
      calc Real.exp (-c * bergmanDist m α z w ^ 2) *
              ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)
          ≤ 1 * ((intrinsicScale m α z)⁻¹ *
              (((m * Real.sqrt α) / 2) * (max 1 R_b) ^ (m / 2 - 1))) := by gcongr
        _ = M_b := by dsimp only [M_b]; ring
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · rw [Set.indicator_of_notMem hwB, zero_add]
    have hw_gt : R_b < ‖w‖ := by simpa [B] using hwB
    have hnear := lt_of_le_of_lt (le_max_left _ _) hw_gt
    have hRu := lt_of_le_of_lt (le_max_right _ _) hw_gt
    have hdist_sq : (c₁ * ‖w‖ ^ (m / 2)) ^ 2 ≤ bergmanDist m α z w ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (bergmanDist_nonneg hm0 hα z w)]
        exact hfar_lb z w hnear hRu)
    have hκ_le : κ * ‖w‖ ^ m ≤ (c / 2) * bergmanDist m α z w ^ 2 := by
      dsimp only [κ]; rw [mul_pow, rpow_half_sq (norm_nonneg w)] at hdist_sq
      exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hdist_sq (by positivity))
    have hexp_split : Real.exp (-c * bergmanDist m α z w ^ 2) =
        Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
          Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_cancel : Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
        Real.exp ((c / 2) * bergmanDist m α z w ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexp_w : Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) ≤
        Real.exp (-κ * ‖w‖ ^ m) := Real.exp_le_exp.mpr (by linarith)
    have hsc := hscale z w
    have hpos_z := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
    have hpos_w := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
    rw [auxGaussianKernel_def, div_eq_mul_inv, mul_inv, hexp_split]
    calc Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
            Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
            ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)
        ≤ Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
            Real.exp (-κ * ‖w‖ ^ m) *
            ((intrinsicScale m α z)⁻¹ *
              (K_sc * Real.exp ((c / 2) * bergmanDist m α z w ^ 2) *
                (intrinsicScale m α z)⁻¹)) := by gcongr
      _ = (K_sc * ((intrinsicScale m α z)⁻¹) ^ 2) *
            (Real.exp (-(c / 2) * bergmanDist m α z w ^ 2) *
              Real.exp ((c / 2) * bergmanDist m α z w ^ 2)) *
            Real.exp (-κ * ‖w‖ ^ m) := by rw [sq]; ring
      _ = (K_sc * ((intrinsicScale m α z)⁻¹) ^ 2) * Real.exp (-κ * ‖w‖ ^ m) := by
            rw [hexp_cancel, mul_one]

/-- Joint continuity of `(z, w, u) ↦ G_{α,β}(z, u, w)`. -/
theorem continuous_commutatorKernelDiff {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) :
    Continuous (fun p : (ℂ × ℂ) × ℂ ↦ commutatorKernelDiff m α β p.1.1 p.2 p.1.2) := by
  have heq : (fun p : (ℂ × ℂ) × ℂ ↦ commutatorKernelDiff m α β p.1.1 p.2 p.1.2) =
      fun p ↦ berezinKernel m α p.1.1 p.2 * berezinKernel m β p.2 p.1.2 -
        berezinKernel m β p.1.1 p.2 * berezinKernel m α p.2 p.1.2 :=
    funext fun p ↦ commutatorKernelDiff_def m α β p.1.1 p.2 p.1.2
  rw [heq]; have := berezinKernel_continuous hm hα; have := berezinKernel_continuous hm hβ; fun_prop

end

private lemma exists_commutatorKernelDiff_dom {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > 0, ∃ c > 0, ∀ z u w : ℂ,
      |commutatorKernelDiff m α β z u w| ≤
        C * auxGaussianKernel m α c z w * auxGaussianKernel m α c z u := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, c₀, hc₀, hdiff⟩ := abs_commutatorKernelDiff_le hm hα hβ
  obtain ⟨K, hK, hscale⟩ := inv_intrinsicScale_le_mul_exp hm hα (by positivity : 0 < c₀ / 4)
  refine ⟨C₀ * K, by positivity, c₀ / 4, by positivity, fun z u w ↦ ?_⟩
  have htri := bergmanDist_triangle hm0 hα z u w
  have hsq : bergmanDist m α z w ^ 2 ≤ 2 * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2) := by
    have h1 : bergmanDist m α z w ^ 2 ≤ (bergmanDist m α z u + bergmanDist m α u w) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (bergmanDist_nonneg hm0 hα z w),
          abs_of_nonneg (add_nonneg (bergmanDist_nonneg hm0 hα z u)
            (bergmanDist_nonneg hm0 hα u w))]
        exact htri)
    nlinarith [sq_nonneg (bergmanDist m α z u - bergmanDist m α u w)]
  have hexp_le : Real.exp (-c₀ * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) ≤
      Real.exp (-(c₀ / 4) * bergmanDist m α z w ^ 2) *
        Real.exp (-(c₀ / 2) * bergmanDist m α z u ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (bergmanDist m α u w)])
  have hexp_split : Real.exp (-(c₀ / 2) * bergmanDist m α z u ^ 2) *
      Real.exp ((c₀ / 4) * bergmanDist m α z u ^ 2) =
      Real.exp (-(c₀ / 4) * bergmanDist m α z u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hpos_z := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
  have hpos_w := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
  have hpos_u := inv_nonneg.mpr (intrinsicScale_pos hm0 hα u).le
  have hsc_u := hscale z u
  calc |commutatorKernelDiff m α β z u w|
      ≤ C₀ * (Real.exp (-c₀ * (bergmanDist m α z u ^ 2 + bergmanDist m α u w ^ 2)) *
          (((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹) *
            ((intrinsicScale m α u)⁻¹ * (intrinsicScale m α u)⁻¹))) := by
        refine (hdiff z u w).trans_eq ?_
        rw [div_eq_mul_inv, mul_inv, mul_inv, sq (intrinsicScale m α u), mul_inv]
    _ ≤ C₀ * ((Real.exp (-(c₀ / 4) * bergmanDist m α z w ^ 2) *
            Real.exp (-(c₀ / 2) * bergmanDist m α z u ^ 2)) *
          (((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹) *
            ((K * Real.exp ((c₀ / 4) * bergmanDist m α z u ^ 2) * (intrinsicScale m α z)⁻¹) *
              (intrinsicScale m α u)⁻¹))) := by gcongr
    _ = (C₀ * K) * auxGaussianKernel m α (c₀ / 4) z w * auxGaussianKernel m α (c₀ / 4) z u := by
        simp only [auxGaussianKernel_def, div_eq_mul_inv, mul_inv]
        calc C₀ * (Real.exp (-(c₀ / 4) * bergmanDist m α z w ^ 2) *
                Real.exp (-(c₀ / 2) * bergmanDist m α z u ^ 2) *
                ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹ *
                  (K * Real.exp ((c₀ / 4) * bergmanDist m α z u ^ 2) *
                    (intrinsicScale m α z)⁻¹ * (intrinsicScale m α u)⁻¹)))
            = C₀ * K * (Real.exp (-(c₀ / 4) * bergmanDist m α z w ^ 2) *
                ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) *
                ((Real.exp (-(c₀ / 2) * bergmanDist m α z u ^ 2) *
                  Real.exp ((c₀ / 4) * bergmanDist m α z u ^ 2)) *
                  ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α u)⁻¹)) := by ring
          _ = C₀ * K * (Real.exp (-(c₀ / 4) * bergmanDist m α z w ^ 2) *
                ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) *
                (Real.exp (-(c₀ / 4) * bergmanDist m α z u ^ 2) *
                  ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α u)⁻¹)) := by rw [hexp_split]

public section

/-- Integrability of `u ↦ G_{α,β}(z, u, w)` with respect to planar Lebesgue measure
for `2 < m` and `α, β > 0`. -/
theorem integrable_commutatorKernelDiff {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β)
    (z w : ℂ) : Integrable (fun u : ℂ ↦ commutatorKernelDiff m α β z u w) volume := by
  obtain ⟨C, _, c, hc, hdom⟩ := exists_commutatorKernelDiff_dom hm hα hβ
  have hcont : Continuous (fun u : ℂ ↦ commutatorKernelDiff m α β z u w) := by
    simp_rw [commutatorKernelDiff_def]
    have := berezinKernel_continuous (by linarith : 0 < m) hα
    have := berezinKernel_continuous (by linarith : 0 < m) hβ
    fun_prop
  refine ((integrable_auxGaussianKernel hm hα hc z).const_mul
    (C * auxGaussianKernel m α c z w)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs]; exact (hdom z u w).trans_eq (by ring)

/-- **Pointwise Gaussian bound on the commutator kernel (`\eqref{C_bound}`, lines 865–895)**:
for `2 < m` and `α, β > 0`, there exist `C > 0` and `c > 0` such that
`|C_{α,β}(z, w)| ≤ C exp(-c d_α(z, w)^2) / (τ_α(z) τ_α(w))` for all `z, w : ℂ`. -/
theorem abs_commutatorKernel_le {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∃ C > 0, ∃ c > 0, ∀ z w : ℂ,
      |commutatorKernel m α β z w| ≤
        C * (Real.exp (-c * bergmanDist m α z w ^ 2) /
          (intrinsicScale m α z * intrinsicScale m α w)) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, c, hc, hdom⟩ := exists_commutatorKernelDiff_dom hm hα hβ
  obtain ⟨C_sup, hC_sup, hsup⟩ := sup_integral_gaussian_bergman_lt_top hm hα hc
  refine ⟨C₀ * C_sup, by positivity, c, hc, fun z w ↦ ?_⟩
  rw [commutatorKernel_def]
  have hint := norm_integral_le_of_norm_le
    ((integrable_auxGaussianKernel hm hα hc z).const_mul (C₀ * auxGaussianKernel m α c z w))
    (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hdom z u w)
  rw [Real.norm_eq_abs, integral_const_mul] at hint
  have hnn : 0 ≤ C₀ * auxGaussianKernel m α c z w :=
    mul_nonneg hC₀.le (auxGaussianKernel_nonneg hm0 hα c z w)
  have hsup_z : ∫ u : ℂ, auxGaussianKernel m α c z u ∂volume ≤ C_sup := by
    simpa only [auxGaussianKernel_def] using hsup z
  calc |∫ u : ℂ, commutatorKernelDiff m α β z u w ∂volume|
      ≤ (C₀ * auxGaussianKernel m α c z w) * ∫ u : ℂ, auxGaussianKernel m α c z u ∂volume := hint
    _ ≤ (C₀ * auxGaussianKernel m α c z w) * C_sup := mul_le_mul_of_nonneg_left hsup_z hnn
    _ = (C₀ * C_sup) * auxGaussianKernel m α c z w := by ring

end

/-! ### 2. Integral Kernel Representation of the Commutator (`coeFn_berezinCommutator`) -/

private lemma berezinKernel_le_const_div_sq {m α : ℝ} (hm : 2 < m) (hα : 0 < α) :
    ∃ C > 0, ∀ z w : ℂ, berezinKernel m α z w ≤ C / (intrinsicScale m α z) ^ 2 := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_g, hC_g, c_g, hc_g, hgauss⟩ := berezinKernel_le_gaussian hm hα
  obtain ⟨K, hK, hscale⟩ := inv_intrinsicScale_le_mul_exp hm hα hc_g
  refine ⟨C_g * K, by positivity, fun z w ↦ ?_⟩
  have hsc := hscale z w
  have hexp_cancel : Real.exp (-c_g * bergmanDist m α z w ^ 2) *
      Real.exp (c_g * bergmanDist m α z w ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos_z := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
  calc berezinKernel m α z w
      ≤ C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) *
          ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by
        refine (hgauss z w).trans_eq ?_; rw [div_eq_mul_inv, mul_inv]
    _ ≤ C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) *
          ((intrinsicScale m α z)⁻¹ *
            (K * Real.exp (c_g * bergmanDist m α z w ^ 2) * (intrinsicScale m α z)⁻¹))) := by
        gcongr
    _ = (C_g * K) / (intrinsicScale m α z) ^ 2 := by
        have : C_g * (Real.exp (-c_g * bergmanDist m α z w ^ 2) * ((intrinsicScale m α z)⁻¹ *
            (K * Real.exp (c_g * bergmanDist m α z w ^ 2) * (intrinsicScale m α z)⁻¹))) =
            (C_g * K) * (Real.exp (-c_g * bergmanDist m α z w ^ 2) *
              Real.exp (c_g * bergmanDist m α z w ^ 2)) *
              ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α z)⁻¹) := by ring
        rw [this, hexp_cancel, mul_one, ← sq, inv_pow, div_eq_mul_inv]

private lemma berezinKernel_two_le {α : ℝ} (hα : 0 < α) (z w : ℂ) :
    berezinKernel 2 α z w ≤ α / Real.pi := by
  rw [berezinKernel_two hα]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - w‖]))

private lemma memLp_two_berezinKernel_right {m α : ℝ} (hm : 2 ≤ m) (hα : 0 < α) (z : ℂ) :
    MemLp (fun w : ℂ ↦ berezinKernel m α z w) 2 volume := by
  have hm0 : 0 < m := by linarith
  have hcont : Continuous (fun w : ℂ ↦ berezinKernel m α z w) := by
    have := berezinKernel_continuous hm0 hα; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hpt_bd : ∃ M_k : ℝ, ∀ w : ℂ, berezinKernel m α z w ≤ M_k := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · exact ⟨α / Real.pi, berezinKernel_two_le hα z⟩
    · obtain ⟨C, _, hbd⟩ := berezinKernel_le_const_div_sq hm2 hα
      exact ⟨C / (intrinsicScale m α z) ^ 2, hbd z⟩
  obtain ⟨M_k, hbd⟩ := hpt_bd
  refine ((integrable_berezinKernel_right hm0 hα z).const_mul M_k).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  have hnn := berezinKernel_nonneg hm0 hα z w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn, sq]
  exact mul_le_mul_of_nonneg_right (hbd w) hnn

private lemma berezinKernel_row_col_bound {m β : ℝ} (hm : 2 ≤ m) (hβ : 0 < β) :
    ∃ B : ℝ≥0,
      (∀ x : ℂ, ∫⁻ w : ℂ, ENNReal.ofReal (berezinKernel m β x w) ∂volume ≤ B) ∧
      (∀ y : ℂ, ∫⁻ u : ℂ, ENNReal.ofReal (berezinKernel m β u y) ∂volume ≤ B) := by
  have hm0 : 0 < m := by linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_berezinKernel_right hm0 hβ x)
        (ae_of_all _ fun w ↦ berezinKernel_nonneg hm0 hβ x w),
        integral_berezinKernel_right hm0 hβ x, ENNReal.ofReal_one, ENNReal.coe_one]
    · have hsymm : (∫⁻ u : ℂ, ENNReal.ofReal (berezinKernel 2 β u y) ∂volume) =
          ∫⁻ u : ℂ, ENNReal.ofReal (berezinKernel 2 β y u) ∂volume := by
        congr 1 with u; rw [berezinKernel_two hβ, berezinKernel_two hβ, norm_sub_rev]
      rw [hsymm, ← ofReal_integral_eq_lintegral_ofReal (integrable_berezinKernel_right hm0 hβ y)
        (ae_of_all _ fun u ↦ berezinKernel_nonneg hm0 hβ y u),
        integral_berezinKernel_right hm0 hβ y, ENNReal.ofReal_one, ENNReal.coe_one]
  · obtain ⟨C_g, hC_g, c_g, hc_g, hgauss⟩ := berezinKernel_le_gaussian hm2 hβ
    obtain ⟨C_sup, _, hsup⟩ := sup_integral_gaussian_bergman_lt_top hm2 hβ hc_g
    let B : ℝ≥0 := Real.toNNReal (C_g * C_sup)
    have h1_aux : ∀ x : ℂ,
        ∫⁻ w : ℂ, ENNReal.ofReal (C_g * auxGaussianKernel m β c_g x w) ∂volume ≤ B := fun x ↦ by
      rw [ofReal_toNNReal_eq, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_auxGaussianKernel hm2 hβ hc_g x).const_mul C_g)
        (ae_of_all _ fun w ↦ mul_nonneg hC_g.le (auxGaussianKernel_nonneg hm0 hβ c_g x w)),
        integral_const_mul]
      have hsup_x : ∫ w : ℂ, auxGaussianKernel m β c_g x w ∂volume ≤ C_sup := by
        simpa only [auxGaussianKernel_def] using hsup x
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsup_x hC_g.le)
    refine ⟨B, fun x ↦ (lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hgauss x w)).trans
        (h1_aux x),
      fun y ↦ (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
        ((hgauss u y).trans_eq (by rw [auxGaussianKernel_symm]; rfl))).trans (h1_aux y)⟩

private lemma integrable_iterated_berezin_prod {m α β : ℝ} (hm : 2 ≤ m) (hα : 0 < α) (hβ : 0 < β)
    (z : ℂ) (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    Integrable (Function.uncurry fun u w : ℂ ↦
      (berezinKernel m α z u * berezinKernel m β u w : ℂ) * f w) (volume.prod volume) := by
  have hm0 : 0 < m := by linarith
  have hBα_cont := berezinKernel_continuous hm0 hα
  have hBβ_cont := berezinKernel_continuous hm0 hβ
  have haes : AEStronglyMeasurable (Function.uncurry fun u w : ℂ ↦
      (berezinKernel m α z u * berezinKernel m β u w : ℂ) * f w) (volume.prod volume) := by
    have hker : Continuous (fun p : ℂ × ℂ ↦
        (berezinKernel m α z p.1 : ℂ) * (berezinKernel m β p.1 p.2 : ℂ)) := by fun_prop
    exact (hker.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).congr
      (ae_of_all _ fun p ↦ by simp [Function.uncurry])
  rw [integrable_prod_iff haes]
  refine ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
  · have hmem_β : MemLp (fun w : ℂ ↦ (berezinKernel m β u w : ℂ)) 2 volume :=
      (memLp_two_berezinKernel_right hm hβ u).mono'
        (by have : Continuous (fun w : ℂ ↦ (berezinKernel m β u w : ℂ)) := by fun_prop
            exact this.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          simp [Real.norm_of_nonneg (berezinKernel_nonneg hm0 hβ u w)])
    exact ((hmem_β.integrable_mul (Lp.memLp f)).const_mul (berezinKernel m α z u : ℂ)).congr
      (ae_of_all _ fun w ↦ by dsimp only [Function.uncurry, Pi.mul_apply]; ring)
  · obtain ⟨B, hrow, hcol⟩ := berezinKernel_row_col_bound hm hβ
    let Kβ : ℂ → ℂ → ℝ →L[ℝ] ℝ := fun u w ↦ (berezinKernel m β u w) • ContinuousLinearMap.id ℝ ℝ
    have hKβ_meas : AEStronglyMeasurable (Function.uncurry Kβ) (volume.prod volume) :=
      (hBβ_cont.smul continuous_const).aestronglyMeasurable
    have hnorm_K : ∀ a b : ℂ, ‖Kβ a b‖ₑ = ENNReal.ofReal (berezinKernel m β a b) := fun a b ↦ by
      rw [eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id, mul_one,
        Real.nnNorm_of_nonneg (berezinKernel_nonneg hm0 hβ a b),
        ENNReal.ofReal_eq_coe_nnreal (berezinKernel_nonneg hm0 hβ a b)]
    have hmem_K := TauCeti.memLp_integral_apply (K := Kβ) (u := fun w : ℂ ↦ ‖f w‖) hKβ_meas
      (Lp.memLp f).norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (ae_of_all _ fun x ↦ by simp_rw [hnorm_K]; exact hrow x)
      (ae_of_all _ fun y ↦ by simp_rw [hnorm_K]; exact hcol y)
    have hmem_g : MemLp (fun u : ℂ ↦ ∫ w : ℂ, berezinKernel m β u w * ‖f w‖ ∂volume) 2 volume :=
      hmem_K.ae_eq (ae_of_all _ fun u ↦ by simp [Kβ, smul_apply, smul_eq_mul])
    refine ((memLp_two_berezinKernel_right hm hα z).integrable_mul hmem_g).congr
      (ae_of_all _ fun u ↦ ?_)
    have heq : (fun w : ℂ ↦ ‖(berezinKernel m α z u * berezinKernel m β u w : ℂ) * f w‖) =
        fun w : ℂ ↦ berezinKernel m α z u * (berezinKernel m β u w * ‖f w‖) := by
      ext w; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (berezinKernel_nonneg hm0 hα z u),
        Real.norm_of_nonneg (berezinKernel_nonneg hm0 hβ u w), mul_assoc]
    simp only [Pi.mul_apply, Function.uncurry_apply_pair]
    rw [heq, integral_const_mul]

public section

/-- Almost-everywhere iterated-integral evaluation for the composition of two bounded Berezin
transforms on `L²(ℂ, dA)`. -/
theorem berezinTransform_comp_coeFn {m γ₁ γ₂ : ℝ} (hm : 2 ≤ m) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    (berezinTransformCLM m γ₁ hm hγ₁) ((berezinTransformCLM m γ₂ hm hγ₂) f) =ᵐ[volume]
      fun z ↦ ∫ w : ℂ,
        (∫ u : ℂ, berezinKernel m γ₁ z u * berezinKernel m γ₂ u w ∂volume : ℂ) *
          f w ∂volume := by
  filter_upwards [coeFn_berezinTransformCLM m γ₁ hm hγ₁
    (berezinTransformCLM m γ₂ hm hγ₂ f)] with z hz
  rw [hz, berezinTransform_def]
  have hae_u : (fun u : ℂ ↦
        (berezinKernel m γ₁ z u : ℂ) * (berezinTransformCLM m γ₂ hm hγ₂ f) u) =ᵐ[volume]
      fun u : ℂ ↦
        ∫ w : ℂ, (berezinKernel m γ₁ z u * berezinKernel m γ₂ u w : ℂ) * f w ∂volume := by
    filter_upwards [coeFn_berezinTransformCLM m γ₂ hm hγ₂ f] with u hu
    rw [hu, berezinTransform_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); push_cast; ring
  rw [integral_congr_ae hae_u,
    integral_integral_swap (integrable_iterated_berezin_prod hm hγ₁ hγ₂ z f)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp_rw [← Complex.ofReal_mul]; rw [integral_mul_const]

/-- Almost-everywhere integral kernel representation of `berezinCommutator`:
`([ℬ_α, ℬ_β] f)(z) = ∫_ℂ C_{α,β}(z, w) f(w) dA(w)` for a.e. `z : ℂ`. -/
theorem coeFn_berezinCommutator {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β)
    (f : MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)) :
    berezinCommutator m α β hm.le hα hβ f =ᵐ[volume]
      fun z ↦ ∫ w : ℂ, (commutatorKernel m α β z w : ℂ) * f w ∂volume := by
  have hm0 : 0 < m := by linarith
  filter_upwards [Lp.coeFn_sub
      ((berezinTransformCLM m α hm.le hα) (berezinTransformCLM m β hm.le hβ f))
      ((berezinTransformCLM m β hm.le hβ) (berezinTransformCLM m α hm.le hα f)),
    berezinTransform_comp_coeFn hm.le hα hβ f,
    berezinTransform_comp_coeFn hm.le hβ hα f] with z hsub hαβ hβα
  rw [berezinCommutator_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hsub, Pi.sub_apply, hαβ, hβα]
  have hint_fn : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      Integrable (fun w : ℂ ↦
        (∫ u : ℂ, berezinKernel m γ₁ z u * berezinKernel m γ₂ u w ∂volume : ℂ) *
          f w) volume := by
    intro γ₁ γ₂ hγ₁ hγ₂
    refine (integrable_iterated_berezin_prod hm.le hγ₁ hγ₂ z f).swap.integral_prod_left.congr
      (ae_of_all _ fun w ↦ ?_)
    dsimp only [Function.uncurry, Function.swap, Function.comp_apply, Prod.swap]
    simp_rw [← Complex.ofReal_mul]; rw [integral_mul_const]
  rw [← integral_sub (hint_fn α β hα hβ) (hint_fn β α hβ hα)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hprod_int : ∀ (γ₁ γ₂ : ℝ) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂),
      Integrable (fun u : ℂ ↦ berezinKernel m γ₁ z u * berezinKernel m γ₂ u w) volume := by
    intro γ₁ γ₂ hγ₁ hγ₂
    obtain ⟨C₁, _, hbd₁⟩ := berezinKernel_le_const_div_sq hm hγ₁
    obtain ⟨C_g, hC_g, c_g, hc_g, hgauss⟩ := berezinKernel_le_gaussian hm hγ₂
    have hcont : Continuous (fun u : ℂ ↦ berezinKernel m γ₁ z u * berezinKernel m γ₂ u w) := by
      have := berezinKernel_continuous hm0 hγ₁; have := berezinKernel_continuous hm0 hγ₂; fun_prop
    refine ((integrable_auxGaussianKernel hm hγ₂ hc_g w).const_mul
      ((C₁ / (intrinsicScale m γ₁ z) ^ 2) * C_g)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (berezinKernel_nonneg hm0 hγ₁ z u)
      (berezinKernel_nonneg hm0 hγ₂ u w))]
    calc berezinKernel m γ₁ z u * berezinKernel m γ₂ u w
        ≤ (C₁ / (intrinsicScale m γ₁ z) ^ 2) * (C_g * auxGaussianKernel m γ₂ c_g u w) :=
          mul_le_mul (hbd₁ z u) (hgauss u w) (berezinKernel_nonneg hm0 hγ₂ u w)
            (by positivity [intrinsicScale_pos hm0 hγ₁ z])
      _ = ((C₁ / (intrinsicScale m γ₁ z) ^ 2) * C_g) * auxGaussianKernel m γ₂ c_g w u := by
          rw [auxGaussianKernel_symm]; ring
  dsimp only
  have heq_sub : ((∫ u : ℂ, (berezinKernel m α z u : ℂ) * (berezinKernel m β u w : ℂ) ∂volume) *
        f w -
      (∫ u : ℂ, (berezinKernel m β z u : ℂ) * (berezinKernel m α u w : ℂ) ∂volume) * f w) =
      (commutatorKernel m α β z w : ℂ) * f w := by
    have hof : ∀ (γ₁ γ₂ : ℝ),
        (∫ u : ℂ, (berezinKernel m γ₁ z u : ℂ) * (berezinKernel m γ₂ u w : ℂ) ∂volume) =
          ((∫ u : ℂ, berezinKernel m γ₁ z u * berezinKernel m γ₂ u w ∂volume : ℝ) : ℂ) := by
      intro γ₁ γ₂
      rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
      congr 1; ext u; rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]
    rw [hof α β, hof β α, ← sub_mul, ← Complex.ofReal_sub,
      ← integral_sub (hprod_int α β hα hβ) (hprod_int β α hβ hα), commutatorKernel_def]
    simp_rw [commutatorKernelDiff_def]
  exact heq_sub

end

end

end Papers.arxiv_2610_33937
