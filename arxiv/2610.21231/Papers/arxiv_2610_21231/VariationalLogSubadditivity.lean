module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_21231.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variational Log-Subadditivity from Second-Order Differential Classes

Formalization of the second-order differential characterizations for quadratic $f$-divergence
bounds and variational $(\pm \log(1 \pm \gamma x), f)$-divergence subadditivity in
*On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`), proving Theorems 3–4
of `[abin2026class:isit]` and Lemmas `\label{lem:POI9}` and `\label{lem:POI99}` directly under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.fDiv_prod_le_quad_add_one`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_logAddOne_of_TClass`:
  for `x ^ 2 * f''(x) ∈ TClassGamma 1`, $D_f(q_Y q_Z \Vert r_Y r_Z) \le a + b + ab$ and
  divergence-subadditivity of $(\log(1 + x), f)$.
* `Papers.arxiv_2610_21231.fDiv_prod_le_quad_sub_one`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_negLogSubOne_of_TClassNeg`:
  for `x ^ 2 * f''(x) ∈ TClassGammaNeg 1`, $D_f(q_Y q_Z \Vert r_Y r_Z) \le a + b - ab$ and
  divergence-subadditivity of $(-\log(1 - x), f)$ when `fDivMax f ≤ 1`.
* `Papers.arxiv_2610_21231.fDiv_prod_le_quad_add`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_logMul_of_TClass`:
  `\label{lem:POI9}` for `TClassGamma γ` (`γ > 0`).
* `Papers.arxiv_2610_21231.fDiv_prod_le_quad_sub`,
  `Papers.arxiv_2610_21231.isDivergenceSubadditive_negLogMul_of_TClassNeg`:
  `\label{lem:POI99}` for `TClassGammaNeg γ` (`γ > 0`).

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  Theorems 3–4 of `[abin2026class:isit]` and Lemmas `\label{lem:POI9}`, `\label{lem:POI99}`.

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

section CalculusHelpers

private lemma convexOn_Icc_nonneg_at_one {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ) (h0 : φ 0 = 0) (h'0 : HasDerivAt φ 0 0) :
    0 ≤ φ 1 := by
  refine le_of_tendsto h'0.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hle := hcvx.2 (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, sub_zero] at hle ⊢
  rw [inv_mul_le_iff₀ ht.1]
  linarith

private lemma contDiffOn_Ioi_hasDerivAt {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt φ (deriv φ x) x :=
  ((hφ.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt

private lemma contDiffOn_Ioi_hasDerivAt_deriv {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
  (((hφ.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
    (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt

private lemma contDiffOn_Ioi_continuousAt {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ContinuousAt φ x :=
  hφ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)

private lemma interp_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht0 hb)

private lemma hasDerivAt_interp_div (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((1 - s) * a + s * b) / c) ((b - a) / c) t := by
  have h1 := ((hasDerivAt_id t).const_sub 1 |>.mul_const a).add ((hasDerivAt_id t).mul_const b)
  exact (h1.div_const c).congr_deriv (by ring)

private lemma stepA_sum_ineq {β : Type*} [Fintype β] {f g : ℝ → ℝ} (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (hg_eq : ∀ x > 0, g x = x ^ 2 * deriv (deriv f) x)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0)) {σ : ℝ}
    (hσ : ∀ x > 0, ∀ α > 0, x ^ 2 * deriv (deriv g) x - σ * g α * g (x / α) ≤ 0)
    {r q : β → ℝ} (hr_pos : ∀ z, 0 < r z) (hq_pos : ∀ z, 0 < q z)
    (hr_sum : ∑ z, r z = 1) (hq_sum : ∑ z, q z = 1) {x : ℝ} (hx : 0 < x) :
    ∑ z, r z * g (x * (q z / r z)) ≤ (1 + σ * ∑ z, r z * f (q z / r z)) * g x := by
  let qt : ℝ → β → ℝ := fun t z ↦ (1 - t) * r z + t * q z
  let α : ℝ → β → ℝ := fun t z ↦ qt t z / r z
  let L : ℝ → ℝ := fun t ↦
    (1 + σ * ∑ z, r z * f (α t z)) * g x - ∑ z, r z * g (x * α t z)
  let L' : ℝ → ℝ := fun t ↦
    (σ * ∑ z, (q z - r z) * deriv f (α t z)) * g x -
      ∑ z, (q z - r z) * x * deriv g (x * α t z)
  let L'' : ℝ → ℝ := fun t ↦
    ∑ z, r z * ((q z - r z) / qt t z) ^ 2 *
      (σ * g (α t z) * g x - (x * α t z) ^ 2 * deriv (deriv g) (x * α t z))
  have hqt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, 0 < qt t z :=
    fun t ht z ↦ interp_pos (hr_pos z) (hq_pos z) ht
  have hα_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, 0 < α t z :=
    fun t ht z ↦ div_pos (hqt_pos t ht z) (hr_pos z)
  have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt L (L' t) t := by
    intro t ht
    have hsum1 : HasDerivAt (fun s ↦ ∑ z, r z * f (α s z))
        (∑ z, (q z - r z) * deriv f (α t z)) t := by
      refine HasDerivAt.fun_sum fun z _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt hf_c2 (hα_pos t ht z)).comp t
        (hasDerivAt_interp_div (r z) (q z) (r z) t)
      exact (hd.const_mul (r z)).congr_deriv (by field_simp [(hr_pos z).ne'])
    have hsum2 : HasDerivAt (fun s ↦ ∑ z, r z * g (x * α s z))
        (∑ z, (q z - r z) * x * deriv g (x * α t z)) t := by
      refine HasDerivAt.fun_sum fun z _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt hg_c2 (mul_pos hx (hα_pos t ht z))).comp t
        ((hasDerivAt_interp_div (r z) (q z) (r z) t).const_mul x)
      exact (hd.const_mul (r z)).congr_deriv (by field_simp [(hr_pos z).ne'])
    exact (((hsum1.const_mul σ).const_add 1).mul_const (g x)).sub hsum2
  have hL'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt L' (L'' t) t := by
    intro t ht
    have hsum1 : HasDerivAt (fun s ↦ ∑ z, (q z - r z) * deriv f (α s z))
        (∑ z, r z * ((q z - r z) / qt t z) ^ 2 * g (α t z)) t := by
      refine HasDerivAt.fun_sum fun z _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt_deriv hf_c2 (hα_pos t ht z)).comp t
        (hasDerivAt_interp_div (r z) (q z) (r z) t)
      refine (hd.const_mul (q z - r z)).congr_deriv ?_
      have hgα := hg_eq (α t z) (hα_pos t ht z)
      dsimp only [α] at hgα ⊢
      rw [hgα]
      field_simp [(hr_pos z).ne', (hqt_pos t ht z).ne']
    have hsum2 : HasDerivAt (fun s ↦ ∑ z, (q z - r z) * x * deriv g (x * α s z))
        (∑ z, r z * ((q z - r z) / qt t z) ^ 2 *
          ((x * α t z) ^ 2 * deriv (deriv g) (x * α t z))) t := by
      refine HasDerivAt.fun_sum fun z _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt_deriv hg_c2 (mul_pos hx (hα_pos t ht z))).comp t
        ((hasDerivAt_interp_div (r z) (q z) (r z) t).const_mul x)
      refine (hd.const_mul ((q z - r z) * x)).congr_deriv ?_
      dsimp only [α]
      field_simp [(hr_pos z).ne', (hqt_pos t ht z).ne']
    refine (((hsum1.const_mul σ).mul_const (g x)).sub hsum2).congr_deriv ?_
    simp only [L'', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    ring
  have hL''_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ L'' t := by
    intro t ht
    refine Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg (hr_pos z).le (sq_nonneg _)) ?_
    have hαt := hα_pos t ht z
    have hbd := hσ (x * α t z) (mul_pos hx hαt) (α t z) hαt
    rw [mul_div_cancel_right₀ _ hαt.ne'] at hbd
    linarith
  have hL_cvx : ConvexOn ℝ (Set.Icc 0 1) L :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hL_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hL'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hL''_nn t (interior_subset ht))
  have hα0 : ∀ z, α 0 z = 1 := fun z ↦ by simp [α, qt, div_self (hr_pos z).ne']
  have hL0 : L 0 = 0 := by simp [L, hα0, hf1, ← Finset.sum_mul, hr_sum]
  have hL'0 : L' 0 = 0 := by
    have hdiff_sum : ∑ z, (q z - r z) = 0 := by
      rw [Finset.sum_sub_distrib, hq_sum, hr_sum, sub_self]
    simp only [L', hα0, mul_one, ← Finset.sum_mul, hdiff_sum, zero_mul, mul_zero, sub_self]
  have hL1 := convexOn_Icc_nonneg_at_one hL_cvx hL0
    ((hL_deriv 0 (by simp : (0 : ℝ) ∈ Set.Icc 0 1)).congr_deriv hL'0)
  have hα1 : ∀ z, α 1 z = q z / r z := fun z ↦ by simp [α, qt]
  simp only [L, hα1, sub_nonneg] at hL1
  exact hL1

private lemma stepB_sum_ineq {α β : Type*} [Fintype α] [Fintype β] {f g : ℝ → ℝ}
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg_eq : ∀ x > 0, g x = x ^ 2 * deriv (deriv f) x)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0)) {σ : ℝ}
    (hσ : ∀ x > 0, ∀ t > 0, x ^ 2 * deriv (deriv g) x - σ * g t * g (x / t) ≤ 0)
    {rY qY : α → ℝ} (hrY_pos : ∀ y, 0 < rY y) (hqY_pos : ∀ y, 0 < qY y)
    (hrY_sum : ∑ y, rY y = 1) (hqY_sum : ∑ y, qY y = 1)
    {rZ qZ : β → ℝ} (hrZ_pos : ∀ z, 0 < rZ z) (hqZ_pos : ∀ z, 0 < qZ z)
    (hrZ_sum : ∑ z, rZ z = 1) (hqZ_sum : ∑ z, qZ z = 1) :
    ∑ y, ∑ z, rY y * rZ z * f ((qY y * qZ z) / (rY y * rZ z)) ≤
      (∑ y, rY y * f (qY y / rY y)) + (∑ z, rZ z * f (qZ z / rZ z)) +
        σ * (∑ y, rY y * f (qY y / rY y)) * (∑ z, rZ z * f (qZ z / rZ z)) := by
  let b : ℝ := ∑ z, rZ z * f (qZ z / rZ z)
  let uZ : β → ℝ := fun z ↦ qZ z / rZ z
  let qtY : ℝ → α → ℝ := fun s y ↦ (1 - s) * rY y + s * qY y
  let xY : ℝ → α → ℝ := fun s y ↦ qtY s y / rY y
  let Ψ : ℝ → ℝ := fun s ↦
    (1 + σ * b) * (∑ y, rY y * f (xY s y)) + b -
      ∑ y, ∑ z, rY y * rZ z * f (xY s y * uZ z)
  let Ψ' : ℝ → ℝ := fun s ↦
    (1 + σ * b) * (∑ y, (qY y - rY y) * deriv f (xY s y)) -
      ∑ y, ∑ z, (qY y - rY y) * qZ z * deriv f (xY s y * uZ z)
  let Ψ'' : ℝ → ℝ := fun s ↦
    ∑ y, rY y * ((qY y - rY y) / qtY s y) ^ 2 *
      ((1 + σ * b) * g (xY s y) - ∑ z, rZ z * g (xY s y * uZ z))
  have hqt_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < qtY s y :=
    fun s hs y ↦ interp_pos (hrY_pos y) (hqY_pos y) hs
  have hx_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < xY s y :=
    fun s hs y ↦ div_pos (hqt_pos s hs y) (hrY_pos y)
  have hu_pos : ∀ z, 0 < uZ z := fun z ↦ div_pos (hqZ_pos z) (hrZ_pos z)
  have hΨ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ψ (Ψ' s) s := by
    intro s hs
    have hsum1 : HasDerivAt (fun t ↦ ∑ y, rY y * f (xY t y))
        (∑ y, (qY y - rY y) * deriv f (xY s y)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt hf_c2 (hx_pos s hs y)).comp s
        (hasDerivAt_interp_div (rY y) (qY y) (rY y) s)
      exact (hd.const_mul (rY y)).congr_deriv (by field_simp [(hrY_pos y).ne'])
    have hsum2 : HasDerivAt (fun t ↦ ∑ y, ∑ z, rY y * rZ z * f (xY t y * uZ z))
        (∑ y, ∑ z, (qY y - rY y) * qZ z * deriv f (xY s y * uZ z)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ HasDerivAt.fun_sum fun z _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt hf_c2
        (mul_pos (hx_pos s hs y) (hu_pos z))).comp s
        ((hasDerivAt_interp_div (rY y) (qY y) (rY y) s).mul_const (uZ z))
      refine (hd.const_mul (rY y * rZ z)).congr_deriv ?_
      dsimp only [uZ]
      field_simp [(hrY_pos y).ne', (hrZ_pos z).ne']
    exact ((hsum1.const_mul (1 + σ * b)).add_const b).sub hsum2
  have hΨ'_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ψ' (Ψ'' s) s := by
    intro s hs
    have hsum1 : HasDerivAt (fun t ↦ ∑ y, (qY y - rY y) * deriv f (xY t y))
        (∑ y, rY y * ((qY y - rY y) / qtY s y) ^ 2 * g (xY s y)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      have hd := (contDiffOn_Ioi_hasDerivAt_deriv hf_c2 (hx_pos s hs y)).comp s
        (hasDerivAt_interp_div (rY y) (qY y) (rY y) s)
      refine (hd.const_mul (qY y - rY y)).congr_deriv ?_
      have hgx := hg_eq (xY s y) (hx_pos s hs y)
      dsimp only [xY] at hgx ⊢
      rw [hgx]
      field_simp [(hrY_pos y).ne', (hqt_pos s hs y).ne']
    have hsum2 : HasDerivAt (fun t ↦ ∑ y, ∑ z, (qY y - rY y) * qZ z * deriv f (xY t y * uZ z))
        (∑ y, rY y * ((qY y - rY y) / qtY s y) ^ 2 * ∑ z, rZ z * g (xY s y * uZ z)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      have hinner : HasDerivAt (fun t ↦ ∑ z, (qY y - rY y) * qZ z * deriv f (xY t y * uZ z))
          (∑ z, rY y * ((qY y - rY y) / qtY s y) ^ 2 * (rZ z * g (xY s y * uZ z))) s := by
        refine HasDerivAt.fun_sum fun z _ ↦ ?_
        have hd := (contDiffOn_Ioi_hasDerivAt_deriv hf_c2
          (mul_pos (hx_pos s hs y) (hu_pos z))).comp s
          ((hasDerivAt_interp_div (rY y) (qY y) (rY y) s).mul_const (uZ z))
        refine (hd.const_mul ((qY y - rY y) * qZ z)).congr_deriv ?_
        have hgx := hg_eq (xY s y * uZ z) (mul_pos (hx_pos s hs y) (hu_pos z))
        dsimp only [xY, uZ] at hgx ⊢
        rw [hgx]
        field_simp [(hrY_pos y).ne', (hqt_pos s hs y).ne', (hrZ_pos z).ne']
      exact hinner.congr_deriv (Finset.mul_sum _ _ _).symm
    refine ((hsum1.const_mul (1 + σ * b)).sub hsum2).congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hΨ''_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Ψ'' s := fun s hs ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (hrY_pos y).le (sq_nonneg _))
      (sub_nonneg.mpr (stepA_sum_ineq hf1 hf_c2 hg_eq hg_c2 hσ hrZ_pos hqZ_pos hrZ_sum hqZ_sum
        (hx_pos s hs y)))
  have hΨ_cvx : ConvexOn ℝ (Set.Icc 0 1) Ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hΨ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΨ_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ (hΨ'_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hΨ''_nn s (interior_subset hs))
  have hx0 : ∀ y, xY 0 y = 1 := fun y ↦ by simp [xY, qtY, div_self (hrY_pos y).ne']
  have hΨ0 : Ψ 0 = 0 := by
    simp only [Ψ, hx0, hf1, mul_zero, Finset.sum_const_zero, one_mul, b, uZ]
    have hfact : (∑ y, ∑ z, rY y * rZ z * f (qZ z / rZ z)) =
        (∑ y, rY y) * ∑ z, rZ z * f (qZ z / rZ z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ mul_assoc _ _ _
    rw [hfact, hrY_sum, one_mul]
    ring
  have hΨ'0 : Ψ' 0 = 0 := by
    have hdiff_sum : ∑ y, (qY y - rY y) = 0 := by
      rw [Finset.sum_sub_distrib, hqY_sum, hrY_sum, sub_self]
    have h1 : ∑ y, (qY y - rY y) * deriv f (xY 0 y) = 0 := by
      simp [hx0, ← Finset.sum_mul, hdiff_sum]
    have h2 : ∑ y, ∑ z, (qY y - rY y) * qZ z * deriv f (xY 0 y * uZ z) = 0 := by
      have hfact : (∑ y, ∑ z, (qY y - rY y) * qZ z * deriv f (xY 0 y * uZ z)) =
          (∑ y, (qY y - rY y)) * ∑ z, qZ z * deriv f (1 * uZ z) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by rw [hx0]; ring
      rw [hfact, hdiff_sum, zero_mul]
    simp [Ψ', h1, h2]
  have hΨ1 := convexOn_Icc_nonneg_at_one hΨ_cvx hΨ0
    ((hΨ_deriv 0 (by simp : (0 : ℝ) ∈ Set.Icc 0 1)).congr_deriv hΨ'0)
  have hx1 : ∀ y, xY 1 y = qY y / rY y := fun y ↦ by simp [xY, qtY]
  have hprod : ∀ y z, xY 1 y * uZ z = (qY y * qZ z) / (rY y * rZ z) := fun y z ↦ by
    rw [hx1 y]; dsimp only [uZ]; ring
  simp only [Ψ, sub_nonneg] at hΨ1
  simp_rw [hprod, hx1] at hΨ1
  linarith

private lemma tendsto_f_interp_div {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {f₀ : ℝ} (ht0 : Tendsto f (𝓝[>] 0) (𝓝 f₀)) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ f (((1 - ε) * p + ε * r) / r)) (𝓝[>] 0)
      (𝓝 (if p = 0 then f₀ else f (p / r))) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [mul_zero, zero_add, mul_div_cancel_right₀ _ hr.ne', ↓reduceIte]
    exact ht0
  · simp only [hp0, ↓reduceIte]
    have hpr : 0 < p / r := div_pos (lt_of_le_of_ne hp (Ne.symm hp0)) hr
    have hc : Continuous (fun ε : ℝ ↦ ((1 - ε) * p + ε * r) / r) := by fun_prop
    have hlim' := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rw [show ((1 - (0 : ℝ)) * p + 0 * r) / r = p / r by ring] at hlim'
    exact (contDiffOn_Ioi_continuousAt hf_c2 hpr).tendsto.comp
      (hlim'.mono_left nhdsWithin_le_nhds)

private lemma tendsto_f_interp_prod_div {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {f₀ : ℝ} (ht0 : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    {p₁ r₁ p₂ r₂ : ℝ} (hp₁ : 0 ≤ p₁) (hr₁ : 0 < r₁) (hp₂ : 0 ≤ p₂) (hr₂ : 0 < r₂) :
    Tendsto (fun ε : ℝ ↦
        f ((((1 - ε) * p₁ + ε * r₁) * ((1 - ε) * p₂ + ε * r₂)) / (r₁ * r₂)))
      (𝓝[>] 0) (𝓝 (if p₁ * p₂ = 0 then f₀ else f ((p₁ * p₂) / (r₁ * r₂)))) := by
  have hc : Continuous (fun ε : ℝ ↦
      (((1 - ε) * p₁ + ε * r₁) * ((1 - ε) * p₂ + ε * r₂)) / (r₁ * r₂)) := by fun_prop
  have hlim0 : Tendsto (fun ε : ℝ ↦
      (((1 - ε) * p₁ + ε * r₁) * ((1 - ε) * p₂ + ε * r₂)) / (r₁ * r₂)) (𝓝 0)
      (𝓝 ((p₁ * p₂) / (r₁ * r₂))) := by
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto
    rwa [show (((1 - (0 : ℝ)) * p₁ + 0 * r₁) * ((1 - 0) * p₂ + 0 * r₂)) / (r₁ * r₂) =
        (p₁ * p₂) / (r₁ * r₂) by ring] at h
  by_cases hprod : p₁ * p₂ = 0
  · simp only [hprod, ↓reduceIte]
    refine ht0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hprod] using hlim0.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hpos₁ : 0 < (1 - ε) * p₁ + ε * r₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2.le) hp₁) (mul_pos hε.1 hr₁)
    have hpos₂ : 0 < (1 - ε) * p₂ + ε * r₂ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε.2.le) hp₂) (mul_pos hε.1 hr₂)
    exact div_pos (mul_pos hpos₁ hpos₂) (mul_pos hr₁ hr₂)
  · simp only [hprod, ↓reduceIte]
    have hpr : 0 < (p₁ * p₂) / (r₁ * r₂) :=
      div_pos (mul_pos (lt_of_le_of_ne hp₁ (Ne.symm (left_ne_zero_of_mul hprod)))
        (lt_of_le_of_ne hp₂ (Ne.symm (right_ne_zero_of_mul hprod)))) (mul_pos hr₁ hr₂)
    exact (contDiffOn_Ioi_continuousAt hf_c2 hpr).tendsto.comp
      (hlim0.mono_left nhdsWithin_le_nhds)

private lemma tendsto_sum_univ {γ : Type*} [Fintype γ] {l : Filter ℝ}
    {F : γ → ℝ → ℝ} {L : γ → ℝ} (hF : ∀ i, Tendsto (F i) l (𝓝 (L i))) :
    Tendsto (fun x ↦ ∑ i : γ, F i x) l (𝓝 (∑ i : γ, L i)) := by
  classical
  have h : ∀ s : Finset γ, Tendsto (fun x ↦ ∑ i ∈ s, F i x) l (𝓝 (∑ i ∈ s, L i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a).add ih
  exact h Finset.univ

private lemma sum_subtype_of_eq_zero {γ : Type*} [Fintype γ] (p : γ → ℝ) {P : γ → Prop}
    [DecidablePred P] (h0 : ∀ x, ¬P x → p x = 0) :
    (∑ x : {x : γ // P x}, p x.1) = ∑ x : γ, p x := by
  have hs : (∑ x : {x : γ // P x}, p x.1) = ∑ x ∈ Finset.univ.filter P, p x :=
    Finset.sum_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rfl
  · exact (h0 x hx).symm

private lemma pmf_prod_ac {α β : Type*} {qY rY : PMF α} {qZ rZ : PMF β}
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    ∀ p : α × β, (rY.prod rZ) p = 0 → (qY.prod qZ) p = 0 := by
  rintro ⟨y, z⟩ hp
  simp only [PMF.prod_apply, mul_eq_zero] at hp ⊢
  exact hp.elim (fun hy ↦ Or.inl (hqY y hy)) (fun hz ↦ Or.inr (hqZ z hz))

private lemma tendsto_fDivAtZero_toReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    Tendsto f (𝓝[>] 0) (𝓝 (InformationTheory.fDivAtZero f).toReal) := by
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have heq : InformationTheory.fDivAtZero f = ((InformationTheory.fDivAtZero f).toReal : EReal) :=
    (EReal.coe_toReal (fDivAtZero_ne_top_of_convexOn_Ici hf)
      (InformationTheory.fDivAtZero_ne_bot hf_ioi)).symm
  exact EReal.tendsto_coe.mp (heq ▸ InformationTheory.tendsto_fDivAtZero hf_ioi)

private lemma tendsto_fDiv_interp {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (q r : PMF γ) (hqr : ∀ x, r x = 0 → q x = 0) :
    Tendsto (fun ε : ℝ ↦ ∑ x : {x : γ // r x ≠ 0}, (r x.1).toReal *
        f (((1 - ε) * (q x.1).toReal + ε * (r x.1).toReal) / (r x.1).toReal))
      (𝓝[>] 0) (𝓝 (InformationTheory.fDiv f q.toMeasure r.toMeasure).toReal) := by
  rw [fDiv_PMF_eq_ofReal_sum_atZero hf_cvx hf1 q r hqr]
  have ht0 := tendsto_fDivAtZero_toReal hf_cvx
  have hlim := tendsto_sum_univ fun x : {x : γ // r x ≠ 0} ↦
    (tendsto_f_interp_div hf_c2 ht0 (p := (q x.1).toReal) ENNReal.toReal_nonneg
      (ENNReal.toReal_pos x.2 (r.apply_ne_top x.1))).const_mul (r x.1).toReal
  convert hlim using 2
  rw [← sum_subtype_of_eq_zero (P := fun x ↦ r x ≠ 0) _ (fun x hx ↦ by simp [not_not.mp hx])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hq0 : (q x.1).toReal = 0 ↔ q x.1 = 0 := by
    simp [ENNReal.toReal_eq_zero_iff, q.apply_ne_top x.1]
  simp [x.2, hq0, mul_ite]

private lemma pmf_subtype_sum_eq_one {γ : Type*} [Fintype γ] (p r : PMF γ)
    (hpr : ∀ x, r x = 0 → p x = 0) :
    (∑ x : {x : γ // r x ≠ 0}, (p x.1).toReal) = 1 :=
  (sum_subtype_of_eq_zero (fun x ↦ (p x).toReal)
    (fun x hx ↦ by simp [hpr x (not_not.mp hx)])).trans p.sum_toReal_eq_one

private lemma stepC_fDiv_ineq {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {f g : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg_eq : ∀ x > 0, g x = x ^ 2 * deriv (deriv f) x)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0)) {σ : ℝ}
    (hσ : ∀ x > 0, ∀ t > 0, x ^ 2 * deriv (deriv g) x - σ * g t * g (x / t) ≤ 0)
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal ≤
      (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal +
        (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal +
        σ * (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal *
          (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let α₀ := {y : α // rY y ≠ 0}
  let β₀ := {z : β // rZ z ≠ 0}
  let rY₀ : α₀ → ℝ := fun y ↦ (rY y.1).toReal
  let qY₀ : α₀ → ℝ := fun y ↦ (qY y.1).toReal
  let rZ₀ : β₀ → ℝ := fun z ↦ (rZ z.1).toReal
  let qZ₀ : β₀ → ℝ := fun z ↦ (qZ z.1).toReal
  let qYε : ℝ → α₀ → ℝ := fun ε y ↦ (1 - ε) * qY₀ y + ε * rY₀ y
  let qZε : ℝ → β₀ → ℝ := fun ε z ↦ (1 - ε) * qZ₀ z + ε * rZ₀ z
  have hrY_pos : ∀ y : α₀, 0 < rY₀ y := fun y ↦ ENNReal.toReal_pos y.2 (rY.apply_ne_top y.1)
  have hrZ_pos : ∀ z : β₀, 0 < rZ₀ z := fun z ↦ ENNReal.toReal_pos z.2 (rZ.apply_ne_top z.1)
  have hrY_sum : ∑ y : α₀, rY₀ y = 1 := pmf_subtype_sum_eq_one rY rY fun _ h ↦ h
  have hqY_sum : ∑ y : α₀, qY₀ y = 1 := pmf_subtype_sum_eq_one qY rY hqY
  have hrZ_sum : ∑ z : β₀, rZ₀ z = 1 := pmf_subtype_sum_eq_one rZ rZ fun _ h ↦ h
  have hqZ_sum : ∑ z : β₀, qZ₀ z = 1 := pmf_subtype_sum_eq_one qZ rZ hqZ
  let aFun : ℝ → ℝ := fun ε ↦ ∑ y : α₀, rY₀ y * f (qYε ε y / rY₀ y)
  let bFun : ℝ → ℝ := fun ε ↦ ∑ z : β₀, rZ₀ z * f (qZε ε z / rZ₀ z)
  let cFun : ℝ → ℝ := fun ε ↦
    ∑ y : α₀, ∑ z : β₀, rY₀ y * rZ₀ z * f ((qYε ε y * qZε ε z) / (rY₀ y * rZ₀ z))
  have hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cFun ε ≤ aFun ε + bFun ε + σ * aFun ε * bFun ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hqY_pos : ∀ y : α₀, 0 < qYε ε y := fun y ↦ add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hε.2.le) ENNReal.toReal_nonneg) (mul_pos hε.1 (hrY_pos y))
    have hqZ_pos : ∀ z : β₀, 0 < qZε ε z := fun z ↦ add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hε.2.le) ENNReal.toReal_nonneg) (mul_pos hε.1 (hrZ_pos z))
    have hqYε_sum : ∑ y : α₀, qYε ε y = 1 := by
      simp only [qYε, Finset.sum_add_distrib, ← Finset.mul_sum, hqY_sum, hrY_sum]; ring
    have hqZε_sum : ∑ z : β₀, qZε ε z = 1 := by
      simp only [qZε, Finset.sum_add_distrib, ← Finset.mul_sum, hqZ_sum, hrZ_sum]; ring
    exact stepB_sum_ineq hf1 hf_c2 hg_eq hg_c2 hσ hrY_pos hqY_pos hrY_sum hqYε_sum
      hrZ_pos hqZ_pos hrZ_sum hqZε_sum
  have ha_tend := tendsto_fDiv_interp hf_cvx hf1 hf_c2 qY rY hqY
  have hb_tend := tendsto_fDiv_interp hf_cvx hf1 hf_c2 qZ rZ hqZ
  have hc_tend : Tendsto cFun (𝓝[>] 0)
      (𝓝 (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal) := by
    rw [fDiv_PMF_eq_ofReal_sum_atZero hf_cvx hf1 (qY.prod qZ) (rY.prod rZ) (pmf_prod_ac hqY hqZ)]
    have hlim := tendsto_sum_univ fun y : α₀ ↦
      tendsto_sum_univ fun z : β₀ ↦
        (tendsto_f_interp_prod_div hf_c2 (tendsto_fDivAtZero_toReal hf_cvx) (p₁ := qY₀ y)
          ENNReal.toReal_nonneg (hrY_pos y) (p₂ := qZ₀ z) ENNReal.toReal_nonneg
          (hrZ_pos z)).const_mul (rY₀ y * rZ₀ z)
    convert hlim using 2
    rw [Fintype.sum_prod_type, ← sum_subtype_of_eq_zero (P := fun y ↦ rY y ≠ 0) _
      (fun y hy ↦ Finset.sum_eq_zero fun z _ ↦ by simp [PMF.prod_apply, not_not.mp hy])]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← sum_subtype_of_eq_zero (P := fun z ↦ rZ z ≠ 0) _
      (fun z hz ↦ by simp [PMF.prod_apply, not_not.mp hz])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hyz_q : qY₀ y * qZ₀ z = 0 ↔ (qY.prod qZ) (y.1, z.1) = 0 := by
      simp [qY₀, qZ₀, PMF.prod_apply, mul_eq_zero, ENNReal.toReal_eq_zero_iff,
        qY.apply_ne_top y.1, qZ.apply_ne_top z.1]
    simp [y.2, z.2, hyz_q, PMF.prod_apply, ENNReal.toReal_mul, rY₀, rZ₀, qY₀, qZ₀, mul_ite]
  exact le_of_tendsto_of_tendsto hc_tend
    ((ha_tend.add hb_tend).add ((ha_tend.const_mul σ).mul hb_tend)) hineq

private lemma fDiv_PMF_const_mul {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {γ : ℝ} (hγ : 0 < γ) (p q : PMF α) (hpq : ∀ x, q x = 0 → p x = 0) :
    (InformationTheory.fDiv (fun x ↦ γ * f x) p.toMeasure q.toMeasure).toReal =
      γ * (InformationTheory.fDiv f p.toMeasure q.toMeasure).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hfγ_cvx : ConvexOn ℝ (Set.Ici 0) (fun x ↦ γ * f x) := by
    simpa only [smul_eq_mul] using hf.smul hγ.le
  have hfγ1 : (fun x ↦ γ * f x) 1 = 0 := by simp [hf1]
  have hf0_eq : (InformationTheory.fDivAtZero (fun x ↦ γ * f x)).toReal =
      γ * (InformationTheory.fDivAtZero f).toReal :=
    tendsto_nhds_unique (tendsto_fDivAtZero_toReal hfγ_cvx)
      ((tendsto_fDivAtZero_toReal hf).const_mul γ)
  rw [fDiv_PMF_eq_ofReal_sum_atZero hfγ_cvx hfγ1 p q hpq,
    fDiv_PMF_eq_ofReal_sum_atZero hf hf1 p q hpq, hf0_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

private lemma tClass_scale_prop {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hg_c2 : ContDiffOn ℝ 2 (fun x ↦ x ^ 2 * deriv (deriv f) x) (Set.Ioi 0))
    (hg_nn : ∀ x ≥ 0, 0 ≤ x ^ 2 * deriv (deriv f) x) :
    ContDiffOn ℝ 2 (fun x ↦ γ * f x) (Set.Ioi 0) ∧
      ContDiffOn ℝ 2 (fun x ↦ x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x) (Set.Ioi 0) ∧
      (∀ x ≥ 0, 0 ≤ x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x) ∧
      (∀ x > 0, x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x = γ * (x ^ 2 * deriv (deriv f) x)) ∧
      (∀ x > 0, deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv (fun s ↦ γ * f s)) t)) x =
        γ * deriv (deriv (fun t ↦ t ^ 2 * deriv (deriv f) t)) x) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 * deriv (deriv f) x
  let gγ : ℝ → ℝ := fun x ↦ x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x
  have hder_f : Set.EqOn (deriv (fun t ↦ γ * f t)) (fun t ↦ γ * deriv f t) (Set.Ioi 0) :=
    fun y hy ↦ ((contDiffOn_Ioi_hasDerivAt hf_c2 hy).const_mul γ).deriv
  have hEq : Set.EqOn gγ (fun x ↦ γ * g x) (Set.Ioi 0) := by
    intro x hx
    have hder_ev : deriv (fun t ↦ γ * f t) =ᶠ[𝓝 x] (fun t ↦ γ * deriv f t) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hder_f
    have hd2 : deriv (deriv (fun t ↦ γ * f t)) x = γ * deriv (deriv f) x := by
      rw [hder_ev.deriv_eq]
      exact ((contDiffOn_Ioi_hasDerivAt_deriv hf_c2 hx).const_mul γ).deriv
    dsimp only [gγ, g]
    rw [hd2]
    ring
  refine ⟨contDiffOn_const.mul hf_c2, (contDiffOn_const.mul hg_c2).congr hEq, ?_, hEq, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · change 0 ≤ gγ x
      rw [hEq hx_pos]
      exact mul_nonneg hγ (hg_nn x hx)
  · intro x hx
    have hder_g : Set.EqOn (deriv gγ) (fun t ↦ γ * deriv g t) (Set.Ioi 0) := by
      intro y hy
      have hEvy : gγ =ᶠ[𝓝 y] (fun t ↦ γ * g t) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) hEq
      rw [hEvy.deriv_eq]
      exact ((contDiffOn_Ioi_hasDerivAt hg_c2 hy).const_mul γ).deriv
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hder_g).deriv_eq]
    exact ((contDiffOn_Ioi_hasDerivAt_deriv hg_c2 hx).const_mul γ).deriv

end CalculusHelpers

section MainTheorems

/-- **Theorem 3 of `[abin2026class:isit]` (divergence bound)**: if `f` is convex on `[0, ∞)` with
`f 1 = 0`, `C^2` on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGamma 1`, then for any finite-alphabet
distributions `qY ≪ rY` and `qZ ≪ rZ`,
`D_f(qY × qZ ‖ rY × rZ) ≤ D_f(qY ‖ rY) + D_f(qZ ‖ rZ) + D_f(qY ‖ rY) * D_f(qZ ‖ rZ)`. -/
theorem fDiv_prod_le_quad_add_one {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma 1)
    {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal ≤
      (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal +
        (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal +
        (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal *
          (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal := by
  obtain ⟨hg_c2, _, hσ⟩ := mem_tClassGamma_iff.mp hg
  have hstep := stepC_fDiv_ineq hf_cvx hf1 hf_c2 (fun _ _ ↦ rfl) hg_c2 (σ := 1)
    (fun x hx t ht ↦ by simpa only [one_mul] using hσ x hx t ht) qY rY qZ rZ hqY hqZ
  simpa only [one_mul] using hstep

/-- **Theorem 4 of `[abin2026class:isit]` (divergence bound)**: if `f` is convex on `[0, ∞)` with
`f 1 = 0`, `C^2` on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGammaNeg 1`, then for any
finite-alphabet distributions `qY ≪ rY` and `qZ ≪ rZ`,
`D_f(qY × qZ ‖ rY × rZ) ≤ D_f(qY ‖ rY) + D_f(qZ ‖ rZ) - D_f(qY ‖ rY) * D_f(qZ ‖ rZ)`. -/
theorem fDiv_prod_le_quad_sub_one {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg 1)
    {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal ≤
      (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal +
        (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal -
        (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal *
          (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal := by
  obtain ⟨hg_c2, _, hσ⟩ := mem_tClassGammaNeg_iff.mp hg
  have hstep := stepC_fDiv_ineq hf_cvx hf1 hf_c2 (fun _ _ ↦ rfl) hg_c2 (σ := -1)
    (fun x hx t ht ↦ by have h := hσ x hx t ht; linarith) qY rY qZ rZ hqY hqZ
  linarith

/-- **Lemma 6**: if `γ > 0`, `f` is convex on `[0, ∞)` with `f 1 = 0`, `C^2`
on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGamma γ`, then for any finite-alphabet `qY ≪ rY` and
`qZ ≪ rZ`, `D_f(qY × qZ ‖ rY × rZ) ≤ D_f(qY ‖ rY) + D_f(qZ ‖ rZ) + γ * D_f(qY ‖ rY) *
D_f(qZ ‖ rZ)`. -/
theorem fDiv_prod_le_quad_add {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma γ)
    {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal ≤
      (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal +
        (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal +
        γ * (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal *
          (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal := by
  obtain ⟨hg_c2, hg_nn, hg_ineq⟩ := mem_tClassGamma_iff.mp hg
  obtain ⟨hfγ_c2, hgγ_c2, hgγ_nn, hEq, hd2⟩ := tClass_scale_prop hf_c2 hγ.le hg_c2 hg_nn
  have hgγ_mem : (fun x ↦ x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x) ∈ TClassGamma 1 := by
    refine mem_tClassGamma_iff.mpr ⟨hgγ_c2, hgγ_nn, fun x hx α hα ↦ ?_⟩
    rw [hd2 x hx, hEq α hα, hEq (x / α) (div_pos hx hα)]
    have hbd := hg_ineq x hx α hα
    nlinarith
  have h1 := fDiv_prod_le_quad_add_one (by simpa only [smul_eq_mul] using hf_cvx.smul hγ.le)
    (by simp [hf1]) hfγ_c2 hgγ_mem qY rY qZ rZ hqY hqZ
  rw [fDiv_PMF_const_mul hf_cvx hf1 hγ (qY.prod qZ) (rY.prod rZ) (pmf_prod_ac hqY hqZ),
    fDiv_PMF_const_mul hf_cvx hf1 hγ qY rY hqY,
    fDiv_PMF_const_mul hf_cvx hf1 hγ qZ rZ hqZ] at h1
  nlinarith

/-- **Lemma 6 (`\label{lem:POI9}`, divergence subadditivity)**: for `γ > 0`, `f` convex on
`[0, ∞)` with `f 1 = 0`, `C^2` on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGamma γ`, the pair
`(fun x ↦ Real.log (1 + γ * x), f)` is `IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_logMul_of_TClass {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma γ) :
    IsDivergenceSubadditive.{u} (fun x ↦ Real.log (1 + γ * x)) f := by
  rw [isDivergenceSubadditive_iff, isAdmissiblePair_iff]
  refine ⟨⟨hf_cvx, hf1, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact Real.log_le_log (by nlinarith [(mem_fDivDomain_iff.mp hx).1]) (by nlinarith)
  · intro x hx
    exact Real.log_nonneg (by nlinarith [(mem_fDivDomain_iff.mp hx).1])
  · intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
    simp only [variationalGFDiv_def]
    set a := (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal
    set b := (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal
    set c := (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    have hprod := fDiv_prod_le_quad_add hγ hf_cvx hf1 hf_c2 hg qY rY qZ rZ hqY hqZ
    have hpa : 0 < 1 + γ * a := by nlinarith
    have hpb : 0 < 1 + γ * b := by nlinarith
    have hpc : 0 < 1 + γ * c := by nlinarith
    calc Real.log (1 + γ * c)
        ≤ Real.log ((1 + γ * a) * (1 + γ * b)) := Real.log_le_log hpc (by nlinarith)
      _ = Real.log (1 + γ * a) + Real.log (1 + γ * b) := Real.log_mul hpa.ne' hpb.ne'

/-- **Theorem 3 of `[abin2026class:isit]` (divergence subadditivity)**: for `f` convex on
`[0, ∞)` with `f 1 = 0`, `C^2` on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGamma 1`, the pair
`(fun x ↦ Real.log (1 + x), f)` is `IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_logAddOne_of_TClass {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGamma 1) :
    IsDivergenceSubadditive.{u} (fun x ↦ Real.log (1 + x)) f := by
  simpa only [one_mul] using
    isDivergenceSubadditive_logMul_of_TClass zero_lt_one hf_cvx hf1 hf_c2 hg

/-- **Lemma 7**: if `γ > 0`, `f` is convex on `[0, ∞)` with `f 1 = 0`, `C^2`
on `(0, ∞)`, and `x ^ 2 * f''(x) ∈ TClassGammaNeg γ`, then for any finite-alphabet `qY ≪ rY` and
`qZ ≪ rZ`, `D_f(qY × qZ ‖ rY × rZ) ≤ D_f(qY ‖ rY) + D_f(qZ ‖ rZ) - γ * D_f(qY ‖ rY) *
D_f(qZ ‖ rZ)`. -/
theorem fDiv_prod_le_quad_sub {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg γ)
    {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (qY rY : PMF α) (qZ rZ : PMF β)
    (hqY : ∀ y, rY y = 0 → qY y = 0) (hqZ : ∀ z, rZ z = 0 → qZ z = 0) :
    (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal ≤
      (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal +
        (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal -
        γ * (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal *
          (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal := by
  obtain ⟨hg_c2, hg_nn, hg_ineq⟩ := mem_tClassGammaNeg_iff.mp hg
  obtain ⟨hfγ_c2, hgγ_c2, hgγ_nn, hEq, hd2⟩ := tClass_scale_prop hf_c2 hγ.le hg_c2 hg_nn
  have hgγ_mem : (fun x ↦ x ^ 2 * deriv (deriv (fun t ↦ γ * f t)) x) ∈ TClassGammaNeg 1 := by
    refine mem_tClassGammaNeg_iff.mpr ⟨hgγ_c2, hgγ_nn, fun x hx α hα ↦ ?_⟩
    rw [hd2 x hx, hEq α hα, hEq (x / α) (div_pos hx hα)]
    have hbd := hg_ineq x hx α hα
    nlinarith
  have h1 := fDiv_prod_le_quad_sub_one (by simpa only [smul_eq_mul] using hf_cvx.smul hγ.le)
    (by simp [hf1]) hfγ_c2 hgγ_mem qY rY qZ rZ hqY hqZ
  rw [fDiv_PMF_const_mul hf_cvx hf1 hγ (qY.prod qZ) (rY.prod rZ) (pmf_prod_ac hqY hqZ),
    fDiv_PMF_const_mul hf_cvx hf1 hγ qY rY hqY,
    fDiv_PMF_const_mul hf_cvx hf1 hγ qZ rZ hqZ] at h1
  nlinarith

private lemma mul_lt_one_of_mem_fDivDomain {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hmax : ENNReal.ofReal γ * InformationTheory.fDivMax f ≤ 1)
    {x : ℝ} (hx : x ∈ fDivDomain f) : γ * x < 1 := by
  have hlt := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hγ).ne' ENNReal.ofReal_ne_top
    (mem_fDivDomain_iff.mp hx).2
  have hlt1 : ENNReal.ofReal (γ * x) < 1 := by
    rw [ENNReal.ofReal_mul hγ.le]
    exact hlt.trans_le hmax
  exact ENNReal.ofReal_lt_one.mp hlt1

/-- **Lemma 7 (`\label{lem:POI99}`, divergence subadditivity)**: for `γ > 0`, `f` convex on
`[0, ∞)` with `f 1 = 0`, `C^2` on `(0, ∞)`, `x ^ 2 * f''(x) ∈ TClassGammaNeg γ`, and
`ENNReal.ofReal γ * fDivMax f ≤ 1`, the pair `(fun x ↦ -Real.log (1 - γ * x), f)` is
`IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_negLogMul_of_TClassNeg {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg γ)
    (hmax : ENNReal.ofReal γ * InformationTheory.fDivMax f ≤ 1) :
    IsDivergenceSubadditive.{u} (fun x ↦ -Real.log (1 - γ * x)) f := by
  rw [isDivergenceSubadditive_iff, isAdmissiblePair_iff]
  refine ⟨⟨hf_cvx, hf1, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have hy1 : 0 < 1 - γ * y := sub_pos.mpr (mul_lt_one_of_mem_fDivDomain hγ hmax hy)
    exact neg_le_neg (Real.log_le_log hy1 (by nlinarith))
  · intro x hx
    have hx1 : 0 < 1 - γ * x := sub_pos.mpr (mul_lt_one_of_mem_fDivDomain hγ hmax hx)
    have hle1 : 1 - γ * x ≤ 1 := by nlinarith [(mem_fDivDomain_iff.mp hx).1]
    exact neg_nonneg.mpr (Real.log_nonpos hx1.le hle1)
  · intro α β _ _ _ _ _ _ qY rY qZ rZ hqY hqZ
    simp only [variationalGFDiv_def]
    by_cases h0 : InformationTheory.fDivMax f = 0
    · have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f :=
        hf_cvx.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)
      rw [fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hf1 h0
          (pmf_absolutelyContinuous_of_zero (pmf_prod_ac hqY hqZ)),
        fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hf1 h0 (pmf_absolutelyContinuous_of_zero hqY),
        fDiv_eq_zero_of_fDivMax_eq_zero hf_ioi hf1 h0 (pmf_absolutelyContinuous_of_zero hqZ)]
      simp
    · have hpos : 0 < InformationTheory.fDivMax f := pos_iff_ne_zero.mpr h0
      set a := (InformationTheory.fDiv f qY.toMeasure rY.toMeasure).toReal
      set b := (InformationTheory.fDiv f qZ.toMeasure rZ.toMeasure).toReal
      set c := (InformationTheory.fDiv f (qY.prod qZ).toMeasure (rY.prod rZ).toMeasure).toReal
      have ha_pos : 0 < 1 - γ * a := sub_pos.mpr (mul_lt_one_of_mem_fDivDomain hγ hmax
        (toReal_fDiv_PMF_mem_fDivDomain hf_cvx hf1 hpos hqY))
      have hb_pos : 0 < 1 - γ * b := sub_pos.mpr (mul_lt_one_of_mem_fDivDomain hγ hmax
        (toReal_fDiv_PMF_mem_fDivDomain hf_cvx hf1 hpos hqZ))
      have hprod := fDiv_prod_le_quad_sub hγ hf_cvx hf1 hf_c2 hg qY rY qZ rZ hqY hqZ
      have hlog : Real.log (1 - γ * a) + Real.log (1 - γ * b) ≤ Real.log (1 - γ * c) := by
        rw [← Real.log_mul ha_pos.ne' hb_pos.ne']
        exact Real.log_le_log (mul_pos ha_pos hb_pos) (by nlinarith)
      linarith

/-- **Theorem 4 of `[abin2026class:isit]` (divergence subadditivity)**: for `f` convex on
`[0, ∞)` with `f 1 = 0`, `C^2` on `(0, ∞)`, `x ^ 2 * f''(x) ∈ TClassGammaNeg 1`, and
`fDivMax f ≤ 1`, the pair `(fun x ↦ -Real.log (1 - x), f)` is `IsDivergenceSubadditive`. -/
theorem isDivergenceSubadditive_negLogSubOne_of_TClassNeg {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hg : (fun x ↦ x ^ 2 * deriv (deriv f) x) ∈ TClassGammaNeg 1)
    (hmax : InformationTheory.fDivMax f ≤ 1) :
    IsDivergenceSubadditive.{u} (fun x ↦ -Real.log (1 - x)) f := by
  have h := isDivergenceSubadditive_negLogMul_of_TClassNeg zero_lt_one hf_cvx hf1 hf_c2 hg
    (by simpa using hmax)
  simpa only [one_mul] using h

end MainTheorems

end Papers.arxiv_2610_21231
