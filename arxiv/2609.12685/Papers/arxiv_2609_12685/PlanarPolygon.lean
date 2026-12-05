module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Segal, "Self-dual sets up to a
   translation: a negative answer to Milman's question", arXiv:2609.12685,
   https://arxiv.org/abs/2609.12685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_12685.CircleOrbit
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# Planar Infinite Inscribed Polygon, Symmetries, and Supporting Half-Planes

This module constructs the infinite inscribed polygon
$K_\alpha = \mathrm{conv}\{p(t) : t \in \Lambda_\alpha\}$ from Subsection 3.1 of Alex Segal's
preprint *Self-dual sets up to a translation: a negative answer to Milman's question*
(`arXiv:2609.12685`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Compact convex body (`infPolygonBody`, `zero_mem_interior_infPolygonBody`)**: for `m > 0`
  and `α > 0`, $K_\alpha$ is a compact convex body in $\mathbb{R}^2$ containing the origin in
  its interior.
- **Axis reflection symmetry (`axisReflect2`, `axisReflect2_image_infPolygonBody`)**:
  $K_\alpha$ is invariant under $(x_0, x_1) \mapsto (x_0, -x_1)$.
- **Supporting half-planes (`inner_dualParam_circleParam_le_one`,
  `inner_dualParam_some_circleParam_lt_one_of_ne`,
  `segment_subset_infPolygonBody_inter_inner_dualParam_eq_one`)**: every $q(t)$ with
  $t \in \Lambda_\alpha$ satisfies $\langle q(t), x \rangle \le 1$ on $K_\alpha$, and for
  $t \notin \{0, \infty\}$ equality holds on the segment joining $p(t)$ and $p(\lambda t)$ and
  strictly fails at all other vertices in $\Lambda_\alpha$.

## Source correspondence

- `\eqref{eq:K-alpha}` and $0 \in \mathrm{int}(K_\alpha)$: `infPolygonBody`,
  `zero_mem_interior_infPolygonBody`, `axisReflect2`, `axisReflect2_image_infPolygonBody`.
- `\label{lem:supporting-halfplanes}` (`\eqref{eq:support-inequality}`):
  `inner_dualParam_some_circleParam_some_self`, `inner_dualParam_some_circleParam_some_mul`,
  `inner_dualParam_circleParam_le_one`, `inner_dualParam_some_circleParam_lt_one_of_ne`,
  `inner_dualParam_le_one_of_mem_infPolygonBody`,
  `segment_subset_infPolygonBody_inter_inner_dualParam_eq_one`.
-/

namespace Papers.arxiv_2609_12685

public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

/-! ### Private coordinate and convex-combination helpers -/

private lemma single_zero_apply' (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (0 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 0 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma single_one_apply' (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (1 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 1 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma inner_finTwo' (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma coord_abs_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_finTwo']; ring
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_abs (z 0), sq_abs (z 1), norm_nonneg z]

private lemma four_convex_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {p₁ p₂ p₃ p₄ : E}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hp₄ : p₄ ∈ S)
    {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₄ : 0 < w₄)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1) :
    w₁ • p₁ + w₂ • p₂ + w₃ • p₃ + w₄ • p₄ ∈ S := by
  have h12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ S :=
    hS hp₁ hp₂ (div_nonneg hw₁.le (by linarith)) (div_nonneg hw₂.le (by linarith))
      (by rw [← add_div]; exact div_self (by linarith))
  have h34 : (w₃ / (w₃ + w₄)) • p₃ + (w₄ / (w₃ + w₄)) • p₄ ∈ S :=
    hS hp₃ hp₄ (div_nonneg hw₃.le (by linarith)) (div_nonneg hw₄.le (by linarith))
      (by rw [← add_div]; exact div_self (by linarith))
  have hall := hS h12 h34 (by linarith : 0 ≤ w₁ + w₂) (by linarith : 0 ≤ w₃ + w₄) (by linarith)
  have hrew : (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) +
      (w₃ + w₄) • ((w₃ / (w₃ + w₄)) • p₃ + (w₄ / (w₃ + w₄)) • p₄) =
      w₁ • p₁ + w₂ • p₂ + w₃ • p₃ + w₄ • p₄ := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ (by linarith), mul_div_cancel₀ _ (by linarith),
      mul_div_cancel₀ _ (by linarith), mul_div_cancel₀ _ (by linarith)]
    abel
  rwa [hrew] at hall

/-! ### The infinite inscribed polygon `infPolygonBody` and its symmetries -/

/-- The infinite inscribed polygon $K_\alpha = \mathrm{conv}\{p(t) : t \in \Lambda_\alpha\}$ as a
compact convex body in $\mathbb{R}^2$. -/
noncomputable def infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ (circleParam m '' orbitParamSet m α)
  convex' := convex_convexHull ℝ _
  isCompact' := IsCompact.convexHull (isCompact_image_circleParam_orbitParamSet hm hα)
  nonempty' :=
    ⟨circleParam m none, subset_convexHull ℝ _ ⟨none, none_mem_orbitParamSet m α, rfl⟩⟩

/-- Definitional unfolding of `infPolygonBody`. -/
theorem infPolygonBody_def {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    infPolygonBody hm hα =
      ⟨convexHull ℝ (circleParam m '' orbitParamSet m α), convex_convexHull ℝ _,
        IsCompact.convexHull (isCompact_image_circleParam_orbitParamSet hm hα),
        ⟨circleParam m none, subset_convexHull ℝ _ ⟨none, none_mem_orbitParamSet m α, rfl⟩⟩⟩ := by
  rw [infPolygonBody]

/-- Underlying set of `infPolygonBody hm hα`. -/
@[simp]
theorem coe_infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (infPolygonBody hm hα : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (circleParam m '' orbitParamSet m α) := by
  rw [infPolygonBody]; rfl

private lemma some_mem_orbitParamSet_self (m α : ℝ) : some α ∈ orbitParamSet m α := by
  simpa using some_mul_zpow_mem_orbitParamSet m α 0

private lemma some_neg_self_mem_orbitParamSet (m α : ℝ) : some (-α) ∈ orbitParamSet m α := by
  simpa using some_neg_mul_zpow_mem_orbitParamSet m α 0

/-- The origin `0` lies in the interior of `infPolygonBody hm hα`. -/
theorem zero_mem_interior_infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  set R := circleRadius m
  have hR_pos : 0 < R := circleRadius_pos m
  have hsub_pos : 0 < 2 * R - m := two_mul_circleRadius_sub_pos m
  have hadd_pos : 0 < 2 * R + m := two_mul_circleRadius_add_pos m
  set xr : ℝ := m / 2 + R
  set xl : ℝ := m / 2 - R
  set xα : ℝ := m / 2 + R * ((1 - α ^ 2) / (1 + α ^ 2))
  set yα : ℝ := R * (2 * α / (1 + α ^ 2))
  have hxl_neg : xl < 0 := by dsimp [xl]; linarith
  have hxr_pos : 0 < xr := by dsimp [xr]; linarith
  have hyα_pos : 0 < yα := by dsimp [yα]; positivity
  set c : ℝ := min (-xl) xr
  have hc_pos : 0 < c := lt_min (neg_pos.mpr hxl_neg) hxr_pos
  have hc_xl : c ≤ -xl := min_le_left _ _
  have hc_xr : c ≤ xr := min_le_right _ _
  set t : ℝ := min (1 / 2 : ℝ) (c / (4 * (|xα| + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hc_pos (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_c : t ≤ c / (4 * (|xα| + 1)) := min_le_right _ _
  have ht_xα_abs : t * |xα| ≤ c / 4 := by
    have hmul : t * (4 * (|xα| + 1)) ≤ c := (le_div_iff₀ (by positivity)).mp ht_le_c
    have hle : 4 * (t * |xα|) ≤ t * (4 * (|xα| + 1)) := by nlinarith [ht_pos]
    linarith
  have ht_xα_hi : t * xα ≤ c / 4 :=
    (mul_le_mul_of_nonneg_left (le_abs_self xα) ht_pos.le).trans ht_xα_abs
  have ht_xα_lo : -(c / 4) ≤ t * xα := by
    have h := mul_le_mul_of_nonneg_left (neg_le_abs xα) ht_pos.le
    linarith
  have h1t_xr : c / 2 ≤ (1 - t) * xr := by nlinarith
  have h1t_xl : (1 - t) * xl ≤ -(c / 2) := by nlinarith
  set δ0 : ℝ := c / 4
  set δ1 : ℝ := t * yα
  set ε : ℝ := min δ0 δ1
  have hε_pos : 0 < ε := lt_min (by positivity) (mul_pos ht_pos hyα_pos)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆
      ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0 := abs_lt.mp ((coord_abs_le_norm z 0).trans_lt (hz.trans_le (min_le_left _ _)))
    have hz1 := abs_lt.mp ((coord_abs_le_norm z 1).trans_lt (hz.trans_le (min_le_right _ _)))
    have hden_pos : 0 < xr - xl := by dsimp [xr, xl]; linarith
    set wr : ℝ := (z 0 - t * xα - (1 - t) * xl) / (xr - xl)
    set wl : ℝ := ((1 - t) * xr - (z 0 - t * xα)) / (xr - xl)
    set wu : ℝ := t / 2 + z 1 / (2 * yα)
    set wd : ℝ := t / 2 - z 1 / (2 * yα)
    have hwr_pos : 0 < wr := by
      refine div_pos ?_ hden_pos
      dsimp [δ0] at hz0 ht_xα_lo ht_xα_hi; linarith
    have hwl_pos : 0 < wl := by
      refine div_pos ?_ hden_pos
      dsimp [δ0] at hz0 ht_xα_lo ht_xα_hi; linarith
    have hwu_pos : 0 < wu := by
      have : -(t / 2) < z 1 / (2 * yα) := by
        rw [lt_div_iff₀ (by positivity)]; dsimp [δ1] at hz1; linarith
      dsimp [wu]; linarith
    have hwd_pos : 0 < wd := by
      have : z 1 / (2 * yα) < t / 2 := by
        rw [div_lt_iff₀ (by positivity)]; dsimp [δ1] at hz1; linarith
      dsimp [wd]; linarith
    have hsum : wr + wl + wu + wd = 1 := by
      dsimp [wr, wl, wu, wd]
      field_simp [hden_pos.ne']
      ring
    have hcomb : wr • circleParam m (some 0) + wl • circleParam m none +
        wu • circleParam m (some α) + wd • circleParam m (some (-α)) = z := by
      ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circleParam_some_zero,
          circleParam_none_zero]
        have hsome0 : m / 2 + R * ((1 - (0 : ℝ) ^ 2) / (1 + (0 : ℝ) ^ 2)) = xr := by
          dsimp [xr]; ring
        have hsome_neg : m / 2 + R * ((1 - (-α) ^ 2) / (1 + (-α) ^ 2)) = xα := by
          dsimp [xα]; ring
        change wr * (m / 2 + R * ((1 - 0 ^ 2) / (1 + 0 ^ 2))) + wl * xl +
          wu * xα + wd * (m / 2 + R * ((1 - (-α) ^ 2) / (1 + (-α) ^ 2))) = z 0
        rw [hsome0, hsome_neg]
        dsimp [wr, wl, wu, wd]
        field_simp [hden_pos.ne']
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circleParam_some_one,
          circleParam_none_one]
        have h0_y : R * (2 * (0 : ℝ) / (1 + (0 : ℝ) ^ 2)) = 0 := by ring
        have hneg_y : R * (2 * (-α) / (1 + (-α) ^ 2)) = -yα := by
          dsimp [yα]; ring
        change wr * (R * (2 * 0 / (1 + 0 ^ 2))) + wl * 0 + wu * yα +
          wd * (R * (2 * (-α) / (1 + (-α) ^ 2))) = z 1
        rw [h0_y, hneg_y]
        dsimp [wu, wd]
        field_simp [hyα_pos.ne']
        ring
    rw [coe_infPolygonBody, ← hcomb]
    exact four_convex_mem (convex_convexHull ℝ (circleParam m '' orbitParamSet m α))
      (subset_convexHull ℝ _ ⟨some 0, some_zero_mem_orbitParamSet m α, rfl⟩)
      (subset_convexHull ℝ _ ⟨none, none_mem_orbitParamSet m α, rfl⟩)
      (subset_convexHull ℝ _ ⟨some α, some_mem_orbitParamSet_self m α, rfl⟩)
      (subset_convexHull ℝ _ ⟨some (-α), some_neg_self_mem_orbitParamSet m α, rfl⟩)
      hwr_pos hwl_pos hwu_pos hwd_pos hsum
  exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hε_pos)

/-- Reflection across the horizontal axis `(x 0, x 1) ↦ (x 0, -x 1)` as a linear isometry
equivalence on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def axisReflect2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := x 0 • EuclideanSpace.single 0 1 + (-x 1) • EuclideanSpace.single 1 1
  invFun x := x 0 • EuclideanSpace.single 0 1 + (-x 1) • EuclideanSpace.single 1 1
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖x 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-x 1) • EuclideanSpace.single 1 1‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_finTwo', inner_finTwo']
      simp
    nlinarith [norm_nonneg x,
      norm_nonneg (x 0 • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-x 1) • EuclideanSpace.single 1 1)]

/-- First coordinate under `axisReflect2`. -/
@[simp]
theorem axisReflect2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    axisReflect2 x 0 = x 0 := by simp [axisReflect2]

/-- Second coordinate under `axisReflect2`. -/
@[simp]
theorem axisReflect2_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    axisReflect2 x 1 = -x 1 := by simp [axisReflect2]

/-- `axisReflect2` negates the parameter `t` of `circleParam`. -/
theorem axisReflect2_circleParam (m : ℝ) (t : Option ℝ) :
    axisReflect2 (circleParam m t) = circleParam m (t.map Neg.neg) := by
  ext i
  cases t with
  | none => fin_cases i <;> simp
  | some u => fin_cases i <;> simp; ring

/-- The infinite polygon `infPolygonBody hm hα` is invariant under `axisReflect2`. -/
theorem axisReflect2_image_infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    axisReflect2 '' ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_infPolygonBody]
  have himg :
      (axisReflect2.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
        convexHull ℝ (circleParam m '' orbitParamSet m α) =
      convexHull ℝ ((axisReflect2.toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
          (circleParam m '' orbitParamSet m α)) :=
    (axisReflect2.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).image_convexHull _
  change (axisReflect2.toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
    convexHull ℝ (circleParam m '' orbitParamSet m α) = _
  rw [himg]; congr 1; ext y
  simp only [mem_image, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [axisReflect2_circleParam]
    cases t with
    | none => exact ⟨none, none_mem_orbitParamSet m α, rfl⟩
    | some u => exact ⟨some (-u), some_neg_mem_orbitParamSet ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    cases t with
    | none => exact ⟨circleParam m none, ⟨none, none_mem_orbitParamSet m α, rfl⟩,
        by simpa using axisReflect2_circleParam m none⟩
    | some u => exact ⟨circleParam m (some (-u)), ⟨some (-u), some_neg_mem_orbitParamSet ht, rfl⟩,
        by simpa using axisReflect2_circleParam m (some (-u))⟩

/-! ### Supporting half-planes -/

/-- Self-pairing at any finite parameter: $\langle q(\tau), p(\tau) \rangle = 1$. -/
theorem inner_dualParam_some_circleParam_some_self (m τ : ℝ) :
    inner ℝ (dualParam m (some τ)) (circleParam m (some τ)) = 1 := by
  rw [dualParam_apply]; exact mem_circle_circleParam m (some τ)

/-- Consecutive-vertex pairing: $\langle q(\tau), p(\lambda \tau) \rangle = 1$ for `m > 0`. -/
theorem inner_dualParam_some_circleParam_some_mul {m : ℝ} (hm : 0 < m) (τ : ℝ) :
    inner ℝ (dualParam m (some τ)) (circleParam m (some (orbitMultiplier m * τ))) = 1 := by
  have h := inner_dualParam_circleParam_some_some hm τ (orbitMultiplier m * τ)
  rw [sub_self, mul_zero, zero_div] at h
  exact sub_eq_zero.mp h

private lemma orbit_factor_nonpos {m α τ v : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hτ : some τ ∈ orbitParamSet m α) (hτ_ne : τ ≠ 0)
    (hv : some v ∈ orbitParamSet m α) :
    (τ - v) * (v - orbitMultiplier m * τ) ≤ 0 ∧
      ((τ - v) * (v - orbitMultiplier m * τ) = 0 ↔
        v = τ ∨ v = orbitMultiplier m * τ) := by
  set lam := orbitMultiplier m
  have hlam : 1 < lam := one_lt_orbitMultiplier hm
  have hlam_pos : 0 < lam := orbitMultiplier_pos hm
  have hτ_cases : (∃ n : ℤ, τ = α * lam ^ n) ∨ (∃ n : ℤ, τ = -(α * lam ^ n)) := by
    rcases (mem_orbitParamSet_iff m α (some τ)).mp hτ with h | h | ⟨n, h⟩ | ⟨n, h⟩
    · cases h
    · exact False.elim (hτ_ne (Option.some.inj h))
    · exact Or.inl ⟨n, Option.some.inj h⟩
    · exact Or.inr ⟨n, Option.some.inj h⟩
  have hv_cases : v = 0 ∨ (∃ k : ℤ, v = α * lam ^ k) ∨ (∃ k : ℤ, v = -(α * lam ^ k)) := by
    rcases (mem_orbitParamSet_iff m α (some v)).mp hv with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · cases h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Or.inl ⟨k, Option.some.inj h⟩)
    · exact Or.inr (Or.inr ⟨k, Option.some.inj h⟩)
  refine ⟨?_, ?_⟩
  · rcases hτ_cases with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hτ_pos : 0 < α * lam ^ n := mul_pos hα (zpow_pos hlam_pos n)
      have hlamτ_gt : α * lam ^ n < lam * (α * lam ^ n) := by nlinarith
      rcases hv_cases with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · nlinarith
      · by_cases hkn : k ≤ n
        · have := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hlam.le hkn) hα.le; nlinarith
        · have hlam_eq : lam * (α * lam ^ n) = α * lam ^ (n + 1) := by
            rw [zpow_add_one₀ hlam_pos.ne']; ring
          have := mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ hlam.le (by omega : n + 1 ≤ k)) hα.le
          nlinarith
      · have : -(α * lam ^ k) < 0 := neg_lt_zero.mpr (mul_pos hα (zpow_pos hlam_pos k)); nlinarith
    · have hτ_neg : -(α * lam ^ n) < 0 := neg_lt_zero.mpr (mul_pos hα (zpow_pos hlam_pos n))
      have hlamτ_lt : lam * (-(α * lam ^ n)) < -(α * lam ^ n) := by nlinarith
      rcases hv_cases with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · nlinarith
      · have : 0 < α * lam ^ k := mul_pos hα (zpow_pos hlam_pos k); nlinarith
      · by_cases hkn : k ≤ n
        · have := neg_le_neg (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hlam.le hkn) hα.le)
          nlinarith
        · have hlam_eq : lam * (-(α * lam ^ n)) = -(α * lam ^ (n + 1)) := by
            rw [zpow_add_one₀ hlam_pos.ne']; ring
          have := neg_le_neg (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right₀ hlam.le (by omega : n + 1 ≤ k)) hα.le)
          nlinarith
  · constructor
    · intro hzero
      rcases mul_eq_zero.mp hzero with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1).symm
      · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (rfl | rfl) <;> ring

/-- Supporting half-plane inequality: for every
$t, u \in \Lambda_\alpha$, $\langle q(t), p(u) \rangle \le 1$. -/
theorem inner_dualParam_circleParam_le_one {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {t u : Option ℝ} (ht : t ∈ orbitParamSet m α) (hu : u ∈ orbitParamSet m α) :
    inner ℝ (dualParam m t) (circleParam m u) ≤ 1 := by
  have hR_pos : 0 < circleRadius m := circleRadius_pos m
  have h2Rm_pos : 0 < 2 * circleRadius m - m := two_mul_circleRadius_sub_pos m
  have h2Rp_pos : 0 < 2 * circleRadius m + m := two_mul_circleRadius_add_pos m
  cases t with
  | none =>
    cases u with
    | none => exact (inner_dualParam_none_circleParam_none m).le
    | some v =>
      have h := inner_dualParam_none_circleParam_some m v
      have hneg : -(circleRadius m * (2 * circleRadius m + m)) / (1 + v ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      linarith
  | some τ =>
    cases u with
    | none =>
      have h := inner_dualParam_some_circleParam_none m τ
      have hneg : -(circleRadius m * (2 * circleRadius m - m)) / (1 + τ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      linarith
    | some v =>
      by_cases hτ0 : τ = 0
      · subst hτ0
        have h := inner_dualParam_some_zero_circleParam_some hm v
        have hnum : 0 ≤ circleRadius m * (2 * circleRadius m - m) * v ^ 2 :=
          mul_nonneg (mul_pos hR_pos h2Rm_pos).le (sq_nonneg v)
        have hneg : -(circleRadius m * (2 * circleRadius m - m) * v ^ 2) / (1 + v ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      · have h := inner_dualParam_circleParam_some_some hm τ v
        have hfac := (orbit_factor_nonpos hm hα ht hτ0 hu).1
        have hnonpos : circleRadius m * (2 * circleRadius m - m) *
            (τ - v) * (v - orbitMultiplier m * τ) / ((1 + τ ^ 2) * (1 + v ^ 2)) ≤ 0 := by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
          rw [show circleRadius m * (2 * circleRadius m - m) * (τ - v) *
              (v - orbitMultiplier m * τ) = (circleRadius m * (2 * circleRadius m - m)) *
              ((τ - v) * (v - orbitMultiplier m * τ)) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hR_pos h2Rm_pos).le hfac
        linarith

/-- Strict inequality on non-adjacent vertices: for $t = \mathrm{some}\,\tau \in \Lambda_\alpha$
with $\tau \ne 0$ and $u \in \Lambda_\alpha$ with $u \notin \{t, \lambda t\}$,
$\langle q(t), p(u) \rangle < 1$. -/
theorem inner_dualParam_some_circleParam_lt_one_of_ne {m α τ : ℝ} (hm : 0 < m) (hα : 0 < α)
    (hτ : some τ ∈ orbitParamSet m α) (hτ0 : τ ≠ 0) {u : Option ℝ} (hu : u ∈ orbitParamSet m α)
    (hne1 : u ≠ some τ) (hne2 : u ≠ some (orbitMultiplier m * τ)) :
    inner ℝ (dualParam m (some τ)) (circleParam m u) < 1 := by
  refine lt_of_le_of_ne (inner_dualParam_circleParam_le_one hm hα hτ hu) fun heq ↦ ?_
  have hR_pos : 0 < circleRadius m := circleRadius_pos m
  have h2Rm_pos : 0 < 2 * circleRadius m - m := two_mul_circleRadius_sub_pos m
  cases u with
  | none =>
    have h := inner_dualParam_some_circleParam_none m τ
    rw [heq, sub_self] at h
    have hneg : -(circleRadius m * (2 * circleRadius m - m)) / (1 + τ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith
  | some v =>
    have h := inner_dualParam_circleParam_some_some hm τ v
    rw [heq, sub_self] at h
    have hnum0 : circleRadius m * (2 * circleRadius m - m) *
        (τ - v) * (v - orbitMultiplier m * τ) = 0 :=
      (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
    rw [show circleRadius m * (2 * circleRadius m - m) * (τ - v) * (v - orbitMultiplier m * τ) =
        (circleRadius m * (2 * circleRadius m - m)) * ((τ - v) * (v - orbitMultiplier m * τ)) by
      ring] at hnum0
    have hfac0 : (τ - v) * (v - orbitMultiplier m * τ) = 0 :=
      (mul_eq_zero.mp hnum0).resolve_left (mul_pos hR_pos h2Rm_pos).ne'
    rcases (orbit_factor_nonpos hm hα hτ hτ0 hu).2.mp hfac0 with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl

/-- Every $x \in K_\alpha$ satisfies $\langle q(t), x \rangle \le 1$ for each
$t \in \Lambda_\alpha$. -/
theorem inner_dualParam_le_one_of_mem_infPolygonBody {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {t : Option ℝ} (ht : t ∈ orbitParamSet m α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ infPolygonBody hm hα) :
    inner ℝ (dualParam m t) x ≤ 1 := by
  have hsub : (infPolygonBody hm hα : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | inner ℝ (dualParam m t) y ≤ 1} := by
    rw [coe_infPolygonBody]
    refine convexHull_min
      (by rintro _ ⟨u, hu, rfl⟩; exact inner_dualParam_circleParam_le_one hm hα ht hu) ?_
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change inner ℝ (dualParam m t) (a • y₁ + b • y₂) ≤ 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [show inner ℝ (dualParam m t) y₁ ≤ 1 from hy₁,
      show inner ℝ (dualParam m t) y₂ ≤ 1 from hy₂]
  exact hsub hx

/-- For $t = \mathrm{some}\,\tau \in \Lambda_\alpha$, the line $\langle q(t), x \rangle = 1$
supports $K_\alpha$ along the segment $[p(\tau), p(\lambda \tau)]$. -/
theorem segment_subset_infPolygonBody_inter_inner_dualParam_eq_one {m α τ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hτ : some τ ∈ orbitParamSet m α) :
    segment ℝ (circleParam m (some τ)) (circleParam m (some (orbitMultiplier m * τ))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        x ∈ infPolygonBody hm hα ∧ inner ℝ (dualParam m (some τ)) x = 1} := by
  intro x hx
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨?_, ?_⟩
  · exact (infPolygonBody hm hα).convex
      (by rw [coe_infPolygonBody]
          exact subset_convexHull ℝ _ ⟨some τ, hτ, rfl⟩)
      (by rw [coe_infPolygonBody]
          exact subset_convexHull ℝ _
            ⟨some (orbitMultiplier m * τ), some_mul_orbitMultiplier_mem_orbitParamSet hm hτ, rfl⟩)
      ha hb hab
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_dualParam_some_circleParam_some_self m τ,
      inner_dualParam_some_circleParam_some_mul hm τ]
    linarith

end

end Papers.arxiv_2609_12685
