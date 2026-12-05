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

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Shifted-Ball Counterexample to Dual-Sum Uniqueness

This module formalizes the shifted-ball construction and counterexample to dual-sum uniqueness
from Alex Segal, *Self-dual sets up to a translation: a negative answer to Milman's question*
(`arXiv:2609.12685`), proved under standard Lean axioms:

- **Shifted Euclidean ball (`shiftedBallBody`)**: for any shift vector $a \in \mathbb{R}^n$,
  the set $K = \{x \in \mathbb{R}^n : \langle x, x - a \rangle \le 1\}$ coincides with the closed
  Euclidean ball $\overline{B}\!\left(\frac{1}{2} a, \sqrt{1 + \frac{1}{4}\|a\|^2}\right)$, is
  compact and convex, and contains the origin in its interior (`zero_mem_interior_shiftedBallBody`).
- **Minkowski gauge of the shifted ball (`gauge_shiftedBallBody_eq`)**: for every $x \ne 0$,
  $$\gamma_K(x) = \frac{-\langle a, x \rangle + \sqrt{\langle a, x \rangle^2 + 4\|x\|^2}}{2}.$$
- **Polarity of the shifted polar (`polarBody_vadd_polarBody_shiftedBallBody_eq`)**: the
  translated polar body $T = K^\circ + a$ contains $0$ in its interior
  (`zero_mem_interior_polarBody_vadd_shiftedBallBody`) and satisfies $(K^\circ + a)^\circ = K - a$.
- **Dual-sum identity and distinctness (`shiftedBallBody_add_polarBody_eq`,
  `shiftedBallBody_ne_polarBody_vadd`, `polarBody_shiftedBallBody_ne_polarBody_vadd`)**: for
  $a \ne 0$ and $n \ge 2$, the bodies $K$ and $T = K^\circ + a$ satisfy
  $K + K^\circ = T + T^\circ$ while $K \ne T$ and $K \ne T^\circ$, yielding the counterexample
  `exists_ne_convexBody_add_polarBody_eq`.

## Source correspondence

- `\label{thm-main2}`: `exists_ne_convexBody_add_polarBody_eq`.
- Section 4 (shifted-ball construction, gauge computation, $(K^\circ + a)^\circ = K - a$, and
  $K + K^\circ = T + T^\circ$ with $T \ne K$ and $T \ne K^\circ$): `shiftedBallBody`,
  `coe_shiftedBallBody_eq_closedBall`, `zero_mem_interior_shiftedBallBody`,
  `zero_mem_interior_polarBody_vadd_shiftedBallBody`, `gauge_shiftedBallBody_eq`,
  `polarBody_vadd_polarBody_shiftedBallBody_eq`, `shiftedBallBody_add_polarBody_eq`,
  `shiftedBallBody_ne_polarBody_vadd`, `polarBody_shiftedBallBody_ne_polarBody_vadd`.
-/

namespace Papers.arxiv_2609_12685

public section

open Set
open scoped Pointwise Topology RealInnerProductSpace

/-! ### Private algebraic and analytic helpers -/

/-- Two nonnegative real numbers satisfying the same strict-positive upper bounds are equal. -/
private lemma eq_of_nonneg_of_forall_pos_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (a ≤ t ↔ b ≤ t)) : a = b := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (h (b + ε) (by linarith)).mpr (by linarith)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact (h (a + ε) (by linarith)).mp (by linarith)

/-- Set identity $\{x \in \mathbb{R}^n : \langle x, x - a \rangle \le 1\} =
\overline{B}(\tfrac{1}{2}a, \sqrt{1 + \tfrac{1}{4}\|a\|^2})$. -/
private lemma setOf_inner_self_sub_le_one_eq_closedBall {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) :
    {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (x - a) ≤ 1} =
      Metric.closedBall ((1 / 2 : ℝ) • a) (Real.sqrt (1 + ‖a‖ ^ 2 / 4)) := by
  have hr_nonneg : 0 ≤ Real.sqrt (1 + ‖a‖ ^ 2 / 4) := Real.sqrt_nonneg _
  have hr_sq : Real.sqrt (1 + ‖a‖ ^ 2 / 4) ^ 2 = 1 + ‖a‖ ^ 2 / 4 :=
    Real.sq_sqrt (by positivity)
  ext x
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) hr_nonneg, hr_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a x]
  constructor <;> intro h <;> linarith

/-- Existence of a unit vector orthogonal to a given vector in `EuclideanSpace ℝ (Fin n)`
whenever `2 ≤ n`. -/
private lemma exists_unit_inner_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ inner ℝ a u = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  by_cases ha0 : a i₀ = 0
  · refine ⟨e₀, he₀_norm, ?_⟩
    simp [e₀, EuclideanSpace.inner_single_right, ha0]
  · have ha_ne : a ≠ 0 := fun h ↦ ha0 (by simp [h])
    have ha_norm_sq_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha_ne)
    let c : ℝ := inner ℝ e₁ a / ‖a‖ ^ 2
    let w : EuclideanSpace ℝ (Fin n) := e₁ - c • a
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 : w i₀ = 0 := by simp [hw0]
      simp only [w, e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀₁), smul_eq_mul, zero_sub, neg_eq_zero,
        mul_eq_zero] at h0
      have hc0 : c = 0 := Or.resolve_right h0 ha0
      have hw1 : w = e₁ := by simp [w, hc0]
      rw [hw0] at hw1
      have : (0 : ℝ) = 1 := by
        rw [← hw1, norm_zero] at he₁_norm
        exact he₁_norm
      norm_num at this
    have haw : inner ℝ a w = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm e₁ a]
      dsimp only [c]
      rw [div_mul_cancel₀ _ ha_norm_sq_ne, sub_self]
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm_pos.le),
        inv_mul_cancel₀ hwnorm_pos.ne']
    · rw [real_inner_smul_right, haw, mul_zero]

/-! ### Shifted Euclidean ball and its Minkowski gauge -/

/-- The shifted Euclidean ball $K = \{x \in \mathbb{R}^n : \langle x, x - a \rangle \le 1\}$
bundled as a convex body in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def shiftedBallBody {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (x - a) ≤ 1}
  convex' := by
    rw [setOf_inner_self_sub_le_one_eq_closedBall]
    exact convex_closedBall _ _
  isCompact' := by
    rw [setOf_inner_self_sub_le_one_eq_closedBall]
    exact isCompact_closedBall _ _
  nonempty' := ⟨0, by simp⟩

/-- Definitional unfolding of `shiftedBallBody`. -/
theorem shiftedBallBody_def {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (shiftedBallBody a : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | inner ℝ x (x - a) ≤ 1} := by
  rw [shiftedBallBody]
  rfl

/-- Membership criterion for `shiftedBallBody`: `x ∈ shiftedBallBody a` if and only if
`inner ℝ x (x - a) ≤ 1`. -/
@[simp, grind =]
theorem mem_shiftedBallBody_iff {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    x ∈ shiftedBallBody a ↔ inner ℝ x (x - a) ≤ 1 := by
  rw [← SetLike.mem_coe, shiftedBallBody_def, mem_ofPred_eq]

/-- Characterization of `shiftedBallBody a` as a closed Euclidean ball centered at
$\frac{1}{2}a$ with radius $\sqrt{1 + \frac{1}{4}\|a\|^2}$. -/
theorem coe_shiftedBallBody_eq_closedBall {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (shiftedBallBody a : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.closedBall ((1 / 2 : ℝ) • a) (Real.sqrt (1 + ‖a‖ ^ 2 / 4)) := by
  rw [shiftedBallBody_def]
  exact setOf_inner_self_sub_le_one_eq_closedBall a

/-- The origin `0` lies in the interior of `shiftedBallBody a` for every shift vector `a`. -/
theorem zero_mem_interior_shiftedBallBody {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (shiftedBallBody a : Set _) := by
  rw [coe_shiftedBallBody_eq_closedBall]
  refine Metric.ball_subset_interior_closedBall ?_
  rw [Metric.mem_ball, dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsq : ((1 / 2 : ℝ) * ‖a‖) ^ 2 < Real.sqrt (1 + ‖a‖ ^ 2 / 4) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [norm_nonneg a, Real.sqrt_nonneg (1 + ‖a‖ ^ 2 / 4)]

/-- Explicit formula for the Minkowski gauge of `shiftedBallBody a` at any nonzero vector
`x ≠ 0`: $\gamma_K(x) = \frac{-\langle a, x \rangle + \sqrt{\langle a, x \rangle^2 + 4\|x\|^2}}{2}$.
-/
theorem gauge_shiftedBallBody_eq {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    gauge (shiftedBallBody a : Set _) x =
      (-inner ℝ a x + Real.sqrt (inner ℝ a x ^ 2 + 4 * ‖x‖ ^ 2)) / 2 := by
  set K := shiftedBallBody a
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_shiftedBallBody a
  set d : ℝ := inner ℝ a x ^ 2 + 4 * ‖x‖ ^ 2
  set s : ℝ := Real.sqrt d
  set r : ℝ := (-inner ℝ a x + s) / 2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_pos : 0 < d := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = d := Real.sq_sqrt hd_pos.le
  have habs_lt : |inner ℝ a x| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    dsimp only [d]
    have h4 : 0 < 4 * ‖x‖ ^ 2 := by positivity
    linarith
  have h_abs := abs_lt.mp habs_lt
  have h_abs1 : -s < inner ℝ a x := h_abs.1
  have h_abs2 : inner ℝ a x < s := h_abs.2
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith
  have hr_add_pos : 0 < r + inner ℝ a x := by
    dsimp only [r]
    linarith
  have hr_quad : r ^ 2 + r * inner ℝ a x = ‖x‖ ^ 2 := by
    have h2r : 2 * r + inner ℝ a x = s := by dsimp only [r]; ring
    have hsq : (2 * r + inner ℝ a x) ^ 2 = d := by rw [h2r, hs_sq]
    dsimp only [d] at hsq
    linarith
  refine eq_of_nonneg_of_forall_pos_le_iff (gauge_nonneg x) hr_pos.le fun t ht ↦ ?_
  have hxa : inner ℝ x a = inner ℝ a x := real_inner_comm a x
  rw [ConvexBody.gauge_le_iff_mem_smul hK0 ht, mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    SetLike.mem_coe, mem_shiftedBallBody_iff, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hxa]
  have hinv_ne : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  have h_iff_quad : t⁻¹ * (t⁻¹ * ‖x‖ ^ 2) - t⁻¹ * inner ℝ a x ≤ 1 ↔
      ‖x‖ ^ 2 ≤ t ^ 2 + t * inner ℝ a x := by
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg t)
      have hcalc : t ^ 2 * (t⁻¹ * (t⁻¹ * ‖x‖ ^ 2) - t⁻¹ * inner ℝ a x) =
          ‖x‖ ^ 2 - t * inner ℝ a x := by
        field_simp [ht.ne']
      linarith
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg t))
      have hcalc : (t ^ 2)⁻¹ * (t ^ 2 + t * inner ℝ a x) = 1 + t⁻¹ * inner ℝ a x := by
        field_simp [ht.ne']
      have hcalc2 : (t ^ 2)⁻¹ * ‖x‖ ^ 2 = t⁻¹ * (t⁻¹ * ‖x‖ ^ 2) := by ring
      linarith
  rw [h_iff_quad, ← hr_quad]
  have hfac : t ^ 2 + t * inner ℝ a x - (r ^ 2 + r * inner ℝ a x) =
      (t - r) * (t + r + inner ℝ a x) := by ring
  constructor
  · intro h
    have hprod : 0 ≤ (t - r) * (t + r + inner ℝ a x) := by linarith
    have hsum_pos : 0 < t + r + inner ℝ a x := by linarith
    have hsub : 0 ≤ t - r := nonneg_of_mul_nonneg_left hprod hsum_pos
    linarith
  · intro h
    have hprod : 0 ≤ (t - r) * (t + r + inner ℝ a x) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### Polarity of the shifted polar body and the dual-sum counterexample -/

/-- The translated polar body $a + K^\circ$ of `K = shiftedBallBody a` contains the origin `0` in
its interior. -/
theorem zero_mem_interior_polarBody_vadd_shiftedBallBody {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior ((a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a) :
        ConvexBody _) : Set _) := by
  set K := shiftedBallBody a
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_shiftedBallBody a
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-a)
  have hx₀_inner : inner ℝ x₀ (-a) < 1 := by
    have hmem : inner ℝ x₀ (x₀ - a) ≤ 1 := (mem_shiftedBallBody_iff a x₀).mp hx₀
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hmem
    have hle : inner ℝ x₀ (-a) ≤ 1 - ‖x₀‖ ^ 2 := by
      rw [inner_neg_right]
      linarith
    by_contra hnot
    push Not at hnot
    have hnorm0 : ‖x₀‖ ^ 2 ≤ 0 := by linarith
    have hx₀0 : x₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
    simp [hx₀0] at hnot
    norm_num at hnot
  set m : ℝ := K.innerSupportFun (-a)
  have hm_lt : m < 1 := hx₀_eq ▸ hx₀_inner
  obtain ⟨R, hR_pos, hK_bdd⟩ := K.isBounded.exists_pos_norm_le
  set ε : ℝ := (1 - m) / R
  have hε_pos : 0 < ε := div_pos (by linarith) hR_pos
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      ((a +ᵥ K.polarBody hK0 : ConvexBody _) : Set _) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [SetLike.mem_coe, ConvexBody.mem_vadd, ConvexBody.mem_polarBody]
    intro x hx
    rw [inner_add_right, inner_neg_right, ← inner_neg_right x a]
    have hxm : inner ℝ x (-a) ≤ m := K.inner_le_innerSupportFun (-a) hx
    have hxz : inner ℝ x z ≤ ‖x‖ * ‖z‖ := real_inner_le_norm x z
    have hxR : ‖x‖ ≤ R := hK_bdd x hx
    have hR_lt : R * ‖z‖ < 1 - m := by
      have hmul := mul_lt_mul_of_pos_left hz hR_pos
      have hcalc : R * ε = 1 - m := mul_div_cancel₀ _ hR_pos.ne'
      linarith
    nlinarith [norm_nonneg x, norm_nonneg z]
  exact interior_maximal hball_sub Metric.isOpen_ball (Metric.mem_ball_self hε_pos)

/-- Polarity identity $(K^\circ + a)^\circ = K - a$ for $K = \mathrm{shiftedBallBody}(a)$. -/
theorem polarBody_vadd_polarBody_shiftedBallBody_eq {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) :
    (a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a)).polarBody
        (zero_mem_interior_polarBody_vadd_shiftedBallBody a) =
      (-a) +ᵥ shiftedBallBody a := by
  set K := shiftedBallBody a
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_shiftedBallBody a
  have hT0 := zero_mem_interior_polarBody_vadd_shiftedBallBody a
  apply ConvexBody.ext
  ext x
  rw [SetLike.mem_coe, ConvexBody.mem_polarBody, SetLike.mem_coe, ConvexBody.mem_vadd,
    neg_neg, mem_shiftedBallBody_iff, add_comm a x, add_sub_cancel_right, inner_add_left,
    real_inner_self_eq_norm_sq]
  have hforall_iff : (∀ z ∈ a +ᵥ K.polarBody hK0, inner ℝ z x ≤ 1) ↔
      (K.polarBody hK0).innerSupportFun x ≤ 1 - inner ℝ a x := by
    rw [ConvexBody.innerSupportFun_le_iff]
    constructor
    · intro h y hy
      have hy' := h (a + y) (ConvexBody.mem_vadd.mpr (by simpa using hy))
      rw [inner_add_left] at hy'
      linarith
    · intro h z hz
      have hz' : -a + z ∈ K.polarBody hK0 := ConvexBody.mem_vadd.mp hz
      have hzy := h (-a + z) hz'
      have hdecomp : z = a + (-a + z) := by abel
      rw [hdecomp, inner_add_left]
      linarith
  rw [hforall_iff, ← K.gauge_eq_innerSupportFun_polarBody hK0 x]
  by_cases hx : x = 0
  · simp [hx]
  · rw [gauge_shiftedBallBody_eq a x hx]
    set s : ℝ := Real.sqrt (inner ℝ a x ^ 2 + 4 * ‖x‖ ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = inner ℝ a x ^ 2 + 4 * ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hhalf_iff : (-inner ℝ a x + s) / 2 ≤ 1 - inner ℝ a x ↔ s ≤ 2 - inner ℝ a x := by
      constructor <;> intro h <;> linarith
    rw [hhalf_iff]
    constructor
    · intro hs_le
      have h2_nonneg : 0 ≤ 2 - inner ℝ a x := hs_nonneg.trans hs_le
      have hsq : s ^ 2 ≤ (2 - inner ℝ a x) ^ 2 := by nlinarith
      rw [hs_sq] at hsq
      linarith
    · intro hquad
      have h2_nonneg : 0 ≤ 2 - inner ℝ a x := by nlinarith [sq_nonneg ‖x‖]
      have hsq : s ^ 2 ≤ (2 - inner ℝ a x) ^ 2 := by
        rw [hs_sq]
        linarith
      nlinarith

/-- Dual-sum identity $K + K^\circ = T + T^\circ$ for $K = \mathrm{shiftedBallBody}(a)$ and
$T = K^\circ + a$. -/
theorem shiftedBallBody_add_polarBody_eq {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    shiftedBallBody a +
        (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a) =
      (a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a)) +
        (a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a)).polarBody
          (zero_mem_interior_polarBody_vadd_shiftedBallBody a) := by
  rw [polarBody_vadd_polarBody_shiftedBallBody_eq a]
  set K := shiftedBallBody a
  set P := K.polarBody (zero_mem_interior_shiftedBallBody a)
  apply ConvexBody.ext
  ext z
  simp only [ConvexBody.coe_add, ConvexBody.coe_vadd, Set.mem_add,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨a + y, by simpa using hy, -a + x, by simpa using hx, ?_⟩
    abel
  · rintro ⟨u, hu, w, hw, rfl⟩
    refine ⟨a + w, hw, -a + u, hu, ?_⟩
    abel

/-- For any nonzero shift `a ≠ 0`, $K^\circ \ne K^\circ + a$ where
$K = \mathrm{shiftedBallBody}(a)$. -/
theorem polarBody_shiftedBallBody_ne_polarBody_vadd {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a) ≠
      a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a) := by
  intro heq
  set P := (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a)
  have hsup := congrArg (fun C : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ C.innerSupportFun a) heq
  rw [ConvexBody.innerSupportFun_vadd, real_inner_self_eq_norm_sq] at hsup
  have ha_norm0 : ‖a‖ ^ 2 = 0 := by linarith
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_norm0))

/-- For `2 ≤ n` and any nonzero shift `a ≠ 0`, $K \ne K^\circ + a$ where
$K = \mathrm{shiftedBallBody}(a)$. -/
theorem shiftedBallBody_ne_polarBody_vadd {n : ℕ} (hn : 2 ≤ n)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    shiftedBallBody a ≠
      a +ᵥ (shiftedBallBody a).polarBody (zero_mem_interior_shiftedBallBody a) := by
  intro heq
  set K := shiftedBallBody a
  have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_shiftedBallBody a
  obtain ⟨u, hu_norm, hau⟩ := exists_unit_inner_eq_zero hn a
  have hu_ne : u ≠ 0 := by
    intro h
    simp [h] at hu_norm
  set r : ℝ := Real.sqrt (1 + ‖a‖ ^ 2 / 4)
  have hr_gt_one : 1 < r := by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt zero_le_one ?_
    have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
    linarith
  have hK_sup : 1 < K.innerSupportFun u := by
    let x : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • a + r • u
    have hx_mem : x ∈ K := by
      rw [← SetLike.mem_coe, coe_shiftedBallBody_eq_closedBall, Metric.mem_closedBall,
        dist_eq_norm]
      have hdiff : x - (1 / 2 : ℝ) • a = r • u := by dsimp only [x]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr_gt_one.le), hu_norm, mul_one]
    have hxu : inner ℝ x u = r := by
      dsimp only [x]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hau, hu_norm]
      ring
    exact hr_gt_one.trans_le (hxu ▸ K.inner_le_innerSupportFun u hx_mem)
  have hT_sup : (a +ᵥ K.polarBody hK0).innerSupportFun u = 1 := by
    rw [ConvexBody.innerSupportFun_vadd, hau, zero_add,
      ← K.gauge_eq_innerSupportFun_polarBody hK0 u, gauge_shiftedBallBody_eq a u hu_ne, hau,
      hu_norm]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsup := congrArg (fun C : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ C.innerSupportFun u) heq
  linarith

/-- For every dimension `n ≥ 2`, there exist convex bodies $K, T \subseteq \mathbb{R}^n$
containing the origin in their interiors such that $K + K^\circ = T + T^\circ$, $K \ne T$, and
$K \ne T^\circ$. -/
theorem exists_ne_convexBody_add_polarBody_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K T : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
      (hT0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (T : Set _)),
      K ≠ T ∧ K ≠ T.polarBody hT0 ∧ K + K.polarBody hK0 = T + T.polarBody hT0 := by
  let a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have ha : a ≠ 0 := by
    intro h
    have h0 : a ⟨0, by omega⟩ = 0 := by simp [h]
    simp [a] at h0
  set K := shiftedBallBody a
  have hK0 := zero_mem_interior_shiftedBallBody a
  set T := a +ᵥ K.polarBody hK0
  have hT0 := zero_mem_interior_polarBody_vadd_shiftedBallBody a
  refine ⟨K, T, hK0, hT0, shiftedBallBody_ne_polarBody_vadd hn ha, ?_,
    shiftedBallBody_add_polarBody_eq a⟩
  rw [polarBody_vadd_polarBody_shiftedBallBody_eq a]
  intro heq
  have hsup := congrArg (fun C : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ C.innerSupportFun (-a)) heq
  rw [ConvexBody.innerSupportFun_vadd, real_inner_self_eq_norm_sq, norm_neg] at hsup
  have ha_norm0 : ‖a‖ ^ 2 = 0 := by linarith
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp ha_norm0))

end

end Papers.arxiv_2609_12685
