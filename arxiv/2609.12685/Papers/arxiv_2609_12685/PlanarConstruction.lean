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
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_12685.CircleOrbit
public import Papers.arxiv_2609_12685.PlanarPolygon

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Body

/-!
# Half-Plane Representation, Self-Polarity up to Translation, and Planar Theorem

This module completes the two-dimensional construction from Subsections 3.1 and 3.2 of Alex
Segal's preprint *Self-dual sets up to a translation: a negative answer to Milman's question*
(`arXiv:2609.12685`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Half-plane representation (`coe_infPolygonBody_eq_iInter_halfspace`)**:
  $K_\alpha = \bigcap_{t \in \Lambda_\alpha} \{x \in \mathbb{R}^2 :
  \langle q(t), x \rangle \le 1\}$.
- **Self-polarity up to translation (`polarBody_infPolygonBody_eq`)**:
  $K_\alpha^\circ = K_\alpha - (m, 0)$ for every $m > 0$ and $\alpha > 0$.
- **Distinctness and planar counterexample (`infPolygonBody_one_ne_sqrt_multiplier`,
  `exists_ne_convexBody_polarBody_eq_vadd_finTwo`)**: $K_1 \ne K_{\sqrt{\lambda}}$, and by
  planar rotation every nonzero shift $s \in \mathbb{R}^2$ admits distinct convex bodies
  $K_1 \ne K_2$ with $K_i^\circ = K_i - s$.

## Source correspondence

- `\label{prop:halfplane-representation}` (`\eqref{eq:halfplane-representation}`,
  `\eqref{eq:halfspace-representation}`): `coe_infPolygonBody_eq_iInter_halfspace`.
- Section 3.1 final proposition ($K_\alpha^\circ = K_\alpha - s$): `polarBody_infPolygonBody_eq`.
- Subsection 3.2 (planar case of `\label{thm-main1}`): `infPolygonBody_one_ne_sqrt_multiplier`,
  `exists_ne_convexBody_polarBody_eq_vadd_finTwo`.
-/

namespace Papers.arxiv_2609_12685

public section

open Filter Set
open scoped Pointwise Topology RealInnerProductSpace

/-! ### Private planar helpers -/

private lemma single_zero_apply'' (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (0 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 0 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma single_one_apply'' (c : ℝ) (j : Fin 2) :
    (EuclideanSpace.single (1 : Fin 2) c : EuclideanSpace ℝ (Fin 2)) j =
      if j = 1 then c else 0 := by
  simp [EuclideanSpace.single]

private lemma inner_finTwo'' (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma neg_half_sub_circleRadius_mul (m : ℝ) :
    (-m / 2 - circleRadius m) * (m / 2 - circleRadius m) = 1 := by
  linarith [circleRadius_sq m, show (-m / 2 - circleRadius m) * (m / 2 - circleRadius m) =
    circleRadius m ^ 2 - m ^ 2 / 4 by ring]

private lemma neg_half_add_circleRadius_mul (m : ℝ) :
    (-m / 2 + circleRadius m) * (m / 2 + circleRadius m) = 1 := by
  linarith [circleRadius_sq m, show (-m / 2 + circleRadius m) * (m / 2 + circleRadius m) =
    circleRadius m ^ 2 - m ^ 2 / 4 by ring]

private lemma exists_param_inner_eq_one_of_support {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {v : EuclideanSpace ℝ (Fin 2)} (hv_le : ∀ y ∈ infPolygonBody hm hα, inner ℝ v y ≤ 1)
    (hv_one : ∃ y ∈ infPolygonBody hm hα, inner ℝ v y = 1) :
    ∃ t ∈ orbitParamSet m α, inner ℝ v (circleParam m t) = 1 := by
  by_contra hnot; push Not at hnot
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ v y := by fun_prop
  obtain ⟨p₀, ⟨t₀, ht₀, rfl⟩, hp₀_max⟩ :=
    (isCompact_image_circleParam_orbitParamSet hm hα).exists_isMaxOn
      ⟨circleParam m none, none, none_mem_orbitParamSet m α, rfl⟩ hcont.continuousOn
  set c := inner ℝ v (circleParam m t₀)
  have ht₀_hull : circleParam m t₀ ∈
      ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_infPolygonBody]
    exact subset_convexHull ℝ (circleParam m '' orbitParamSet m α) ⟨t₀, ht₀, rfl⟩
  have hlt : c < 1 := lt_of_le_of_ne (hv_le _ ht₀_hull) (hnot t₀ ht₀)
  have hsub : (infPolygonBody hm hα : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | inner ℝ v y ≤ c} := by
    rw [coe_infPolygonBody]
    refine convexHull_min (by rintro _ ⟨t, ht, rfl⟩; exact hp₀_max ⟨t, ht, rfl⟩) ?_
    intro x hx y hy a b ha hb hab
    change inner ℝ v (a • x + b • y) ≤ c
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [show inner ℝ v x ≤ c from hx, show inner ℝ v y ≤ c from hy]
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hv_one
  have hy₀_le : inner ℝ v y₀ ≤ c := hsub hy₀_mem
  linarith

private lemma vertical_zero_of_none_support {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv_param : ∀ u ∈ orbitParamSet m α, inner ℝ v (circleParam m u) ≤ 1)
    (hv0 : v 0 = -m / 2 - circleRadius m) : v 1 = 0 := by
  have hv0_pair : v 0 * (m / 2 - circleRadius m) = 1 := by
    rw [hv0]; exact neg_half_sub_circleRadius_mul m
  have h_step : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ k : ℕ,
      s * v 1 ≤ -v 0 / (α * orbitMultiplier m ^ (k : ℤ)) := by
    intro s hs k
    set εk := α * orbitMultiplier m ^ (k : ℤ)
    have hεk_pos : 0 < εk := mul_pos hα (zpow_pos (orbitMultiplier_pos hm) k)
    have hmem : some (s * εk) ∈ orbitParamSet m α := by
      rcases hs with h | h
      · rw [h, one_mul]; exact some_mul_zpow_mem_orbitParamSet m α k
      · rw [h, neg_one_mul]; exact some_neg_mul_zpow_mem_orbitParamSet m α k
    have hle := hv_param (some (s * εk)) hmem
    rw [inner_finTwo'', circleParam_some_zero, circleParam_some_one] at hle
    have hd : 1 + (s * εk) ^ 2 ≠ 0 := by positivity
    have hdiff : v 0 * (m / 2 + circleRadius m * ((1 - (s * εk) ^ 2) / (1 + (s * εk) ^ 2))) +
        v 1 * (circleRadius m * (2 * (s * εk) / (1 + (s * εk) ^ 2))) - 1 =
        2 * circleRadius m * (v 0 + s * v 1 * εk) / (1 + (s * εk) ^ 2) := by
      rcases hs with rfl | rfl <;>
        (simp; field_simp [hd]; linear_combination 2 * (1 + εk ^ 2) * hv0_pair)
    have hnum : 2 * circleRadius m * (v 0 + s * v 1 * εk) ≤ 0 :=
      (div_nonpos_iff.mp
        (by linarith :
          2 * circleRadius m * (v 0 + s * v 1 * εk) / (1 + (s * εk) ^ 2) ≤ 0)).resolve_left
        (by intro h; linarith [show 0 < 1 + (s * εk) ^ 2 by positivity]) |>.1
    rw [le_div_iff₀ hεk_pos]
    linarith [nonpos_of_mul_nonpos_right hnum
      (mul_pos zero_lt_two (circleRadius_pos m))]
  have hlim : Tendsto (fun k : ℕ ↦ -v 0 / (α * orbitMultiplier m ^ (k : ℤ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop hα (tendsto_pow_atTop_atTop_of_one_lt
        (one_lt_orbitMultiplier hm) |>.congr fun n ↦ (zpow_natCast _ n).symm))
  have hle1 : v 1 ≤ 0 := ge_of_tendsto' hlim (by simpa using h_step 1 (Or.inl rfl))
  have hle2 : -v 1 ≤ 0 := ge_of_tendsto' hlim (by simpa using h_step (-1) (Or.inr rfl))
  linarith

private lemma vertical_zero_of_zero_support {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv_param : ∀ u ∈ orbitParamSet m α, inner ℝ v (circleParam m u) ≤ 1)
    (hv0 : v 0 = -m / 2 + circleRadius m) : v 1 = 0 := by
  have hv0_pair : v 0 * (m / 2 + circleRadius m) = 1 := by
    rw [hv0]; exact neg_half_add_circleRadius_mul m
  have h_step : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ k : ℕ,
      s * v 1 ≤ v 0 * (α * orbitMultiplier m ^ (-(k : ℤ))) := by
    intro s hs k
    set δk := α * orbitMultiplier m ^ (-(k : ℤ))
    have hδk_pos : 0 < δk := mul_pos hα (zpow_pos (orbitMultiplier_pos hm) _)
    have hmem : some (s * δk) ∈ orbitParamSet m α := by
      rcases hs with h | h
      · rw [h, one_mul]; exact some_mul_zpow_mem_orbitParamSet m α (-(k : ℤ))
      · rw [h, neg_one_mul]; exact some_neg_mul_zpow_mem_orbitParamSet m α (-(k : ℤ))
    have hle := hv_param (some (s * δk)) hmem
    rw [inner_finTwo'', circleParam_some_zero, circleParam_some_one] at hle
    have hd : 1 + (s * δk) ^ 2 ≠ 0 := by positivity
    have hdiff : v 0 * (m / 2 + circleRadius m * ((1 - (s * δk) ^ 2) / (1 + (s * δk) ^ 2))) +
        v 1 * (circleRadius m * (2 * (s * δk) / (1 + (s * δk) ^ 2))) - 1 =
        2 * circleRadius m * δk * (-v 0 * δk + s * v 1) / (1 + (s * δk) ^ 2) := by
      rcases hs with rfl | rfl <;>
        (simp; field_simp [hd]; linear_combination 2 * (1 + δk ^ 2) * hv0_pair)
    have hnum : 2 * circleRadius m * δk * (-v 0 * δk + s * v 1) ≤ 0 :=
      (div_nonpos_iff.mp
        (by linarith :
          2 * circleRadius m * δk * (-v 0 * δk + s * v 1) / (1 + (s * δk) ^ 2) ≤ 0)).resolve_left
        (by intro h; linarith [show 0 < 1 + (s * δk) ^ 2 by positivity]) |>.1
    linarith [nonpos_of_mul_nonpos_right hnum
      (mul_pos (mul_pos zero_lt_two (circleRadius_pos m)) hδk_pos)]
  have hlim_zpow : Tendsto (fun k : ℕ ↦ orbitMultiplier m ^ (-(k : ℤ))) atTop (nhds 0) := by
    rw [show (fun k : ℕ ↦ orbitMultiplier m ^ (-(k : ℤ))) =
      fun k : ℕ ↦ (orbitMultiplier m ^ k)⁻¹ from funext fun k ↦ by rw [zpow_neg, zpow_natCast]]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_orbitMultiplier hm))
  have hlim : Tendsto (fun k : ℕ ↦ v 0 * (α * orbitMultiplier m ^ (-(k : ℤ)))) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ α * orbitMultiplier m ^ (-(k : ℤ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hlim_zpow
    simpa using tendsto_const_nhds.mul h0
  have hle1 : v 1 ≤ 0 := ge_of_tendsto' hlim (by simpa using h_step 1 (Or.inl rfl))
  have hle2 : -v 1 ≤ 0 := ge_of_tendsto' hlim (by simpa using h_step (-1) (Or.inr rfl))
  linarith

/-! ### Half-plane representation and self-polarity up to translation -/

/-- Half-plane representation:
$K_\alpha = \bigcap_{t \in \Lambda_\alpha}
\{x \in \mathbb{R}^2 : \langle q(t), x \rangle \le 1\}$. -/
theorem coe_infPolygonBody_eq_iInter_halfspace {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ((infPolygonBody hm hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋂ t ∈ orbitParamSet m α, {x : EuclideanSpace ℝ (Fin 2) | inner ℝ (dualParam m t) x ≤ 1} := by
  set K := infPolygonBody hm hα
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hx t ht
    exact inner_dualParam_le_one_of_mem_infPolygonBody hm hα ht hx
  · intro hx_all
    by_contra hx_not
    obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx_not
    have hu_pos : 0 < u := by
      simpa using hfK 0 (interior_subset (zero_mem_interior_infPolygonBody hm hα))
    set w : EuclideanSpace ℝ (Fin 2) := u⁻¹ • (InnerProductSpace.toDual ℝ _).symm f
    have hw_lt_K : ∀ y ∈ K, inner ℝ w y < 1 := fun y hy ↦ by
      dsimp [w]
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
        inv_mul_lt_iff₀ hu_pos, mul_one]
      exact hfK y hy
    have hw_gt_x : 1 < inner ℝ w x := by
      dsimp [w]
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
        lt_inv_mul_iff₀ hu_pos, mul_one]
      exact hfx
    set M := K.innerSupportFun w
    have hM_pos : 0 < M := by
      have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hw_gt_x; linarith
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.mem_nhds_iff.mp
          (mem_interior_iff_mem_nhds.mp (zero_mem_interior_infPolygonBody hm hα))
      let z : EuclideanSpace ℝ (Fin 2) := ((r / 2) * ‖w‖⁻¹) • w
      have hz_mem : z ∈ K := hr_ball (by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]
        exact half_lt_self hr_pos)
      have hzw : 0 < inner ℝ z w := by
        dsimp [z]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne; positivity
      exact hzw.trans_le (K.inner_le_innerSupportFun w hz_mem)
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun w
    have hM_lt_one : M < 1 := by
      have h0 : M = inner ℝ y₀ w := hy₀_eq.symm
      rw [h0, real_inner_comm]
      exact hw_lt_K y₀ hy₀_mem
    set v : EuclideanSpace ℝ (Fin 2) := M⁻¹ • w
    have hv_le : ∀ y ∈ K, inner ℝ v y ≤ 1 := fun y hy ↦ by
      dsimp [v]; rw [real_inner_smul_left, inv_mul_le_iff₀ hM_pos, mul_one, real_inner_comm]
      exact K.inner_le_innerSupportFun w hy
    have hv_one : ∃ y ∈ K, inner ℝ v y = 1 :=
      ⟨y₀, hy₀_mem, by dsimp [v]; rw [real_inner_smul_left, real_inner_comm, hy₀_eq,
        inv_mul_cancel₀ hM_pos.ne']⟩
    have hv_gt_x : 1 < inner ℝ v x := by
      dsimp [v]; rw [real_inner_smul_left, lt_inv_mul_iff₀ hM_pos, mul_one]
      exact hM_lt_one.trans hw_gt_x
    obtain ⟨t₀, ht₀, hvt₀⟩ := exists_param_inner_eq_one_of_support hm hα hv_le hv_one
    have hv_param : ∀ u ∈ orbitParamSet m α, inner ℝ v (circleParam m u) ≤ 1 := by
      intro u hu
      refine hv_le _ ?_
      change circleParam m u ∈ (infPolygonBody hm hα : Set (EuclideanSpace ℝ (Fin 2)))
      rw [coe_infPolygonBody]
      exact subset_convexHull ℝ (circleParam m '' orbitParamSet m α) ⟨u, hu, rfl⟩
    cases t₀ with
    | none =>
      have hv0 : v 0 = -m / 2 - circleRadius m := by
        rw [inner_finTwo'', circleParam_none_zero, circleParam_none_one, mul_zero,
          add_zero] at hvt₀
        have h1 : (-m / 2 - circleRadius m) * (m / 2 - circleRadius m) = 1 :=
          neg_half_sub_circleRadius_mul m
        have hsub0 : (v 0 - (-m / 2 - circleRadius m)) * (m / 2 - circleRadius m) = 0 := by
          linarith
        have hne0 : m / 2 - circleRadius m ≠ 0 := by
          have := two_mul_circleRadius_sub_pos m; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne0)
      have hv1 : v 1 = 0 := vertical_zero_of_none_support hm hα hv_param hv0
      have hv_eq : v = dualParam m none := by
        ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> simp [hv0, hv1]; ring
      have hx_le := hx_all none (none_mem_orbitParamSet m α)
      rw [← hv_eq] at hx_le; linarith
    | some τ =>
      by_cases hτ0 : τ = 0
      · subst hτ0
        have hv0 : v 0 = -m / 2 + circleRadius m := by
          rw [inner_finTwo'', circleParam_some_zero, circleParam_some_one] at hvt₀
          have hvt₀' : v 0 * (m / 2 + circleRadius m) = 1 := by simpa using hvt₀
          have h1 : (-m / 2 + circleRadius m) * (m / 2 + circleRadius m) = 1 :=
            neg_half_add_circleRadius_mul m
          have hsub0 : (v 0 - (-m / 2 + circleRadius m)) * (m / 2 + circleRadius m) = 0 := by
            linarith
          have hne0 : m / 2 + circleRadius m ≠ 0 := by
            have := two_mul_circleRadius_add_pos m; linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hne0)
        have hv1 : v 1 = 0 := vertical_zero_of_zero_support hm hα hv_param hv0
        have hv_eq : v = dualParam m (some 0) := by
          ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> simp [hv0, hv1]; ring
        have hx_le := hx_all (some 0) (some_zero_mem_orbitParamSet m α)
        rw [← hv_eq] at hx_le; linarith
      · set lam := orbitMultiplier m
        have hlam : 1 < lam := one_lt_orbitMultiplier hm
        have hlam_pos : 0 < lam := orbitMultiplier_pos hm
        set τ_prev := τ / lam
        set τ_next := lam * τ
        have hprev_mem : some τ_prev ∈ orbitParamSet m α :=
          some_div_orbitMultiplier_mem_orbitParamSet hm ht₀
        have hnext_mem : some τ_next ∈ orbitParamSet m α :=
          some_mul_orbitMultiplier_mem_orbitParamSet hm ht₀
        have hprev_ne : τ_prev ≠ 0 := div_ne_zero hτ0 hlam_pos.ne'
        set p0 := circleParam m (some τ)
        set p_prev := circleParam m (some τ_prev)
        set p_next := circleParam m (some τ_next)
        set q0 := dualParam m (some τ)
        set q_prev := dualParam m (some τ_prev)
        have hq0_p0 : inner ℝ q0 p0 = 1 := inner_dualParam_some_circleParam_some_self m τ
        have hq0_pnext : inner ℝ q0 p_next = 1 := inner_dualParam_some_circleParam_some_mul hm τ
        have hqprev_pprev : inner ℝ q_prev p_prev = 1 :=
          inner_dualParam_some_circleParam_some_self m τ_prev
        have hqprev_p0 : inner ℝ q_prev p0 = 1 := by
          have h := inner_dualParam_some_circleParam_some_mul hm τ_prev
          rwa [show orbitMultiplier m * τ_prev = τ from mul_div_cancel₀ τ hlam_pos.ne'] at h
        have hmul_prev : lam * τ_prev = τ := mul_div_cancel₀ τ hlam_pos.ne'
        have hqprev_pnext_lt : inner ℝ q_prev p_next < 1 := by
          refine inner_dualParam_some_circleParam_lt_one_of_ne hm hα hprev_mem hprev_ne
            hnext_mem ?_ ?_
          · intro heq
            have h1 := congrArg (fun z ↦ z * lam) (Option.some.inj heq)
            rw [div_mul_cancel₀ _ hlam_pos.ne'] at h1
            rcases mul_eq_zero.mp (by linarith : τ * (lam ^ 2 - 1) = 0) with h | h
            · exact hτ0 h
            · nlinarith
          · intro heq
            have hval := Option.some.inj heq
            rcases mul_eq_zero.mp
                (by linarith [show orbitMultiplier m * τ_prev = τ from hmul_prev] :
                  τ * (lam - 1) = 0) with h | h
            · exact hτ0 h
            · linarith
        have hq0_pprev_lt : inner ℝ q0 p_prev < 1 := by
          refine inner_dualParam_some_circleParam_lt_one_of_ne hm hα ht₀ hτ0 hprev_mem ?_ ?_
          · intro heq
            have h1 := congrArg (fun z ↦ z * lam) (Option.some.inj heq)
            rw [div_mul_cancel₀ _ hlam_pos.ne'] at h1
            rcases mul_eq_zero.mp (by linarith : τ * (lam - 1) = 0) with h | h
            · exact hτ0 h
            · linarith
          · intro heq
            have h1 := congrArg (fun z ↦ z * lam) (Option.some.inj heq)
            rw [div_mul_cancel₀ _ hlam_pos.ne'] at h1
            rcases mul_eq_zero.mp (by linarith : τ * (lam ^ 2 - 1) = 0) with h | h
            · exact hτ0 h
            · nlinarith
        set D := q_prev 0 * q0 1 - q_prev 1 * q0 0
        have hD_ne : D ≠ 0 := by
          intro hD0
          by_cases hq0_zero : q0 0 = 0 ∧ q0 1 = 0
          · have hq0_vec : q0 = 0 := by
              ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
                simp [hq0_zero.1, hq0_zero.2]
            rw [hq0_vec, inner_zero_left] at hq0_p0; norm_num at hq0_p0
          · have hrel : (q0 1) • q_prev - (q_prev 1) • q0 = 0 ∧
                (-(q0 0)) • q_prev + (q_prev 0) • q0 = 0 := by
              constructor <;> ext i <;> fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
                simp <;> linarith [hD0]
            have hq_eq : q_prev = q0 := by
              by_cases hq01 : q0 1 ≠ 0
              · have h1 := congrArg (fun z ↦ inner ℝ z p0) hrel.1
                rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
                  inner_zero_left, hqprev_p0, hq0_p0, mul_one, mul_one] at h1
                have hcoeff : q_prev 1 = q0 1 := by linarith
                have hcoeff0 : q_prev 0 = q0 0 := mul_right_cancel₀ hq01
                  (by linear_combination hD0 + q0 0 * hcoeff : q_prev 0 * q0 1 = q0 0 * q0 1)
                ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
                  simp [hcoeff0, hcoeff]
              · push Not at hq01
                have hq00 : q0 0 ≠ 0 := fun h ↦ hq0_zero ⟨h, hq01⟩
                have h2 := congrArg (fun z ↦ inner ℝ z p0) hrel.2
                rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                  inner_zero_left, hqprev_p0, hq0_p0, mul_one, mul_one] at h2
                have hcoeff : q_prev 0 = q0 0 := by linarith
                have hcoeff1 : q_prev 1 = q0 1 := mul_right_cancel₀ hq00
                  (by linear_combination -hD0 + q0 1 * hcoeff : q_prev 1 * q0 0 = q0 1 * q0 0)
                ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
                  simp [hcoeff, hcoeff1]
            rw [hq_eq] at hqprev_pnext_lt; linarith
        set a := (v 0 * q0 1 - v 1 * q0 0) / D
        set b := (q_prev 0 * v 1 - q_prev 1 * v 0) / D
        have haD : a * D = v 0 * q0 1 - v 1 * q0 0 := div_mul_cancel₀ _ hD_ne
        have hbD : b * D = q_prev 0 * v 1 - q_prev 1 * v 0 := div_mul_cancel₀ _ hD_ne
        have hv_comb : v = a • q_prev + b • q0 := by
          have h0 : v 0 = a * q_prev 0 + b * q0 0 := mul_right_cancel₀ hD_ne (by
            calc v 0 * D
                = q_prev 0 * (v 0 * q0 1 - v 1 * q0 0) +
                    q0 0 * (q_prev 0 * v 1 - q_prev 1 * v 0) := by dsimp [D]; ring
              _ = q_prev 0 * (a * D) + q0 0 * (b * D) := by rw [← haD, ← hbD]
              _ = (a * q_prev 0 + b * q0 0) * D := by ring)
          have h1 : v 1 = a * q_prev 1 + b * q0 1 := mul_right_cancel₀ hD_ne (by
            calc v 1 * D
                = q_prev 1 * (v 0 * q0 1 - v 1 * q0 0) +
                    q0 1 * (q_prev 0 * v 1 - q_prev 1 * v 0) := by dsimp [D]; ring
              _ = q_prev 1 * (a * D) + q0 1 * (b * D) := by rw [← haD, ← hbD]
              _ = (a * q_prev 1 + b * q0 1) * D := by ring)
          ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1]
        have hab_sum : a + b = 1 := by
          have h1 : inner ℝ v p0 = a * inner ℝ q_prev p0 + b * inner ℝ q0 p0 := by
            rw [hv_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rw [hvt₀, hqprev_p0, hq0_p0, mul_one, mul_one] at h1; exact h1.symm
        have ha_nonneg : 0 ≤ a := by
          have hle : inner ℝ v p_next ≤ 1 := hv_param (some τ_next) hnext_mem
          have h1 : inner ℝ v p_next = a * inner ℝ q_prev p_next + b * inner ℝ q0 p_next := by
            rw [hv_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rw [hq0_pnext, mul_one] at h1
          nlinarith [show a * (inner ℝ q_prev p_next - 1) ≤ 0 by linarith,
            sub_lt_zero.mpr hqprev_pnext_lt]
        have hb_nonneg : 0 ≤ b := by
          have hle : inner ℝ v p_prev ≤ 1 := hv_param (some τ_prev) hprev_mem
          have h1 : inner ℝ v p_prev = a * inner ℝ q_prev p_prev + b * inner ℝ q0 p_prev := by
            rw [hv_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          rw [hqprev_pprev, mul_one] at h1
          nlinarith [show b * (inner ℝ q0 p_prev - 1) ≤ 0 by linarith,
            sub_lt_zero.mpr hq0_pprev_lt]
        have hx_comb : inner ℝ v x = a * inner ℝ q_prev x + b * inner ℝ q0 x := by
          rw [hv_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith [hx_all (some τ_prev) hprev_mem, hx_all (some τ) ht₀]

/-- Self-polarity up to translation (Section 3.1): for every `m > 0` and `α > 0`,
$K_\alpha^\circ = K_\alpha - (m, 0)$. -/
theorem polarBody_infPolygonBody_eq {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    (infPolygonBody hm hα).polarBody (zero_mem_interior_infPolygonBody hm hα) =
      (-(m • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) +ᵥ
        infPolygonBody hm hα := by
  set K := infPolygonBody hm hα
  set s : EuclideanSpace ℝ (Fin 2) := m • EuclideanSpace.single 0 1
  set S := circleParam m '' orbitParamSet m α
  set Y := dualParam m '' orbitParamSet m α
  have hY_eq : Y = (-s) +ᵥ S := by
    ext y
    simp only [Y, S, mem_image, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
      dualParam_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by abel⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, ht, by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          congrArg (fun z ↦ -s + z) h⟩
  have hK_polar_Y : (K : Set (EuclideanSpace ℝ (Fin 2))) = InnerProductSpace.oneSidedPolar Y := by
    rw [coe_infPolygonBody_eq_iInter_halfspace hm hα]; ext x
    simp only [mem_iInter, mem_ofPred_eq, InnerProductSpace.mem_oneSidedPolar, Y, mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hs_mem_K : s ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    set R := circleRadius m
    have hR_pos : 0 < R := circleRadius_pos m
    have hR_inv : circleRadius m * (circleRadius m)⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'
    have habs : |m| / 2 < R := half_lt_circleRadius m
    have hm_le : m ≤ |m| := le_abs_self m
    have hneg_le : -m ≤ |m| := neg_le_abs m
    set wr : ℝ := (R + m / 2) / (2 * R)
    set wl : ℝ := (R - m / 2) / (2 * R)
    have hsum : wr + wl = 1 := by dsimp [wr, wl]; field_simp [hR_pos.ne']; ring
    have hcomb : wr • circleParam m (some 0) + wl • circleParam m none = s := by
      ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circleParam_some_zero,
          circleParam_none_zero, single_zero_apply'', ↓reduceIte, mul_one]
        dsimp [wr, wl, R]; field_simp [hR_pos.ne']; linear_combination m * 8 * hR_inv
      · simp [s]
    rw [coe_infPolygonBody, ← hcomb]
    exact (convex_convexHull ℝ S)
      (subset_convexHull ℝ S ⟨some 0, some_zero_mem_orbitParamSet m α, rfl⟩)
      (subset_convexHull ℝ S ⟨none, none_mem_orbitParamSet m α, rfl⟩)
      (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by positivity)) hsum
  have hconvY : convexHull ℝ Y = (-s) +ᵥ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    have himg : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
        (AffineEquiv.vaddConst ℝ (-s)).toAffineMap '' T = (-s) +ᵥ T := by
      intro T; ext z
      simp [AffineEquiv.vaddConst_apply, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    rw [hY_eq, coe_infPolygonBody, ← himg S, ← himg (convexHull ℝ S)]
    exact ((AffineEquiv.vaddConst ℝ (-s)).toAffineMap.image_convexHull S).symm
  have h0_convY : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ Y := by
    rw [hconvY, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, add_zero]; exact hs_mem_K
  have hconv_ins : convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin 2)) Y) = convexHull ℝ Y :=
    Subset.antisymm (convexHull_min (insert_subset h0_convY (subset_convexHull ℝ Y))
      (convex_convexHull ℝ Y)) (convexHull_mono (subset_insert 0 Y))
  have hcl_convY : closure (convexHull ℝ Y) = convexHull ℝ Y := by
    have hcl : IsClosed (convexHull ℝ Y) := by
      rw [hconvY]; exact (K.isCompact.vadd (-s)).isClosed
    exact hcl.closure_eq
  apply ConvexBody.ext
  rw [ConvexBody.coe_polarBody, hK_polar_Y, InnerProductSpace.oneSidedPolar_oneSidedPolar,
    hconv_ins, hcl_convY, hconvY, ConvexBody.coe_vadd]

/-- Distinctness of $K_1$ and $K_{\sqrt{\lambda}}$ for every `m > 0`. -/
theorem infPolygonBody_one_ne_sqrt_multiplier {m : ℝ} (hm : 0 < m) :
    infPolygonBody hm zero_lt_one ≠
      infPolygonBody hm (Real.sqrt_pos.mpr (orbitMultiplier_pos hm)) := by
  intro heq
  set lam := orbitMultiplier m
  set α2 := Real.sqrt lam
  have hlam : 1 < lam := one_lt_orbitMultiplier hm
  have hlam_pos : 0 < lam := orbitMultiplier_pos hm
  have hα2_pos : 0 < α2 := Real.sqrt_pos.mpr hlam_pos
  have hα2_sq : α2 ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hα2_gt_one : 1 < α2 := by nlinarith
  have hp1_mem : circleParam m (some 1) ∈
      ((infPolygonBody hm zero_lt_one : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_infPolygonBody]
    exact subset_convexHull ℝ _ ⟨some 1, by simpa using some_mul_zpow_mem_orbitParamSet m 1 0, rfl⟩
  rw [heq, coe_infPolygonBody_eq_iInter_halfspace hm hα2_pos] at hp1_mem
  simp only [mem_iInter, mem_ofPred_eq] at hp1_mem
  set τ := α2 * lam ^ (-1 : ℤ)
  have hle : inner ℝ (dualParam m (some τ)) (circleParam m (some 1)) ≤ 1 :=
    hp1_mem (some τ) (some_mul_zpow_mem_orbitParamSet m α2 (-1))
  have hτ_eq : τ = α2⁻¹ := by dsimp [τ]; rw [zpow_neg_one, ← hα2_sq]; field_simp [hα2_pos.ne']
  have hlamτ_eq : lam * τ = α2 := by rw [hτ_eq, ← hα2_sq]; field_simp [hα2_pos.ne']
  have hτ_lt_one : τ < 1 := by rw [hτ_eq]; exact inv_lt_one_of_one_lt₀ hα2_gt_one
  have hid := inner_dualParam_circleParam_some_some hm τ 1
  have hpos : 0 < circleRadius m * (2 * circleRadius m - m) *
      (τ - 1) * (1 - orbitMultiplier m * τ) / ((1 + τ ^ 2) * (1 + 1 ^ 2)) := by
    change 0 < circleRadius m * (2 * circleRadius m - m) *
      (τ - 1) * (1 - lam * τ) / ((1 + τ ^ 2) * (1 + 1 ^ 2))
    rw [hlamτ_eq]
    refine div_pos ?_ (by positivity)
    rw [show circleRadius m * (2 * circleRadius m - m) * (τ - 1) * (1 - α2) =
        (circleRadius m * (2 * circleRadius m - m)) * ((τ - 1) * (1 - α2)) by ring]
    exact mul_pos (mul_pos (circleRadius_pos m) (two_mul_circleRadius_sub_pos m))
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  linarith

private noncomputable def rotateToVec (s : EuclideanSpace ℝ (Fin 2)) (hs : s ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let m := ‖s‖
  let a := s 0 / m
  let b := s 1 / m
  have hm : m ≠ 0 := norm_ne_zero_iff.mpr hs
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b, m]
    have hnorm_sq : s 0 ^ 2 + s 1 ^ 2 = ‖s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_finTwo'']; ring
    field_simp [hm]; exact hnorm_sq
  { toFun := fun x ↦
      (a * x 0 - b * x 1) • EuclideanSpace.single 0 1 +
        (b * x 0 + a * x 1) • EuclideanSpace.single 1 1
    invFun := fun y ↦
      (a * y 0 + b * y 1) • EuclideanSpace.single 0 1 +
        (-b * y 0 + a * y 1) • EuclideanSpace.single 1 1
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun x ↦ by
      ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_apply'',
          single_one_apply'', Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero,
          zero_ne_one, zero_add]
        linear_combination x 0 * hab
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_apply'',
          single_one_apply'', Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero,
          zero_ne_one, zero_add]
        linear_combination x 1 * hab
    right_inv := fun y ↦ by
      ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_apply'',
          single_one_apply'', Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero,
          zero_ne_one, zero_add]
        linear_combination y 0 * hab
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_apply'',
          single_one_apply'', Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero,
          zero_ne_one, zero_add]
        linear_combination y 1 * hab
    norm_map' := fun x ↦ by
      dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq :
          ‖(a * x 0 - b * x 1) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
            (b * x 0 + a * x 1) • EuclideanSpace.single 1 1‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_finTwo'',
          inner_finTwo'']
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_zero_apply'',
          single_one_apply'', Fin.isValue, ↓reduceIte, mul_one, one_ne_zero, mul_zero, add_zero,
          zero_ne_one, zero_add]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * hab
      nlinarith [norm_nonneg x,
        norm_nonneg ((a * x 0 - b * x 1) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          (b * x 0 + a * x 1) • EuclideanSpace.single 1 1)] }

private lemma rotateToVec_smul_single_zero (s : EuclideanSpace ℝ (Fin 2)) (hs : s ≠ 0) :
    rotateToVec s hs (‖s‖ • EuclideanSpace.single 0 1) = s := by
  have hm : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [map_smul]
  ext i; fin_cases i
  · have h0 : (rotateToVec s hs (EuclideanSpace.single 0 1)) 0 = s 0 / ‖s‖ := by
      simp [rotateToVec]
    simp only [Fin.isValue, Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, h0]
    exact mul_div_cancel₀ _ hm
  · have h1 : (rotateToVec s hs (EuclideanSpace.single 0 1)) 1 = s 1 / ‖s‖ := by
      simp [rotateToVec]
    simp only [Fin.isValue, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, h1]
    exact mul_div_cancel₀ _ hm

/-- Subsection 3.2: for every nonzero shift $s \in \mathbb{R}^2$, there exist distinct convex
bodies $K_1 \ne K_2$ containing the origin in their interiors such that $K_1^\circ = K_1 - s$ and
$K_2^\circ = K_2 - s$. -/
theorem exists_ne_convexBody_polarBody_eq_vadd_finTwo {s : EuclideanSpace ℝ (Fin 2)} (hs : s ≠ 0) :
    ∃ (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK₁0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K₁ : Set _))
      (hK₂0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K₂ : Set _)),
      K₁ ≠ K₂ ∧ K₁.polarBody hK₁0 = (-s) +ᵥ K₁ ∧ K₂.polarBody hK₂0 = (-s) +ᵥ K₂ := by
  set m := ‖s‖
  have hm : 0 < m := norm_pos_iff.mpr hs
  set U := rotateToVec s hs
  set f := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hUs : U (m • EuclideanSpace.single 0 1) = s := rotateToVec_smul_single_zero s hs
  set L₁ := infPolygonBody hm zero_lt_one
  set L₂ := infPolygonBody hm (Real.sqrt_pos.mpr (orbitMultiplier_pos hm))
  have hL₁0 := zero_mem_interior_infPolygonBody hm zero_lt_one
  have hL₂0 := zero_mem_interior_infPolygonBody hm (Real.sqrt_pos.mpr (orbitMultiplier_pos hm))
  set K₁ := L₁.map f
  set K₂ := L₂.map f
  have hK₁0 := ConvexBody.zero_mem_interior_map_linearIsometryEquiv U hL₁0
  have hK₂0 := ConvexBody.zero_mem_interior_map_linearIsometryEquiv U hL₂0
  have hne : K₁ ≠ K₂ := by
    intro heq
    apply infPolygonBody_one_ne_sqrt_multiplier hm
    apply ConvexBody.ext; ext x
    constructor
    · intro hx
      have hmem : U x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← heq, ConvexBody.coe_map]; exact ⟨x, hx, rfl⟩
      rw [ConvexBody.coe_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact U.injective hyx ▸ hy
    · intro hx
      have hmem : U x ∈ (K₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [heq, ConvexBody.coe_map]; exact ⟨x, hx, rfl⟩
      rw [ConvexBody.coe_map] at hmem
      rcases hmem with ⟨y, hy, hyx⟩
      exact U.injective hyx ▸ hy
  have hpolar_map : ∀ (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _)),
      L.polarBody hL0 =
        (-(m • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) +ᵥ L →
      (L.map f).polarBody (ConvexBody.zero_mem_interior_map_linearIsometryEquiv U hL0) =
        (-s) +ᵥ L.map f := by
    intro L hL0 hL_polar
    rw [ConvexBody.polarBody_map_linearIsometryEquiv U L hL0, hL_polar]
    apply ConvexBody.ext; ext z
    simp only [ConvexBody.coe_map, ConvexBody.coe_vadd, mem_image,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨m • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) + x, hx, ?_⟩
      change U (m • EuclideanSpace.single 0 1 + x) = s + U x; rw [map_add, hUs]
    · rintro ⟨y, hy, hyz⟩
      refine ⟨-(m • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) + y,
        by simpa [add_assoc] using hy, ?_⟩
      change U (-(m • EuclideanSpace.single 0 1) + y) = z
      have hyz' : U y = s + z := hyz
      rw [map_add, map_neg, hUs, hyz', neg_add_cancel_left]
  exact ⟨K₁, K₂, hK₁0, hK₂0, hne,
    hpolar_map L₁ hL₁0 (polarBody_infPolygonBody_eq hm zero_lt_one),
    hpolar_map L₂ hL₂0
      (polarBody_infPolygonBody_eq hm (Real.sqrt_pos.mpr (orbitMultiplier_pos hm)))⟩

end

end Papers.arxiv_2609_12685
