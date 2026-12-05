module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Smooth Strongly Convex Calculus, Examples, Localization, and Block Gadget

Calculus of strong convexity and smoothness under averaging, first-order quadratic bounds,
coercive minimization and measurable ERM selectors, necessity of sub-Gaussian increments on
unbounded domains, regularized logistic/margin loss examples, integer localization, and the
two-dimensional block lower-bound gadget.

## Main declarations

- `Papers.arxiv_2605_07239.IsStronglyConvexSmooth.populationLoss`,
  `Papers.arxiv_2605_07239.IsStronglyConvexSmooth.empiricalLoss`,
  `Papers.arxiv_2605_07239.IsStronglyConvexSmooth.exists_hasLipschitzGrad`,
  `Papers.arxiv_2605_07239.IsStronglyConvexSmooth.first_order_bounds`,
  `Papers.arxiv_2605_07239.IsStronglyConvexSmooth.exists_isMinOn_closed`: calculus, first-order
  bounds, and coercive attainment for smooth strongly convex functions.
- `Papers.arxiv_2605_07239.exists_isERMSelector_linftyIntBall`,
  `Papers.arxiv_2605_07239.exists_isERMSelector_closed_convex`: measurable ERM selector existence
  on integer boxes $X_R^{(\infty)}$ and closed convex sets $K \subseteq \mathbb{R}^d$.
- `Papers.arxiv_2605_07239.sc_unbounded_no_increment_excess_prob_gt`,
  `Papers.arxiv_2605_07239.sc_unbounded_optSampleComplexity_eq_top`: necessity of the
  sub-Gaussian increment assumption.
- `Papers.arxiv_2605_07239.regularizedLogisticLoss`,
  `Papers.arxiv_2605_07239.isStronglyConvexSmooth_regularizedLogisticLoss`,
  `Papers.arxiv_2605_07239.not_lipschitzWith_regularizedLogisticLoss`,
  `Papers.arxiv_2605_07239.mem_scDistributionClass_regularizedLogisticLoss`,
  `Papers.arxiv_2605_07239.regularizedMarginLoss`,
  `Papers.arxiv_2605_07239.isStronglyConvexSmooth_regularizedMarginLoss`,
  `Papers.arxiv_2605_07239.mem_scDistributionClass_regularizedMarginLoss`: non-Lipschitz
  regularized logistic and margin loss remarks.
- `Papers.arxiv_2605_07239.sc_integer_localization`: $O(\sqrt{d \bar{\kappa} + s/\mu})$
  sublevel-set localization on $X_R^{(\infty)}$.
- `Papers.arxiv_2605_07239.scBlockGadget`, `Papers.arxiv_2605_07239.scBlockDecoder`,
  `Papers.arxiv_2605_07239.scBlockOptPoint`,
  `Papers.arxiv_2605_07239.scBlockGadget_properties`: 2D block gadget for the lower bound.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Section 5: `IsStronglyConvexSmooth` calculus and ERM
  selectors.
- Remark 5.1:
  `sc_unbounded_no_increment_excess_prob_gt`, `sc_unbounded_optSampleComplexity_eq_top`.
- Remark 5.3: `regularizedLogisticLoss`,
  `regularizedMarginLoss`, and their smoothness / non-Lipschitzness / increment theorems.
- Lemma E.1: `sc_integer_localization`.
- Lemma E.4: `scBlockGadget_properties`.

## Formalization Notes

None.
-/
public section
open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Papers.arxiv_2605_07239

/-! ### 1. Smooth Strongly Convex Calculus, Coercivity, and Measurable ERM Selectors -/

/-- Population averaging preserves $\mu$-strong convexity and $L$-smoothness (`L507-508`). -/
lemma IsStronglyConvexSmooth.populationLoss {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : Measure Z} [IsProbabilityMeasure D]
    (hint : ∀ x, Integrable (f x) D) (hf : ∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) :
    IsStronglyConvexSmooth μ L (Papers.arxiv_2605_07239.populationLoss f D) := by
  have havg (Φ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hΦ : ∀ x, Integrable (Φ x) D)
      (hc : ∀ z, ConvexOn ℝ univ (Φ · z)) : ConvexOn ℝ univ (fun x ↦ ∫ z, Φ x z ∂D) := ⟨convex_univ,
    fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]; rw [← integral_const_mul a, ← integral_const_mul b,
        ← integral_add ((hΦ x).const_mul a) ((hΦ y).const_mul b)]
      exact integral_mono (hΦ (a • x + b • y)) (((hΦ x).const_mul a).add ((hΦ y).const_mul b))
        fun z ↦ by simpa [smul_eq_mul] using (hc z).2 (mem_univ x) (mem_univ y) ha hb hab⟩
  rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]; constructor
  · convert havg (fun x z ↦ f x z - μ / 2 * ‖x‖ ^ 2)
      (fun x ↦ (hint x).sub (integrable_const _))
      (fun z ↦ strongConvexOn_iff_convex.mp (isStronglyConvexSmooth_iff.mp (hf z)).1) using 1
    ext w; rw [populationLoss_apply, integral_sub (hint w) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  · convert havg (fun x z ↦ L / 2 * ‖x‖ ^ 2 - f x z)
      (fun x ↦ (integrable_const _).sub (hint x))
      (fun z ↦ (isStronglyConvexSmooth_iff.mp (hf z)).2) using 1
    ext w; rw [populationLoss_apply, integral_sub (integrable_const _) (hint w), integral_const,
      probReal_univ, one_smul]

/-- Empirical averaging preserves $\mu$-strong convexity and $L$-smoothness (`L507-508`). -/
lemma IsStronglyConvexSmooth.empiricalLoss {d m : ℕ} {Z : Type*} (hm : 0 < m) {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} (S : Fin m → Z)
    (hf : ∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) :
    IsStronglyConvexSmooth μ L (Papers.arxiv_2605_07239.empiricalLoss f S) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have havg (Φ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (hc : ∀ z, ConvexOn ℝ univ (Φ · z)) :
      ConvexOn ℝ univ (fun x ↦ (m : ℝ)⁻¹ * ∑ i, Φ x (S i)) := ⟨convex_univ,
    fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      calc (m : ℝ)⁻¹ * ∑ i, Φ (a • x + b • y) (S i)
          ≤ (m : ℝ)⁻¹ * ∑ i, (a * Φ x (S i) + b * Φ y (S i)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              simpa [smul_eq_mul] using (hc (S i)).2 (mem_univ x) (mem_univ y) ha hb hab)
              (by positivity)
        _ = a * ((m : ℝ)⁻¹ * ∑ i, Φ x (S i)) + b * ((m : ℝ)⁻¹ * ∑ i, Φ y (S i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring⟩
  rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]; constructor
  · convert havg (fun x z ↦ f x z - μ / 2 * ‖x‖ ^ 2)
      (fun z ↦ strongConvexOn_iff_convex.mp (isStronglyConvexSmooth_iff.mp (hf z)).1) using 1
    ext w; rw [empiricalLoss_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_ne]
  · convert havg (fun x z ↦ L / 2 * ‖x‖ ^ 2 - f x z)
      (fun z ↦ (isStronglyConvexSmooth_iff.mp (hf z)).2) using 1
    ext w; rw [empiricalLoss_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_ne]

/-- Every $\mu$-strongly convex, $L$-smooth $h : \mathbb{R}^d \to \mathbb{R}$ ($0 < \mu \le L$) has
an $L$-Lipschitz Fréchet gradient satisfying. -/
theorem IsStronglyConvexSmooth.exists_hasLipschitzGrad {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsStronglyConvexSmooth μ L h) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ x, HasFDerivAt h (innerSL ℝ (g x)) x) ∧ TauCeti.HasLipschitzGrad L h g ∧ Continuous h ∧
      (∀ x y, μ / 2 * ‖y - x‖ ^ 2 ≤ h y - h x - ⟪g x, y - x⟫) ∧
      (∀ x y, h y - h x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL; obtain ⟨hh_sc, hh_sm⟩ := isStronglyConvexSmooth_iff.mp hh
  have hconv : ConvexOn ℝ univ h := hh_sc.convexOn fun _ ↦ by positivity
  have hex (x : _) : ∃ gx, ∀ v, 0 ≤ h (x + v) - h x - ⟪gx, v⟫ ∧
      h (x + v) - h x - ⟪gx, v⟫ ≤ L / 2 * ‖v‖ ^ 2 := by
    obtain ⟨p₁, hp₁⟩ := hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
    obtain ⟨p₂, hp₂⟩ := hh_sm.exists_forall_add_inner_le isOpen_univ (mem_univ x)
    have hsum_v (v : _) : 0 ≤ L / 2 * ‖v‖ ^ 2 + ⟪v, L • x - p₁ - p₂⟫ := by
      have h1 := hp₁ (x + v) (mem_univ _); have h2 := hp₂ (x + v) (mem_univ _)
      simp only [add_sub_cancel_left] at h1 h2; rw [norm_add_sq_real x v] at h2
      linarith [show ⟪v, L • x - p₁ - p₂⟫ = L * ⟪x, v⟫ - ⟪v, p₁⟫ - ⟪v, p₂⟫ by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, real_inner_comm v x]]
    let w := L • x - p₁ - p₂; have ht := hsum_v ((-(1 / L)) • w)
    rw [show L / 2 * ‖(-(1 / L)) • w‖ ^ 2 = 1 / (2 * L) * ‖w‖ ^ 2 by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hL.ne'],
      real_inner_smul_left, real_inner_self_eq_norm_sq] at ht
    have hw0 : w = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm (by
      have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * L)
      linarith [show 2 * L * (1 / (2 * L) * ‖w‖ ^ 2 + -(1 / L) * ‖w‖ ^ 2) = -‖w‖ ^ 2 by
        field_simp [hL.ne']; ring]) (sq_nonneg _)
    refine ⟨p₁, fun v ↦ ⟨by have h1 := hp₁ (x + v) (mem_univ _)
                            rw [add_sub_cancel_left, real_inner_comm p₁ v] at h1; linarith, ?_⟩⟩
    have h2 := hp₂ (x + v) (mem_univ _); simp only [add_sub_cancel_left] at h2
    have hp₂_eq : p₂ = L • x - p₁ := by
      have := sub_eq_zero.mp hw0; abel_nf at this ⊢; exact this.symm
    rw [hp₂_eq, inner_sub_right, inner_smul_right, real_inner_comm x v, real_inner_comm p₁ v,
      norm_add_sq_real x v] at h2; linarith
  choose g hg_spec using hex
  have hsand (x y : _) : 0 ≤ h y - h x - ⟪g x, y - x⟫ ∧
      h y - h x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2 := by
    simpa [add_sub_cancel] using hg_spec x (y - x)
  have hfderiv (x : _) : HasFDerivAt h (innerSL ℝ (g x)) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [ball_mem_nhds 0 (div_pos (mul_pos two_pos hε) hL)] with v hv
    rw [mem_ball_zero_iff] at hv; have hb := hg_spec x v
    rw [Real.norm_eq_abs, innerSL_apply_apply, abs_of_nonneg hb.1]
    exact (by simpa [sq, mul_assoc] using hb.2 : _ ≤ (L / 2 * ‖v‖) * ‖v‖).trans
      (mul_le_mul_of_nonneg_right (by linarith [(lt_div_iff₀ hL).mp hv]) (norm_nonneg v))
  have hlip_grad (x y : _) : ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    have hbreg (u w : _) : ‖g w - g u‖ ^ 2 ≤ 2 * L * (h w - h u - ⟪g u, w - u⟫) := by
      let st := (-(1 / L)) • (g w - g u); have hlow := (hsand u (w + st)).1
      have hupp := (hg_spec w st).2
      rw [show w + st - u = (w - u) + st by abel, inner_add_right] at hlow
      have hin2 : ⟪g w, st⟫ - ⟪g u, st⟫ = -(1 / L) * ‖g w - g u‖ ^ 2 := by
        rw [← inner_sub_left]; dsimp [st]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hns : L / 2 * ‖st‖ ^ 2 = 1 / (2 * L) * ‖g w - g u‖ ^ 2 := by
        dsimp [st]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hL.ne']
      have hdiff_le : 1 / (2 * L) * ‖g w - g u‖ ^ 2 ≤ h w - h u - ⟪g u, w - u⟫ := by
        have hstep := show (1 / L) * ‖g w - g u‖ ^ 2 - 1 / (2 * L) * ‖g w - g u‖ ^ 2 =
          1 / (2 * L) * ‖g w - g u‖ ^ 2 by ring
        linarith
      have hm := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ 2 * L)
      linarith [show 2 * L * (1 / (2 * L) * ‖g w - g u‖ ^ 2) = ‖g w - g u‖ ^ 2 by
        field_simp [hL.ne']]
    have h1 := hbreg x y; have h2 := hbreg y x; rw [norm_sub_rev (g x) (g y)] at h2
    have hsq : ‖g y - g x‖ ^ 2 ≤ L * ‖g y - g x‖ * ‖y - x‖ := by
      nlinarith [real_inner_le_norm (g y - g x) (y - x), show (h y - h x - ⟪g x, y - x⟫) +
        (h x - h y - ⟪g y, x - y⟫) = ⟪g y - g x, y - x⟫ by
        rw [show x - y = -(y - x) by abel, inner_neg_right, inner_sub_left]; ring]
    rw [norm_sub_rev (g x) (g y), norm_sub_rev x y]
    rcases eq_or_lt_of_le (norm_nonneg (g y - g x)) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left (by nlinarith : ‖g y - g x‖ * ‖g y - g x‖ ≤
        ‖g y - g x‖ * (L * ‖y - x‖)) hpos
  have hLip : TauCeti.HasLipschitzGrad L h g := ⟨hL.le, hfderiv, hlip_grad⟩
  exact ⟨g, hfderiv, hLip, hLip.continuous,
    fun x y ↦ by linarith [hh_sc.add_inner_add_half_le_of_hasFDerivAt (hfderiv x) y],
    fun x y ↦ (hsand x y).2⟩

/-- Alias exposing the first-order quadratic sandwich bounds. -/
theorem IsStronglyConvexSmooth.first_order_bounds {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsStronglyConvexSmooth μ L h) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ x, HasFDerivAt h (innerSL ℝ (g x)) x) ∧ TauCeti.HasLipschitzGrad L h g ∧ Continuous h ∧
      (∀ x y, μ / 2 * ‖y - x‖ ^ 2 ≤ h y - h x - ⟪g x, y - x⟫) ∧
      (∀ x y, h y - h x - ⟪g x, y - x⟫ ≤ L / 2 * ‖y - x‖ ^ 2) := hh.exists_hasLipschitzGrad hμ hμL

/-- Coercive attainment on any nonempty closed subset $C \subseteq \mathbb{R}^d$. -/
theorem IsStronglyConvexSmooth.exists_isMinOn_closed {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsStronglyConvexSmooth μ L h)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) :
    ∃ xStar ∈ C, IsMinOn h C xStar := by
  obtain ⟨g, -, -, hcont, hlow, -⟩ := hh.exists_hasLipschitzGrad hμ hμL; obtain ⟨c₀, hc₀⟩ := hC_ne
  let B : ℝ := max (‖c₀‖ ^ 2) ((4 / μ) * max 0 (h c₀ - h 0 + ‖g 0‖ ^ 2 / μ + 1))
  have hB_nn : 0 ≤ B := (sq_nonneg ‖c₀‖).trans (le_max_left _ _)
  have hc₀_S : c₀ ∈ C ∩ closedBall 0 √B :=
    ⟨hc₀, mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (le_max_left _ _))⟩
  obtain ⟨xStar, hxStar_S, hmin_S⟩ :=
    ((isCompact_closedBall 0 √B).inter_left hC_closed).exists_isMinOn ⟨c₀, hc₀_S⟩ hcont.continuousOn
  refine ⟨xStar, hxStar_S.1, fun x hxC ↦ ?_⟩; by_cases hx_ball : x ∈ closedBall 0 √B
  · exact hmin_S ⟨hxC, hx_ball⟩
  · have hx_sq : B < ‖x‖ ^ 2 := by
      have hnot : √B < ‖x‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hx_ball)
      nlinarith [Real.sq_sqrt hB_nn, Real.sqrt_nonneg B]
    have hlb0 := hlow 0 x; rw [sub_zero] at hlb0
    have hyoung : ‖g 0‖ * ‖x‖ ≤ μ / 4 * ‖x‖ ^ 2 + ‖g 0‖ ^ 2 / μ := by
      have := div_nonneg (sq_nonneg (μ / 2 * ‖x‖ - ‖g 0‖)) hμ.le
      linarith [show (μ / 2 * ‖x‖ - ‖g 0‖) ^ 2 / μ =
        μ / 4 * ‖x‖ ^ 2 - ‖g 0‖ * ‖x‖ + ‖g 0‖ ^ 2 / μ by field_simp [hμ.ne']; ring]
    have hB_ge : (4 / μ) * (h c₀ - h 0 + ‖g 0‖ ^ 2 / μ + 1) ≤ B :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans (le_max_right _ _)
    have hm := mul_lt_mul_of_pos_left (hB_ge.trans_lt hx_sq) (by positivity : 0 < μ / 4)
    have hc : μ / 4 * (4 / μ * (h c₀ - h 0 + ‖g 0‖ ^ 2 / μ + 1)) =
        h c₀ - h 0 + ‖g 0‖ ^ 2 / μ + 1 := by field_simp [hμ.ne']
    exact (hmin_S hc₀_S).trans
      (by linarith [abs_real_inner_le_norm (g 0) x, neg_abs_le ⟪g 0, x⟫] : h c₀ < h x).le

lemma isClosed_intLattice (d : ℕ) : IsClosed (intLattice d) := by
  have hrc : IsClosed (range (Int.cast : ℤ → ℝ)) := by
    rw [← isOpen_compl_iff, show (range (Int.cast : ℤ → ℝ))ᶜ = ⋃ z : ℤ, Ioo (z : ℝ) ((z : ℝ) + 1) by
      ext r; simp only [mem_compl_iff, mem_range, not_exists, mem_iUnion, mem_Ioo]
      refine ⟨fun h ↦ ⟨⌊r⌋, lt_of_le_of_ne (Int.floor_le r) (h ⌊r⌋), Int.lt_floor_add_one r⟩, ?_⟩
      rintro ⟨z, hz1, hz2⟩ w rfl; have := (Int.cast_lt (R := ℝ)).mp hz1
      have : w < z + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      omega]; exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  rw [show intLattice d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      range (Int.cast : ℤ → ℝ) by ext x; simp [mem_intLattice_iff, eq_comm]]
  exact isClosed_iInter fun i ↦ hrc.preimage (PiLp.continuous_apply 2 _ i)

lemma countable_intLattice (d : ℕ) : (intLattice d).Countable := by
  rw [show intLattice d = range (fun z : Fin d → ℤ ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)) by
    ext x; simp only [mem_intLattice_iff, mem_range]
    exact ⟨fun hx ↦ ⟨fun i ↦ (hx i).choose, by ext i; exact ((hx i).choose_spec).symm⟩,
      by rintro ⟨z, rfl⟩ i; exact ⟨z i, rfl⟩⟩]; exact countable_range _

lemma isClosed_eBoxBall (d : ℕ) (R : ℝ≥0∞) : IsClosed (eBoxBall d R) := by
  by_cases htop : R = ⊤; · simp [htop]
  · rw [show eBoxBall d R = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ R.toReal} by
      ext x; simp [mem_eBoxBall_iff, ENNReal.ofReal_le_iff_le_toReal htop]]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

lemma convex_eBoxBall (d : ℕ) (R : ℝ≥0∞) : Convex ℝ (eBoxBall d R) := by
  by_cases htop : R = ⊤; · simp [htop, convex_univ]
  · intro x hx y hy a b ha hb hab; rw [mem_eBoxBall_iff] at hx hy ⊢; intro i
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    have hxi := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hx i)
    have hyi := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hy i)
    calc |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ ≤ a * R.toReal + b * R.toReal := by gcongr
      _ = R.toReal := by rw [← add_mul, hab, one_mul]

lemma isClosed_linftyIntBall (d : ℕ) (R : ℝ≥0∞) : IsClosed (linftyIntBall d R) :=
  linftyIntBall_def d R ▸ (isClosed_eBoxBall d R).inter (isClosed_intLattice d)
lemma countable_linftyIntBall (d : ℕ) (R : ℝ≥0∞) : (linftyIntBall d R).Countable :=
  linftyIntBall_def d R ▸ (countable_intLattice d).mono inter_subset_right

private lemma exists_measurable_seq_selector {E Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    {m : ℕ} {f : E → Z → ℝ} (hmeas : ∀ x, Measurable (f x)) (e : ℕ → E) (ε : ℝ)
    (hex : ∀ S : Fin m → Z, ∃ n, ∀ k, empiricalLoss f S (e n) ≤ empiricalLoss f S (e k) + ε) :
    ∃ sel : (Fin m → Z) → E, Measurable sel ∧ (∀ S, sel S ∈ range e) ∧
      ∀ S k, empiricalLoss f S (sel S) ≤ empiricalLoss f S (e k) + ε := by
  classical
  have hm_emp (x : E) : Measurable (fun S : Fin m → Z ↦ empiricalLoss f S x) := by
    simp only [empiricalLoss_apply]; exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ (hmeas x).comp (measurable_pi_apply i))
  let P (S : Fin m → Z) (n : ℕ) : Prop := ∀ k, empiricalLoss f S (e n) ≤ empiricalLoss f S (e k) + ε
  have hPm (n : ℕ) : MeasurableSet {S : Fin m → Z | P S n} := by
    rw [show {S | P S n} = ⋂ k, {S | empiricalLoss f S (e n) ≤ empiricalLoss f S (e k) + ε} by
      ext S; simp [P]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le (hm_emp (e n)) ((hm_emp (e k)).add_const _)
  have hfind : Measurable (fun S : Fin m → Z ↦ Nat.find (hex S)) := measurable_to_countable'
    fun n ↦ by
      rw [show (fun S ↦ Nat.find (hex S)) ⁻¹' {n} = {S | P S n} ∩ ⋂ j : Fin n, ({S | P S j}ᶜ) by
        ext S; simp only [mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_inter_iff,
          mem_ofPred_eq, mem_iInter, mem_compl_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j j.isLt⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ h2 ⟨k, hk⟩⟩⟩]
      exact (hPm n).inter (MeasurableSet.iInter fun j ↦ (hPm j).compl)
  exact ⟨fun S ↦ e (Nat.find (hex S)), (measurable_of_countable e).comp hfind,
    fun _ ↦ mem_range_self _, fun S k ↦ Nat.find_spec (hex S) k⟩

/-- Existence of a measurable ERM selector over the countable integer box $X_R^{(\infty)}$. -/
theorem exists_isERMSelector_linftyIntBall {d m : ℕ} {Z : Type*} [MeasurableSpace Z] {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hm : 0 < m) (R : ℝ≥0∞) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hmeas : ∀ x, Measurable (f x)) (hf : ∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) :
    ∃ hatX, IsERMSelector (linftyIntBall d R) f m hatX := by
  obtain ⟨e, he⟩ := (countable_linftyIntBall d R).exists_eq_range ⟨0, zero_mem_linftyIntBall d R⟩
  obtain ⟨sel, hsel_m, hsel_r, hsel_le⟩ := exists_measurable_seq_selector hmeas e 0 fun S ↦ by
    obtain ⟨xStar, hxStar, hmin⟩ := (IsStronglyConvexSmooth.empiricalLoss hm S
      hf).exists_isMinOn_closed hμ hμL ⟨0, zero_mem_linftyIntBall d R⟩ (isClosed_linftyIntBall d R)
    rw [he] at hxStar; obtain ⟨n, rfl⟩ := hxStar
    exact ⟨n, fun k ↦ by simpa using hmin (he.symm ▸ mem_range_self k)⟩
  refine ⟨sel, ?_⟩; rw [isERMSelector_iff, isProperRule_iff]
  refine ⟨⟨hsel_m, fun S ↦ he ▸ hsel_r S⟩, fun S x hx ↦ ?_⟩
  rw [he] at hx; obtain ⟨k, rfl⟩ := hx; simpa using hsel_le S k

/-- Existence of a measurable ERM selector over any nonempty closed convex $K \subseteq
\mathbb{R}^d$. -/
theorem exists_isERMSelector_closed_convex {d m : ℕ} {Z : Type*} [MeasurableSpace Z] {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hm : 0 < m) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hmeas : ∀ x, Measurable (f x))
    (hf : ∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) :
    ∃ hatX, IsERMSelector K f m hatX := by
  choose hatX hhat_mem hhat_min using fun S : Fin m → Z ↦
    (IsStronglyConvexSmooth.empiricalLoss hm S hf).exists_isMinOn_closed hμ hμL hK_ne hK_closed
  have : Nonempty K := hK_ne.to_subtype
  let dSeq (n : ℕ) : EuclideanSpace ℝ (Fin d) := (TopologicalSpace.denseSeq K n : _)
  have hdSeq_K (n : ℕ) : dSeq n ∈ K := (TopologicalSpace.denseSeq K n).2
  have hdSeq_inf (S : Fin m → Z) {η : ℝ} (hη : 0 < η) :
      ∃ n, empiricalLoss f S (dSeq n) < empiricalLoss f S (hatX S) + η := by
    obtain ⟨_, -, -, hcont, -, -⟩ :=
      (IsStronglyConvexSmooth.empiricalLoss hm S hf).exists_hasLipschitzGrad hμ hμL
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := hatX S)) η hη
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_dist_lt
      ⟨hatX S, hhat_mem S⟩ hδ_pos
    have hlt : |empiricalLoss f S (dSeq n) - empiricalLoss f S (hatX S)| < η := by
      simpa [Real.dist_eq] using hδ (by simpa [dSeq, Subtype.dist_eq, dist_comm] using hn)
    exact ⟨n, by linarith [abs_lt.mp hlt]⟩
  choose approx happrox_m happrox_r happrox_le using fun k : ℕ ↦
    exists_measurable_seq_selector hmeas dSeq (1 / ((k : ℝ) + 1)) fun S ↦ by
      obtain ⟨n, hn⟩ := hdSeq_inf S (show 0 < 1 / ((k : ℝ) + 1) by positivity)
      exact ⟨n, fun j ↦ by
        have : empiricalLoss f S (hatX S) ≤ empiricalLoss f S (dSeq j) := hhat_min S (hdSeq_K j)
        linarith⟩
  have happrox_lim (S : Fin m → Z) : Tendsto (fun k ↦ approx k S) atTop (𝓝 (hatX S)) := by
    have hsc_K : StrongConvexOn K μ (empiricalLoss f S) := ⟨hK_conv, fun x _ y _ a b ha hb hab ↦
      (isStronglyConvexSmooth_iff.mp
        (IsStronglyConvexSmooth.empiricalLoss hm S hf)).1.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    have hval_le (k : ℕ) :
        empiricalLoss f S (approx k S) - empiricalLoss f S (hatX S) ≤ 1 / ((k : ℝ) + 1) :=
      le_of_forall_pos_lt_add fun η hη ↦ by
        obtain ⟨j, hj⟩ := hdSeq_inf S hη; linarith [happrox_le k S j]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ ↦ √(2 / (μ * ((k : ℝ) + 1))))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := happrox_r k S; have hmem_k : approx k S ∈ K := hn ▸ hdSeq_K n
      have hle := (hsc_K.half_mul_norm_sub_sq_le_of_isMinOn (hhat_mem S) (hhat_min S) hmem_k).trans
        (hval_le k)
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (mul_pos hμ (by positivity))).mpr ?_)
      have hm1 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * ((k : ℝ) + 1))
      linarith [show ‖approx k S - hatX S‖ ^ 2 * (μ * ((k : ℝ) + 1)) =
        2 * ((k : ℝ) + 1) * (μ / 2 * ‖approx k S - hatX S‖ ^ 2) by ring,
        show 2 * ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 2 by field_simp]
    · have h0 : Tendsto (fun k : ℕ ↦ 2 / (μ * ((k : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop hμ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0; rwa [Real.sqrt_zero] at hsqrt
  refine ⟨hatX, ?_⟩; rw [isERMSelector_iff, isProperRule_iff]
  exact ⟨⟨measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr happrox_lim), hhat_mem⟩,
    hhat_min⟩

/-! ### 2. Remark 5.1: Necessity of Sub-Gaussian Increments on Unbounded Domains -/

/-- **Remark 5.1** (`\label{rem:sc-increment-necessity}`, two-point obstruction). -/
theorem sc_unbounded_no_increment_excess_prob_gt {μ ε δ : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} (hm : 0 < m) {A : (Fin m → ℝ) → ℝ} (hA : Measurable A) :
    ∃ D : Measure ℝ, IsProbabilityMeasure D ∧
      (∀ x : ℝ, Integrable (fun z ↦ μ / 2 * (x - z) ^ 2) D) ∧
      δ < (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → ℝ |
        ∃ x : ℝ, ε < populationLoss (fun y z ↦ μ / 2 * (y - z) ^ 2) D (A S) -
          populationLoss (fun y z ↦ μ / 2 * (y - z) ^ 2) D x} := by
  let f₁ (y z : ℝ) : ℝ := μ / 2 * (y - z) ^ 2; let r : ℝ := δ ^ (1 / (m : ℝ)); let p := (r + 1) / 2
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hδ0 _
  have hr_lt1 : r < 1 := Real.rpow_lt_one hδ0.le hδ1 (by positivity)
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hq_pos : 0 < 1 - p := by dsimp [p]; linarith
  have hpm_gt : δ < p ^ m := by
    have hrm : r ^ m = δ := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
    exact hrm ▸ pow_lt_pow_left₀ (by dsimp [p]; linarith) hr_pos.le hm.ne'
  let S₀ : Fin m → ℝ := fun _ ↦ 0; let step : ℝ := (⌈2 * √(ε / μ)⌉₊ : ℝ); let θ : ℝ := A S₀ + step
  have hθ_dist : ε < μ / 2 * (A S₀ - θ) ^ 2 := by
    have hge : 2 * √(ε / μ) ≤ step := Nat.le_ceil _
    have h1 : (2 * √(ε / μ)) ^ 2 ≤ (A S₀ - θ) ^ 2 := by
      dsimp [θ]; nlinarith [Real.sqrt_nonneg (ε / μ)]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ μ / 2)
    linarith [show μ / 2 * (2 ^ 2 * (ε / μ)) = 2 * ε by field_simp [hμ.ne']]
  let z₁ : ℝ := θ / (1 - p)
  let D : Measure ℝ :=
    ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac z₁
  have hD_prob : IsProbabilityMeasure D := ⟨by
    simp only [D, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le hq_pos.le, add_sub_cancel, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure D := hD_prob; let P := Measure.pi fun _ : Fin m ↦ D
  have hD_int (x : ℝ) : Integrable (f₁ x) D :=
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  have hpop_eq (y : ℝ) : populationLoss f₁ D y - populationLoss f₁ D θ = μ / 2 * (y - θ) ^ 2 := by
    have hval (w : ℝ) :
        populationLoss f₁ D w = p * (μ / 2 * w ^ 2) + (1 - p) * (μ / 2 * (w - z₁) ^ 2) := by
      simp only [populationLoss_apply, D]
      rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac _ 0, integral_dirac _ z₁]
      simp [f₁, smul_eq_mul, ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq_pos.le]
    rw [hval y, hval θ]; linear_combination μ * (θ - y) * (mul_div_cancel₀ θ hq_pos.ne')
  let Good : Set (Fin m → ℝ) := {S | ∀ x, populationLoss f₁ D (A S) - populationLoss f₁ D x ≤ ε}
  have hGood_eq : Good = {S | μ / 2 * (A S - θ) ^ 2 ≤ ε} := by
    ext S; simp only [Good, mem_ofPred_eq]; exact ⟨fun h ↦ by linarith [h θ, hpop_eq (A S)],
      fun h x ↦ by linarith [hpop_eq x, hpop_eq (A S), show 0 ≤ μ / 2 * (x - θ) ^ 2 by positivity]⟩
  have hGood_meas : MeasurableSet Good := hGood_eq ▸
    measurableSet_le (measurable_const.mul ((hA.sub_const θ).pow_const 2)) measurable_const
  have hS₀_not : S₀ ∉ Good := by rw [hGood_eq]; exact not_le.mpr hθ_dist
  have hsing_eq : ({S₀} : Set (Fin m → ℝ)) = Set.pi univ (fun _ ↦ ({0} : Set ℝ)) := by
    ext S; simp [S₀, funext_iff]
  have hsing_meas : MeasurableSet ({S₀} : Set (Fin m → ℝ)) :=
    hsing_eq ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hpi_sing : p ^ m ≤ P.real {S₀} := by
    have hd0 : Measure.dirac (0 : ℝ) {0} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
    have hD0 : ENNReal.ofReal p ≤ D {0} := by
      simp only [D, add_apply, smul_apply, hd0, smul_eq_mul, mul_one]; exact le_self_add
    have hprod : ENNReal.ofReal (p ^ m) ≤ P {S₀} := by
      rw [hsing_eq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hp_pos.le]; exact pow_le_pow_left' hD0 m
    have := ENNReal.toReal_mono (measure_ne_top _ _) hprod
    rwa [ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at this
  refine ⟨D, hD_prob, hD_int, ?_⟩
  change δ < P.real {S | ∃ x, ε < populationLoss f₁ D (A S) - populationLoss f₁ D x}
  rw [show {S | ∃ x, ε < populationLoss f₁ D (A S) - populationLoss f₁ D x} = Goodᶜ by
      ext S; simp only [Good, mem_ofPred_eq, mem_compl_iff, not_forall, not_le],
    probReal_compl_eq_one_sub hGood_meas]
  have hGood_le : P.real Good ≤ 1 - p ^ m :=
    (measureReal_mono (show Good ⊆ {S₀}ᶜ from fun _ hS hEq ↦
      hS₀_not (mem_singleton_iff.mp hEq ▸ hS))).trans
      ((probReal_compl_eq_one_sub hsing_meas).trans_le (by linarith))
  linarith

/-- **Remark 5.1** (`\label{rem:sc-increment-necessity}`, sample complexity divergence). -/
theorem sc_unbounded_optSampleComplexity_eq_top {μ ε δ : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ z : ℝ, IsStronglyConvexSmooth μ μ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ μ / 2 * (x 0 - z) ^ 2)) ∧
    optSampleComplexity (univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun x (z : ℝ) ↦ μ / 2 * (x 0 - z) ^ 2) ε δ
      {D : Measure ℝ | IsProbabilityMeasure D ∧
        ∀ x : EuclideanSpace ℝ (Fin 1), Integrable (fun z ↦ μ / 2 * (x 0 - z) ^ 2) D} = ⊤ := by
  let f₀ (w z : ℝ) : ℝ := μ / 2 * (w - z) ^ 2
  let f (x : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ := f₀ (x 0) z
  have hnorm1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hf_sc (z : ℝ) : IsStronglyConvexSmooth μ μ (fun x ↦ f x z) := by
    rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]
    refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩,
      ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩ <;>
    · simp only [f, f₀, hnorm1, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      obtain rfl := eq_sub_of_add_eq' hab; linarith
  refine ⟨hf_sc, ?_⟩; rw [optSampleComplexity_def, iInf_eq_top]; intro m; rw [iInf_eq_top]
  intro hOpt; rw [isOptSampleSize_iff] at hOpt; obtain ⟨hm, A, hA_prop, hopt⟩ := hOpt
  rw [isProperRule_iff] at hA_prop
  obtain ⟨D, hD_prob, hD_int, hgt⟩ := sc_unbounded_no_increment_excess_prob_gt hμ hε hδ0 hδ1 hm
    (show Measurable (fun S : Fin m → ℝ ↦ (A S) 0) from
      (PiLp.continuous_apply 2 _ 0).measurable.comp hA_prop.1)
  have : IsProbabilityMeasure D := hD_prob; have hint (x : _) : Integrable (f x) D := hD_int _
  have hle := hopt D ⟨hD_prob, hint⟩; let P := Measure.pi fun _ : Fin m ↦ D
  have hFD_sc := IsStronglyConvexSmooth.populationLoss hint hf_sc
  obtain ⟨_, -, -, hcont_FD, -, -⟩ := hFD_sc.exists_hasLipschitzGrad hμ le_rfl
  obtain ⟨xStar, hxStar, hmin_FD⟩ :=
    hFD_sc.exists_isMinOn_closed hμ le_rfl ⟨0, mem_univ 0⟩ isClosed_univ
  let Good : Set (Fin m → ℝ) := {S | ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))),
    populationLoss f D (A S) - populationLoss f D x ≤ ε}
  have hGood_meas : MeasurableSet Good := by
    rw [show Good = {S | populationLoss f D (A S) - populationLoss f D xStar ≤ ε} by
      ext S; exact excessLoss_le_iff_of_isMinOn hxStar hmin_FD (A S) ε]
    exact measurableSet_le ((hcont_FD.measurable.comp hA_prop.1).sub_const _) measurable_const
  have hBad_sub : {S | ∃ y, ε < populationLoss f₀ D ((A S) 0) - populationLoss f₀ D y} ⊆ Goodᶜ := by
    intro S hS_ex hS
    rcases hS_ex with ⟨y, hy⟩
    let xy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ y)
    have hxy : populationLoss f D xy = populationLoss f₀ D y := by
      simp [populationLoss_apply, f, xy]
    have hAS : populationLoss f D (A S) = populationLoss f₀ D ((A S) 0) := by
      simp [populationLoss_apply, f]
    have hleS := hS xy (mem_univ xy)
    rw [hAS, hxy] at hleS
    exact not_le.mpr hy hleS
  have hBad_le : P.real {S | ∃ y, ε < populationLoss f₀ D ((A S) 0) - populationLoss f₀ D y} ≤
      1 - P.real Good := (measureReal_mono hBad_sub).trans_eq (probReal_compl_eq_one_sub hGood_meas)
  change 1 - δ ≤ P.real Good at hle; change δ < P.real _ at hgt; linarith

/-! ### 3. Remark 5.3: Regularized Logistic Loss with Bounded Features -/

/-- Regularized logistic sample loss. -/
noncomputable def regularizedLogisticLoss {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ab : EuclideanSpace ℝ (Fin d) × Bool) : ℝ :=
  μ / 2 * ‖x‖ ^ 2 + Real.log (1 + Real.exp (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫))
lemma regularizedLogisticLoss_def {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ab : EuclideanSpace ℝ (Fin d) × Bool) : regularizedLogisticLoss μ x ab = μ / 2 * ‖x‖ ^ 2 +
      Real.log (1 + Real.exp (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫)) := by rfl
@[simp] lemma regularizedLogisticLoss_apply {d : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ab : EuclideanSpace ℝ (Fin d) × Bool) : regularizedLogisticLoss μ x ab = μ / 2 * ‖x‖ ^ 2 +
      Real.log (1 + Real.exp (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫)) := by rfl

private lemma hasDerivAt_logistic1D (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t)) (Real.exp u / (1 + Real.exp u)) u := by
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
  simpa [div_eq_mul_inv] using hexp.log (by positivity)
private lemma hasDerivAt_logistic1D_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t))
      (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
  have hpos : 1 + Real.exp u ≠ 0 := by positivity
  exact ((Real.hasDerivAt_exp u).div hd hpos).congr_deriv (by field_simp [hpos]; ring)
private lemma continuous_logistic1D : Continuous (fun u : ℝ ↦ Real.log (1 + Real.exp u)) :=
  Continuous.log (by fun_prop) fun _ ↦ by positivity
private lemma convexOn_logistic1D : ConvexOn ℝ univ (fun u : ℝ ↦ Real.log (1 + Real.exp u)) :=
  convexOn_of_hasDerivWithinAt2_nonneg convex_univ continuous_logistic1D.continuousOn
    (fun u _ ↦ (hasDerivAt_logistic1D u).hasDerivWithinAt)
    (fun u _ ↦ (hasDerivAt_logistic1D_deriv u).hasDerivWithinAt) fun _ _ ↦ by positivity
private lemma convexOn_quad_sub_logistic1D :
    ConvexOn ℝ univ (fun u : ℝ ↦ u ^ 2 / 8 - Real.log (1 + Real.exp u)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (((continuous_id.pow 2).div_const 8).sub continuous_logistic1D).continuousOn
    (fun u _ ↦ (((((hasDerivAt_id' u).pow 2).div_const 8).congr_deriv (by ring)).sub
      (hasDerivAt_logistic1D u)).hasDerivWithinAt)
    (fun u _ ↦ (((by simpa using (hasDerivAt_id' u).div_const 4 :
      HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) u)).sub
      (hasDerivAt_logistic1D_deriv u)).hasDerivWithinAt) fun u _ ↦ ?_
  have : Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (1 - Real.exp u)]
  linarith
private lemma lipschitzWith_logistic1D : LipschitzWith 1 (fun u : ℝ ↦ Real.log (1 + Real.exp u)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_logistic1D t).hasDerivWithinAt)
      (fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
                    exact div_le_one_of_le₀ (by linarith) (by positivity))
      convex_univ (mem_univ v) (mem_univ u)
    simpa [Real.dist_eq] using h

/-- **Remark 5.3** (`\label{rem:sc-logistic-example}`, smoothness and strong convexity). -/
theorem isStronglyConvexSmooth_regularizedLogisticLoss {d : ℕ} (μ : ℝ) {M : ℝ}
    {ab : EuclideanSpace ℝ (Fin d) × Bool} (hab : ‖ab.1‖ ≤ M) :
    IsStronglyConvexSmooth μ (μ + M ^ 2 / 4) (fun x ↦ regularizedLogisticLoss μ x ab) := by
  let s : ℝ := if ab.2 then (1 : ℝ) else -1; let w := (-s) • ab.1
  have hw_norm : ‖w‖ ≤ M := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rwa [this, one_mul]
  let Lmap : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin d)) w
  have hLmap_eq (x : _) : Lmap x = -s * ⟪ab.1, x⟫ := by simp [Lmap, w, real_inner_comm]
  rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]; constructor
  · refine (convexOn_logistic1D.comp_linearMap Lmap).congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [regularizedLogisticLoss_apply, hLmap_eq x]; ring
  · have hc2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (M ^ 2 * ‖x‖ ^ 2 - (Lmap x) ^ 2) / 8) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, map_add, map_smul]
      have hcs : |Lmap (x - y)| ≤ M * ‖x - y‖ := (abs_real_inner_le_norm w (x - y)).trans
        (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))
      have hsq_le : (Lmap x - Lmap y) ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
        simpa [map_sub, mul_pow] using (show (Lmap (x - y)) ^ 2 ≤ (M * ‖x - y‖) ^ 2 by
          nlinarith [le_abs_self (Lmap (x - y)), neg_le_of_abs_le hcs])
      have hvar : a * ((M ^ 2 * ‖x‖ ^ 2 - (Lmap x) ^ 2) / 8) +
          b * ((M ^ 2 * ‖y‖ ^ 2 - (Lmap y) ^ 2) / 8) -
          (M ^ 2 * ‖a • x + b • y‖ ^ 2 - (a * Lmap x + b * Lmap y) ^ 2) / 8 =
          a * b * (M ^ 2 * ‖x - y‖ ^ 2 - (Lmap x - Lmap y) ^ 2) / 8 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, norm_sub_sq_real x y]
        obtain rfl := eq_sub_of_add_eq' hab; ring
      linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hsq_le))
        (by norm_num : (0 : ℝ) ≤ 8)]⟩
    refine ((convexOn_quad_sub_logistic1D.comp_linearMap Lmap).add hc2).congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [regularizedLogisticLoss_apply, hLmap_eq x]; ring

/-- **Remark 5.3** (`\label{rem:sc-logistic-example}`, non-Lipschitzness). -/
theorem not_lipschitzWith_regularizedLogisticLoss {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (ab : EuclideanSpace ℝ (Fin d) × Bool) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ regularizedLogisticLoss μ x ab) := by
  rintro ⟨K, hLip⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = ⟨0, hd⟩ then (1 : ℝ) else 0)
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  set f₀ := regularizedLogisticLoss μ 0 ab
  have h0_nn : 0 ≤ f₀ := by
    rw [show f₀ = regularizedLogisticLoss μ 0 ab from rfl, regularizedLogisticLoss_apply,
      norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    exact Real.log_nonneg (le_add_of_nonneg_right (Real.exp_nonneg _))
  have hnum_pos : 0 < (K : ℝ) + f₀ + 1 := by linarith [K.coe_nonneg]
  let t : ℝ := 2 * ((K : ℝ) + f₀ + 1) / μ + 1
  have ht1 : 1 < t := by dsimp [t]; linarith [div_pos (mul_pos two_pos hnum_pos) hμ]
  have ht_pos : 0 < t := zero_lt_one.trans ht1; have hdist := hLip.dist_le_mul (t • e₀) 0
  rw [Real.dist_eq, dist_zero_right, norm_smul, he₀_norm, mul_one,
    Real.norm_of_nonneg ht_pos.le] at hdist
  have hupp : regularizedLogisticLoss μ (t • e₀) ab ≤ f₀ + (K : ℝ) * t := by
    linarith [le_abs_self (regularizedLogisticLoss μ (t • e₀) ab - f₀)]
  have hlow : μ / 2 * t ^ 2 ≤ regularizedLogisticLoss μ (t • e₀) ab := by
    rw [regularizedLogisticLoss_apply, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    linarith [Real.log_nonneg (le_add_of_nonneg_right (Real.exp_nonneg
      (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, t • e₀⟫)))]
  have hm := mul_lt_mul_of_pos_left
    (show 2 * ((K : ℝ) + f₀ + 1) / μ < t by dsimp [t]; linarith) (by positivity : 0 < μ / 2 * t)
  have hc : μ / 2 * t * (2 * ((K : ℝ) + f₀ + 1) / μ) = ((K : ℝ) + f₀ + 1) * t := by
    field_simp [hμ.ne']
  nlinarith [mul_nonneg h0_nn (sub_nonneg.mpr ht1.le)]

/-- **Remark 5.3** (`\label{rem:sc-logistic-example}`, sub-Gaussian increments). -/
theorem mem_scDistributionClass_regularizedLogisticLoss {d : ℕ} (μ : ℝ) {M : ℝ}
    {D : Measure (EuclideanSpace ℝ (Fin d) × Bool)} [IsProbabilityMeasure D]
    (hab : ∀ᵐ ab ∂D, ‖ab.1‖ ≤ M) :
    D ∈ scDistributionClass univ (regularizedLogisticLoss μ) M := by
  have : (ae D).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero D)
  obtain ⟨ab₀, hab₀⟩ := hab.exists; have hM : 0 ≤ M := (norm_nonneg ab₀.1).trans hab₀
  let logPart (x : EuclideanSpace ℝ (Fin d)) (ab : EuclideanSpace ℝ (Fin d) × Bool) : ℝ :=
    Real.log (1 + Real.exp (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫))
  have hmeas_l (x : _) : Measurable (logPart x) := by
    have hs : Measurable (fun ab : EuclideanSpace ℝ (Fin d) × Bool ↦
        if ab.2 then (1 : ℝ) else -1) :=
      (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp measurable_snd
    have hin : Measurable (fun ab : EuclideanSpace ℝ (Fin d) × Bool ↦ ⟪ab.1, x⟫) :=
      (Continuous.inner continuous_id continuous_const).measurable.comp measurable_fst
    exact lipschitzWith_logistic1D.continuous.measurable.comp (hs.neg.mul hin)
  have hdiff_le (x y : _) : ∀ᵐ ab ∂D, |logPart x ab - logPart y ab| ≤ M * ‖x - y‖ := by
    filter_upwards [hab] with ab hnorm; let s : ℝ := if ab.2 then (1 : ℝ) else -1
    have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hl : |logPart x ab - logPart y ab| ≤ |(-s * ⟪ab.1, x⟫) - (-s * ⟪ab.1, y⟫)| := by
      have hd := lipschitzWith_logistic1D.dist_le_mul (-s * ⟪ab.1, x⟫) (-s * ⟪ab.1, y⟫)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd; exact hd
    refine hl.trans ?_; rw [show (-s * ⟪ab.1, x⟫) - (-s * ⟪ab.1, y⟫) = -s * ⟪ab.1, x - y⟫ by
      rw [inner_sub_right]; ring, abs_mul, abs_neg, hs1, one_mul]
    exact (abs_real_inner_le_norm ab.1 (x - y)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hint_l (x : _) : Integrable (logPart x) D := by
    refine Integrable.of_mem_Icc (Real.log 2 - M * ‖x‖) (Real.log 2 + M * ‖x‖)
      (hmeas_l x).aemeasurable ?_
    filter_upwards [hdiff_le x 0] with ab h0
    have hl0 : logPart 0 ab = Real.log 2 := by
      simp only [logPart, inner_zero_right, mul_zero, Real.exp_zero]; norm_num
    rw [hl0, sub_zero] at h0
    exact ⟨by linarith [(abs_sub_le_iff.mp h0).2], by linarith [(abs_sub_le_iff.mp h0).1]⟩
  rw [mem_scDistributionClass_iff, hasSubgaussianIncrement_iff]
  refine ⟨inferInstance, fun x ↦ (integrable_const _).add (hint_l x), fun x _ y _ ↦ ?_⟩
  let R : ℝ := M * ‖x - y‖
  have hsubg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    ((hmeas_l x).sub (hmeas_l y)).aemeasurable
    (by filter_upwards [hdiff_le x y] with ab hxy; exact abs_le.mp hxy :
      ∀ᵐ ab ∂D, logPart x ab - logPart y ab ∈ Icc (-R) R)
  have hparam : (‖R - -R‖₊ / 2) ^ 2 = Real.toNNReal (M ^ 2 * ‖x - y‖ ^ 2) := by
    ext; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      sub_neg_eq_add, Real.coe_toNNReal _ (by positivity : 0 ≤ M ^ 2 * ‖x - y‖ ^ 2)]
    rw [abs_of_nonneg (by positivity : 0 ≤ R + R)]; dsimp [R]; ring_nf
  rw [hparam] at hsubg
  have hpop_eq (w : _) : populationLoss (regularizedLogisticLoss μ) D w =
      μ / 2 * ‖w‖ ^ 2 + ∫ ab, logPart w ab ∂D := by
    rw [populationLoss_apply, show regularizedLogisticLoss μ w =
        fun ab ↦ μ / 2 * ‖w‖ ^ 2 + logPart w ab from rfl,
      integral_add (integrable_const _) (hint_l w), integral_const, probReal_univ, one_smul]
  refine hsubg.congr (ae_of_all D fun ab ↦ ?_); dsimp only [Pi.sub_apply]
  rw [integral_sub (hint_l x) (hint_l y), hpop_eq x, hpop_eq y]
  dsimp [logPart, regularizedLogisticLoss]; ring

/-- Regularized convex margin loss
$f(\mathbf{x}; (\mathbf{a}, b)) = \frac{\mu}{2}\|\mathbf{x}\|_2^2 +
\ell(-b \langle \mathbf{a}, \mathbf{x} \rangle)$. -/
noncomputable def regularizedMarginLoss {d : ℕ} (μ : ℝ) (ℓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ab : EuclideanSpace ℝ (Fin d) × Bool) : ℝ :=
  μ / 2 * ‖x‖ ^ 2 + ℓ (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫)

lemma regularizedMarginLoss_def {d : ℕ} (μ : ℝ) (ℓ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ab : EuclideanSpace ℝ (Fin d) × Bool) : regularizedMarginLoss μ ℓ x ab =
      μ / 2 * ‖x‖ ^ 2 + ℓ (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫) := by rfl

@[simp] lemma regularizedMarginLoss_apply {d : ℕ} (μ : ℝ) (ℓ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ab : EuclideanSpace ℝ (Fin d) × Bool) :
    regularizedMarginLoss μ ℓ x ab =
      μ / 2 * ‖x‖ ^ 2 + ℓ (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫) := by rfl

/-- **Remark 5.3** (`\label{rem:sc-logistic-example}`, general $\beta$-smooth convex margin
loss): if $\ell$ is convex and $\beta$-smooth with $\beta \ge 0$ and $\|\mathbf{a}\|_2 \le M$,
then $\mathbf{x} \mapsto \frac{\mu}{2}\|\mathbf{x}\|_2^2 + \ell(-b\langle \mathbf{a}, \mathbf{x}
\rangle)$ is $\mu$-strongly convex and $(\mu + \beta M^2)$-smooth. -/
theorem isStronglyConvexSmooth_regularizedMarginLoss {d : ℕ} (μ : ℝ) {β M : ℝ} (hβ : 0 ≤ β)
    {ℓ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ℓ)
    (hsmooth : ConvexOn ℝ univ (fun u : ℝ ↦ β / 2 * u ^ 2 - ℓ u))
    {ab : EuclideanSpace ℝ (Fin d) × Bool} (hab : ‖ab.1‖ ≤ M) :
    IsStronglyConvexSmooth μ (μ + β * M ^ 2) (fun x ↦ regularizedMarginLoss μ ℓ x ab) := by
  let s : ℝ := if ab.2 then (1 : ℝ) else -1; let w := (-s) • ab.1
  have hw_norm : ‖w‖ ≤ M := by
    dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rwa [this, one_mul]
  let Lmap : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin d)) w
  have hLmap_eq (x : _) : Lmap x = -s * ⟪ab.1, x⟫ := by simp [Lmap, w, real_inner_comm]
  rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]; constructor
  · refine (hconv.comp_linearMap Lmap).congr fun x _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [regularizedMarginLoss_apply, hLmap_eq x]; ring
  · have hc2 : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦
        β / 2 * (M ^ 2 * ‖x‖ ^ 2 - (Lmap x) ^ 2)) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, map_add, map_smul]
      have hcs : |Lmap (x - y)| ≤ M * ‖x - y‖ := (abs_real_inner_le_norm w (x - y)).trans
        (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))
      have hsq_le : (Lmap x - Lmap y) ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
        simpa [map_sub, mul_pow] using (show (Lmap (x - y)) ^ 2 ≤ (M * ‖x - y‖) ^ 2 by
          nlinarith [le_abs_self (Lmap (x - y)), neg_le_of_abs_le hcs])
      have hvar : a * (β / 2 * (M ^ 2 * ‖x‖ ^ 2 - (Lmap x) ^ 2)) +
          b * (β / 2 * (M ^ 2 * ‖y‖ ^ 2 - (Lmap y) ^ 2)) -
          β / 2 * (M ^ 2 * ‖a • x + b • y‖ ^ 2 - (a * Lmap x + b * Lmap y) ^ 2) =
          a * b * (β / 2 * (M ^ 2 * ‖x - y‖ ^ 2 - (Lmap x - Lmap y) ^ 2)) := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, norm_sub_sq_real x y]
        obtain rfl := eq_sub_of_add_eq' hab; ring
      linarith [mul_nonneg (mul_nonneg ha hb)
        (mul_nonneg (div_nonneg hβ two_pos.le) (sub_nonneg.mpr hsq_le))]⟩
    refine ((hsmooth.comp_linearMap Lmap).add hc2).congr fun x _ ↦ ?_
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [regularizedMarginLoss_apply, hLmap_eq x]; ring

/-- **Remark 5.3** (`\label{rem:sc-logistic-example}`, sub-Gaussian increments for general
$\rho$-Lipschitz margin loss): if $\ell$ is $\rho$-Lipschitz and $\|\mathbf{a}\|_2 \le M$
$D$-almost surely, then $D$ satisfies the $(\rho M)$-sub-Gaussian increment condition. -/
theorem mem_scDistributionClass_regularizedMarginLoss {d : ℕ} (μ : ℝ) {ρ : ℝ≥0} {M : ℝ}
    {ℓ : ℝ → ℝ} (hLip : LipschitzWith ρ ℓ)
    {D : Measure (EuclideanSpace ℝ (Fin d) × Bool)} [IsProbabilityMeasure D]
    (hab : ∀ᵐ ab ∂D, ‖ab.1‖ ≤ M) :
    D ∈ scDistributionClass univ (regularizedMarginLoss μ ℓ) ((ρ : ℝ) * M) := by
  have : (ae D).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero D)
  obtain ⟨ab₀, hab₀⟩ := hab.exists; have hM : 0 ≤ M := (norm_nonneg ab₀.1).trans hab₀
  let margPart (x : EuclideanSpace ℝ (Fin d)) (ab : EuclideanSpace ℝ (Fin d) × Bool) : ℝ :=
    ℓ (-(if ab.2 then (1 : ℝ) else -1) * ⟪ab.1, x⟫)
  have hmeas_m (x : _) : Measurable (margPart x) := by
    have hs : Measurable (fun ab : EuclideanSpace ℝ (Fin d) × Bool ↦
        if ab.2 then (1 : ℝ) else -1) :=
      (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp measurable_snd
    have hin : Measurable (fun ab : EuclideanSpace ℝ (Fin d) × Bool ↦ ⟪ab.1, x⟫) :=
      (Continuous.inner continuous_id continuous_const).measurable.comp measurable_fst
    exact hLip.continuous.measurable.comp (hs.neg.mul hin)
  have hdiff_le (x y : _) : ∀ᵐ ab ∂D, |margPart x ab - margPart y ab| ≤ (ρ : ℝ) * M * ‖x - y‖ := by
    filter_upwards [hab] with ab hnorm; let s : ℝ := if ab.2 then (1 : ℝ) else -1
    have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hl : |margPart x ab - margPart y ab| ≤
        (ρ : ℝ) * |(-s * ⟪ab.1, x⟫) - (-s * ⟪ab.1, y⟫)| := by
      have hd := hLip.dist_le_mul (-s * ⟪ab.1, x⟫) (-s * ⟪ab.1, y⟫)
      rwa [Real.dist_eq, Real.dist_eq] at hd
    refine hl.trans ?_; rw [show (-s * ⟪ab.1, x⟫) - (-s * ⟪ab.1, y⟫) = -s * ⟪ab.1, x - y⟫ by
      rw [inner_sub_right]; ring, abs_mul, abs_neg, hs1, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ab.1 (x - y)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) ρ.coe_nonneg
  have hint_m (x : _) : Integrable (margPart x) D := by
    refine Integrable.of_mem_Icc (ℓ 0 - (ρ : ℝ) * M * ‖x‖) (ℓ 0 + (ρ : ℝ) * M * ‖x‖)
      (hmeas_m x).aemeasurable ?_
    filter_upwards [hdiff_le x 0] with ab h0
    have hm0 : margPart 0 ab = ℓ 0 := by simp [margPart]
    rw [hm0, sub_zero] at h0
    exact ⟨by linarith [(abs_sub_le_iff.mp h0).2], by linarith [(abs_sub_le_iff.mp h0).1]⟩
  rw [mem_scDistributionClass_iff, hasSubgaussianIncrement_iff]
  refine ⟨inferInstance, fun x ↦ (integrable_const _).add (hint_m x), fun x _ y _ ↦ ?_⟩
  let R : ℝ := (ρ : ℝ) * M * ‖x - y‖
  have hsubg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    ((hmeas_m x).sub (hmeas_m y)).aemeasurable
    (by filter_upwards [hdiff_le x y] with ab hxy; exact abs_le.mp hxy :
      ∀ᵐ ab ∂D, margPart x ab - margPart y ab ∈ Icc (-R) R)
  have hparam : (‖R - -R‖₊ / 2) ^ 2 = Real.toNNReal (((ρ : ℝ) * M) ^ 2 * ‖x - y‖ ^ 2) := by
    ext; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      sub_neg_eq_add, Real.coe_toNNReal _ (by positivity : 0 ≤ ((ρ : ℝ) * M) ^ 2 * ‖x - y‖ ^ 2)]
    rw [abs_of_nonneg (by positivity : 0 ≤ R + R)]; dsimp [R]; ring_nf
  rw [hparam] at hsubg
  have hpop_eq (w : _) : populationLoss (regularizedMarginLoss μ ℓ) D w =
      μ / 2 * ‖w‖ ^ 2 + ∫ ab, margPart w ab ∂D := by
    rw [populationLoss_apply, show regularizedMarginLoss μ ℓ w =
        fun ab ↦ μ / 2 * ‖w‖ ^ 2 + margPart w ab from rfl,
      integral_add (integrable_const _) (hint_m w), integral_const, probReal_univ, one_smul]
  refine hsubg.congr (ae_of_all D fun ab ↦ ?_); dsimp only [Pi.sub_apply]
  rw [integral_sub (hint_m x) (hint_m y), hpop_eq x, hpop_eq y]
  dsimp [margPart, regularizedMarginLoss]; ring

/-! ### 4. Lemma E.1: Integer Localization for Smooth Strongly Convex Objectives -/

/-- **Lemma E.1**: Suboptimality $\le s$ over $X_R^{(\infty)}$
implies $\|\mathbf{x} - \mathbf{x}^\star\|_2 \le 2\sqrt{d\min\{\kappa, \lfloor R \rfloor^2\} +
s / \mu}$. -/
theorem sc_integer_localization {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {R : ℝ≥0∞} (hR : 1 ≤ R) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsStronglyConvexSmooth μ L F)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ linftyIntBall d R)
    (hmin : IsMinOn F (linftyIntBall d R) xStar)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ linftyIntBall d R)
    {s : ℝ} (hs : 0 ≤ s) (hsub : F x - F xStar ≤ s) :
    ‖x - xStar‖ ≤ 2 * √((d : ℝ) * effectiveKappa (L / μ) R + s / μ) := by
  have hL : 0 < L := hμ.trans_le hμL; have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have heff_nn : 0 ≤ effectiveKappa (L / μ) R := zero_le_one.trans (one_le_effectiveKappa hκ1 hR)
  let rBox : ℝ := (⌊R.toReal⌋₊ : ℝ); let R_box : ℝ≥0∞ := if R = ⊤ then ⊤ else ENNReal.ofReal rBox
  have hbox_iff {y : EuclideanSpace ℝ (Fin d)} (htop : R ≠ ⊤) :
      y ∈ eBoxBall d R_box ↔ ∀ j, |y j| ≤ rBox := by
    rw [show R_box = ENNReal.ofReal rBox by simp [R_box, htop],
      mem_eBoxBall_ofReal_iff (Nat.cast_nonneg _)]
  have hsub_box : linftyIntBall d R ⊆ eBoxBall d R_box := fun y hy ↦ by
    by_cases htop : R = ⊤; · simp [R_box, htop]
    · rw [hbox_iff htop]; rw [mem_linftyIntBall_iff] at hy; intro j; obtain ⟨zj, hzj⟩ := hy.2 j
      have habs_le : |y j| ≤ R.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hy.1 j)
      have hy_abs : ∃ w : ℕ, |y j| = (w : ℝ) := by
        obtain ⟨w, rfl | rfl⟩ := Int.eq_nat_or_neg zj <;>
          exact ⟨w, by simp [hzj, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) w)]⟩
      obtain ⟨w, hw⟩ := hy_abs; exact hw ▸ Nat.cast_le.mpr (Nat.le_floor (hw ▸ habs_le))
  obtain ⟨g, hfderiv, -, -, hlow, hupp⟩ := hF.exists_hasLipschitzGrad hμ hμL
  obtain ⟨u, hu_box, hmin_u⟩ := hF.exists_isMinOn_closed hμ hμL
    ⟨0, zero_mem_eBoxBall d R_box⟩ (isClosed_eBoxBall d R_box)
  have hF_conv : ConvexOn ℝ univ F :=
    (isStronglyConvexSmooth_iff.mp hF).1.convexOn fun _ ↦ by positivity
  have hvar_u : ∀ y ∈ eBoxBall d R_box, 0 ≤ ⟪g u, y - u⟫ :=
    (TauCeti.isMinOn_iff_forall_inner_grad_nonneg (convex_eBoxBall d R_box) hF_conv hu_box
      (hfderiv u)).mp hmin_u
  have hqg_u (y : _) (hy : y ∈ eBoxBall d R_box) : μ / 2 * ‖y - u‖ ^ 2 ≤ F y - F u := by
    linarith [hlow u y, hvar_u y hy]
  let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (⌊u j + 1 / 2⌋ : ℝ))
  have hq_dist (j : Fin d) : |q j - u j| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (u j + 1 / 2)], by linarith [Int.floor_le (u j + 1 / 2)]⟩
  have hq_int_fixed (j : Fin d) (z : ℤ) (huj : u j = (z : ℝ)) : q j = u j := by
    have h1 : z - 1 < ⌊u j + 1 / 2⌋ := (Int.cast_lt (R := ℝ)).mp
      (by push_cast; linarith [Int.lt_floor_add_one (u j + 1 / 2)])
    have h2 : ⌊u j + 1 / 2⌋ < z + 1 := (Int.cast_lt (R := ℝ)).mp
      (by push_cast; linarith [Int.floor_le (u j + 1 / 2)])
    rw [PiLp.toLp_apply, show ⌊u j + 1 / 2⌋ = z by omega, huj]
  have hq_mem : q ∈ linftyIntBall d R := by
    rw [mem_linftyIntBall_iff]; refine ⟨fun j ↦ ?_, fun j ↦ ⟨⌊u j + 1 / 2⌋, rfl⟩⟩
    by_cases htop : R = ⊤; · simp [htop]
    · have hu_j : |u j| ≤ rBox := (hbox_iff htop).mp hu_box j; let Kz : ℤ := (⌊R.toReal⌋₊ : ℤ)
      have hKz_eq : (Kz : ℝ) = rBox := by simp [Kz, rBox]
      have hfl1 : -Kz - 1 < ⌊u j + 1 / 2⌋ := (Int.cast_lt (R := ℝ)).mp
        (by push_cast; rw [hKz_eq]
            linarith [(abs_le.mp hu_j).1, Int.lt_floor_add_one (u j + 1 / 2)])
      have hfl2 : ⌊u j + 1 / 2⌋ < Kz + 1 := (Int.cast_lt (R := ℝ)).mp
        (by push_cast; rw [hKz_eq]
            linarith [(abs_le.mp hu_j).2, Int.floor_le (u j + 1 / 2)])
      have hqK : |q j| ≤ rBox := by
        rw [PiLp.toLp_apply]; dsimp [rBox]; exact abs_le.mpr
          ⟨by exact_mod_cast (by omega : -Kz ≤ ⌊u j + 1 / 2⌋),
           by exact_mod_cast (by omega : ⌊u j + 1 / 2⌋ ≤ Kz)⟩
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr
        (hqK.trans (Nat.floor_le ENNReal.toReal_nonneg))
  have hq_orth : ⟪g u, q - u⟫ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    by_cases hqj : q j = u j; · simp [hqj]
    · suffices g u j = 0 by simp [this]
      let δj : ℝ := if R = ⊤ then 1 else rBox - |u j|
      have hδj_pos : 0 < δj := by
        by_cases htop : R = ⊤; · simp [δj, htop]
        · simp only [δj, htop, ↓reduceIte]
          refine lt_of_le_of_ne (sub_nonneg.mpr ((hbox_iff htop).mp hu_box j)) fun heq ↦ hqj ?_
          rcases abs_cases (u j) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hq_int_fixed j (⌊R.toReal⌋₊ : ℤ) (by push_cast; dsimp [rBox] at heq; linarith)
          · exact hq_int_fixed j (-(⌊R.toReal⌋₊ : ℤ)) (by push_cast; dsimp [rBox] at heq; linarith)
      let ej (sgn : ℝ) : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i ↦ if i = j then sgn * δj else 0
      have hpert (sgn : ℝ) (hsgn : |sgn| = 1) : u + ej sgn ∈ eBoxBall d R_box := by
        by_cases htop : R = ⊤; · simp [R_box, htop]
        · rw [hbox_iff htop]; intro i; have hu_i := (hbox_iff htop).mp hu_box i
          by_cases hij : i = j
          · subst hij; simp only [PiLp.add_apply, ej, ↓reduceIte]
            have hδ_eq : δj = rBox - |u i| := by simp [δj, htop]
            calc |u i + sgn * δj| ≤ |u i| + |sgn * δj| := abs_add_le _ _
              _ = |u i| + δj := by rw [abs_mul, hsgn, one_mul, abs_of_pos hδj_pos]
              _ = rBox := by linarith
          · simpa [ej, hij] using hu_i
      have hin_ej (sgn : ℝ) : ⟪g u, (u + ej sgn) - u⟫ = sgn * δj * g u j := by
        rw [add_sub_cancel_left, PiLp.inner_apply]; simp only [ej, RCLike.inner_apply, conj_trivial,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hp := hvar_u _ (hpert 1 (by norm_num)); rw [hin_ej 1, one_mul] at hp
      have hm := hvar_u _ (hpert (-1) (by norm_num)); rw [hin_ej (-1), neg_one_mul] at hm
      nlinarith
  have hqu_norm : ‖q - u‖ ^ 2 ≤ (d : ℝ) / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin d, ‖(q - u) j‖ ^ 2 ≤ ∑ _ : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs]; have := hq_dist j
          nlinarith [abs_nonneg (q j - u j)]
      _ = (d : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hFq_le : F q - F u ≤ L * (d : ℝ) / 8 := by
    have huq := hupp u q; rw [hq_orth, sub_zero] at huq
    nlinarith [mul_le_mul_of_nonneg_left hqu_norm (by positivity : 0 ≤ L / 2)]
  have hFxStar_le : F xStar - F u ≤ L * (d : ℝ) / 8 := by
    linarith [show F xStar ≤ F q from hmin hq_mem]
  have hxStar_u : ‖xStar - u‖ ^ 2 ≤ (d : ℝ) * (L / μ) / 4 := by
    have h1 := (hqg_u xStar (hsub_box hxStar)).trans hFxStar_le
    rw [mul_comm (d : ℝ), div_mul_eq_mul_div, le_div_iff₀ (by norm_num : 0 < (4 : ℝ)),
      le_div_iff₀ hμ]; linarith
  have hx_u : ‖x - u‖ ^ 2 ≤ (d : ℝ) * (L / μ) / 4 + 2 * (s / μ) := by
    have h1 : μ / 2 * ‖x - u‖ ^ 2 ≤ L * (d : ℝ) / 8 + s := by linarith [hqg_u x (hsub_box hx)]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / μ)
    linarith [show 2 / μ * (μ / 2 * ‖x - u‖ ^ 2) = ‖x - u‖ ^ 2 by field_simp [hμ.ne'],
      show 2 / μ * (L * (d : ℝ) / 8 + s) = (d : ℝ) * (L / μ) / 4 + 2 * (s / μ) by
        field_simp [hμ.ne']; ring]
  have hkappa_bound : ‖x - xStar‖ ^ 2 ≤ 4 * ((d : ℝ) * (L / μ) + s / μ) := by
    have htri : ‖x - xStar‖ ≤ ‖x - u‖ + ‖xStar - u‖ :=
      (show ‖x - xStar‖ = ‖(x - u) - (xStar - u)‖ by congr 1; abel) ▸ norm_sub_le _ _
    have hcs : (‖x - u‖ + ‖xStar - u‖) ^ 2 ≤ 2 * (‖x - u‖ ^ 2 + ‖xStar - u‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x - u‖ - ‖xStar - u‖)]
    nlinarith [norm_nonneg (x - xStar), show 0 ≤ (d : ℝ) * (L / μ) by positivity]
  have hcomb_sq : ‖x - xStar‖ ^ 2 ≤ 4 * ((d : ℝ) * effectiveKappa (L / μ) R + s / μ) := by
    by_cases htop : R = ⊤; · simpa [htop] using hkappa_bound
    · simp only [effectiveKappa_def, htop, ↓reduceIte]
      rcases min_cases (L / μ) (rBox ^ 2) with ⟨heq, _⟩ | ⟨heq, _⟩; · rwa [heq]
      · rw [heq]; have hx_b := (hbox_iff htop).mp (hsub_box hx)
        have hxS_b := (hbox_iff htop).mp (hsub_box hxStar)
        have hdiam : ‖x - xStar‖ ^ 2 ≤ 4 * ((d : ℝ) * rBox ^ 2) := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ j : Fin d, ‖(x - xStar) j‖ ^ 2 ≤ ∑ _ : Fin d, (2 * rBox) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [PiLp.sub_apply, Real.norm_eq_abs]
                  have hj : |x j - xStar j| ≤ 2 * rBox :=
                    (abs_sub (x j) (xStar j)).trans (by linarith [hx_b j, hxS_b j])
                  nlinarith [abs_nonneg (x j - xStar j)]
            _ = 4 * ((d : ℝ) * rBox ^ 2) := by simp; ring
        linarith [div_nonneg hs hμ.le]
  linarith [Real.le_sqrt_of_sq_le
    (show (‖x - xStar‖ / 2) ^ 2 ≤ (d : ℝ) * effectiveKappa (L / μ) R + s / μ by
      rw [div_pow]; linarith [hcomb_sq])]

/-! ### 5. Lemma E.4: Two-Dimensional Integer Block Gadget -/

/-- Two-dimensional smooth strongly convex integer block gadget. -/
noncomputable def scBlockGadget (μ L : ℝ) (τ : ℕ) (γ : ℝ) (b : Bool)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  μ * (xy 0 - (τ : ℝ) * xy 1) ^ 2 + L / 4 * (xy 1 - 1 / 2) ^ 2 -
    γ * (if b then (1 : ℝ) else -1) * (xy 0 / (τ : ℝ))
lemma scBlockGadget_def (μ L : ℝ) (τ : ℕ) (γ : ℝ) (b : Bool) (xy : EuclideanSpace ℝ (Fin 2)) :
    scBlockGadget μ L τ γ b xy = μ * (xy 0 - (τ : ℝ) * xy 1) ^ 2 + L / 4 * (xy 1 - 1 / 2) ^ 2 -
      γ * (if b then (1 : ℝ) else -1) * (xy 0 / (τ : ℝ)) := by rfl
@[simp] lemma scBlockGadget_apply (μ L : ℝ) (τ : ℕ) (γ : ℝ) (b : Bool)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    scBlockGadget μ L τ γ b xy = μ * (xy 0 - (τ : ℝ) * xy 1) ^ 2 + L / 4 * (xy 1 - 1 / 2) ^ 2 -
      γ * (if b then (1 : ℝ) else -1) * (xy 0 / (τ : ℝ)) := by rfl

/-- Block sign decoder $\widehat{b}_{\mathrm{block}}(x, y)$. -/
noncomputable def scBlockDecoder (τ : ℕ) (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if xy 0 = (τ : ℝ) ∧ xy 1 = 1 then 1 else -1
lemma scBlockDecoder_def (τ : ℕ) (xy : EuclideanSpace ℝ (Fin 2)) :
    scBlockDecoder τ xy = if xy 0 = (τ : ℝ) ∧ xy 1 = 1 then 1 else -1 := by rfl
@[simp] lemma scBlockDecoder_apply (τ : ℕ) (xy : EuclideanSpace ℝ (Fin 2)) :
    scBlockDecoder τ xy = if xy 0 = (τ : ℝ) ∧ xy 1 = 1 then 1 else -1 := by rfl

/-- Unique integer minimizer of `scBlockGadget`. -/
noncomputable def scBlockOptPoint (τ : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then WithLp.toLp 2 ![((τ : ℕ) : ℝ), 1] else 0
lemma scBlockOptPoint_def (τ : ℕ) (b : Bool) :
    scBlockOptPoint τ b = if b then WithLp.toLp 2 ![((τ : ℕ) : ℝ), 1] else 0 := by rfl
@[simp] lemma scBlockOptPoint_false (τ : ℕ) : scBlockOptPoint τ false = 0 := by rfl
@[simp] lemma scBlockOptPoint_true (τ : ℕ) :
    scBlockOptPoint τ true = WithLp.toLp 2 ![((τ : ℕ) : ℝ), 1] := by rfl
private lemma scBlockOptPoint_zero_coord (τ : ℕ) (b : Bool) :
    scBlockOptPoint τ b 0 = if b then (τ : ℝ) else 0 := by cases b <;> simp
private lemma scBlockOptPoint_one_coord (τ : ℕ) (b : Bool) :
    scBlockOptPoint τ b 1 = if b then 1 else 0 := by cases b <;> simp

/-- **Lemma E.4**: Smoothness/strong convexity, unique integer
minimizer with $\gamma$ gap, and decoding regret bound for the 2D block gadget $\phi_b$. -/
theorem scBlockGadget_properties {μ L : ℝ} {τ : ℕ} {γ : ℝ}
    (hμ : 0 < μ) (hκ : 64 ≤ L / μ) (hτ1 : 1 ≤ τ) (hτ2 : (τ : ℝ) ^ 2 ≤ (L / μ) / 16)
    (hγ0 : 0 < γ) (hγ : γ ≤ μ / 24) :
    (∀ b : Bool, IsStronglyConvexSmooth μ L (scBlockGadget μ L τ γ b)) ∧
    (∀ b : Bool, scBlockOptPoint τ b ∈ intLattice 2 ∧
      ∀ xy ∈ intLattice 2, xy ≠ scBlockOptPoint τ b →
        scBlockGadget μ L τ γ b (scBlockOptPoint τ b) + γ ≤ scBlockGadget μ L τ γ b xy) ∧
    (∀ b : Bool, ∀ xy ∈ intLattice 2,
      γ / 24 * (1 - (if b then (1 : ℝ) else -1) * scBlockDecoder τ xy) ≤
        scBlockGadget μ L τ γ b xy - scBlockGadget μ L τ γ b (scBlockOptPoint τ b)) := by
  have h64μ : 64 * μ ≤ L := (le_div_iff₀ hμ).mp hκ; have hL : 0 < L := by linarith
  have h16τ : 16 * μ * (τ : ℝ) ^ 2 ≤ L := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp hτ2
    linarith [(le_div_iff₀ hμ).mp (by linarith : 16 * (τ : ℝ) ^ 2 ≤ L / μ)]
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ1
  have hnorm2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hsc_all (b : Bool) : IsStronglyConvexSmooth μ L (scBlockGadget μ L τ γ b) := by
    let φ₁ (w : EuclideanSpace ℝ (Fin 2)) : ℝ := scBlockGadget μ L τ γ b w - μ / 2 * ‖w‖ ^ 2
    let φ₂ (w : EuclideanSpace ℝ (Fin 2)) : ℝ := L / 2 * ‖w‖ ^ 2 - scBlockGadget μ L τ γ b w
    rw [isStronglyConvexSmooth_iff, strongConvexOn_iff_convex]
    refine ⟨⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hcc ↦ ?_⟩,
      ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hcc ↦ ?_⟩⟩
    · change φ₁ (c₁ • u + c₂ • v) ≤ c₁ • φ₁ u + c₂ • φ₁ v; simp only [smul_eq_mul]
      have hid : c₁ * φ₁ u + c₂ * φ₁ v - φ₁ (c₁ • u + c₂ • v) =
          c₁ * c₂ * (μ / 2 * ((u 0 - v 0) - 2 * (τ : ℝ) * (u 1 - v 1)) ^ 2 +
            (L / 4 - μ * (τ : ℝ) ^ 2 - μ / 2) * (u 1 - v 1) ^ 2) := by
        simp only [φ₁, scBlockGadget_apply, hnorm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq' hcc; ring
      have hcoef1 : 0 ≤ L / 4 - μ * (τ : ℝ) ^ 2 - μ / 2 := by linarith
      have hterm1 : 0 ≤ μ / 2 * ((u 0 - v 0) - 2 * (τ : ℝ) * (u 1 - v 1)) ^ 2 := by positivity
      have hterm2 : 0 ≤ (L / 4 - μ * (τ : ℝ) ^ 2 - μ / 2) * (u 1 - v 1) ^ 2 :=
        mul_nonneg hcoef1 (sq_nonneg _)
      linarith [mul_nonneg (mul_nonneg hc₁ hc₂) (add_nonneg hterm1 hterm2)]
    · change φ₂ (c₁ • u + c₂ • v) ≤ c₁ • φ₂ u + c₂ • φ₂ v; simp only [smul_eq_mul]
      have hid : c₁ * φ₂ u + c₂ * φ₂ v - φ₂ (c₁ • u + c₂ • v) =
          c₁ * c₂ * (L / 4 * ((u 0 - v 0) + 4 * μ * (τ : ℝ) / L * (u 1 - v 1)) ^ 2 +
            (L / 4 - μ) * (u 0 - v 0) ^ 2 +
            (L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L) * (u 1 - v 1) ^ 2) := by
        simp only [φ₂, scBlockGadget_apply, hnorm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        obtain rfl := eq_sub_of_add_eq' hcc; field_simp [hL.ne']; ring
      have hcoef : 0 ≤ L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L :=
        (show (L * (L / 4 - μ * (τ : ℝ) ^ 2) - 4 * μ * (μ * (τ : ℝ) ^ 2)) / L =
            L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L by field_simp [hL.ne']) ▸
          div_nonneg (by nlinarith) hL.le
      have hcoef0 : 0 ≤ L / 4 - μ := by linarith
      have hterm0 : 0 ≤ L / 4 * ((u 0 - v 0) + 4 * μ * (τ : ℝ) / L * (u 1 - v 1)) ^ 2 := by
        positivity
      have hterm1 : 0 ≤ (L / 4 - μ) * (u 0 - v 0) ^ 2 := mul_nonneg hcoef0 (sq_nonneg _)
      have hterm2 : 0 ≤ (L / 4 - μ * (τ : ℝ) ^ 2 - 4 * μ ^ 2 * (τ : ℝ) ^ 2 / L) *
          (u 1 - v 1) ^ 2 := mul_nonneg hcoef (sq_nonneg _)
      linarith [mul_nonneg (mul_nonneg hc₁ hc₂) (add_nonneg (add_nonneg hterm0 hterm1) hterm2)]
  have hval_false : scBlockGadget μ L τ γ false (scBlockOptPoint τ false) = L / 16 := by
    rw [scBlockGadget_apply, scBlockOptPoint_zero_coord, scBlockOptPoint_one_coord]; simp; ring
  have hval_true : scBlockGadget μ L τ γ true (scBlockOptPoint τ true) = L / 16 - γ := by
    rw [scBlockGadget_apply, scBlockOptPoint_zero_coord, scBlockOptPoint_one_coord]
    simp [div_self hτ_pos.ne']; ring
  have hgap_all (b : Bool) : scBlockOptPoint τ b ∈ intLattice 2 ∧
      ∀ xy ∈ intLattice 2, xy ≠ scBlockOptPoint τ b →
        scBlockGadget μ L τ γ b (scBlockOptPoint τ b) + γ ≤ scBlockGadget μ L τ γ b xy := by
    refine ⟨?_, fun xy hxy hne ↦ ?_⟩
    · rw [mem_intLattice_iff]; intro i; fin_cases i <;> cases b <;>
        [exact ⟨0, by simp⟩; exact ⟨τ, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    · rw [mem_intLattice_iff] at hxy; obtain ⟨zx, hzx⟩ := hxy 0; obtain ⟨zy, hzy⟩ := hxy 1
      let pz : ℤ := zx - (τ : ℤ) * zy; let p : ℝ := (pz : ℝ)
      have hp_eq : p = xy 0 - (τ : ℝ) * xy 1 := by simp [p, pz, hzx, hzy]
      have hp_int (hp0 : pz ≠ 0) : 1 ≤ |p| ∧ 1 ≤ p ^ 2 := by
        have hr1 : (1 : ℝ) ≤ |p| := by
          rw [show |p| = ((|pz| : ℤ) : ℝ) by simp [p]]; exact_mod_cast Int.one_le_abs hp0
        exact ⟨hr1, by nlinarith [sq_abs p]⟩
      have habs_pz : |p| ≤ p ^ 2 := by
        by_cases hp0 : pz = 0; · simp [p, hp0]
        · nlinarith [(hp_int hp0).1, sq_abs p]
      have hxy_zero_iff : zx = 0 ∧ zy = 0 ↔ xy = scBlockOptPoint τ false := by
        rw [PiLp.ext_iff, Fin.forall_fin_two, scBlockOptPoint_zero_coord, scBlockOptPoint_one_coord,
          hzx, hzy]; simp
      have hxy_opt1_iff : zx = τ ∧ zy = 1 ↔ xy = scBlockOptPoint τ true := by
        rw [PiLp.ext_iff, Fin.forall_fin_two, scBlockOptPoint_zero_coord, scBlockOptPoint_one_coord,
          hzx, hzy]
        exact ⟨fun ⟨hx1, hy1⟩ ↦ ⟨by simp [hx1], by simp [hy1]⟩,
          fun ⟨hx1, hy1⟩ ↦ ⟨by exact_mod_cast hx1, by exact_mod_cast hy1⟩⟩
      by_cases hother : xy = scBlockOptPoint τ (!b)
      · cases b
        · rw [hother, hval_false, scBlockGadget_apply, scBlockOptPoint_zero_coord,
            scBlockOptPoint_one_coord]; simp [div_self hτ_pos.ne']; linarith
        · rw [hother, hval_true, scBlockGadget_apply, scBlockOptPoint_zero_coord,
            scBlockOptPoint_one_coord]; simp; linarith
      · have hn0 : ¬ (zx = 0 ∧ zy = 0) :=
          mt hxy_zero_iff.mp (by cases b <;> [exact hne; exact hother])
        have hn1 : ¬ (zx = τ ∧ zy = 1) :=
          mt hxy_opt1_iff.mp (by cases b <;> [exact hother; exact hne])
        let G : ℝ := p ^ 2 + (L / μ) * (xy 1 * (xy 1 - 1))
        have hq_lb : μ / 4 * G ≤ μ * p ^ 2 + L / 4 * (xy 1 * (xy 1 - 1)) := by
          have hid : μ / 4 * G = μ / 4 * p ^ 2 + L / 4 * (xy 1 * (xy 1 - 1)) := by
            dsimp [G]; field_simp [hμ.ne']
          linarith [mul_nonneg hμ.le (sq_nonneg p)]
        have hG : 1 ≤ G ∧ |xy 0 / (τ : ℝ)| + |xy 0 / (τ : ℝ) - 1| ≤ 3 * G := by
          have hxdiv : xy 0 / (τ : ℝ) = xy 1 + p / (τ : ℝ) := by
            rw [hp_eq]; field_simp [hτ_pos.ne']; ring
          have hp_div : |p / (τ : ℝ)| ≤ p ^ 2 := by
            rw [abs_div, abs_of_pos hτ_pos]
            exact (div_le_self (abs_nonneg p) (by exact_mod_cast hτ1)).trans habs_pz
          have htri : |xy 0 / (τ : ℝ)| + |xy 0 / (τ : ℝ) - 1| ≤
              |xy 1| + |xy 1 - 1| + 2 * |p / (τ : ℝ)| := by
            rw [hxdiv, show xy 1 + p / (τ : ℝ) - 1 = (xy 1 - 1) + p / (τ : ℝ) by ring]
            linarith [abs_add_le (xy 1) (p / (τ : ℝ)), abs_add_le (xy 1 - 1) (p / (τ : ℝ))]
          by_cases hzy01 : zy = 0 ∨ zy = 1
          · have hy_prod : xy 1 * (xy 1 - 1) = 0 := by rcases hzy01 with hy | hy <;> simp [hzy, hy]
            have hpz_ne : pz ≠ 0 := by
              intro hp0; rcases hzy01 with hy0 | hy1
              · exact hn0 ⟨by dsimp [pz] at hp0; rw [hy0, mul_zero] at hp0; omega, hy0⟩
              · exact hn1 ⟨by dsimp [pz] at hp0; rw [hy1, mul_one] at hp0; omega, hy1⟩
            have hy_sum : |xy 1| + |xy 1 - 1| = 1 := by rcases hzy01 with hy | hy <;> simp [hzy, hy]
            have hp1 := (hp_int hpz_ne).2
            dsimp [G]; rw [hy_prod, mul_zero, add_zero]; exact ⟨hp1, by linarith⟩
          · push Not at hzy01; have hzy_cases : zy ≤ -1 ∨ 2 ≤ zy := by omega
            have hy_ge1 : 1 ≤ xy 1 * (xy 1 - 1) := by
              have hiz : (1 : ℤ) ≤ zy * (zy - 1) := by rcases hzy_cases with hle | hge <;> nlinarith
              have hrz : (1 : ℝ) ≤ ((zy * (zy - 1) : ℤ) : ℝ) := by exact_mod_cast hiz
              simpa [hzy] using hrz
            have hy_sum : |xy 1| + |xy 1 - 1| ≤ 3 * (xy 1 * (xy 1 - 1)) := by
              rcases hzy_cases with hle | hge
              · have hy_le : xy 1 ≤ -1 := by rw [hzy]; exact_mod_cast hle
                rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
                linarith [sq_nonneg (xy 1 + 1)]
              · have hy_ge : (2 : ℝ) ≤ xy 1 := by rw [hzy]; exact_mod_cast hge
                rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
                linarith [sq_nonneg (xy 1 - 2)]
            have hκ_prod : xy 1 * (xy 1 - 1) ≤ (L / μ) * (xy 1 * (xy 1 - 1)) :=
              le_mul_of_one_le_left (by linarith) (by linarith)
            dsimp [G]; exact ⟨by linarith [sq_nonneg p], by linarith [sq_nonneg p]⟩
        have hlin : γ * |xy 0 / (τ : ℝ)| + γ * |xy 0 / (τ : ℝ) - 1| ≤ μ / 8 * G := by
          have := mul_le_mul_of_nonneg_left hG.2 hγ0.le; nlinarith
        have h3γ : 3 * γ ≤ μ / 8 * G := by
          linarith [mul_le_mul_of_nonneg_left hG.1 (by positivity : 0 ≤ μ / 8)]
        cases b
        · have hdiff : scBlockGadget μ L τ γ false xy -
              scBlockGadget μ L τ γ false (scBlockOptPoint τ false) =
              μ * p ^ 2 + L / 4 * (xy 1 * (xy 1 - 1)) + γ * (xy 0 / (τ : ℝ)) := by
            rw [hval_false, scBlockGadget_apply, ← hp_eq]; simp; ring
          linarith [mul_nonneg hγ0.le (abs_nonneg (xy 0 / (τ : ℝ) - 1)),
            mul_le_mul_of_nonneg_left (neg_abs_le (xy 0 / (τ : ℝ))) hγ0.le]
        · have hdiff : scBlockGadget μ L τ γ true xy -
              scBlockGadget μ L τ γ true (scBlockOptPoint τ true) =
              μ * p ^ 2 + L / 4 * (xy 1 * (xy 1 - 1)) - γ * (xy 0 / (τ : ℝ) - 1) := by
            rw [hval_true, scBlockGadget_apply, ← hp_eq]; simp; ring
          linarith [mul_nonneg hγ0.le (abs_nonneg (xy 0 / (τ : ℝ))),
            mul_le_mul_of_nonneg_left (le_abs_self (xy 0 / (τ : ℝ) - 1)) hγ0.le]
  refine ⟨hsc_all, hgap_all, fun b xy hxy ↦ ?_⟩
  by_cases hopt : xy = scBlockOptPoint τ b
  · subst hopt; cases b
    · have hne1 : (0 : ℝ) ≠ 1 := by norm_num
      simp [scBlockDecoder_apply, hne1]
    · simp [scBlockDecoder_apply]
  · have hgap := (hgap_all b).2 xy hxy hopt
    have hdec_le : 1 - (if b then (1 : ℝ) else -1) * scBlockDecoder τ xy ≤ 2 := by
      simp only [scBlockDecoder_apply]; split_ifs <;> norm_num
    linarith [mul_le_mul_of_nonneg_left hdec_le (by positivity : 0 ≤ γ / 24)]

end Papers.arxiv_2605_07239
