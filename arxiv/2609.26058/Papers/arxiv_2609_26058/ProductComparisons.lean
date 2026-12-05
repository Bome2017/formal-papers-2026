module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.ModulusBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Rigidity and Unequal-Exponent Product Comparisons

Formalization of Appendix A (*Near equality and products with different exponents*) from *A proof
of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Quantitative rigidity (`prop:quantitative-rigidity`)**:
  - `sum_sq_sub_mean_eq_sum_pairs`: discrete variance identity
    $\sum_j (x_j - \bar x)^2 = \frac{1}{m} \sum_{i < j} (x_i - x_j)^2$.
  - `quantitative_rigidity`: Jensen gap lower bound and modulus-deficit identity
    (`eq:jensen-gap`), argument variance bound (`eq:argument-variance-bound`), and coefficient
    variance bound (`eq:coefficient-variance-bound`).
  - `hasDerivAt_radialEqLHS_deficit` and `quantitative_rigidity_uniform_rate`: local first-order
    expansion of $D_\rho$ at $\rho_*$ and uniform $O(\rho_* - \rho)$ bounds on compact
    subintervals of the open Farey interval with $\rho$ bounded away from zero.
* **Products with different exponents (`thm:unequal-product-bound`)**:
  - `waterFillLevel` and `waterFillOpt`: water-filling threshold $c$ and constrained maximizer
    $v_j^* = \min(c, U_j)$, together with existence, uniqueness, and optimality
    (`waterFillLevel_spec`, `waterFillOpt_max_sin_prod`).
  - `unequal_product_bound`: sharp sine-product bound (`eq:unequal-sharp-product`), quadratic
    logarithmic deficit (`eq:unequal-quadratic-deficit`), equality characterization, and
    equal-budget specialization.
  - `unequal_product_bound_equal_exponents`: recovery of the equal-exponent equality condition
    $u_j = A + B$ and $\beta_j = \beta_k$.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped Topology

namespace Papers.arxiv_2609_26058

/-! ### Strong Concavity of $\log \sin$ and Discrete Variance Identity -/

/-- Strong concavity of $t \mapsto \log \sin t$ on $(0, \pi)$ with modulus $1$:
$\log \sin x - \log \sin y \le \cot y \cdot (x - y) - \tfrac12 (x - y)^2$. -/
private lemma log_sin_sub_le_cot_mul_sub_half_sq {x y : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) (hy : y ∈ Set.Ioo 0 Real.pi) :
    Real.log (Real.sin x) - Real.log (Real.sin y) ≤
      (Real.cos y / Real.sin y) * (x - y) - (1 / 2 : ℝ) * (x - y) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (Real.sin t) - (1 / 2 : ℝ) * t ^ 2
  let g' : ℝ → ℝ := fun t ↦ -(Real.cos t / Real.sin t) - t
  have hg : ∀ t ∈ Set.Ioo 0 Real.pi, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.log (Real.sin u)) (-(Real.cos t / Real.sin t)) t :=
      ((Real.hasDerivAt_sin t).log hs).neg
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) t t := by
      simpa [mul_comm, mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    exact h1.sub h2
  have hg' : ∀ t ∈ Set.Ioo 0 Real.pi, HasDerivAt g' ((Real.cos t / Real.sin t) ^ 2) t :=
    fun t ht ↦ by
      have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
      have hq : HasDerivAt (fun u : ℝ ↦ Real.cos u / Real.sin u)
          ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2) t :=
        (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs
      have hd := hq.neg.sub (hasDerivAt_id t)
      have hval : -((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2) - 1 =
          (Real.cos t / Real.sin t) ^ 2 := by
        field_simp
        linarith [Real.sin_sq_add_cos_sq t, sq (Real.sin t), sq (Real.cos t)]
      rwa [hval] at hd
  have hmono : MonotoneOn g' (Set.Ioo 0 Real.pi) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 Real.pi)
      (fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg' t (interior_subset ht)).deriv]
        exact sq_nonneg _)
  have hbound : g' y * (x - y) ≤ g x - g y := by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hsub : Set.Icc y x ⊆ Set.Ioo 0 Real.pi := Set.Icc_subset_Ioo hy.1 hx.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hyx
        (fun t ht ↦ (hg t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg t (hsub (Set.Ioo_subset_Icc_self ht)))
      have hle : g' y ≤ g' ξ := hmono hy (hsub (Set.Ioo_subset_Icc_self hξ)) hξ.1.le
      have hgx : g x - g y = g' ξ * (x - y) := by
        have hne : x - y ≠ 0 := (sub_pos.mpr hyx).ne'
        rw [hslope]; field_simp
      rw [hgx]
      exact mul_le_mul_of_nonneg_right hle (sub_pos.mpr hyx).le
    · simp
    · have hsub : Set.Icc x y ⊆ Set.Ioo 0 Real.pi := Set.Icc_subset_Ioo hx.1 hy.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxy
        (fun t ht ↦ (hg t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hg t (hsub (Set.Ioo_subset_Icc_self ht)))
      have hle : g' ξ ≤ g' y := hmono (hsub (Set.Ioo_subset_Icc_self hξ)) hy hξ.2.le
      have hgx : g y - g x = g' ξ * (y - x) := by
        have hne : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
        rw [hslope]; field_simp
      have hmul : g' ξ * (y - x) ≤ g' y * (y - x) :=
        mul_le_mul_of_nonneg_right hle (sub_pos.mpr hxy).le
      linarith
  dsimp only [g, g'] at hbound
  nlinarith

/-- Quadratic lower bound for `convexLogFactor M` around any `u₀ ∈ (0, M)`:
$F(u) - F(u_0) - F'(u_0)(u - u_0) \ge \tfrac12 (u - u_0)^2$. -/
private lemma convexLogFactor_quadratic_lower {M : ℝ} (hM : M ∈ Set.Ioo 0 Real.pi)
    {u u₀ : ℝ} (hu : u ∈ Set.Ioo 0 M) (hu₀ : u₀ ∈ Set.Ioo 0 M) :
    (1 / 2 : ℝ) * (u - u₀) ^ 2 ≤
      convexLogFactor M u - convexLogFactor M u₀ -
        (Real.cos (M - u₀) / Real.sin (M - u₀)) * (u - u₀) := by
  have hsM : 0 < Real.sin M := Real.sin_pos_of_pos_of_lt_pi hM.1 hM.2
  have hMu : M - u ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hu.2, by linarith [hu.1, hM.2]⟩
  have hMu₀ : M - u₀ ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hu₀.2, by linarith [hu₀.1, hM.2]⟩
  have hsMu : 0 < Real.sin (M - u) := Real.sin_pos_of_pos_of_lt_pi hMu.1 hMu.2
  have hsMu₀ : 0 < Real.sin (M - u₀) := Real.sin_pos_of_pos_of_lt_pi hMu₀.1 hMu₀.2
  have h := log_sin_sub_le_cot_mul_sub_half_sq hMu hMu₀
  rw [convexLogFactor_def, convexLogFactor_def,
    Real.log_div hsMu.ne' hsM.ne', Real.log_div hsMu₀.ne' hsM.ne']
  have hdiff : (M - u) - (M - u₀) = -(u - u₀) := by ring
  rw [hdiff] at h
  nlinarith

/-- Discrete variance identity: for $m \ge 1$ and $x : \mathrm{Fin}\, m \to \mathbb{R}$ with
average $\bar x = \frac{1}{m} \sum_j x_j$,
$\sum_{j=1}^m (x_j - \bar x)^2 = \frac{1}{m} \sum_{i < j} (x_i - x_j)^2$. -/
theorem sum_sq_sub_mean_eq_sum_pairs {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    let xBar := (∑ j : Fin m, x j) / (m : ℝ)
    ∑ j : Fin m, (x j - xBar) ^ 2 =
      (1 / (m : ℝ)) *
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
          (x p.1 - x p.2) ^ 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  dsimp only
  set S : ℝ := ∑ j : Fin m, x j
  set xBar : ℝ := S / (m : ℝ)
  set Q : ℝ := ∑ j : Fin m, x j ^ 2
  have hlhs : ∑ j : Fin m, (x j - xBar) ^ 2 = Q - S ^ 2 / (m : ℝ) := by
    have hexp : ∑ j : Fin m, (x j - xBar) ^ 2 =
        ∑ j : Fin m, (x j ^ 2 - 2 * xBar * x j + xBar ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change Q - 2 * xBar * S + (m : ℝ) * xBar ^ 2 = Q - S ^ 2 / (m : ℝ)
    dsimp only [xBar]
    field_simp [hmR]
    ring
  have hall : ∑ p : Fin m × Fin m, (x p.1 - x p.2) ^ 2 =
      2 * (m : ℝ) * Q - 2 * S ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m, (x i - x j) ^ 2 = (m : ℝ) * x i ^ 2 - 2 * x i * S + Q := fun i ↦ by
      have hexp : ∑ j : Fin m, (x i - x j) ^ 2 =
          ∑ j : Fin m, (x i ^ 2 - 2 * x i * x j + x j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      show ∑ i : Fin m, 2 * x i * S = 2 * S * S by
        rw [show (fun i : Fin m ↦ 2 * x i * S) = fun i ↦ (2 * S) * x i from
          funext fun i ↦ by ring, ← Finset.mul_sum],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m : ℝ) * Q - 2 * S * S + (m : ℝ) * Q = 2 * (m : ℝ) * Q - 2 * S ^ 2
    ring
  let sLt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)
  let sGt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.2 < p.1)
  have hsym : ∑ p ∈ sGt, (x p.1 - x p.2) ^ 2 = ∑ p ∈ sLt, (x p.1 - x p.2) ^ 2 := by
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun p _ ↦ by ring)
    · simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · refine ⟨(p.2, p.1), ?_, rfl⟩
      simpa only [sGt, sLt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hp
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hall_split : ∑ p : Fin m × Fin m, (x p.1 - x p.2) ^ 2 =
      ∑ p ∈ sLt ∪ sGt, (x p.1 - x p.2) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_union, sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_lt] at hp
    have heq : p.1 = p.2 := le_antisymm hp.2 hp.1
    rw [heq, sub_self, sq, mul_zero]
  rw [hall_split, Finset.sum_union hdisj, hsym, ← two_mul] at hall
  rw [hlhs]
  field_simp [hmR]
  linarith

/-- Lower Lipschitz bound on $\beta \mapsto \mathrm{Arg}(w - \beta)$ on $[0, 1]$ when
$\mathrm{Im}\, w > 0$:
$|u(\beta_1) - u(\beta_2)| \ge \frac{\mathrm{Im}\, w}{(1 + \|w\|)^2} |\beta_1 - \beta_2|$. -/
private lemma arg_sub_lipschitz_lower {w : ℂ} (hw : 0 < w.im) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Icc 0 1) (hβ₂ : β₂ ∈ Set.Icc 0 1) :
    (w.im / (1 + ‖w‖) ^ 2) * |β₁ - β₂| ≤
      |Complex.arg (w - (β₁ : ℂ)) - Complex.arg (w - (β₂ : ℂ))| := by
  let f : ℝ → ℝ := fun β ↦ Complex.arg (w - (β : ℂ))
  let f' : ℝ → ℝ := fun β ↦ w.im / ‖w - (β : ℂ)‖ ^ 2
  have hc_le : ∀ β ∈ Set.Icc (0 : ℝ) 1, w.im / (1 + ‖w‖) ^ 2 ≤ f' β := fun β hβ ↦ by
    have hnorm_pos : 0 < ‖w - (β : ℂ)‖ := norm_pos_iff.mpr fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
      linarith
    have hnorm_le : ‖w - (β : ℂ)‖ ≤ 1 + ‖w‖ := by
      calc ‖w - (β : ℂ)‖ ≤ ‖w‖ + ‖(β : ℂ)‖ := norm_sub_le w (β : ℂ)
        _ = ‖w‖ + |β| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖w‖ + β := by rw [abs_of_nonneg hβ.1]
        _ ≤ 1 + ‖w‖ := by linarith [hβ.2]
    exact div_le_div_of_nonneg_left hw.le (sq_pos_of_pos hnorm_pos)
      (pow_le_pow_left₀ hnorm_pos.le hnorm_le 2)
  rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
  · have hsub : Set.Icc β₁ β₂ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hβ₁.1 hβ₂.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun β _ ↦ (hasDerivAt_arg_sub hw β).continuousAt.continuousWithinAt)
      (fun β _ ↦ hasDerivAt_arg_sub hw β)
    have hdiff : f β₂ - f β₁ = f' ξ * (β₂ - β₁) := by
      have hne : β₂ - β₁ ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [hslope]; field_simp
    have hpos : 0 < f β₂ - f β₁ :=
      sub_pos.mpr (strictMono_arg_sub hw hlt)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, abs_sub_comm, abs_of_pos hpos, hdiff]
    exact mul_le_mul_of_nonneg_right (hc_le ξ (hsub (Set.Ioo_subset_Icc_self hξ)))
      (sub_pos.mpr hlt).le
  · simp
  · have hsub : Set.Icc β₂ β₁ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hβ₂.1 hβ₁.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun β _ ↦ (hasDerivAt_arg_sub hw β).continuousAt.continuousWithinAt)
      (fun β _ ↦ hasDerivAt_arg_sub hw β)
    have hdiff : f β₁ - f β₂ = f' ξ * (β₁ - β₂) := by
      have hne : β₁ - β₂ ≠ 0 := (sub_pos.mpr hgt).ne'
      rw [hslope]; field_simp
    have hpos : 0 < f β₁ - f β₂ :=
      sub_pos.mpr (strictMono_arg_sub hw hgt)
    rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos hpos, hdiff]
    exact mul_le_mul_of_nonneg_right (hc_le ξ (hsub (Set.Ioo_subset_Icc_self hξ)))
      (sub_pos.mpr hgt).le

/-! ### Quantitative Rigidity (`prop:quantitative-rigidity`) -/

/-- **Proposition (`prop:quantitative-rigidity`)**: Under the hypotheses of
`modulus_bound_of_product_phase` (`thm:convex-product`), the Jensen gap $J$, modulus deficit
$D_\rho$, factor arguments $u_j$, and coefficients $\beta_j$ satisfy:
1. $\bar u = A + B$,
2. $J \ge \tfrac12 \sum_j (u_j - \bar u)^2$ and
   $D_\rho = \rho^{s/m} \sin A (e^{J/m} - 1)$ (`eq:jensen-gap`),
3. $\sum_j (u_j - \bar u)^2 \le 2 m \log(1 + D_\rho / (\rho^{s/m} \sin A))
   \le 2 m D_\rho / (\rho^{s/m} \sin A)$ (`eq:argument-variance-bound`),
4. $c_\rho > 0$ and $\sum_j (\beta_j - \bar \beta)^2 \le c_\rho^{-2} \sum_j (u_j - \bar u)^2$
   (`eq:coefficient-variance-bound`). -/
theorem quantitative_rigidity {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (_hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    {ϑ ρ : ℝ} (hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi))
    (hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s)
    (hAB : arcA q p ϑ + arcB m s r ϑ < Real.pi) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
    {ω : ℂ} (hω : ω = (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I))
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ico 0 1)
    (hprod : ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
      ∏ j : Fin m, ((1 - β j : ℝ) : ℂ))
    (hphase : ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ +
        ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
      2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ))) :
    let A := arcA q p ϑ
    let B := arcB m s r ϑ
    let u : Fin m → ℝ := fun j ↦ Complex.arg (ω ^ q - (β j : ℂ))
    let M := Complex.arg (ω ^ q - 1)
    let uBar := (∑ j : Fin m, u j) / (m : ℝ)
    let J := (∑ j : Fin m, convexLogFactor M (u j)) - (m : ℝ) * convexLogFactor M uBar
    let Dρ := Real.sin (A + B) - radialEqLHS q s m A B ρ
    let βBar := (∑ j : Fin m, β j) / (m : ℝ)
    let cρ := ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2
    uBar = A + B ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (u j - uBar) ^ 2 ≤ J ∧
      Dρ = ρ ^ ((s : ℝ) / m) * Real.sin A * (Real.exp (J / (m : ℝ)) - 1) ∧
      ∑ j : Fin m, (u j - uBar) ^ 2 ≤
        2 * (m : ℝ) * Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) ∧
      2 * (m : ℝ) * Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) ≤
        2 * (m : ℝ) * Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A) ∧
      0 < cρ ∧
      ∑ j : Fin m, (β j - βBar) ^ 2 ≤ cρ⁻¹ ^ 2 * ∑ j : Fin m, (u j - uBar) ^ 2 := by
  have hs_pos := lt_trans hq hqs
  have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set A := arcA q p ϑ
  set B := arcB m s r ϑ
  have hA_pos : 0 < A := by
    have h := (div_lt_iff₀ hqR).mp (by
      have hm_lo := mul_lt_mul_of_pos_left hϑ_lo hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_lo)
    dsimp only [A]; rw [arcA_def]; linarith
  have hB_pos : 0 < B := by
    have h := (lt_div_iff₀ hsR).mp (by
      have hm_hi := mul_lt_mul_of_pos_left hϑ_hi hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_hi)
    dsimp only [B]; rw [arcB_def]; exact div_pos (by linarith) hmR
  have hA_lt_pi : A < Real.pi := by linarith
  set w : ℂ := ω ^ q
  obtain ⟨hw_polar, hw_re, hw_im, hw_im_pos, hw_arg⟩ :=
    hω ▸ omega_pow_q_props (p := p) (q := q) hρ0 hA_pos hA_lt_pi
  rw [show arcA q p ϑ = A from rfl] at hw_polar hw_re hw_im hw_arg
  have hρq_pos : 0 < ρ ^ q := pow_pos hρ0 q
  have hsA_pos : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt_pi
  have hρsm_pos : 0 < ρ ^ ((s : ℝ) / m) := Real.rpow_pos_of_pos hρ0 _
  set M := Complex.arg (w - 1)
  have hM_im : 0 < (w - 1).im := by simpa using hw_im_pos
  have hM_ne0 : w - 1 ≠ 0 := fun h ↦ by rw [h] at hM_im; simp at hM_im
  have hM_pos : 0 < M := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hM_im.le) fun h ↦ by
    have := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith
  have hM_lt_pi : M < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hM_im.ne')
  have hM_mem : M ∈ Set.Ioo 0 Real.pi := ⟨hM_pos, hM_lt_pi⟩
  set u : Fin m → ℝ := fun j ↦ Complex.arg (w - (β j : ℂ))
  have hu_ge_A : ∀ j : Fin m, A ≤ u j := fun j ↦ by
    have h0 : Complex.arg (w - ((0 : ℝ) : ℂ)) = A := by simpa using hw_arg
    exact h0 ▸ (strictMono_arg_sub hw_im_pos).monotone (hβ j).1
  have hu_lt_M : ∀ j : Fin m, u j < M := fun j ↦ by
    have h1 : Complex.arg (w - ((1 : ℝ) : ℂ)) = M := by simp [M]
    exact h1 ▸ strictMono_arg_sub hw_im_pos (hβ j).2
  have hu_mem : ∀ j : Fin m, u j ∈ Set.Ioo 0 M :=
    fun j ↦ ⟨lt_of_lt_of_le hA_pos (hu_ge_A j), hu_lt_M j⟩
  set uBar := (∑ j : Fin m, u j) / (m : ℝ)
  have huBar_eq : uBar = A + B := by
    have hsum_u : ∑ j : Fin m, u j =
        2 * Real.pi * ((r : ℝ) - (m : ℝ) * p) - ((s : ℝ) - (m : ℝ) * q) * ϑ := by
      linarith [hphase]
    dsimp only [uBar]
    rw [hsum_u]
    dsimp only [A, B]; rw [arcA_def, arcB_def]
    field_simp [hmR.ne']
    ring
  have huBar_mem : uBar ∈ Set.Ioo 0 M := by
    refine ⟨by linarith [huBar_eq], ?_⟩
    have hsum_lt : ∑ j : Fin m, u j < ∑ _j : Fin m, M :=
      Finset.sum_lt_sum (fun j _ ↦ (hu_lt_M j).le) ⟨⟨0, hm⟩, Finset.mem_univ _, hu_lt_M _⟩
    have hsum_M : ∑ _j : Fin m, M = (m : ℝ) * M := by simp
    have hsum_uBar : ∑ j : Fin m, u j = (m : ℝ) * uBar := by
      dsimp only [uBar]; field_simp [hmR.ne']
    nlinarith
  set J := (∑ j : Fin m, convexLogFactor M (u j)) - (m : ℝ) * convexLogFactor M uBar
  have hsum_diff_zero : ∑ j : Fin m, (u j - uBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [uBar]; field_simp [hmR.ne']; ring
  have hJ_ge : (1 / 2 : ℝ) * ∑ j : Fin m, (u j - uBar) ^ 2 ≤ J := by
    have hterm : ∀ j : Fin m, (1 / 2 : ℝ) * (u j - uBar) ^ 2 ≤
        convexLogFactor M (u j) - convexLogFactor M uBar -
          (Real.cos (M - uBar) / Real.sin (M - uBar)) * (u j - uBar) :=
      fun j ↦ convexLogFactor_quadratic_lower hM_mem (hu_mem j) huBar_mem
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_diff_zero, mul_zero, sub_zero] at hsum
    exact hsum
  -- Connect J to Dρ
  set c := (1 - w.re) / w.im
  have hc_eq : c = -Real.cos M / Real.sin M := by
    have := (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi).ne'
    have := norm_ne_zero_iff.mpr hM_ne0
    have hcos : Real.cos M = (w.re - 1) / ‖w - 1‖ := by simpa using Complex.cos_arg hM_ne0
    have hsin : Real.sin M = w.im / ‖w - 1‖ := by simpa using Complex.sin_arg (w - 1)
    dsimp only [c]; rw [hcos, hsin]; field_simp; ring
  set g : Fin m → ℂ := fun j ↦ (w - (β j : ℂ)) / ((1 - β j : ℝ) : ℂ)
  have hg_ne0 : ∀ j : Fin m, g j ≠ 0 := fun j h ↦ by
    have him : 0 < (g j).im := by
      simp only [g, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact div_pos hw_im_pos (sub_pos.mpr (hβ j).2)
    rw [h] at him; simp at him
  have hg_arg : ∀ j : Fin m, Complex.arg (g j) = u j := fun j ↦ by
    rw [show g j = ((1 - β j)⁻¹ : ℝ) * (w - (β j : ℂ)) by
        simp only [g, div_eq_mul_inv, mul_comm]; push_cast; rfl,
      Complex.arg_real_mul _ (inv_pos.mpr (sub_pos.mpr (hβ j).2))]
  have hg_log : ∀ j : Fin m, convexLogFactor M (u j) = Real.log ‖g j‖ := fun j ↦ by
    have hcos : ‖g j‖ * Real.cos (u j) = (g j).re := hg_arg j ▸ Complex.norm_mul_cos_arg (g j)
    have hsin : ‖g j‖ * Real.sin (u j) = (g j).im := hg_arg j ▸ Complex.norm_mul_sin_arg (g j)
    have h1β : 1 - β j ≠ 0 := (sub_pos.mpr (hβ j).2).ne'
    have hw_im0 : w.im ≠ 0 := hw_im_pos.ne'
    have hline : ‖g j‖ * (Real.sin (M - u j) / Real.sin M) = 1 := by
      rw [← lineFactor_eq_sin_sub_div_sin hM_mem, ← hc_eq, lineFactor_def, mul_add,
        ← mul_assoc, mul_comm ‖g j‖ c, mul_assoc, hcos, hsin]
      simp only [g, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, c]
      field_simp [hw_im0, h1β]; ring
    have hD : 0 < Real.sin (M - u j) / Real.sin M :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hu_mem j).2)
        (by linarith [(hu_mem j).1, hM_lt_pi])) (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi)
    have hlog := congrArg Real.log hline
    rw [Real.log_mul (norm_pos_iff.mpr (hg_ne0 j)).ne' hD.ne', Real.log_one] at hlog
    rw [convexLogFactor_def]; linarith
  have hprod_norm : ρ ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, ‖g j‖ = 1 := by
    have hnorm := congrArg (‖·‖) hprod
    have hωn : ‖ω‖ = ρ := by
      rw [hω, norm_mul, Complex.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_zpow, hωn, norm_prod, norm_prod,
      Finset.prod_congr rfl fun j _ ↦ Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
      at hnorm
    have hden_pos : 0 < ∏ j : Fin m, (1 - β j) :=
      Finset.prod_pos fun j _ ↦ sub_pos.mpr (hβ j).2
    have hpg : ∏ j : Fin m, ‖g j‖ =
        (∏ j : Fin m, ‖w - (β j : ℂ)‖) / ∏ j : Fin m, (1 - β j) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [g, norm_div, Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
    rw [hpg, ← mul_div_assoc, div_eq_one_iff_eq hden_pos.ne']; exact hnorm
  have hsum_F : ∑ j : Fin m, convexLogFactor M (u j) =
      ((m : ℝ) * (q : ℝ) - (s : ℝ)) * Real.log ρ := by
    have hlp := congrArg Real.log hprod_norm
    rw [Real.log_mul (zpow_pos hρ0 _).ne'
        (Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (hg_ne0 j)).ne',
      Real.log_zpow, Real.log_prod fun j _ ↦ (norm_pos_iff.mpr (hg_ne0 j)).ne', Real.log_one,
      show (((s : ℤ) - (m : ℤ) * (q : ℤ) : ℤ) : ℝ) = (s : ℝ) - (m : ℝ) * q by
        push_cast; ring] at hlp
    rw [Finset.sum_congr rfl fun j _ ↦ hg_log j]
    linarith
  have hDAB : Real.sin (M - (A + B)) / Real.sin M =
      (Real.sin (A + B) - ρ ^ q * Real.sin B) / (ρ ^ q * Real.sin A) := by
    rw [← lineFactor_eq_sin_sub_div_sin hM_mem, ← hc_eq, lineFactor_def]
    dsimp only [c]; rw [hw_re, hw_im]
    have hsinB : Real.sin B =
        Real.sin (A + B) * Real.cos A - Real.cos (A + B) * Real.sin A := by
      nth_rw 1 [show B = (A + B) - A by ring, Real.sin_sub]
    rw [hsinB]; have := (mul_pos hρq_pos hsA_pos).ne'; field_simp; ring
  have hD_pos : 0 < Real.sin (M - (A + B)) / Real.sin M :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (huBar_eq ▸ huBar_mem).2)
      (by linarith [(huBar_eq ▸ huBar_mem).1, hM_lt_pi]))
      (Real.sin_pos_of_pos_of_lt_pi hM_pos hM_lt_pi)
  have hexp_J : Real.exp (J / (m : ℝ)) =
      (Real.sin (A + B) - ρ ^ q * Real.sin B) / (ρ ^ ((s : ℝ) / m) * Real.sin A) := by
    have hJm : J / (m : ℝ) =
        ((q : ℝ) - (s : ℝ) / m) * Real.log ρ +
          Real.log (Real.sin (M - (A + B)) / Real.sin M) := by
      dsimp only [J]
      rw [hsum_F, huBar_eq, convexLogFactor_def]
      field_simp [hmR.ne']; ring
    rw [hJm, Real.exp_add, Real.exp_log hD_pos, hDAB,
      show Real.exp (((q : ℝ) - (s : ℝ) / m) * Real.log ρ) = ρ ^ ((q : ℝ) - (s : ℝ) / m) by
        rw [Real.rpow_def_of_pos hρ0, mul_comm]]
    have hrpow : ρ ^ ((q : ℝ) - (s : ℝ) / m) * ρ ^ ((s : ℝ) / m) = ρ ^ q := by
      rw [← Real.rpow_add hρ0, sub_add_cancel, Real.rpow_natCast]
    have hne1 : ρ ^ q * Real.sin A ≠ 0 := (mul_pos hρq_pos hsA_pos).ne'
    have hne2 : ρ ^ ((s : ℝ) / m) * Real.sin A ≠ 0 := (mul_pos hρsm_pos hsA_pos).ne'
    rw [mul_div_assoc', eq_div_iff hne2, div_mul_eq_mul_div,
      div_eq_iff hne1]
    calc ρ ^ ((q : ℝ) - (s : ℝ) / m) * (Real.sin (A + B) - ρ ^ q * Real.sin B) *
            (ρ ^ ((s : ℝ) / m) * Real.sin A)
        = (Real.sin (A + B) - ρ ^ q * Real.sin B) *
            ((ρ ^ ((q : ℝ) - (s : ℝ) / m) * ρ ^ ((s : ℝ) / m)) * Real.sin A) := by ring
      _ = (Real.sin (A + B) - ρ ^ q * Real.sin B) * (ρ ^ q * Real.sin A) := by rw [hrpow]
  set Dρ := Real.sin (A + B) - radialEqLHS q s m A B ρ
  have hDρ_eq : Dρ = ρ ^ ((s : ℝ) / m) * Real.sin A * (Real.exp (J / (m : ℝ)) - 1) := by
    have hne : ρ ^ ((s : ℝ) / m) * Real.sin A ≠ 0 := (mul_pos hρsm_pos hsA_pos).ne'
    rw [hexp_J, mul_sub, mul_one, mul_div_cancel₀ _ hne]
    dsimp only [Dρ]; rw [radialEqLHS_def]; ring
  have hratio : 1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A) = Real.exp (J / (m : ℝ)) := by
    have hne : ρ ^ ((s : ℝ) / m) * Real.sin A ≠ 0 := (mul_pos hρsm_pos hsA_pos).ne'
    rw [hDρ_eq, mul_div_cancel_left₀ _ hne, add_sub_cancel]
  have hlog_eq : Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) = J / (m : ℝ) := by
    rw [hratio, Real.log_exp]
  have hu_var_log : ∑ j : Fin m, (u j - uBar) ^ 2 ≤
      2 * (m : ℝ) * Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) := by
    rw [hlog_eq]
    have : 2 * (m : ℝ) * (J / (m : ℝ)) = 2 * J := by field_simp [hmR.ne']
    linarith
  have hlog_le_lin : 2 * (m : ℝ) * Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) ≤
      2 * (m : ℝ) * Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A) := by
    have hpos_arg : 0 < 1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A) := by
      rw [hratio]; exact Real.exp_pos _
    have h1 := Real.log_le_sub_one_of_pos hpos_arg
    rw [add_sub_cancel_left] at h1
    calc 2 * (m : ℝ) * Real.log (1 + Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A))
        ≤ 2 * (m : ℝ) * (Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (m : ℝ) * Dρ / (ρ ^ ((s : ℝ) / m) * Real.sin A) := by ring
  -- Coefficient variance bound
  set βBar := (∑ j : Fin m, β j) / (m : ℝ)
  set cρ := ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2
  have hcρ_pos : 0 < cρ := by dsimp only [cρ]; positivity
  have hw_norm : ‖w‖ = ρ ^ q := by
    dsimp only [w]
    rw [hw_polar, norm_mul, Complex.norm_of_nonneg hρq_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpair_le : ∀ i j : Fin m, (β i - β j) ^ 2 ≤ cρ⁻¹ ^ 2 * (u i - u j) ^ 2 := fun i j ↦ by
    have hlip := arg_sub_lipschitz_lower hw_im_pos
      ⟨(hβ i).1, (hβ i).2.le⟩ ⟨(hβ j).1, (hβ j).2.le⟩
    rw [hw_im, hw_norm] at hlip
    have hlip' : cρ * |β i - β j| ≤ |u i - u j| := hlip
    have hsq := pow_le_pow_left₀ (mul_nonneg hcρ_pos.le (abs_nonneg _)) hlip' 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg cρ⁻¹)
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hcρ_pos.ne', one_pow, one_mul] at hmul
  have hβ_var : ∑ j : Fin m, (β j - βBar) ^ 2 ≤ cρ⁻¹ ^ 2 * ∑ j : Fin m, (u j - uBar) ^ 2 := by
    rw [sum_sq_sub_mean_eq_sum_pairs hm β, sum_sq_sub_mean_eq_sum_pairs hm u]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p ↦ p.1 < p.2)) ↦ hpair_le p.1 p.2
    rw [← Finset.mul_sum] at hsum
    calc (1 / (m : ℝ)) * ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
            (β p.1 - β p.2) ^ 2
        ≤ (1 / (m : ℝ)) * (cρ⁻¹ ^ 2 *
            ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
              (u p.1 - u p.2) ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = cρ⁻¹ ^ 2 * ((1 / (m : ℝ)) *
            ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
              (u p.1 - u p.2) ^ 2) := by ring
  exact ⟨huBar_eq, hJ_ge, hDρ_eq, hu_var_log, hlog_le_lin, hcρ_pos, hβ_var⟩

/-- Derivative of $H(t) = t^{s/m} \sin A + t^q \sin B$ at any $t > 0$. -/
private lemma hasDerivAt_radialEqLHS {q s m : ℕ} {A B t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialEqLHS q s m A B)
      (((s : ℝ) / m) * t ^ ((s : ℝ) / m - 1) * Real.sin A +
        (q : ℝ) * t ^ (q - 1) * Real.sin B) t := by
  rw [show radialEqLHS q s m A B =
      fun x ↦ x ^ ((s : ℝ) / m) * Real.sin A + x ^ q * Real.sin B from
    funext (radialEqLHS_def q s m A B)]
  exact ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul_const _).add
    ((hasDerivAt_pow q t).mul_const _)

/-- First-order expansion of the modulus deficit
$D_\rho = \sin(A + B) - \mathrm{radialEqLHS}(q, s, m, A, B, \rho)$ at $\rho_*$:
$D_\rho = H'(\rho_*)(\rho_* - \rho) + o(\rho_* - \rho)$ as $\rho \to \rho_*$. -/
theorem hasDerivAt_radialEqLHS_deficit {q s m : ℕ} (hq : 0 < q) (hs : 0 < s) (hm : 0 < m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    let ρStar := candidateRoot q s m A B
    let H' := ((s : ℝ) / m) * ρStar ^ ((s : ℝ) / m - 1) * Real.sin A +
      (q : ℝ) * ρStar ^ (q - 1) * Real.sin B
    0 < H' ∧
      HasDerivAt (fun ρ ↦ Real.sin (A + B) - radialEqLHS q s m A B ρ) (-H') ρStar ∧
      Filter.Tendsto
        (fun ρ ↦ (Real.sin (A + B) - radialEqLHS q s m A B ρ) / (ρStar - ρ))
        (𝓝[≠] ρStar) (𝓝 H') := by
  set ρStar := candidateRoot q s m A B
  have hρStar := candidateRoot_mem_Ioo hq hs hm hA hB hAB
  have hρStar_eq := radialEqLHS_candidateRoot hq hs hm hA hB hAB
  have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hH'_pos : 0 < ((s : ℝ) / m) * ρStar ^ ((s : ℝ) / m - 1) * Real.sin A +
      (q : ℝ) * ρStar ^ (q - 1) * Real.sin B := by
    have : 0 < ρStar ^ ((s : ℝ) / m - 1) := Real.rpow_pos_of_pos hρStar.1 _
    have : 0 < ρStar ^ (q - 1) := pow_pos hρStar.1 _
    have : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    positivity
  have hd : HasDerivAt (fun ρ ↦ Real.sin (A + B) - radialEqLHS q s m A B ρ)
      (-(((s : ℝ) / m) * ρStar ^ ((s : ℝ) / m - 1) * Real.sin A +
        (q : ℝ) * ρStar ^ (q - 1) * Real.sin B)) ρStar :=
    (hasDerivAt_radialEqLHS hρStar.1).const_sub (Real.sin (A + B))
  refine ⟨hH'_pos, hd, ?_⟩
  have hslope := by
    simpa only [neg_neg] using (hasDerivAt_iff_tendsto_slope.mp hd).neg
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ ≠ ρStar)
  rw [slope_def_field, hρStar_eq, sub_self, sub_zero]
  have hne : ρ - ρStar ≠ 0 := sub_ne_zero.mpr hρ
  have hne' : ρStar - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  field_simp [hne, hne']; ring

/-- **Uniform $O(\rho_* - \rho)$ rate (`prop:quantitative-rigidity`)**: For fixed Farey parameters
$(p, r, q, s, m)$, any compact subinterval $[\vartheta_1, \vartheta_2] \subset (2\pi p/q,
2\pi r/s)$ on which $A + B < \pi$, and any lower bound $\rho_0 > 0$, there exist uniform constants
$C_u, C_\beta > 0$ such that for all $\vartheta \in [\vartheta_1, \vartheta_2]$, all
$\rho \in [\rho_0, 1)$, and all admissible $\beta : \mathrm{Fin}\, m \to [0, 1)$ satisfying the
product relation and real argument identity,
$\sum_j (u_j - \bar u)^2 \le C_u (\rho_* - \rho)$ and
$\sum_j (\beta_j - \bar \beta)^2 \le C_\beta (\rho_* - \rho)$. -/
theorem quantitative_rigidity_uniform_rate {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    {ϑ₁ ϑ₂ ρ₀ : ℝ}
    (hsub : Set.Icc ϑ₁ ϑ₂ ⊆ Set.Ioo (2 * Real.pi * (p : ℝ) / q) (2 * Real.pi * (r : ℝ) / s))
    (hAB_sub : ∀ ϑ ∈ Set.Icc ϑ₁ ϑ₂, arcA q p ϑ + arcB m s r ϑ < Real.pi)
    (hρ₀ : 0 < ρ₀) :
    ∃ C_u C_β : ℝ, 0 < C_u ∧ 0 < C_β ∧
      ∀ ϑ ∈ Set.Icc ϑ₁ ϑ₂, ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ∀ β : Fin m → ℝ, (∀ j : Fin m, β j ∈ Set.Ico 0 1) →
        let ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
        ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
          ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) →
        ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ +
            ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
          2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ)) →
        let A := arcA q p ϑ
        let B := arcB m s r ϑ
        let ρStar := candidateRoot q s m A B
        let u : Fin m → ℝ := fun j ↦ Complex.arg (ω ^ q - (β j : ℂ))
        let uBar := (∑ j : Fin m, u j) / (m : ℝ)
        let βBar := (∑ j : Fin m, β j) / (m : ℝ)
        ∑ j : Fin m, (u j - uBar) ^ 2 ≤ C_u * (ρStar - ρ) ∧
          ∑ j : Fin m, (β j - βBar) ^ 2 ≤ C_β * (ρStar - ρ) := by
  have hs_pos := lt_trans hq hqs
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hne : (Set.Icc ϑ₁ ϑ₂).Nonempty
  · have hA_pos_on : ∀ ϑ ∈ Set.Icc ϑ₁ ϑ₂, 0 < arcA q p ϑ := fun ϑ hϑ ↦ by
      have hlo := (hsub hϑ).1
      rw [arcA_def]
      have := (div_lt_iff₀ hqR).mp hlo
      linarith
    have hB_pos_on : ∀ ϑ ∈ Set.Icc ϑ₁ ϑ₂, 0 < arcB m s r ϑ := fun ϑ hϑ ↦ by
      have hhi := (hsub hϑ).2
      rw [arcB_def]
      have := (lt_div_iff₀ hsR).mp hhi
      exact div_pos (by linarith) hmR
    have hcont : ContinuousOn (fun ϑ ↦ Real.sin (arcA q p ϑ)) (Set.Icc ϑ₁ ϑ₂) :=
      (Real.continuous_sin.comp (continuous_arcA q p)).continuousOn
    obtain ⟨ϑ_min, hϑ_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    set sA_min := Real.sin (arcA q p ϑ_min)
    have hsA_min_pos : 0 < sA_min :=
      Real.sin_pos_of_pos_of_lt_pi (hA_pos_on ϑ_min hϑ_min)
        (by linarith [hB_pos_on ϑ_min hϑ_min, hAB_sub ϑ_min hϑ_min])
    set M_H := ((s : ℝ) / m) * max 1 (ρ₀ ^ ((s : ℝ) / m - 1)) + (q : ℝ)
    have hM_H_pos : 0 < M_H := by
      have : (0 : ℝ) < max 1 (ρ₀ ^ ((s : ℝ) / m - 1)) := lt_max_of_lt_left one_pos
      dsimp only [M_H]; positivity
    set C_u := 2 * (m : ℝ) * M_H / (ρ₀ ^ ((s : ℝ) / m) * sA_min)
    set C_β := (4 / (ρ₀ ^ q * sA_min)) ^ 2 * C_u
    have hCu_pos : 0 < C_u := by dsimp only [C_u]; positivity
    have hCβ_pos : 0 < C_β := by dsimp only [C_β]; positivity
    refine ⟨C_u, C_β, hCu_pos, hCβ_pos, fun ϑ hϑ ρ hρ_lo hρ1 β hβ hprod hphase ↦ ?_⟩
    have hρ0 : 0 < ρ := lt_of_lt_of_le hρ₀ hρ_lo
    have hpi := Real.two_pi_pos
    have hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi) := by
      rw [lt_div_iff₀' hpi]
      have h1 := (hsub hϑ).1
      rwa [mul_div_assoc] at h1
    have hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s := by
      rw [div_lt_iff₀' hpi]
      have h2 := (hsub hϑ).2
      rwa [mul_div_assoc] at h2
    have hA_pos := hA_pos_on ϑ hϑ
    have hB_pos := hB_pos_on ϑ hϑ
    have hAB := hAB_sub ϑ hϑ
    have hsA_ge : sA_min ≤ Real.sin (arcA q p ϑ) := hmin hϑ
    have hsA_pos : 0 < Real.sin (arcA q p ϑ) := lt_of_lt_of_le hsA_min_pos hsA_ge
    have hsB_pos : 0 < Real.sin (arcB m s r ϑ) :=
      Real.sin_pos_of_pos_of_lt_pi hB_pos (by linarith)
    set A := arcA q p ϑ
    set B := arcB m s r ϑ
    set ρStar := candidateRoot q s m A B
    have hρStar_mem := candidateRoot_mem_Ioo hq hs_pos hm hA_pos hB_pos hAB
    have hρStar_eq := radialEqLHS_candidateRoot hq hs_pos hm hA_pos hB_pos hAB
    have hmod := modulus_bound_of_product_phase hq hqs hm hdet hϑ_lo hϑ_hi hAB hρ0 hρ1
      rfl hβ hprod hphase
    have hρ_le_star : ρ ≤ ρStar := hmod.2.2
    have hrig := quantitative_rigidity hq hqs hm hdet hϑ_lo hϑ_hi hAB hρ0 hρ1
      rfl hβ hprod hphase
    -- Bound Dρ ≤ M_H * (ρStar - ρ) via MVT
    have hDρ_le : Real.sin (A + B) - radialEqLHS q s m A B ρ ≤ M_H * (ρStar - ρ) := by
      rcases eq_or_lt_of_le hρ_le_star with rfl | hlt
      · rw [hρStar_eq, sub_self, sub_self, mul_zero]
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (radialEqLHS q s m A B)
          (fun t ↦ ((s : ℝ) / m) * t ^ ((s : ℝ) / m - 1) * Real.sin A +
            (q : ℝ) * t ^ (q - 1) * Real.sin B) hlt
          (fun t ht ↦
            (hasDerivAt_radialEqLHS (lt_of_lt_of_le hρ0 ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ hasDerivAt_radialEqLHS (lt_trans hρ0 ht.1))
        have hξ_lo : ρ₀ ≤ ξ := le_trans hρ_lo hξ.1.le
        have hξ_pos : 0 < ξ := lt_of_lt_of_le hρ₀ hξ_lo
        have hξ_le1 : ξ ≤ 1 := le_trans hξ.2.le hρStar_mem.2.le
        have hpow1 : ξ ^ ((s : ℝ) / m - 1) ≤ max 1 (ρ₀ ^ ((s : ℝ) / m - 1)) := by
          by_cases hexp : 0 ≤ (s : ℝ) / m - 1
          · exact le_trans (Real.rpow_le_one hξ_pos.le hξ_le1 hexp) (le_max_left _ _)
          · push Not at hexp
            exact le_trans (Real.rpow_le_rpow_of_nonpos hρ₀ hξ_lo hexp.le) (le_max_right _ _)
        have hpow2 : ξ ^ (q - 1) ≤ 1 := pow_le_one₀ hξ_pos.le hξ_le1
        have hderiv_le : ((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) * Real.sin A +
            (q : ℝ) * ξ ^ (q - 1) * Real.sin B ≤ M_H := by
          have h1 : ((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) * Real.sin A ≤
              ((s : ℝ) / m) * max 1 (ρ₀ ^ ((s : ℝ) / m - 1)) := by
            calc ((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) * Real.sin A
                ≤ ((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) * 1 :=
                  mul_le_mul_of_nonneg_left (Real.sin_le_one A) (by positivity)
              _ = ((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) := mul_one _
              _ ≤ ((s : ℝ) / m) * max 1 (ρ₀ ^ ((s : ℝ) / m - 1)) :=
                  mul_le_mul_of_nonneg_left hpow1 (by positivity)
          have h2 : (q : ℝ) * ξ ^ (q - 1) * Real.sin B ≤ (q : ℝ) := by
            calc (q : ℝ) * ξ ^ (q - 1) * Real.sin B
                ≤ (q : ℝ) * 1 * 1 := by
                  gcongr; exact Real.sin_le_one B
              _ = (q : ℝ) := by ring
          dsimp only [M_H]; linarith
        have hdiff : Real.sin (A + B) - radialEqLHS q s m A B ρ =
            (((s : ℝ) / m) * ξ ^ ((s : ℝ) / m - 1) * Real.sin A +
              (q : ℝ) * ξ ^ (q - 1) * Real.sin B) * (ρStar - ρ) := by
          rw [← hρStar_eq]
          have hne_sub : ρStar - ρ ≠ 0 := (sub_pos.mpr hlt).ne'
          dsimp only [ρStar] at hslope hne_sub ⊢
          rw [hslope]; field_simp
        rw [hdiff]
        exact mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hlt).le
    have hden_ge : ρ₀ ^ ((s : ℝ) / m) * sA_min ≤ ρ ^ ((s : ℝ) / m) * Real.sin A :=
      mul_le_mul (Real.rpow_le_rpow hρ₀.le hρ_lo (by positivity)) hsA_ge hsA_min_pos.le
        (Real.rpow_pos_of_pos hρ0 _).le
    have hDρ_nonneg : 0 ≤ Real.sin (A + B) - radialEqLHS q s m A B ρ :=
      sub_nonneg.mpr hmod.1
    have hu_bound : ∑ j : Fin m, (Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q -
            (β j : ℂ)) -
          (∑ k : Fin m, Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q -
            (β k : ℂ))) / (m : ℝ)) ^ 2 ≤ C_u * (ρStar - ρ) := by
      have h1 := le_trans hrig.2.2.2.1 hrig.2.2.2.2.1
      have h2 : 2 * (m : ℝ) * (Real.sin (A + B) - radialEqLHS q s m A B ρ) /
            (ρ ^ ((s : ℝ) / m) * Real.sin A) ≤
          2 * (m : ℝ) * (M_H * (ρStar - ρ)) / (ρ₀ ^ ((s : ℝ) / m) * sA_min) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hDρ_le (by positivity))
          (by positivity) hden_ge
      calc _ ≤ 2 * (m : ℝ) * (Real.sin (A + B) - radialEqLHS q s m A B ρ) /
              (ρ ^ ((s : ℝ) / m) * Real.sin A) := h1
        _ ≤ 2 * (m : ℝ) * (M_H * (ρStar - ρ)) / (ρ₀ ^ ((s : ℝ) / m) * sA_min) := h2
        _ = C_u * (ρStar - ρ) := by dsimp only [C_u]; ring
    have hcρ_ge : ρ₀ ^ q * sA_min / 4 ≤ ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2 := by
      have hnum : ρ₀ ^ q * sA_min ≤ ρ ^ q * Real.sin A :=
        mul_le_mul (pow_le_pow_left₀ hρ₀.le hρ_lo q) hsA_ge hsA_min_pos.le (pow_pos hρ0 q).le
      have hden : (1 + ρ ^ q) ^ 2 ≤ 4 := by
        have hρq_le1 : ρ ^ q ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        nlinarith [pow_pos hρ0 q]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcinv_le : (ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2)⁻¹ ≤ 4 / (ρ₀ ^ q * sA_min) :=
      calc (ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2)⁻¹
          ≤ (ρ₀ ^ q * sA_min / 4)⁻¹ := inv_anti₀ (by positivity) hcρ_ge
        _ = 4 / (ρ₀ ^ q * sA_min) := inv_div _ _
    have hβ_bound : ∑ j : Fin m, (β j - (∑ k : Fin m, β k) / (m : ℝ)) ^ 2 ≤
        C_β * (ρStar - ρ) := by
      have hsq_inv : (ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2)⁻¹ ^ 2 ≤
          (4 / (ρ₀ ^ q * sA_min)) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hrig.2.2.2.2.2.1.le) hcinv_le 2
      have hsum_nonneg : 0 ≤ ∑ j : Fin m,
          (Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q - (β j : ℂ)) -
            (∑ k : Fin m, Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q -
              (β k : ℂ))) / (m : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ∑ j : Fin m, (β j - (∑ k : Fin m, β k) / (m : ℝ)) ^ 2
          ≤ (ρ ^ q * Real.sin A / (1 + ρ ^ q) ^ 2)⁻¹ ^ 2 *
              ∑ j : Fin m, (Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q -
                  (β j : ℂ)) -
                (∑ k : Fin m, Complex.arg (((ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)) ^ q -
                  (β k : ℂ))) / (m : ℝ)) ^ 2 := hrig.2.2.2.2.2.2
        _ ≤ (4 / (ρ₀ ^ q * sA_min)) ^ 2 * (C_u * (ρStar - ρ)) :=
            mul_le_mul hsq_inv hu_bound hsum_nonneg (by positivity)
        _ = C_β * (ρStar - ρ) := by dsimp only [C_β]; ring
    exact ⟨hu_bound, hβ_bound⟩
  · exact ⟨1, 1, one_pos, one_pos, fun ϑ hϑ ↦ (hne ⟨ϑ, hϑ⟩).elim⟩

/-! ### Water-Filling Optimization and Products with Different Exponents -/

/-- Water-filling threshold $c = \sup\{t \in \mathbb{R} : (\exists j,\, t \le U_j) \land
\sum_j \min(t, U_j) \le S\}$ for upper bounds $U : \mathrm{Fin}\, m \to \mathbb{R}$ and total
budget $S$. -/
noncomputable def waterFillLevel {m : ℕ} (U : Fin m → ℝ) (S : ℝ) : ℝ :=
  sSup {c : ℝ | (∃ j : Fin m, c ≤ U j) ∧ ∑ j : Fin m, min c (U j) ≤ S}

/-- Definitional unfolding of `waterFillLevel`. -/
theorem waterFillLevel_def {m : ℕ} (U : Fin m → ℝ) (S : ℝ) :
    waterFillLevel U S =
      sSup {c : ℝ | (∃ j : Fin m, c ≤ U j) ∧ ∑ j : Fin m, min c (U j) ≤ S} := by
  rfl

/-- Water-filling maximizer $v_j^* = \min(\mathrm{waterFillLevel}(U, S), U_j)$. -/
noncomputable def waterFillOpt {m : ℕ} (U : Fin m → ℝ) (S : ℝ) (j : Fin m) : ℝ :=
  min (waterFillLevel U S) (U j)

/-- Definitional unfolding of `waterFillOpt`. -/
theorem waterFillOpt_def {m : ℕ} (U : Fin m → ℝ) (S : ℝ) :
    waterFillOpt U S = fun j ↦ min (waterFillLevel U S) (U j) := by
  rfl

/-- Evaluation of `waterFillOpt` at an index `j`. -/
@[simp]
theorem waterFillOpt_apply {m : ℕ} (U : Fin m → ℝ) (S : ℝ) (j : Fin m) :
    waterFillOpt U S j = min (waterFillLevel U S) (U j) := by
  rfl

private lemma strictMonoOn_sum_min {m : ℕ} (hm : 0 < m) (U : Fin m → ℝ) :
    StrictMonoOn (fun c : ℝ ↦ ∑ j : Fin m, min c (U j))
      (Set.Iic (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U)) := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
  intro c₁ _ c₂ hc₂ hlt
  refine Finset.sum_lt_sum (fun j _ ↦ min_le_min_right (U j) hlt.le) ⟨j₀, Finset.mem_univ _, ?_⟩
  have hc₂_le : c₂ ≤ U j₀ := hj₀ ▸ hc₂
  rw [min_eq_left (lt_of_lt_of_le hlt hc₂_le).le, min_eq_left hc₂_le]
  exact hlt

/-- Existence and uniqueness of the water-filling level `c = waterFillLevel U S` for positive
upper bounds $U_j > 0$ and budget $0 < S \le \sum_j U_j$:
- $c \in (0, \max_j U_j]$ and $\sum_j \min(c, U_j) = S$,
- $c$ is the unique element of $(0, \max_j U_j]$ solving $\sum_j \min(c, U_j) = S$,
- if $S < \sum_j U_j$ then $c \in (0, \max_j U_j)$ (uniquely), and if $S = \sum_j U_j$ then
  $c = \max_j U_j$ and $v_j^* = U_j$. -/
theorem waterFillLevel_spec {m : ℕ} (hm : 0 < m) {U : Fin m → ℝ} (hU : ∀ j : Fin m, 0 < U j)
    {S : ℝ} (hS_pos : 0 < S) (hS_le : S ≤ ∑ j : Fin m, U j) :
    let Umax := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
    let c := waterFillLevel U S
    0 < c ∧ c ≤ Umax ∧ ∑ j : Fin m, min c (U j) = S ∧
      (∀ c' ∈ Set.Ioc 0 Umax, ∑ j : Fin m, min c' (U j) = S → c' = c) ∧
      (S < ∑ j : Fin m, U j → c < Umax) ∧
      (S = ∑ j : Fin m, U j → c = Umax ∧ ∀ j : Fin m, waterFillOpt U S j = U j) := by
  set Umax := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
  have hU_le_max : ∀ j : Fin m, U j ≤ Umax :=
    fun j ↦ Finset.le_sup' U (Finset.mem_univ j)
  have hUmax_pos : 0 < Umax := lt_of_lt_of_le (hU ⟨0, hm⟩) (hU_le_max ⟨0, hm⟩)
  let φ : ℝ → ℝ := fun c ↦ ∑ j : Fin m, min c (U j)
  have hφ_cont : Continuous φ := by
    have h : ∀ s : Finset (Fin m), Continuous (fun c : ℝ ↦ ∑ j ∈ s, min c (U j)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t ha ih =>
        simpa [Finset.sum_insert ha] using (continuous_id.min continuous_const).fun_add ih
    exact h Finset.univ
  have hφ_zero : φ 0 = 0 := by
    dsimp only [φ]
    exact Finset.sum_eq_zero fun j _ ↦ min_eq_left (hU j).le
  have hφ_max : φ Umax = ∑ j : Fin m, U j := by
    dsimp only [φ]
    exact Finset.sum_congr rfl fun j _ ↦ min_eq_right (hU_le_max j)
  have hmono : StrictMonoOn φ (Set.Iic Umax) := strictMonoOn_sum_min hm U
  have hex : ∃ c₀ ∈ Set.Ioc 0 Umax, φ c₀ = S := by
    rcases eq_or_lt_of_le hS_le with rfl | hlt
    · exact ⟨Umax, ⟨hUmax_pos, le_rfl⟩, hφ_max⟩
    · obtain ⟨c₀, hc₀, hφc₀⟩ := intermediate_value_Ioo hUmax_pos.le hφ_cont.continuousOn
        ⟨hφ_zero.symm ▸ hS_pos, hφ_max.symm ▸ hlt⟩
      exact ⟨c₀, ⟨hc₀.1, hc₀.2.le⟩, hφc₀⟩
  obtain ⟨c₀, hc₀, hφc₀⟩ := hex
  have hc_eq : waterFillLevel U S = c₀ := by
    rw [waterFillLevel_def]
    have hmem : c₀ ∈ {c : ℝ | (∃ j : Fin m, c ≤ U j) ∧ φ c ≤ S} := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
      exact ⟨⟨j₀, hj₀.symm ▸ hc₀.2⟩, hφc₀.le⟩
    have hbdd : ∀ c ∈ {c : ℝ | (∃ j : Fin m, c ≤ U j) ∧ φ c ≤ S}, c ≤ c₀ := by
      rintro c ⟨⟨j, hj⟩, hφc⟩
      by_contra hgt
      push Not at hgt
      have hc_le : c ≤ Umax := le_trans hj (hU_le_max j)
      have := hmono hc₀.2 hc_le hgt
      linarith
    exact le_antisymm (csSup_le ⟨c₀, hmem⟩ hbdd) (le_csSup ⟨c₀, hbdd⟩ hmem)
  refine ⟨hc_eq.symm ▸ hc₀.1, hc_eq.symm ▸ hc₀.2, hc_eq.symm ▸ hφc₀,
    fun c' hc' hφc' ↦ ?_, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rw [hc_eq]
    exact hmono.injOn hc'.2 hc₀.2 (hφc'.trans hφc₀.symm)
  · rw [hc_eq]
    refine lt_of_le_of_ne hc₀.2 fun h ↦ ?_
    rw [h, hφ_max] at hφc₀
    linarith
  · have hc_max : waterFillLevel U S = Umax := by
      rw [hc_eq]
      exact hmono.injOn hc₀.2 le_rfl (hφc₀.trans (heq.trans hφ_max.symm))
    exact ⟨hc_max, fun j ↦ by rw [waterFillOpt_apply, hc_max, min_eq_right (hU_le_max j)]⟩

/-- **Water-filling unique maximization of $\prod_j \sin w_j$**: Among all
$w : \mathrm{Fin}\, m \to \mathbb{R}$ satisfying $0 < w_j \le U_j < \pi$ and $\sum_j w_j = S$, the
water-filling profile $v_j^* = \mathrm{waterFillOpt}(U, S, j)$ satisfies
1. $0 < v_j^* \le U_j$ and $\sum_j v_j^* = S$,
2. $\log \frac{\prod_j \sin v_j^*}{\prod_j \sin w_j} \ge \tfrac12 \sum_j (w_j - v_j^*)^2$,
3. $\prod_j \sin w_j \le \prod_j \sin v_j^*$, with equality iff $w = v^*$. -/
theorem waterFillOpt_max_sin_prod {m : ℕ} (hm : 0 < m) {U : Fin m → ℝ}
    (hU_pos : ∀ j : Fin m, 0 < U j) (hU_lt : ∀ j : Fin m, U j < Real.pi)
    {S : ℝ} (hS_pos : 0 < S) (hS_le : S ≤ ∑ j : Fin m, U j) :
    let vStar := waterFillOpt U S
    (∀ j : Fin m, 0 < vStar j ∧ vStar j ≤ U j ∧ vStar j < Real.pi) ∧
      (∑ j : Fin m, vStar j = S) ∧
      ∀ w : Fin m → ℝ, (∀ j : Fin m, 0 < w j ∧ w j ≤ U j) → (∑ j : Fin m, w j = S) →
        (1 / 2 : ℝ) * ∑ j : Fin m, (w j - vStar j) ^ 2 ≤
          Real.log ((∏ j : Fin m, Real.sin (vStar j)) / (∏ j : Fin m, Real.sin (w j))) ∧
        ∏ j : Fin m, Real.sin (w j) ≤ ∏ j : Fin m, Real.sin (vStar j) ∧
        (∏ j : Fin m, Real.sin (w j) = ∏ j : Fin m, Real.sin (vStar j) ↔
          ∀ j : Fin m, w j = vStar j) := by
  have hspec := waterFillLevel_spec hm hU_pos hS_pos hS_le
  set Umax := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
  set c := waterFillLevel U S
  set vStar := waterFillOpt U S
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U
  have hc_pos : 0 < c := hspec.1
  have hc_lt_pi : c < Real.pi :=
    lt_of_le_of_lt hspec.2.1 (by dsimp only [Umax]; rw [hj_max]; exact hU_lt j_max)
  have hsc_pos : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_pos hc_lt_pi
  have hvStar_bounds : ∀ j : Fin m, 0 < vStar j ∧ vStar j ≤ U j ∧ vStar j < Real.pi := fun j ↦ by
    refine ⟨lt_min hc_pos (hU_pos j), min_le_right c (U j),
      lt_of_le_of_lt (min_le_right c (U j)) (hU_lt j)⟩
  have hvStar_sum : ∑ j : Fin m, vStar j = S := hspec.2.2.1
  refine ⟨hvStar_bounds, hvStar_sum, fun w hw hw_sum ↦ ?_⟩
  have hw_lt_pi : ∀ j : Fin m, w j < Real.pi := fun j ↦ lt_of_le_of_lt (hw j).2 (hU_lt j)
  have hs_w : ∀ j : Fin m, 0 < Real.sin (w j) :=
    fun j ↦ Real.sin_pos_of_pos_of_lt_pi (hw j).1 (hw_lt_pi j)
  have hs_v : ∀ j : Fin m, 0 < Real.sin (vStar j) :=
    fun j ↦ Real.sin_pos_of_pos_of_lt_pi (hvStar_bounds j).1 (hvStar_bounds j).2.2
  have hterm : ∀ j : Fin m, Real.log (Real.sin (w j)) - Real.log (Real.sin (vStar j)) ≤
      (Real.cos (vStar j) / Real.sin (vStar j)) * (w j - vStar j) -
        (1 / 2 : ℝ) * (w j - vStar j) ^ 2 := fun j ↦
    log_sin_sub_le_cot_mul_sub_half_sq ⟨(hw j).1, hw_lt_pi j⟩
      ⟨(hvStar_bounds j).1, (hvStar_bounds j).2.2⟩
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hΔ_sum : ∑ j : Fin m, (w j - vStar j) = 0 := by
    rw [Finset.sum_sub_distrib, hw_sum, hvStar_sum, sub_self]
  have hlin_le :
      ∑ j : Fin m, (Real.cos (vStar j) / Real.sin (vStar j)) * (w j - vStar j) ≤ 0 := by
    have hshift :
        ∑ j : Fin m, (Real.cos (vStar j) / Real.sin (vStar j)) * (w j - vStar j) =
          ∑ j : Fin m,
            (Real.cos (vStar j) / Real.sin (vStar j) - Real.cos c / Real.sin c) *
              (w j - vStar j) := by
      have h0 : ∑ j : Fin m, (Real.cos c / Real.sin c) * (w j - vStar j) = 0 := by
        rw [← Finset.mul_sum, hΔ_sum, mul_zero]
      have hsub :
          ∑ j : Fin m,
            (Real.cos (vStar j) / Real.sin (vStar j) - Real.cos c / Real.sin c) *
              (w j - vStar j) =
          (∑ j : Fin m, (Real.cos (vStar j) / Real.sin (vStar j)) * (w j - vStar j)) -
            (∑ j : Fin m, (Real.cos c / Real.sin c) * (w j - vStar j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hshift]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    by_cases hle : c ≤ U j
    · have hvj : vStar j = c := by dsimp only [vStar]; rw [waterFillOpt_apply, min_eq_left hle]
      rw [hvj, sub_self, zero_mul]
    · push Not at hle
      have hvj : vStar j = U j := by
        dsimp only [vStar]; rw [waterFillOpt_apply, min_eq_right hle.le]
      rw [hvj]
      have hsUj : 0 < Real.sin (U j) := Real.sin_pos_of_pos_of_lt_pi (hU_pos j) (hU_lt j)
      have hcot : Real.cos (U j) / Real.sin (U j) - Real.cos c / Real.sin c =
          Real.sin (c - U j) / (Real.sin (U j) * Real.sin c) := by
        rw [Real.sin_sub]
        field_simp [hsUj.ne', hsc_pos.ne']
      have hcot_pos : 0 < Real.cos (U j) / Real.sin (U j) - Real.cos c / Real.sin c := by
        rw [hcot]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hle)
          (by linarith [hU_pos j, hc_lt_pi])) (mul_pos hsUj hsc_pos)
      exact mul_nonpos_of_nonneg_of_nonpos hcot_pos.le (sub_nonpos.mpr (hw j).2)
  have hprod_w_pos : 0 < ∏ j : Fin m, Real.sin (w j) := Finset.prod_pos fun j _ ↦ hs_w j
  have hprod_v_pos : 0 < ∏ j : Fin m, Real.sin (vStar j) := Finset.prod_pos fun j _ ↦ hs_v j
  have hlog_ratio :
      Real.log ((∏ j : Fin m, Real.sin (vStar j)) / (∏ j : Fin m, Real.sin (w j))) =
        (∑ j : Fin m, Real.log (Real.sin (vStar j))) -
          (∑ j : Fin m, Real.log (Real.sin (w j))) := by
    rw [Real.log_div hprod_v_pos.ne' hprod_w_pos.ne',
      Real.log_prod fun j _ ↦ (hs_v j).ne', Real.log_prod fun j _ ↦ (hs_w j).ne']
  have hquad : (1 / 2 : ℝ) * ∑ j : Fin m, (w j - vStar j) ^ 2 ≤
      Real.log ((∏ j : Fin m, Real.sin (vStar j)) / (∏ j : Fin m, Real.sin (w j))) := by
    rw [hlog_ratio]; linarith
  have hlog_nonneg :
      0 ≤ Real.log ((∏ j : Fin m, Real.sin (vStar j)) / (∏ j : Fin m, Real.sin (w j))) :=
    le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hquad
  have hprod_le : ∏ j : Fin m, Real.sin (w j) ≤ ∏ j : Fin m, Real.sin (vStar j) := by
    have h1 : 1 ≤ (∏ j : Fin m, Real.sin (vStar j)) / (∏ j : Fin m, Real.sin (w j)) := by
      have := (Real.log_nonneg_iff (div_pos hprod_v_pos hprod_w_pos)).mp hlog_nonneg
      exact this
    rwa [one_le_div hprod_w_pos] at h1
  refine ⟨hquad, hprod_le, ⟨fun heq ↦ ?_,
    fun hfun ↦ Finset.prod_congr rfl fun j _ ↦ by rw [hfun j]⟩⟩
  rw [heq, div_self hprod_v_pos.ne', Real.log_one] at hquad
  have hsum_zero : ∑ j : Fin m, (w j - vStar j) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heach :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j - vStar j)).mp hsum_zero
  intro j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (heach j (Finset.mem_univ j)))

/-- **Theorem (`thm:unequal-product-bound`)**: Product bound with different exponents
$q_1, \dots, q_m \ge 1$ and integer exponent $e$. Under the product relation and real argument
identity (`eq:unequal-product-phase`), the residual arguments $v_j = M_j - u_j$ satisfy
$0 < v_j \le U_j < \pi$ and $\sum_j v_j = S \in (0, \sum_j U_j]$, and with the water-filling
maximizer $v_j^* = \mathrm{waterFillOpt}(U, S, j)$:
1. $\rho^e \prod_j \sin M_j = \prod_j \sin v_j \le \prod_j \sin v_j^*$
   (`eq:unequal-sharp-product`), with equality iff $v_j = v_j^*$ for all $j$,
2. $\log \frac{\prod_j \sin v_j^*}{\rho^e \prod_j \sin M_j} \ge \tfrac12 \sum_j (v_j - v_j^*)^2$
   (`eq:unequal-quadratic-deficit`),
3. if $S / m \le \min_j U_j$, then $\rho^e \prod_j \sin M_j \le \sin^m (S / m)$ with equality iff
   $v_j = S / m$ for all $j$. -/
theorem unequal_product_bound {m : ℕ} (hm : 0 < m) {q : Fin m → ℕ}
    (_hq : ∀ j : Fin m, 0 < q j) {e L : ℤ} {ρ θ : ℝ} (hρ : 0 < ρ)
    {z : ℂ} (hz : z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (hA : ∀ j : Fin m, Complex.arg (z ^ q j) ∈ Set.Ioo 0 Real.pi)
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ico 0 1)
    (hprod : z ^ e * ∏ j : Fin m, (z ^ q j - (β j : ℂ)) = ∏ j : Fin m, ((1 - β j : ℝ) : ℂ))
    (hphase : (e : ℝ) * θ + ∑ j : Fin m, Complex.arg (z ^ q j - (β j : ℂ)) =
      2 * Real.pi * (L : ℝ)) :
    let A : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j)
    let M : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j - 1)
    let u : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j - (β j : ℂ))
    let v : Fin m → ℝ := fun j ↦ M j - u j
    let U : Fin m → ℝ := fun j ↦ M j - A j
    let S : ℝ := (∑ j : Fin m, M j) + (e : ℝ) * θ - 2 * Real.pi * (L : ℝ)
    let vStar : Fin m → ℝ := waterFillOpt U S
    (∀ j : Fin m, 0 < v j ∧ v j ≤ U j ∧ U j < Real.pi) ∧
      (∑ j : Fin m, v j = S) ∧
      (0 < S ∧ S ≤ ∑ j : Fin m, U j) ∧
      ρ ^ e * ∏ j : Fin m, Real.sin (M j) = ∏ j : Fin m, Real.sin (v j) ∧
      ρ ^ e * ∏ j : Fin m, Real.sin (M j) ≤ ∏ j : Fin m, Real.sin (vStar j) ∧
      (ρ ^ e * ∏ j : Fin m, Real.sin (M j) = ∏ j : Fin m, Real.sin (vStar j) ↔
        ∀ j : Fin m, v j = vStar j) ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (v j - vStar j) ^ 2 ≤
        Real.log ((∏ j : Fin m, Real.sin (vStar j)) / (ρ ^ e * ∏ j : Fin m, Real.sin (M j))) ∧
      (S / (m : ℝ) ≤ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U →
        (∀ j : Fin m, vStar j = S / (m : ℝ)) ∧
        ρ ^ e * ∏ j : Fin m, Real.sin (M j) ≤ Real.sin (S / (m : ℝ)) ^ m ∧
        (ρ ^ e * ∏ j : Fin m, Real.sin (M j) = Real.sin (S / (m : ℝ)) ^ m ↔
          ∀ j : Fin m, v j = S / (m : ℝ))) := by
  set A : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j)
  set M : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j - 1)
  set u : Fin m → ℝ := fun j ↦ Complex.arg (z ^ q j - (β j : ℂ))
  set v : Fin m → ℝ := fun j ↦ M j - u j
  set U : Fin m → ℝ := fun j ↦ M j - A j
  set S : ℝ := (∑ j : Fin m, M j) + (e : ℝ) * θ - 2 * Real.pi * (L : ℝ)
  set vStar : Fin m → ℝ := waterFillOpt U S
  have hw_im_pos : ∀ j : Fin m, 0 < (z ^ q j).im := fun j ↦ by
    have hne : z ^ q j ≠ 0 := fun h ↦ by
      have h0 := (hA j).1
      rw [h, Complex.arg_zero] at h0
      exact lt_irrefl 0 h0
    rw [← Complex.norm_mul_sin_arg (z ^ q j)]
    exact mul_pos (norm_pos_iff.mpr hne) (Real.sin_pos_of_pos_of_lt_pi (hA j).1 (hA j).2)
  have hM_mem : ∀ j : Fin m, M j ∈ Set.Ioo 0 Real.pi := fun j ↦ by
    have him : 0 < (z ^ q j - 1).im := by simpa using hw_im_pos j
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h ↦ ?_,
      Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
    have := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith
  have hv_bounds : ∀ j : Fin m, 0 < v j ∧ v j ≤ U j ∧ U j < Real.pi := fun j ↦ by
    have hu_ge : A j ≤ u j := by
      have h0 : Complex.arg (z ^ q j - ((0 : ℝ) : ℂ)) = A j := by simp [A]
      exact h0 ▸ (strictMono_arg_sub (hw_im_pos j)).monotone (hβ j).1
    have hu_lt : u j < M j := by
      have h1 : Complex.arg (z ^ q j - ((1 : ℝ) : ℂ)) = M j := by simp [M]
      exact h1 ▸ strictMono_arg_sub (hw_im_pos j) (hβ j).2
    exact ⟨sub_pos.mpr hu_lt, sub_le_sub_left hu_ge (M j),
      by dsimp only [U]; linarith [(hM_mem j).2, (hA j).1]⟩
  have hU_pos : ∀ j : Fin m, 0 < U j := fun j ↦ lt_of_lt_of_le (hv_bounds j).1 (hv_bounds j).2.1
  have hU_lt : ∀ j : Fin m, U j < Real.pi := fun j ↦ (hv_bounds j).2.2
  have hv_sum : ∑ j : Fin m, v j = S := by
    dsimp only [v, S]
    rw [Finset.sum_sub_distrib]
    linarith [hphase]
  have hS_pos : 0 < S := by
    rw [← hv_sum]
    exact Finset.sum_pos (fun j _ ↦ (hv_bounds j).1) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hS_le : S ≤ ∑ j : Fin m, U j := by
    rw [← hv_sum]
    exact Finset.sum_le_sum fun j _ ↦ (hv_bounds j).2.1
  -- Product identity ρ^e ∏ sin M_j = ∏ sin v_j
  set g : Fin m → ℂ := fun j ↦ (z ^ q j - (β j : ℂ)) / ((1 - β j : ℝ) : ℂ)
  have hg_sin : ∀ j : Fin m, ‖g j‖ * Real.sin (v j) = Real.sin (M j) := fun j ↦ by
    set w := z ^ q j
    have hw_im : 0 < w.im := hw_im_pos j
    have hM_im : 0 < (w - 1).im := by simpa using hw_im
    have hM_ne0 : w - 1 ≠ 0 := fun h ↦ by rw [h] at hM_im; simp at hM_im
    have hsM_pos : 0 < Real.sin (M j) := Real.sin_pos_of_pos_of_lt_pi (hM_mem j).1 (hM_mem j).2
    set c := (1 - w.re) / w.im
    have hc_eq : c = -Real.cos (M j) / Real.sin (M j) := by
      have := norm_ne_zero_iff.mpr hM_ne0
      have hcos : Real.cos (M j) = (w.re - 1) / ‖w - 1‖ := by
        simpa [M, w] using Complex.cos_arg hM_ne0
      have hsin : Real.sin (M j) = w.im / ‖w - 1‖ := by
        simpa [M, w] using Complex.sin_arg (w - 1)
      dsimp only [c]; rw [hcos, hsin]; field_simp [hsM_pos.ne']; ring
    have hg_arg : Complex.arg (g j) = u j := by
      rw [show g j = ((1 - β j)⁻¹ : ℝ) * (w - (β j : ℂ)) by
          simp only [g, w, div_eq_mul_inv, mul_comm]; push_cast; rfl,
        Complex.arg_real_mul _ (inv_pos.mpr (sub_pos.mpr (hβ j).2))]
    have hcos : ‖g j‖ * Real.cos (u j) = (g j).re := hg_arg ▸ Complex.norm_mul_cos_arg (g j)
    have hsin : ‖g j‖ * Real.sin (u j) = (g j).im := hg_arg ▸ Complex.norm_mul_sin_arg (g j)
    have h1β : 1 - β j ≠ 0 := (sub_pos.mpr (hβ j).2).ne'
    have hline : ‖g j‖ * (Real.sin (v j) / Real.sin (M j)) = 1 := by
      change ‖g j‖ * (Real.sin (M j - u j) / Real.sin (M j)) = 1
      rw [← lineFactor_eq_sin_sub_div_sin (hM_mem j), ← hc_eq, lineFactor_def, mul_add,
        ← mul_assoc, mul_comm ‖g j‖ c, mul_assoc, hcos, hsin]
      simp only [g, w, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, c]
      field_simp [(hw_im_pos j).ne', h1β]; ring
    rw [mul_div_assoc', div_eq_one_iff_eq hsM_pos.ne'] at hline
    exact hline
  have hprod_norm : ρ ^ e * ∏ j : Fin m, ‖g j‖ = 1 := by
    have hnorm := congrArg (‖·‖) hprod
    have hzn : ‖z‖ = ρ := by
      rw [hz, norm_mul, Complex.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_zpow, hzn, norm_prod, norm_prod,
      Finset.prod_congr rfl fun j _ ↦ Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
      at hnorm
    have hden_pos : 0 < ∏ j : Fin m, (1 - β j) :=
      Finset.prod_pos fun j _ ↦ sub_pos.mpr (hβ j).2
    have hpg : ∏ j : Fin m, ‖g j‖ =
        (∏ j : Fin m, ‖z ^ q j - (β j : ℂ)‖) / ∏ j : Fin m, (1 - β j) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [g, norm_div, Complex.norm_of_nonneg (sub_nonneg.mpr (hβ j).2.le)]
    rw [hpg, ← mul_div_assoc, div_eq_one_iff_eq hden_pos.ne']
    exact hnorm
  have hprod_sin : ρ ^ e * ∏ j : Fin m, Real.sin (M j) = ∏ j : Fin m, Real.sin (v j) := by
    calc ρ ^ e * ∏ j : Fin m, Real.sin (M j)
        = ρ ^ e * ∏ j : Fin m, (‖g j‖ * Real.sin (v j)) := by
            rw [Finset.prod_congr rfl fun j _ ↦ (hg_sin j).symm]
      _ = (ρ ^ e * ∏ j : Fin m, ‖g j‖) * ∏ j : Fin m, Real.sin (v j) := by
            rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∏ j : Fin m, Real.sin (v j) := by rw [hprod_norm, one_mul]
  have hopt := (waterFillOpt_max_sin_prod hm hU_pos hU_lt hS_pos hS_le).2.2 v
    (fun j ↦ ⟨(hv_bounds j).1, (hv_bounds j).2.1⟩) hv_sum
  refine ⟨hv_bounds, hv_sum, ⟨hS_pos, hS_le⟩, hprod_sin,
    hprod_sin.symm ▸ hopt.2.1, hprod_sin.symm ▸ hopt.2.2, hprod_sin.symm ▸ hopt.1,
    fun havg_le ↦ ?_⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have havg_le_each : ∀ j : Fin m, S / (m : ℝ) ≤ U j := fun j ↦
    le_trans havg_le (Finset.inf'_le U (Finset.mem_univ j))
  have hUmax_ge : S / (m : ℝ) ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ U :=
    le_trans (havg_le_each ⟨0, hm⟩) (Finset.le_sup' U (Finset.mem_univ ⟨0, hm⟩))
  have hsum_avg : ∑ j : Fin m, min (S / (m : ℝ)) (U j) = S := by
    rw [Finset.sum_congr rfl fun j _ ↦ min_eq_left (havg_le_each j),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR.ne']
  have hc_eq : waterFillLevel U S = S / (m : ℝ) :=
    ((waterFillLevel_spec hm hU_pos hS_pos hS_le).2.2.2.1 (S / (m : ℝ))
      ⟨div_pos hS_pos hmR, hUmax_ge⟩ hsum_avg).symm
  have hvStar_eq : ∀ j : Fin m, vStar j = S / (m : ℝ) := fun j ↦ by
    dsimp only [vStar]
    rw [waterFillOpt_apply, hc_eq, min_eq_left (havg_le_each j)]
  have hprod_star : ∏ j : Fin m, Real.sin (vStar j) = Real.sin (S / (m : ℝ)) ^ m := by
    rw [Finset.prod_congr rfl fun j _ ↦ by rw [hvStar_eq j],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hvStar_eq, ?_, ?_⟩
  · rw [← hprod_star]; exact hprod_sin.symm ▸ hopt.2.1
  · rw [← hprod_star, hprod_sin, hopt.2.2]
    exact ⟨fun h j ↦ (h j).trans (hvStar_eq j), fun h j ↦ (h j).trans (hvStar_eq j).symm⟩

/-- **Equal-exponent recovery remark**: Specializing `unequal_product_bound` to $q_j = q$,
$z = \omega$, $\theta = \vartheta$, $e = s - m q$, and $L = r - m p$ yields
$S = m(M - A - B)$ with $S / m = M - A - B < M - A = U_j$, so the sharp bound reduces to
$\rho^{s - mq} \sin^m M \le \sin^m(M - A - B)$ and its equality condition is equivalent to
$u_j = A + B$ for every $j$, to equal coefficients $\beta_j = \beta_k$, and to equality in
`modulus_bound_of_product_phase`. -/
theorem unequal_product_bound_equal_exponents {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    {ϑ ρ : ℝ} (hϑ_lo : (p : ℝ) / q < ϑ / (2 * Real.pi))
    (hϑ_hi : ϑ / (2 * Real.pi) < (r : ℝ) / s)
    (hAB : arcA q p ϑ + arcB m s r ϑ < Real.pi) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ω : ℂ} (hω : ω = (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I))
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ico 0 1)
    (hprod : ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
      ∏ j : Fin m, ((1 - β j : ℝ) : ℂ))
    (hphase : ((s : ℝ) - (m : ℝ) * (q : ℝ)) * ϑ +
        ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
      2 * Real.pi * ((r : ℝ) - (m : ℝ) * (p : ℝ))) :
    let A := arcA q p ϑ
    let B := arcB m s r ϑ
    let M := Complex.arg (ω ^ q - 1)
    let u : Fin m → ℝ := fun j ↦ Complex.arg (ω ^ q - (β j : ℂ))
    let v : Fin m → ℝ := fun j ↦ M - u j
    let e : ℤ := (s : ℤ) - (m : ℤ) * (q : ℤ)
    let L : ℤ := r - (m : ℤ) * p
    let S : ℝ := (∑ _j : Fin m, M) + (e : ℝ) * ϑ - 2 * Real.pi * (L : ℝ)
    S = (m : ℝ) * (M - (A + B)) ∧
      S / (m : ℝ) < M - A ∧
      ρ ^ e * Real.sin M ^ m ≤ Real.sin (M - (A + B)) ^ m ∧
      (ρ ^ e * Real.sin M ^ m = Real.sin (M - (A + B)) ^ m ↔
        ∀ j : Fin m, v j = M - (A + B)) ∧
      ((∀ j : Fin m, v j = M - (A + B)) ↔ ∀ j : Fin m, u j = A + B) ∧
      ((∀ j : Fin m, u j = A + B) ↔ ∀ j k : Fin m, β j = β k) ∧
      (ρ ^ e * Real.sin M ^ m = Real.sin (M - (A + B)) ^ m ↔
        radialEqLHS q s m A B ρ = Real.sin (A + B)) := by
  have hs_pos := lt_trans hq hqs
  have hpi := Real.two_pi_pos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set A := arcA q p ϑ
  set B := arcB m s r ϑ
  have hA_pos : 0 < A := by
    have h := (div_lt_iff₀ hqR).mp (by
      have hm_lo := mul_lt_mul_of_pos_left hϑ_lo hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_lo)
    dsimp only [A]; rw [arcA_def]; linarith
  have hB_pos : 0 < B := by
    have h := (lt_div_iff₀ hsR).mp (by
      have hm_hi := mul_lt_mul_of_pos_left hϑ_hi hpi
      rwa [mul_div_cancel₀ _ hpi.ne', mul_div_assoc'] at hm_hi)
    dsimp only [B]; rw [arcB_def]; exact div_pos (by linarith) hmR
  have hA_lt_pi : A < Real.pi := by linarith
  obtain ⟨_, _, _, hw_im_pos, hw_arg⟩ :=
    hω ▸ omega_pow_q_props (p := p) (q := q) hρ0 hA_pos hA_lt_pi
  rw [show arcA q p ϑ = A from rfl] at hw_arg
  set M := Complex.arg (ω ^ q - 1)
  set u : Fin m → ℝ := fun j ↦ Complex.arg (ω ^ q - (β j : ℂ))
  set v : Fin m → ℝ := fun j ↦ M - u j
  set e : ℤ := (s : ℤ) - (m : ℤ) * (q : ℤ)
  set L : ℤ := r - (m : ℤ) * p
  set S : ℝ := (∑ _j : Fin m, M) + (e : ℝ) * ϑ - 2 * Real.pi * (L : ℝ)
  have hS_eq : S = (m : ℝ) * (M - (A + B)) := by
    dsimp only [S, e, L, A, B]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arcA_def, arcB_def]
    push_cast
    field_simp [hmR.ne']
    ring
  have hS_div : S / (m : ℝ) = M - (A + B) := by
    rw [hS_eq, mul_div_cancel_left₀ _ hmR.ne']
  have hS_lt : S / (m : ℝ) < M - A := by rw [hS_div]; linarith
  have hphase' : (e : ℝ) * ϑ + ∑ j : Fin m, u j = 2 * Real.pi * (L : ℝ) := by
    dsimp only [e, L]; push_cast; exact hphase
  have huneq := unequal_product_bound (q := fun _ : Fin m ↦ q) hm (fun _ ↦ hq) hρ0 hω
    (fun _ ↦ by rw [hw_arg]; exact ⟨hA_pos, hA_lt_pi⟩) hβ hprod hphase'
  have hU_inf : Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun _ : Fin m ↦ M - A) = M - A :=
    Finset.inf'_const ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (M - A)
  have heq_budget := huneq.2.2.2.2.2.2.2 (by
    change S / (m : ℝ) ≤ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j : Fin m ↦ M - Complex.arg (ω ^ q))
    simpa only [hw_arg, hU_inf] using hS_lt.le)
  have hprod_sinM : ∏ _j : Fin m, Real.sin M = Real.sin M ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbound : ρ ^ e * Real.sin M ^ m ≤ Real.sin (M - (A + B)) ^ m := by
    have h := heq_budget.2.1
    rw [hprod_sinM, hS_div] at h
    exact h
  have heq_v : ρ ^ e * Real.sin M ^ m = Real.sin (M - (A + B)) ^ m ↔
      ∀ j : Fin m, v j = M - (A + B) := by
    have h := heq_budget.2.2
    rw [hprod_sinM, hS_div] at h
    exact h
  have hv_iff_u : (∀ j : Fin m, v j = M - (A + B)) ↔ ∀ j : Fin m, u j = A + B :=
    ⟨fun h j ↦ by have := h j; dsimp only [v] at this; linarith,
      fun h j ↦ by dsimp only [v]; rw [h j]⟩
  have hu_iff_β : (∀ j : Fin m, u j = A + B) ↔ ∀ j k : Fin m, β j = β k := by
    constructor
    · intro h j k
      exact (strictMono_arg_sub hw_im_pos).injective ((h j).trans (h k).symm)
    · intro h j
      have hrig := (quantitative_rigidity hq hqs hm hdet hϑ_lo hϑ_hi hAB hρ0 hρ1
        hω hβ hprod hphase).1
      have hconst : ∑ k : Fin m, u k = (m : ℝ) * u j := by
        rw [Finset.sum_congr rfl fun k _ ↦ show u k = u j from
          congrArg (fun x : ℝ ↦ Complex.arg (ω ^ q - (x : ℂ))) (h k j),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only at hrig
      rw [hconst, mul_div_cancel_left₀ _ hmR.ne'] at hrig
      exact hrig
  have hmod_iff := (modulus_bound_of_product_phase hq hqs hm hdet hϑ_lo hϑ_hi hAB hρ0 hρ1
    hω hβ hprod hphase).2.1
  exact ⟨hS_eq, hS_lt, hbound, heq_v, hv_iff_u, hu_iff_β,
    heq_v.trans (hv_iff_u.trans (hu_iff_β.trans hmod_iff.symm))⟩

end Papers.arxiv_2609_26058
