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
public import Papers.arxiv_2605_07239.SmoothStronglyConvexSetup

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_07239.SmoothStronglyConvexAnchoredUC
import Papers.arxiv_2605_07239.SubgaussianChaining

/-!
# Smooth Strongly Convex ERM Upper Bounds

Localized ERM upper bound over bounded and unbounded integer boxes and accelerated
$O(1/\varepsilon)$ ERM upper bound over continuous closed convex sets for smooth strongly convex
stochastic objectives.

## Main declarations

- `Papers.arxiv_2605_07239.sc_erm_upper`: localized ERM sample complexity upper bound
  $O((\sigma^2 d \min\{\kappa, \lfloor R \rfloor^2\} / \varepsilon^2)(d + \log(1/\delta)))$
  over $X_R^{(\infty)}$ for $R \in [1, \infty]$ and $0 < \varepsilon \le \mu d$
  (`\label{thm:sc-erm-upper-lower}`, upper bound).
- `Papers.arxiv_2605_07239.thm_sc_continuous_erm`: accelerated continuous ERM sample complexity
  upper bound $O((\sigma^2 / (\mu \varepsilon))(d + \log(1/\delta)))$ over any nonempty closed
  convex set $K \subseteq \mathbb{R}^d$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Theorem 5.5 (`\label{thm:sc-erm-upper-lower}`, `L578-583`, `L1498-1583`, upper bound):
  `sc_erm_upper`.
- Theorem 5.6 (`\label{thm:sc-continuous-erm}`, `L597-603`, `L1815-1878`):
  `thm_sc_continuous_erm`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Peeling Localization Excess-Risk Bound -/

private lemma nat_add_one_sq_le_four_mul_pow (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h2n3 : 2 * (n : ℝ) + 3 ≤ 4 * (2 : ℝ) ^ n := by
      clear ih
      induction n with
      | zero => norm_num
      | succ m ihm =>
        have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ]; linarith
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have hsq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have hdiff : ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 1) ^ 2 + (2 * (n : ℝ) + 3) := by ring
    rw [hsq, hpow, hdiff]
    linarith [ih, h2n3]

private lemma peeling_bound_le {C₁ C₂ : ℝ} (hC₁_pos : 0 < C₁) (hC₂_ge1 : 1 ≤ C₂)
    (hC₂_ge : (64 * C₁ + 32 * √C₁ + 1) ^ 2 ≤ C₂)
    {d m : ℕ} (hd_pos : 1 ≤ d) (hm : 0 < m)
    {μ σ δ A_loc : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA_nn : 0 ≤ A_loc)
    (k : ℕ) :
    let T : ℝ := (d : ℝ) + Real.log (1 / δ)
    let r : ℝ := C₂ * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m))
    let a : ℝ := σ / √(m : ℝ)
    C₁ * a * (2 * √(A_loc + 2 ^ k * r / μ)) *
        (√(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2)) ≤ (2 : ℝ) ^ k / 4 * r := by
  intro T r a
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hT_ge1 : 1 ≤ T := by dsimp [T]; linarith
  have ha_pos : 0 < a := div_pos hσ (Real.sqrt_pos.mpr hm_r)
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le hC₂_ge1
  have hr_pos : 0 < r :=
    mul_pos hC₂_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  have hk_pow : ((k : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ k := nat_add_one_sq_le_four_mul_pow k
  have hk_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hrad1 : √(A_loc + (2 : ℝ) ^ k * r / μ) ≤ √A_loc + √((2 : ℝ) ^ k * r / μ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hA_nn, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ k * r / μ),
      Real.sqrt_nonneg A_loc, Real.sqrt_nonneg ((2 : ℝ) ^ k * r / μ)]
  have hrad2 : √(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2) ≤ 4 * √((2 : ℝ) ^ k * T) := by
    have h1 : √(d : ℝ) ≤ √((2 : ℝ) ^ k * T) := Real.sqrt_le_sqrt <| by
      have hle_T : (d : ℝ) ≤ T := by dsimp [T]; linarith
      nlinarith
    have h2 : √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2) ≤ 3 * √((2 : ℝ) ^ k * T) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : (√((2 : ℝ) ^ k * T)) ^ 2 = (2 : ℝ) ^ k * T := Real.sq_sqrt (by positivity)
      have hlog_T : Real.log (1 / δ) ≤ (2 : ℝ) ^ k * T := by
        have : Real.log (1 / δ) ≤ T := by dsimp [T]; linarith
        nlinarith
      have hkT : ((k : ℝ) + 1) ^ 2 ≤ 4 * ((2 : ℝ) ^ k * T) := by nlinarith
      nlinarith [hsq]
    linarith
  have hmul_a1 : a * √A_loc * √((2 : ℝ) ^ k * T) ≤ (2 : ℝ) ^ k * (r / C₂) := by
    have heq1 : a * √A_loc * √((2 : ℝ) ^ k * T) = √((2 : ℝ) ^ k) * (σ * √(A_loc * T / m)) := by
      dsimp [a]
      rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ k),
        show σ / √(m : ℝ) * √A_loc * (√((2 : ℝ) ^ k) * √T) =
          √((2 : ℝ) ^ k) * (σ * (√A_loc * √T / √(m : ℝ))) by ring,
        ← Real.sqrt_mul hA_nn, ← Real.sqrt_div (by positivity)]
    have hrt_le : √((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hterm_le : σ * √(A_loc * T / m) ≤ r / C₂ := by
      have hr_div : r / C₂ = σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m) := by
        dsimp [r]; rw [mul_div_cancel_left₀ _ hC₂_pos.ne']
      linarith [show 0 ≤ σ ^ 2 * T / (μ * m) by positivity]
    rw [heq1]
    exact (mul_le_mul_of_nonneg_right hrt_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hterm_le (by positivity))
  have hmul_a2 : a * √((2 : ℝ) ^ k * r / μ) * √((2 : ℝ) ^ k * T) ≤
      (2 : ℝ) ^ k * (r / √C₂) := by
    have heq2 : a * √((2 : ℝ) ^ k * r / μ) * √((2 : ℝ) ^ k * T) =
        (2 : ℝ) ^ k * √(r * (σ ^ 2 * T / (μ * m))) := by
      dsimp [a]
      have h1 : √((2 : ℝ) ^ k * r / μ) * √((2 : ℝ) ^ k * T) =
          (2 : ℝ) ^ k * √(r * T / μ) := by
        rw [show (2 : ℝ) ^ k * r / μ = (2 : ℝ) ^ k * (r / μ) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show √((2 : ℝ) ^ k) * √(r / μ) * (√((2 : ℝ) ^ k) * √T) =
            (√((2 : ℝ) ^ k) * √((2 : ℝ) ^ k)) * (√(r / μ) * √T) by ring,
          Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul (by positivity),
          div_mul_eq_mul_div]
      have h2 : σ / √(m : ℝ) * √(r * T / μ) = √(r * (σ ^ 2 * T / (μ * m))) := by
        rw [← Real.sqrt_sq hσ.le, div_mul_eq_mul_div, ← Real.sqrt_mul (sq_nonneg σ),
          ← Real.sqrt_div (by positivity), Real.sq_sqrt (sq_nonneg σ)]
        congr 1; ring
      rw [mul_assoc, h1, ← mul_assoc, mul_comm (σ / √(m : ℝ)) ((2 : ℝ) ^ k), mul_assoc, h2]
    have hterm_le : σ ^ 2 * T / (μ * m) ≤ r / C₂ := by
      have hr_div : r / C₂ = σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m) := by
        dsimp [r]; rw [mul_div_cancel_left₀ _ hC₂_pos.ne']
      linarith [show 0 ≤ σ * √(A_loc * T / m) by positivity]
    have hsq_r : √(r * (σ ^ 2 * T / (μ * m))) ≤ r / √C₂ := by
      rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hC₂_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hterm_le hr_pos.le
      exact hmul.trans_eq (by ring)
    rw [heq2]
    exact mul_le_mul_of_nonneg_left hsq_r (by positivity)
  have hB_exp : C₁ * a * (2 * √(A_loc + 2 ^ k * r / μ)) *
      (√(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2)) ≤
      8 * C₁ * (a * √A_loc * √((2 : ℝ) ^ k * T) +
        a * √((2 : ℝ) ^ k * r / μ) * √((2 : ℝ) ^ k * T)) :=
    calc C₁ * a * (2 * √(A_loc + 2 ^ k * r / μ)) *
          (√(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2))
        ≤ C₁ * a * (2 * (√A_loc + √((2 : ℝ) ^ k * r / μ))) * (4 * √((2 : ℝ) ^ k * T)) := by
          gcongr
      _ = 8 * C₁ * (a * √A_loc * √((2 : ℝ) ^ k * T) +
            a * √((2 : ℝ) ^ k * r / μ) * √((2 : ℝ) ^ k * T)) := by ring
  have hcoef : 8 * C₁ * (1 / C₂ + 1 / √C₂) ≤ 1 / 4 := by
    have hrtC₂ : 64 * C₁ + 32 * √C₁ + 1 ≤ √C₂ := Real.le_sqrt_of_sq_le hC₂_ge
    have h64rt : 64 * C₁ ≤ √C₂ := by linarith [Real.sqrt_nonneg C₁]
    have hC₂_rt : √C₂ ≤ C₂ := by
      rw [Real.sqrt_le_left (zero_le_one.trans hC₂_ge1)]
      nlinarith
    have h64 : 64 * C₁ ≤ C₂ := h64rt.trans hC₂_rt
    have h1 : 8 * C₁ / C₂ ≤ 1 / 8 := (div_le_div_iff₀ hC₂_pos (by norm_num)).mpr (by linarith)
    have h2 : 8 * C₁ / √C₂ ≤ 1 / 8 :=
      (div_le_div_iff₀ (Real.sqrt_pos.mpr hC₂_pos) (by norm_num)).mpr (by linarith)
    linarith [show 8 * C₁ * (1 / C₂ + 1 / √C₂) = 8 * C₁ / C₂ + 8 * C₁ / √C₂ by ring]
  calc C₁ * a * (2 * √(A_loc + 2 ^ k * r / μ)) *
          (√(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2))
      ≤ 8 * C₁ * ((2 : ℝ) ^ k * (r / C₂) + (2 : ℝ) ^ k * (r / √C₂)) :=
        hB_exp.trans (mul_le_mul_of_nonneg_left (add_le_add hmul_a1 hmul_a2) (by positivity))
    _ = (8 * C₁ * (1 / C₂ + 1 / √C₂)) * (2 : ℝ) ^ k * r := by ring
    _ ≤ (1 / 4) * (2 : ℝ) ^ k * r := by gcongr
    _ = (2 : ℝ) ^ k / 4 * r := by ring

private lemma peeling_exp_tsum_le {m : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : Measure (Fin m → Z)} {δ : ℝ} (hδ0 : 0 < δ) {E : ℕ → Set (Fin m → Z)}
    (hE_prob : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (δ * Real.exp (-((k : ℝ) + 1) ^ 2))) :
    P.real (⋃ k : ℕ, E k) ≤ δ := by
  have hsum_exp : Summable (fun k : ℕ ↦ δ * Real.exp (-((k : ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left δ ?_
    refine (Real.summable_exp_nat_mul_of_ge (c := -1) (by norm_num)
      (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) fun k ↦ ?_).congr fun k ↦ by ring_nf
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hdom : ∀ k : ℕ, δ * Real.exp (-((k : ℝ) + 1) ^ 2) ≤ δ * (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    have hk_ge : ((k : ℝ) + 1) ^ 2 ≥ (k : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow : (Real.exp 1) ^ (k + 1) ≥ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    refine mul_le_mul_of_nonneg_left ?_ hδ0.le
    calc Real.exp (-((k : ℝ) + 1) ^ 2)
        ≤ Real.exp (-((k : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp ((k + 1 : ℕ) : ℝ))⁻¹ := by rw [Real.exp_neg]; push_cast; rfl
      _ = ((Real.exp 1) ^ (k + 1))⁻¹ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = (2 : ℝ)⁻¹ ^ (k + 1) := (inv_pow (2 : ℝ) (k + 1)).symm
  have hg_sum : Summable (fun k : ℕ ↦ δ * (2 : ℝ)⁻¹ ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (δ * (2 : ℝ)⁻¹)).congr fun k ↦ by rw [pow_succ]; ring
  have hg_tsum : ∑' k : ℕ, δ * (2 : ℝ)⁻¹ ^ (k + 1) = δ := by
    have hsub : (fun k : ℕ ↦ δ * (2 : ℝ)⁻¹ ^ (k + 1)) = fun k ↦ (δ * 2⁻¹) * (2 : ℝ)⁻¹ ^ k :=
      funext fun k ↦ by rw [pow_succ]; ring
    rw [hsub, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have htsum_le : ∑' k : ℕ, δ * Real.exp (-((k : ℝ) + 1) ^ 2) ≤ δ :=
    (hsum_exp.tsum_le_tsum hdom hg_sum).trans_eq hg_tsum
  have hmeas_union : P (⋃ k : ℕ, E k) ≤ ENNReal.ofReal δ :=
    (measure_iUnion_le E).trans ((tsum_le_tsum hE_prob).trans <|
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_exp).symm.trans_le
        (ENNReal.ofReal_le_ofReal htsum_le))
  have := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas_union
  rwa [ENNReal.toReal_ofReal hδ0.le, ← Measure.real_def] at this

private lemma exists_peeling_excess_risk_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ} {Z : Type*} [MeasurableSpace Z], 0 < m →
      ∀ {μ L σ δ : ℝ}, 0 < μ → μ ≤ L → 0 < σ → 0 < δ → δ < 1 →
      ∀ {X : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
      {D : Measure Z} [IsProbabilityMeasure D],
      (∀ x, Integrable (f x) D) → (∀ x, Measurable (f x)) →
      (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
      HasSubgaussianIncrement X f σ D →
      ∀ {xStar : EuclideanSpace ℝ (Fin d)}, xStar ∈ X →
      IsMinOn (populationLoss f D) X xStar →
      ∀ {A_loc : ℝ}, 0 ≤ A_loc →
      (∀ s : ℝ, 0 ≤ s →
        IsCompact {x ∈ X | populationLoss f D x - populationLoss f D xStar ≤ s} ∧
        {x ∈ X | populationLoss f D x - populationLoss f D xStar ≤ s} ⊆
          Metric.closedBall xStar (2 * √(A_loc + s / μ))) →
      ∀ {hatX : (Fin m → Z) → EuclideanSpace ℝ (Fin d)},
      (∀ S, hatX S ∈ X) → (∀ S, IsMinOn (empiricalLoss f S) X (hatX S)) →
      let T : ℝ := (d : ℝ) + Real.log (1 / δ)
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S : Fin m → Z |
        populationLoss f D (hatX S) - populationLoss f D xStar ≤
          C * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m))} := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := subgaussian_euclidean_ball_sup_le
  let C₂ : ℝ := max 1 ((64 * C₁ + 32 * √C₁ + 1) ^ 2)
  have hC₂_ge1 : 1 ≤ C₂ := le_max_left _ _
  have hC₂_ge : (64 * C₁ + 32 * √C₁ + 1) ^ 2 ≤ C₂ := le_max_right _ _
  refine ⟨2 * C₂, by linarith, ?_⟩
  intro d m Z _ hm μ L σ δ hμ hμL hσ hδ0 hδ1 X f D _ hint hmeas hf hinc xStar hxStar
    hmin_pop A_loc hA_nn hloc hatX hhat_mem hhat_min T
  let P : Measure (Fin m → Z) := Measure.pi fun _ : Fin m ↦ D
  let Δ_D : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ populationLoss f D x - populationLoss f D xStar
  let Δ_S : (Fin m → Z) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun S x ↦ empiricalLoss f S x - empiricalLoss f S xStar
  let G : EuclideanSpace ℝ (Fin d) → (Fin m → Z) → ℝ := fun x S ↦ Δ_D x - Δ_S S x
  have hΔ_nn (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ X) : 0 ≤ Δ_D x :=
    sub_nonneg.mpr (hmin_pop hx)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let a : ℝ := σ / √(m : ℝ)
  have ha_pos : 0 < a := div_pos hσ (Real.sqrt_pos.mpr hm_r)
  let r : ℝ := C₂ * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m))
  have hr_pos : 0 < r :=
    mul_pos (zero_lt_one.trans_le hC₂_ge1)
      (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  by_cases hd0 : d = 0
  · subst hd0
    have hconst : ∀ S : Fin m → Z,
        Δ_D (hatX S) ≤ 2 * C₂ * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m)) := fun S ↦ by
      dsimp [Δ_D]; rw [Subsingleton.elim (hatX S) xStar, sub_self]; positivity
    have huniv : {S : Fin m → Z | populationLoss f D (hatX S) - populationLoss f D xStar ≤
        2 * C₂ * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m))} = univ := by
      ext S; exact iff_true_intro (hconst S)
    rw [huniv, probReal_univ]; linarith
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let B : ℕ → ℝ := fun k ↦ C₁ * a * (2 * √(A_loc + 2 ^ k * r / μ)) *
    (√(d : ℝ) + √(Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2))
  let A_set : ℝ → Set (EuclideanSpace ℝ (Fin d)) := fun s ↦ {x ∈ X | Δ_D x ≤ s}
  let E : ℕ → Set (Fin m → Z) := fun k ↦
    {S : Fin m → Z | ∃ x : A_set (2 ^ k * r), B k < G x.1 S}
  have hpop_cont : Continuous (populationLoss f D) := by
    obtain ⟨_, -, -, hc, -, -⟩ :=
      (IsStronglyConvexSmooth.populationLoss hint hf).exists_hasLipschitzGrad hμ hμL
    exact hc
  have hemp_cont (S : Fin m → Z) : Continuous (empiricalLoss f S) := by
    obtain ⟨_, -, -, hc, -, -⟩ :=
      (IsStronglyConvexSmooth.empiricalLoss hm S hf).exists_hasLipschitzGrad hμ hμL
    exact hc
  have hG_meas (x : EuclideanSpace ℝ (Fin d)) : Measurable (G x) := by
    have hem (y : EuclideanSpace ℝ (Fin d)) :
        Measurable (fun S : Fin m → Z ↦ empiricalLoss f S y) := by
      simp only [empiricalLoss_apply]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ (hmeas y).comp (measurable_pi_apply i))
    exact measurable_const.sub ((hem x).sub (hem xStar))
  have hG_cont (S : Fin m → Z) : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ G x S) :=
    (hpop_cont.sub continuous_const).sub ((hemp_cont S).sub continuous_const)
  have hE_prob : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (δ * Real.exp (-((k : ℝ) + 1) ^ 2)) :=
    fun k ↦ by
      have hs_nn : 0 ≤ (2 : ℝ) ^ k * r := by positivity
      obtain ⟨hcomp, hsub_ball⟩ := hloc (2 ^ k * r) hs_nn
      have hxStar_mem : xStar ∈ A_set (2 ^ k * r) :=
        ⟨hxStar, by simpa [Δ_D] using hs_nn⟩
      have hG_sep : ProbabilityTheory.IsSeparableProcess (fun x : A_set (2 ^ k * r) ↦ G x.1) P :=
        isSeparableProcess_of_continuous P fun S ↦ (hG_cont S).comp continuous_subtype_val
      have hG0 : ∀ S : Fin m → Z, G xStar S = 0 := fun S ↦ by simp [G, Δ_D, Δ_S]
      have hG_mgf : ∀ x y : A_set (2 ^ k * r), ∀ lam : ℝ,
          Integrable (fun S ↦ Real.exp (lam * (G x.1 S - G y.1 S))) P ∧
          ∫ S, Real.exp (lam * (G x.1 S - G y.1 S)) ∂P ≤
            Real.exp (lam ^ 2 * a ^ 2 * ‖x.1 - y.1‖ ^ 2 / 2) := fun x y lam ↦
        hasSubgaussianMGF_empiricalDiff hm hmeas hinc x.2.1 y.2.1 lam
      let t_k : ℝ := Real.log (1 / δ) + ((k : ℝ) + 1) ^ 2
      have ht_k : 0 < t_k := add_pos hlog_pos (by positivity)
      have htail := hC₁ P (by positivity) ha_pos hcomp hxStar_mem hsub_ball
        (fun x ↦ hG_meas x.1) hG_sep (fun S ↦ hG0 S) hG_mgf ht_k
      let Good_k : Set (Fin m → Z) := {S : Fin m → Z | ∀ x : A_set (2 ^ k * r), G x.1 S ≤ B k}
      have hmeas_good : MeasurableSet Good_k := by
        obtain ⟨D₀, hD₀_ct, hD₀_dense⟩ :=
          TopologicalSpace.exists_countable_dense (A_set (2 ^ k * r))
        have heq : Good_k = ⋂ x ∈ D₀, {S : Fin m → Z | G x.1 S ≤ B k} := by
          ext S
          simp only [Good_k, mem_ofPred_eq, mem_iInter]
          refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
          have hcl : IsClosed {y : A_set (2 ^ k * r) | G y.1 S ≤ B k} :=
            isClosed_le ((hG_cont S).comp continuous_subtype_val) continuous_const
          have hsub_cl : closure D₀ ⊆ {y : A_set (2 ^ k * r) | G y.1 S ≤ B k} :=
            closure_minimal (fun y hy ↦ h y hy) hcl
          rw [hD₀_dense.closure_eq] at hsub_cl
          exact hsub_cl (mem_univ x)
        rw [heq]
        exact MeasurableSet.biInter hD₀_ct fun x _ ↦
          measurableSet_le (hG_meas x.1) measurable_const
      have hEk_compl : E k = Good_kᶜ := by ext S; simp [E, Good_k]
      have hexp_eq : Real.exp (-t_k) = δ * Real.exp (-((k : ℝ) + 1) ^ 2) := by
        dsimp [t_k]
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div,
          inv_inv]
      have hEk_real : P.real (E k) ≤ δ * Real.exp (-((k : ℝ) + 1) ^ 2) := by
        rw [hEk_compl, probReal_compl_eq_one_sub hmeas_good, ← hexp_eq]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k)), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hEk_real
  have hunion_le : P.real (⋃ k : ℕ, E k) ≤ δ := peeling_exp_tsum_le hδ0 hE_prob
  have hB_le : ∀ k : ℕ, B k ≤ (2 : ℝ) ^ k / 4 * r := fun k ↦
    peeling_bound_le hC₁_pos hC₂_ge1 hC₂_ge hd_pos hm hμ hσ hδ0 hδ1 hA_nn k
  have hrel : ∀ S : Fin m → Z, S ∉ (⋃ k : ℕ, E k) → ∀ x ∈ X, G x S ≤ Δ_D x / 2 + r := by
    intro S hS_not x hx
    have hnotE (k : ℕ) : S ∉ E k := fun h ↦ hS_not (mem_iUnion.mpr ⟨k, h⟩)
    have hG_le (k : ℕ) (hx_in : Δ_D x ≤ 2 ^ k * r) : G x S ≤ B k := by
      by_contra! hgt
      exact hnotE k ⟨⟨x, hx, hx_in⟩, hgt⟩
    by_cases hbase : Δ_D x ≤ r
    · have := hG_le 0 (by simpa using hbase)
      have hB0 : B 0 ≤ r / 4 := by simpa [div_eq_mul_inv, mul_comm] using hB_le 0
      linarith [hΔ_nn x hx]
    · push Not at hbase
      have hex_k : ∃ k : ℕ, 1 ≤ k ∧ Δ_D x ≤ 2 ^ k * r := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Δ_D x / r) one_lt_two
        refine ⟨k + 1, Nat.succ_pos k, ?_⟩
        have hk' := (div_lt_iff₀ hr_pos).mp hk
        have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
        nlinarith
      let k₀ : ℕ := Nat.find hex_k
      have hk₀_spec := Nat.find_spec hex_k
      have hk₀_pos : 1 ≤ k₀ := hk₀_spec.1
      have hprev : (2 : ℝ) ^ (k₀ - 1) * r < Δ_D x := by
        cases hkm : k₀ - 1 with
        | zero => simpa [hkm] using hbase
        | succ m' =>
          have hlt : m' + 1 < k₀ := by omega
          have hnot := Nat.find_min hex_k hlt
          push Not at hnot
          exact hnot (by omega)
      have hGk := (hG_le k₀ hk₀_spec.2).trans (hB_le k₀)
      have hpow_k₀ : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk₀_pos]
      rw [hpow_k₀] at hGk
      linarith
  have hGood_sub : (⋃ k : ℕ, E k)ᶜ ⊆ {S : Fin m → Z | Δ_D (hatX S) ≤ 2 * r} := by
    intro S hS
    have hΔS_le : Δ_S S (hatX S) ≤ 0 := sub_nonpos.mpr (hhat_min S hxStar)
    have hhat_G : Δ_D (hatX S) ≤ G (hatX S) S := by dsimp [G]; linarith
    have hrel_S := hrel S hS (hatX S) (hhat_mem S)
    dsimp only [mem_ofPred_eq]
    linarith
  have hcompl_ge : 1 - δ ≤ P.real ((⋃ k : ℕ, E k)ᶜ) := by
    have hmeas_E : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ by
      obtain ⟨D₀, hD₀_ct, hD₀_dense⟩ :=
        TopologicalSpace.exists_countable_dense (A_set (2 ^ k * r))
      have heq : E k = ⋃ x ∈ D₀, {S : Fin m → Z | B k < G x.1 S} := by
        ext S
        simp only [E, mem_ofPred_eq, mem_iUnion]
        refine ⟨?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
        rintro ⟨x, hx⟩
        have hopen : IsOpen {y : A_set (2 ^ k * r) | B k < G y.1 S} :=
          isOpen_lt continuous_const ((hG_cont S).comp continuous_subtype_val)
        obtain ⟨y, hyD, hyU⟩ := hD₀_dense.exists_mem_open hopen ⟨x, hx⟩
        exact ⟨y, hyD, hyU⟩
      rw [heq]
      exact MeasurableSet.biUnion hD₀_ct fun x _ ↦ measurableSet_lt measurable_const (hG_meas x.1)
    rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas_E)]
    linarith
  refine hcompl_ge.trans (measureReal_mono (hGood_sub.trans fun S hS ↦ ?_))
  simpa [Δ_D, r, mul_assoc] using hS

/-! ### 2. Theorem 5.5 (Upper Bound) and Theorem 5.6: Localized ERM Bounds -/

/-- **Theorem 5.5 (Upper bound)**: For $R \in [1, \infty]$,
$0 < \mu \le L$, $\sigma > 0$, $0 < \varepsilon \le \mu d$, and $\delta \in (0, 1)$, ERM over
$X_R^{(\infty)}$ has sample complexity at most
$\lceil C (\sigma^2 d \min\{\kappa, \lfloor R\rfloor^2\} / \varepsilon^2)
(d + \log(1/\delta))\rceil$.
-/
theorem sc_erm_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {R : ℝ≥0∞}, 1 ≤ R → ∀ {μ L σ : ℝ},
      0 < μ → μ ≤ L → 0 < σ →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
      (∀ x, Measurable (f x)) → (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
      ∀ {ε δ : ℝ}, 0 < ε → ε ≤ μ * d → 0 < δ → δ < 1 →
      ermSampleComplexity (linftyIntBall d R) f ε δ
        (scDistributionClass (linftyIntBall d R) f σ) ≤
        Nat.ceil (C * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) *
          ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C_peel, hC_ge1, hpeel⟩ := exists_peeling_excess_risk_bound
  refine ⟨(2 * C_peel) ^ 2, by positivity, ?_⟩
  intro d R hR μ L σ hμ hμL hσ Z _ f hmeas hf ε δ hε hε_le hδ0 hδ1
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have h0 : d = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hε_le
    linarith
  have hκ_ge1 : 1 ≤ effectiveKappa (L / μ) R :=
    one_le_effectiveKappa ((one_le_div hμ).mpr hμL) hR
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let T : ℝ := (d : ℝ) + Real.log (1 / δ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let C : ℝ := (2 * C_peel) ^ 2
  let m : ℕ := Nat.ceil (C * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) * T)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  refine ermSampleComplexity_le_of_isERMSampleSize (isERMSampleSize_iff.mpr ⟨hm_pos, ?_, ?_⟩)
  · exact exists_isERMSelector_linftyIntBall hμ hμL hm_pos R hmeas hf
  · intro hatX hhat D hD
    rw [isERMSelector_iff, isProperRule_iff] at hhat
    rw [mem_scDistributionClass_iff] at hD
    obtain ⟨hD_prob, hint, hinc⟩ := hD
    have _ : IsProbabilityMeasure D := hD_prob
    have hFD_sc := IsStronglyConvexSmooth.populationLoss hint hf
    obtain ⟨xStar, hxStar, hmin_pop⟩ := hFD_sc.exists_isMinOn_closed hμ hμL
      ⟨0, zero_mem_linftyIntBall d R⟩ (isClosed_linftyIntBall d R)
    obtain ⟨_, -, -, hFD_cont, -, -⟩ := hFD_sc.exists_hasLipschitzGrad hμ hμL
    let A_loc : ℝ := (d : ℝ) * effectiveKappa (L / μ) R
    have hA_nn : 0 ≤ A_loc := by positivity
    have hloc : ∀ s : ℝ, 0 ≤ s →
        IsCompact {x ∈ linftyIntBall d R | populationLoss f D x - populationLoss f D xStar ≤ s} ∧
        {x ∈ linftyIntBall d R | populationLoss f D x - populationLoss f D xStar ≤ s} ⊆
          Metric.closedBall xStar (2 * √(A_loc + s / μ)) := by
      intro s hs
      have hsub_ball :
          {x ∈ linftyIntBall d R | populationLoss f D x - populationLoss f D xStar ≤ s} ⊆
            Metric.closedBall xStar (2 * √(A_loc + s / μ)) := fun x ⟨hx, hle⟩ ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact sc_integer_localization hμ hμL hR hFD_sc hxStar hmin_pop hx hs hle
      have hcl :
          IsClosed {x ∈ linftyIntBall d R | populationLoss f D x - populationLoss f D xStar ≤ s} :=
        (isClosed_linftyIntBall d R).inter
          (isClosed_le (hFD_cont.sub continuous_const) continuous_const)
      exact ⟨(isCompact_closedBall xStar (2 * √(A_loc + s / μ))).of_isClosed_subset hcl hsub_ball,
        hsub_ball⟩
    have hprob := hpeel hm_pos hμ hμL hσ hδ0 hδ1 hint hmeas hf hinc hxStar hmin_pop hA_nn hloc
      hhat.1.2 hhat.2
    refine hprob.trans (measureReal_mono fun S hS ↦ ?_)
    change ∀ x ∈ linftyIntBall d R,
      populationLoss f D (hatX S) - populationLoss f D x ≤ ε
    rw [excessLoss_le_iff_of_isMinOn hxStar hmin_pop (hatX S) ε]
    have hm_ceil : C * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) * T ≤ (m : ℝ) :=
      Nat.le_ceil _
    have hm_ge : C * (σ ^ 2 * A_loc / ε ^ 2) * T ≤ (m : ℝ) := by
      linarith [show C * (σ ^ 2 * A_loc / ε ^ 2) * T =
        C * (σ ^ 2 * (d : ℝ) * effectiveKappa (L / μ) R / ε ^ 2) * T by dsimp [A_loc]; ring]
    have h1 : σ * √(A_loc * T / m) ≤ ε / (2 * C_peel) := by
      have hsq : (σ * √(A_loc * T / m)) ^ 2 ≤ (ε / (2 * C_peel)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
        have hm_mul := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg ε)
        have h1' : (2 * C_peel) ^ 2 * (σ ^ 2 * A_loc) * T ≤ (m : ℝ) * ε ^ 2 := by
          linarith [show C * (σ ^ 2 * A_loc / ε ^ 2) * T * ε ^ 2 =
            (2 * C_peel) ^ 2 * (σ ^ 2 * A_loc) * T by dsimp [C]; field_simp [hε.ne']]
        have hdiv : σ ^ 2 * (A_loc * T) / (m : ℝ) ≤ ε ^ 2 / (2 * C_peel) ^ 2 := by
          rw [div_le_div_iff₀ hm_r (by positivity)]
          linarith
        simpa [mul_div_assoc] using hdiv
      nlinarith [sq_nonneg (ε / (2 * C_peel) - σ * √(A_loc * T / m)),
        show 0 ≤ σ * √(A_loc * T / m) by positivity,
        show 0 ≤ ε / (2 * C_peel) by positivity]
    have h2 : σ ^ 2 * T / (μ * m) ≤ ε / (2 * C_peel) := by
      have hinv : 1 / (μ * ε) ≤ A_loc / ε ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hμ hε) (sq_pos_of_pos hε)]
        have hA_ge : (d : ℝ) ≤ A_loc := by
          simpa [A_loc] using mul_le_mul_of_nonneg_left hκ_ge1 (Nat.cast_nonneg d)
        nlinarith [mul_le_mul_of_nonneg_left hε_le hε.le]
      have hge2 : (2 * C_peel) ^ 2 * (σ ^ 2 / (μ * ε)) * T ≤ (m : ℝ) := by
        calc (2 * C_peel) ^ 2 * (σ ^ 2 / (μ * ε)) * T
            = C * (σ ^ 2 * (1 / (μ * ε))) * T := by dsimp [C]; ring
          _ ≤ C * (σ ^ 2 * (A_loc / ε ^ 2)) * T := by gcongr
          _ = C * (σ ^ 2 * A_loc / ε ^ 2) * T := by ring
          _ ≤ (m : ℝ) := hm_ge
      have hC_sq : 2 * C_peel ≤ (2 * C_peel) ^ 2 := by nlinarith
      have hge3 : 2 * C_peel * (σ ^ 2 / (μ * ε)) * T ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_sq (by positivity))
          hT_pos.le).trans hge2
      rw [div_le_div_iff₀ (mul_pos hμ hm_r) (by positivity)]
      have hmul' := mul_le_mul_of_nonneg_right hge3 (mul_pos hμ hε).le
      linarith [show 2 * C_peel * (σ ^ 2 / (μ * ε)) * T * (μ * ε) = 2 * C_peel * (σ ^ 2 * T) by
        field_simp [hμ.ne', hε.ne']]
    have hsum_le : C_peel * (σ * √(A_loc * T / m) + σ ^ 2 * T / (μ * m)) ≤ ε := by
      have hadd := add_le_add h1 h2
      have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ C_peel)
      have hhalf : C_peel * (ε / (2 * C_peel) + ε / (2 * C_peel)) = ε := by
        field_simp [(by positivity : 0 < C_peel).ne']
        ring
      exact hmul.trans_eq hhalf
    exact hS.trans hsum_le

/-- **Theorem 5.6**: Over any nonempty closed convex set
$K \subseteq \mathbb{R}^d$, ERM with $\mu$-strongly convex, $L$-smooth objectives under
$\sigma$-sub-Gaussian increments achieves sample complexity
$m_K^{\mathrm{ERM}}(\varepsilon, \delta; \mathfrak{D}_{\mu, L, \sigma}^{\mathrm{sc}}) \le
\lceil C (\sigma^2 / (\mu \varepsilon)) (d + \log(1/\delta)) \rceil$. -/
theorem thm_sc_continuous_erm :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))},
      K.Nonempty → IsClosed K → Convex ℝ K →
      ∀ {μ L σ : ℝ}, 0 < μ → μ ≤ L → 0 < σ →
      ∀ {Z : Type*} [MeasurableSpace Z] {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
      (∀ x, Measurable (f x)) → (∀ z, IsStronglyConvexSmooth μ L (fun x ↦ f x z)) →
      ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
      ermSampleComplexity K f ε δ (scDistributionClass K f σ) ≤
        Nat.ceil (C * (σ ^ 2 / (μ * ε)) * ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C_peel, hC_ge1, hpeel⟩ := exists_peeling_excess_risk_bound
  refine ⟨C_peel, by linarith, ?_⟩
  intro d K hK_ne hK_cl hK_conv μ L σ hμ hμL hσ Z _ f hmeas hf ε δ hε hδ0 hδ1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let T : ℝ := (d : ℝ) + Real.log (1 / δ)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let m : ℕ := Nat.ceil (C_peel * (σ ^ 2 / (μ * ε)) * T)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_r : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  refine ermSampleComplexity_le_of_isERMSampleSize (isERMSampleSize_iff.mpr ⟨hm_pos, ?_, ?_⟩)
  · exact exists_isERMSelector_closed_convex hμ hμL hm_pos hK_ne hK_cl hK_conv hmeas hf
  · intro hatX hhat D hD
    rw [isERMSelector_iff, isProperRule_iff] at hhat
    rw [mem_scDistributionClass_iff] at hD
    obtain ⟨hD_prob, hint, hinc⟩ := hD
    have _ : IsProbabilityMeasure D := hD_prob
    have hFD_sc := IsStronglyConvexSmooth.populationLoss hint hf
    obtain ⟨xStar, hxStar, hmin_pop⟩ := hFD_sc.exists_isMinOn_closed hμ hμL hK_ne hK_cl
    obtain ⟨_, -, -, hFD_cont, -, -⟩ := hFD_sc.exists_hasLipschitzGrad hμ hμL
    have hFD_scK : StrongConvexOn K μ (populationLoss f D) :=
      ⟨hK_conv, fun x _ y _ a b ha hb hab ↦
        (isStronglyConvexSmooth_iff.mp hFD_sc).1.2 (mem_univ x) (mem_univ y) ha hb hab⟩
    have hloc : ∀ s : ℝ, 0 ≤ s →
        IsCompact {x ∈ K | populationLoss f D x - populationLoss f D xStar ≤ s} ∧
        {x ∈ K | populationLoss f D x - populationLoss f D xStar ≤ s} ⊆
          Metric.closedBall xStar (2 * √(0 + s / μ)) := by
      intro s hs
      have hsub_ball : {x ∈ K | populationLoss f D x - populationLoss f D xStar ≤ s} ⊆
          Metric.closedBall xStar (2 * √(0 + s / μ)) := fun x ⟨hx, hle⟩ ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, zero_add]
        have hqg :=
          (StrongConvexOn.half_mul_norm_sub_sq_le_of_isMinOn hFD_scK hxStar hmin_pop hx).trans hle
        have hnorm_sq : ‖x - xStar‖ ^ 2 ≤ 2 * (s / μ) := by
          have hm := mul_le_mul_of_nonneg_left hqg (by positivity : 0 ≤ 2 / μ)
          linarith [show 2 / μ * (μ / 2 * ‖x - xStar‖ ^ 2) = ‖x - xStar‖ ^ 2 by
            field_simp [hμ.ne'], show 2 / μ * s = 2 * (s / μ) by ring]
        have hrt : ‖x - xStar‖ ≤ √(2 * (s / μ)) := Real.le_sqrt_of_sq_le hnorm_sq
        have h2 : √(2 * (s / μ)) ≤ 2 * √(s / μ) := by
          rw [Real.sqrt_mul two_pos.le]
          have hsq2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          nlinarith [Real.sqrt_nonneg (s / μ)]
        exact hrt.trans h2
      have hcl : IsClosed {x ∈ K | populationLoss f D x - populationLoss f D xStar ≤ s} :=
        hK_cl.inter (isClosed_le (hFD_cont.sub continuous_const) continuous_const)
      exact ⟨(isCompact_closedBall xStar (2 * √(0 + s / μ))).of_isClosed_subset hcl hsub_ball,
        hsub_ball⟩
    have hprob := hpeel hm_pos hμ hμL hσ hδ0 hδ1 hint hmeas hf hinc hxStar hmin_pop le_rfl hloc
      hhat.1.2 hhat.2
    refine hprob.trans (measureReal_mono fun S hS ↦ ?_)
    change ∀ x ∈ K, populationLoss f D (hatX S) - populationLoss f D x ≤ ε
    rw [excessLoss_le_iff_of_isMinOn hxStar hmin_pop (hatX S) ε]
    have hm_ge : C_peel * (σ ^ 2 / (μ * ε)) * T ≤ (m : ℝ) := Nat.le_ceil _
    have hbound : C_peel * (σ * √(0 * T / m) + σ ^ 2 * T / (μ * m)) ≤ ε := by
      rw [zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add]
      rw [mul_div_assoc', div_le_iff₀ (mul_pos hμ hm_r)]
      have hmul := mul_le_mul_of_nonneg_right hm_ge (mul_pos hμ hε).le
      linarith [show C_peel * (σ ^ 2 / (μ * ε)) * T * (μ * ε) = C_peel * (σ ^ 2 * T) by
        field_simp [hμ.ne', hε.ne']]
    exact hS.trans hbound

end Papers.arxiv_2605_07239
