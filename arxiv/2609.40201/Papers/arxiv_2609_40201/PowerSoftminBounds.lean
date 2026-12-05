module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minsen Yuan, Amanuel Adane, James Humann,
   Yue Yu, "Nonlinear Trajectory Optimization Models for Uncrewed Aerial Vehicles with Mobile
   Charging Support", arXiv:2609.40201 (v1), https://arxiv.org/abs/2609.40201v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40201.PowerSoftmin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Smooth Power-Softmin Value and Gradient Direction Bounds (Theorem 1)

Active-complement residual factorization, exponential approximation bounds on both function value
and Clarke gradient alignment cosine, and asymptotic convergence as $p \to \infty$, proving
Theorem 1 and Appendix A of Yuan, Adane, Humann, and Yu
(`arXiv:2609.40201v1`).

## Main declarations

* `Papers.arxiv_2609_40201.softminResidualQ`,
  `Papers.arxiv_2609_40201.powerSoftmin_eq_coordMin_mul`,
  `Papers.arxiv_2609_40201.softminResidualQ_bounds`,
  `Papers.arxiv_2609_40201.one_add_softminResidualQ_rpow_ge_exp`:
  active-complement residual $q_p(z)$, factorization $\phi_p(z) = m^{-1/p} z_{\min}
  (1 + q_p(z))^{-1/p}$, and exponential lower bound.
* `Papers.arxiv_2609_40201.inner_gradient_powerSoftmin_nominalMinGrad`,
  `Papers.arxiv_2609_40201.gradient_cosine_eq_inv_sqrt_sum_ratio`,
  `Papers.arxiv_2609_40201.sum_gradient_ratio_sq_eq`,
  `Papers.arxiv_2609_40201.sum_gradient_ratio_sq_le`:
  gradient-cosine identity and squared gradient-ratio decomposition.
* `Papers.arxiv_2609_40201.powerSoftmin_value_bounds`,
  `Papers.arxiv_2609_40201.powerSoftmin_le_coordMin`,
  `Papers.arxiv_2609_40201.coordMin_le_dim_rpow_mul_powerSoftmin`,
  `Papers.arxiv_2609_40201.powerSoftmin_gradient_cosine_lower_bound`,
  `Papers.arxiv_2609_40201.powerSoftmin_value_and_gradient_bounds`:
  Theorem 1 value and gradient-direction alignment bounds.
* `Papers.arxiv_2609_40201.tendsto_powerSoftmin_coordMin_atTop`,
  `Papers.arxiv_2609_40201.tendsto_powerSoftmin_gradient_cosine_one_atTop`:
  asymptotic exactness of value and gradient direction as $p \to \infty$.

## Source correspondence

Anchored to `method/method.tex` (lines 117–142) and
`Appendix/proof.tex` (lines 1–46):

* `\label{appendix:proof}`, `\label{eqn: gradient ratio}`:
  `softminResidualQ`, `powerSoftmin_eq_coordMin_mul`, `softminResidualQ_bounds`,
  `one_add_softminResidualQ_rpow_ge_exp`, `inner_gradient_powerSoftmin_nominalMinGrad`,
  `gradient_cosine_eq_inv_sqrt_sum_ratio`, `sum_gradient_ratio_sq_eq`, `sum_gradient_ratio_sq_le`.
* `\label{theorem: Lp-norm}`, and line 140: `powerSoftmin_value_bounds`,
  `powerSoftmin_le_coordMin`, `coordMin_le_dim_rpow_mul_powerSoftmin`,
  `powerSoftmin_gradient_cosine_lower_bound`, `powerSoftmin_value_and_gradient_bounds`,
  `tendsto_powerSoftmin_coordMin_atTop`, `tendsto_powerSoftmin_gradient_cosine_one_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2609_40201

/-! ### Private analytic helpers -/

private lemma sum_univ_eq_add_sum_sdiff' {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = ∑ i ∈ s, f i + ∑ j ∈ Finset.univ \ s, f j := by
  have huniv : (Finset.univ : Finset (Fin n)) = s ∪ (Finset.univ \ s) :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ s)).symm
  conv_lhs => rw [huniv]
  exact Finset.sum_union Finset.disjoint_sdiff

private lemma rpow_le_rpow_of_nonpos {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : s ≤ 0) :
    y ^ s ≤ x ^ s := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← neg_neg s, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx (-s)) (Real.rpow_le_rpow hx.le hxy (neg_nonneg.2 hs))

private lemma exp_neg_mul_le_one_add_rpow {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.exp (-(s * t)) ≤ (1 + t) ^ (-s) := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : (Real.exp t) ^ (-s) ≤ (1 + t) ^ (-s) :=
    rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hs)
  have hexp : Real.exp (-(s * t)) = (Real.exp t) ^ (-s) := by
    rw [← Real.exp_mul, show -(s * t) = t * (-s) by ring]
  exact hexp ▸ h2

private lemma tendsto_const_rpow_atTop_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun x : ℝ ↦ a ^ x) atTop atTop := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  have heq : (fun x : ℝ ↦ a ^ x) = fun x : ℝ ↦ Real.exp (Real.log a * x) := by
    ext x
    exact Real.rpow_def_of_pos ha_pos x
  rw [heq]
  exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlog)

/-! ### Active-complement residual factorization and intermediate bounds -/

/-- Nonnegative active-complement residual
`q_p(z) = (1 / |A_min(z)|) ∑_{j ∉ A_min(z)} (z_j / z_min)^{-p}` in the factorization of
`powerSoftmin p z`. -/
noncomputable def softminResidualQ {n : ℕ} [NeZero n] (p : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / ((activeMinSet z).card : ℝ)) *
    ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p)

/-- Definitional unfolding of `softminResidualQ`. -/
theorem softminResidualQ_def {n : ℕ} [NeZero n] (p : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    softminResidualQ p z =
      (1 / ((activeMinSet z).card : ℝ)) *
        ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p) := rfl

/-- Active-set factorization `φ_p(z) = |A_min(z)|^{-1/p} z_min (1 + q_p(z))^{-1/p}` on the
positive orthant. -/
theorem powerSoftmin_eq_coordMin_mul {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    powerSoftmin p z =
      ((activeMinSet z).card : ℝ) ^ (-1 / p) * coordMin z *
        (1 + softminResidualQ p z) ^ (-1 / p) := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hq_nonneg : 0 ≤ softminResidualQ p z :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (div_nonneg (hz j).le hzmin_pos.le) (-p))
  have hsplit : ∑ i : Fin n, (z i) ^ (-p) =
      (((activeMinSet z).card : ℝ) * (coordMin z) ^ (-p)) * (1 + softminResidualQ p z) := by
    rw [sum_univ_eq_add_sum_sdiff' (activeMinSet z)]
    have hact : ∑ i ∈ activeMinSet z, (z i) ^ (-p) =
        ((activeMinSet z).card : ℝ) * (coordMin z) ^ (-p) := by
      have hcongr : ∑ i ∈ activeMinSet z, (z i) ^ (-p) =
          ∑ _i ∈ activeMinSet z, (coordMin z) ^ (-p) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [mem_activeMinSet_iff.1 hi]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hinact : ∑ j ∈ Finset.univ \ activeMinSet z, (z j) ^ (-p) =
        (coordMin z) ^ (-p) *
          ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.div_rpow (hz j).le hzmin_pos.le]
      field_simp [(Real.rpow_pos_of_pos hzmin_pos (-p)).ne']
    rw [hact, hinact, softminResidualQ_def]
    field_simp [hm_pos.ne']
  rw [powerSoftmin_def, hsplit]
  have hzpow_pos : 0 < (coordMin z) ^ (-p) := Real.rpow_pos_of_pos hzmin_pos (-p)
  rw [Real.mul_rpow (mul_pos hm_pos hzpow_pos).le (by linarith),
    Real.mul_rpow hm_pos.le hzpow_pos.le, ← Real.rpow_mul hzmin_pos.le,
    show (-p) * (-1 / p) = 1 by field_simp [hp.ne'], Real.rpow_one]

/-- Two-sided bounds `0 ≤ q_p(z) ≤ ((n - m) / m) (1 + Δ / z_min)^{-p}` on `softminResidualQ`. -/
theorem softminResidualQ_bounds {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    0 ≤ softminResidualQ p z ∧
      softminResidualQ p z ≤
        (((n : ℝ) - ((activeMinSet z).card : ℝ)) / ((activeMinSet z).card : ℝ)) *
          (1 + minGap z / coordMin z) ^ (-p) := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hgap_nonneg : 0 ≤ minGap z := minGap_nonneg z
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (div_nonneg (hz j).le hzmin_pos.le) (-p)), ?_⟩
  rw [softminResidualQ_def]
  have hcard : ((Finset.univ \ activeMinSet z).card : ℝ) =
      (n : ℝ) - ((activeMinSet z).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (card_activeMinSet_le z)]
  have hsum_le : ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p) ≤
      ((n : ℝ) - ((activeMinSet z).card : ℝ)) * (1 + minGap z / coordMin z) ^ (-p) := by
    calc
      ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p)
        ≤ ∑ _j ∈ Finset.univ \ activeMinSet z, (1 + minGap z / coordMin z) ^ (-p) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hratio : 1 + minGap z / coordMin z ≤ z j / coordMin z := by
            have h1 : (coordMin z + minGap z) / coordMin z ≤ z j / coordMin z :=
              div_le_div_of_nonneg_right
                (coordMin_add_minGap_le_of_notMem (Finset.mem_sdiff.1 hj).2) hzmin_pos.le
            rwa [add_div, div_self hzmin_pos.ne'] at h1
          exact rpow_le_rpow_of_nonpos (by positivity) hratio (neg_nonpos.2 hp.le)
      _ = ((Finset.univ \ activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (-p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - ((activeMinSet z).card : ℝ)) * (1 + minGap z / coordMin z) ^ (-p) := by
          rw [hcard]
  calc
    (1 / ((activeMinSet z).card : ℝ)) *
        ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-p)
      ≤ (1 / ((activeMinSet z).card : ℝ)) *
          (((n : ℝ) - ((activeMinSet z).card : ℝ)) * (1 + minGap z / coordMin z) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (((n : ℝ) - ((activeMinSet z).card : ℝ)) / ((activeMinSet z).card : ℝ)) *
          (1 + minGap z / coordMin z) ^ (-p) := by ring

/-- Exponential lower bounds `(1 + q_p(z))^{-1/p} ≥ exp(-q_p(z) / p) ≥
exp((m - n) / (p m (1 + Δ / z_min)^p))`. -/
theorem one_add_softminResidualQ_rpow_ge_exp {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
        (p * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ p)) ≤
      Real.exp (-softminResidualQ p z / p) ∧
    Real.exp (-softminResidualQ p z / p) ≤ (1 + softminResidualQ p z) ^ (-1 / p) := by
  obtain ⟨hq_nonneg, hq_le⟩ := softminResidualQ_bounds hp hz
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hgap_nonneg : 0 ≤ minGap z := minGap_nonneg z
  have hbase_pos : 0 < 1 + minGap z / coordMin z := by positivity
  refine ⟨Real.exp_le_exp.2 ?_, ?_⟩
  · rw [Real.rpow_neg hbase_pos.le] at hq_le
    have hdiv := div_le_div_of_nonneg_right hq_le hp.le
    have hneg := neg_le_neg hdiv
    have hrew : -((((n : ℝ) - ((activeMinSet z).card : ℝ)) / ((activeMinSet z).card : ℝ) *
          ((1 + minGap z / coordMin z) ^ p)⁻¹) / p) =
        (((activeMinSet z).card : ℝ) - (n : ℝ)) /
          (p * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ p) := by
      field_simp [hp.ne', hm_pos.ne', (Real.rpow_pos_of_pos hbase_pos p).ne']
      ring
    rw [hrew] at hneg
    rwa [neg_div]
  · have hstep := exp_neg_mul_le_one_add_rpow hq_nonneg (inv_nonneg.2 hp.le)
    simpa only [inv_mul_eq_div, neg_div, one_div] using hstep

/-- Inner product identity `⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ = (∇ (powerSoftmin p) z) i₀`
for any active minimum index `i₀ ∈ activeMinSet z`. -/
theorem inner_gradient_powerSoftmin_nominalMinGrad {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z)
    {i₀ : Fin n} (hi₀ : i₀ ∈ activeMinSet z) :
    ⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ = (∇ (powerSoftmin p) z) i₀ := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  rw [PiLp.inner_apply, sum_univ_eq_add_sum_sdiff' (activeMinSet z)]
  have hinact : ∑ j ∈ Finset.univ \ activeMinSet z,
      ⟪(∇ (powerSoftmin p) z) j, nominalMinGrad z j⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [nominalMinGrad_apply, ite_eq_right (Finset.mem_sdiff.1 hj).2, inner_zero_right]
  rw [hinact, add_zero]
  have hcongr : ∑ i ∈ activeMinSet z, ⟪(∇ (powerSoftmin p) z) i, nominalMinGrad z i⟫_ℝ =
      ∑ _i ∈ activeMinSet z,
        ((1 : ℝ) / ((activeMinSet z).card : ℝ)) * (∇ (powerSoftmin p) z) i₀ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, nominalMinGrad_apply, ite_eq_left hi]
    rw [gradient_powerSoftmin_apply hp hz i, gradient_powerSoftmin_apply hp hz i₀,
      mem_activeMinSet_iff.1 hi, mem_activeMinSet_iff.1 hi₀]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  field_simp [hm_pos.ne']

/-- Cosine identity expressing `⟪∇ φ_p(z), v^⋆⟫ / (‖∇ φ_p(z)‖ ‖v^⋆‖)` as
`((1 / m) ∑_i (g_i / g_{i₀})^2)^{-1/2}` for any active index `i₀ ∈ activeMinSet z`. -/
theorem gradient_cosine_eq_inv_sqrt_sum_ratio {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z)
    {i₀ : Fin n} (hi₀ : i₀ ∈ activeMinSet z) :
    ⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ /
        (‖∇ (powerSoftmin p) z‖ * ‖nominalMinGrad z‖) =
      ((1 / ((activeMinSet z).card : ℝ)) *
        ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2) ^
        (-(1 : ℝ) / 2) := by
  let g₀ : ℝ := (∇ (powerSoftmin p) z) i₀
  have hg₀_eq : (∇ (powerSoftmin p) z) i₀ = g₀ := rfl
  have hg₀_pos : 0 < g₀ := by
    rw [← hg₀_eq, gradient_powerSoftmin_apply hp hz i₀]
    exact Real.rpow_pos_of_pos (div_pos (powerSoftmin_pos hz) (hz i₀)) (p + 1)
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hsum_pos : 0 < ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [hg₀_eq, div_self hg₀_pos.ne', one_pow]
    exact zero_lt_one
  have hnorm_g : ‖∇ (powerSoftmin p) z‖ =
      g₀ * √(∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2) := by
    have hsq : ‖∇ (powerSoftmin p) z‖ ^ 2 =
        (g₀ * √(∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hsum_pos.le, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hg₀_pos.ne']
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  rw [inner_gradient_powerSoftmin_nominalMinGrad hp hz hi₀, hg₀_eq, hnorm_g, norm_nominalMinGrad]
  have hprod : √(∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2) *
      (1 / √((activeMinSet z).card : ℝ)) =
      √((1 / ((activeMinSet z).card : ℝ)) *
        ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  have hrpow : (((1 / ((activeMinSet z).card : ℝ)) *
      ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2) ^ (-(1 : ℝ) / 2)) =
      (√((1 / ((activeMinSet z).card : ℝ)) *
        ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      Real.sqrt_eq_rpow]
  rw [mul_assoc, hprod, hrpow]
  have hsqrt_ne : √((1 / ((activeMinSet z).card : ℝ)) *
      ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / g₀) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (by positivity) hsum_pos)).ne'
  field_simp [hg₀_pos.ne', hsqrt_ne]

/-- Exact decomposition `∑_i (g_i / g_{i₀})^2 = m + ∑_{j ∉ A_min(z)} (z_j / z_min)^{-2p - 2}`
for any active index `i₀ ∈ activeMinSet z`. -/
theorem sum_gradient_ratio_sq_eq {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z)
    {i₀ : Fin n} (hi₀ : i₀ ∈ activeMinSet z) :
    ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 =
      ((activeMinSet z).card : ℝ) +
        ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-2 * p - 2) := by
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hphi_pos : 0 < powerSoftmin p z := powerSoftmin_pos hz
  rw [sum_univ_eq_add_sum_sdiff' (activeMinSet z)]
  have hact : ∑ i ∈ activeMinSet z,
      ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 =
      ((activeMinSet z).card : ℝ) := by
    have hcongr : ∑ i ∈ activeMinSet z,
        ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 =
        ∑ _i ∈ activeMinSet z, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [gradient_powerSoftmin_apply hp hz i, gradient_powerSoftmin_apply hp hz i₀,
        mem_activeMinSet_iff.1 hi, mem_activeMinSet_iff.1 hi₀,
        div_self (Real.rpow_pos_of_pos (div_pos hphi_pos hzmin_pos) (p + 1)).ne', one_pow]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinact : ∑ j ∈ Finset.univ \ activeMinSet z,
      ((∇ (powerSoftmin p) z) j / (∇ (powerSoftmin p) z) i₀) ^ 2 =
      ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-2 * p - 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_powerSoftmin_apply hp hz j, gradient_powerSoftmin_apply hp hz i₀,
      mem_activeMinSet_iff.1 hi₀,
      ← Real.div_rpow (div_nonneg hphi_pos.le (hz j).le) (div_nonneg hphi_pos.le hzmin_pos.le)]
    have hfrac : (powerSoftmin p z / z j) / (powerSoftmin p z / coordMin z) =
        (z j / coordMin z)⁻¹ := by
      field_simp [hphi_pos.ne', (hz j).ne', hzmin_pos.ne']
    have hratio_pos : 0 < z j / coordMin z := div_pos (hz j) hzmin_pos
    rw [hfrac, Real.inv_rpow hratio_pos.le, ← Real.rpow_neg hratio_pos.le,
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hratio_pos.le]
    congr 1
    push_cast
    ring
  rw [hact, hinact]

/-- Upper bound `∑_i (g_i / g_{i₀})^2 ≤ m + (n - m) (1 + Δ / z_min)^{-2p - 2}` for any active
index `i₀ ∈ activeMinSet z`. -/
theorem sum_gradient_ratio_sq_le {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z)
    {i₀ : Fin n} (hi₀ : i₀ ∈ activeMinSet z) :
    ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 ≤
      ((activeMinSet z).card : ℝ) +
        ((n : ℝ) - ((activeMinSet z).card : ℝ)) * (1 + minGap z / coordMin z) ^ (-2 * p - 2) := by
  rw [sum_gradient_ratio_sq_eq hp hz hi₀]
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hgap_nonneg : 0 ≤ minGap z := minGap_nonneg z
  have hcard : ((Finset.univ \ activeMinSet z).card : ℝ) =
      (n : ℝ) - ((activeMinSet z).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (card_activeMinSet_le z)]
  have hsum_le : ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-2 * p - 2) ≤
      ((n : ℝ) - ((activeMinSet z).card : ℝ)) * (1 + minGap z / coordMin z) ^ (-2 * p - 2) := by
    calc
      ∑ j ∈ Finset.univ \ activeMinSet z, (z j / coordMin z) ^ (-2 * p - 2)
        ≤ ∑ _j ∈ Finset.univ \ activeMinSet z, (1 + minGap z / coordMin z) ^ (-2 * p - 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hratio : 1 + minGap z / coordMin z ≤ z j / coordMin z := by
            have h1 : (coordMin z + minGap z) / coordMin z ≤ z j / coordMin z :=
              div_le_div_of_nonneg_right
                (coordMin_add_minGap_le_of_notMem (Finset.mem_sdiff.1 hj).2) hzmin_pos.le
            rwa [add_div, div_self hzmin_pos.ne'] at h1
          exact rpow_le_rpow_of_nonpos (by positivity) hratio (by linarith)
      _ = ((Finset.univ \ activeMinSet z).card : ℝ) *
            (1 + minGap z / coordMin z) ^ (-2 * p - 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - ((activeMinSet z).card : ℝ)) *
            (1 + minGap z / coordMin z) ^ (-2 * p - 2) := by
          rw [hcard]
  linarith

/-! ### Value and gradient direction bounds and asymptotic sharpness -/

/-- Two-sided multiplicative value bounds
`exp((m - n) / (p m (1 + Δ / z_min)^p)) * z_min ≤ m^{1/p} φ_p(z) ≤ z_min` for `powerSoftmin`. -/
theorem powerSoftmin_value_bounds {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
        (p * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ p)) *
      coordMin z ≤ ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z ∧
    ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z ≤ coordMin z := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hm_cancel : ((activeMinSet z).card : ℝ) ^ (1 / p) *
      ((activeMinSet z).card : ℝ) ^ (-1 / p) = 1 := by
    rw [← Real.rpow_add hm_pos, show 1 / p + (-1 / p) = 0 by ring, Real.rpow_zero]
  have hprod : ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z =
      (1 + softminResidualQ p z) ^ (-1 / p) * coordMin z := by
    rw [powerSoftmin_eq_coordMin_mul hp hz]
    calc
      ((activeMinSet z).card : ℝ) ^ (1 / p) *
          (((activeMinSet z).card : ℝ) ^ (-1 / p) * coordMin z *
            (1 + softminResidualQ p z) ^ (-1 / p))
        = (((activeMinSet z).card : ℝ) ^ (1 / p) * ((activeMinSet z).card : ℝ) ^ (-1 / p)) *
            ((1 + softminResidualQ p z) ^ (-1 / p) * coordMin z) := by ring
      _ = (1 + softminResidualQ p z) ^ (-1 / p) * coordMin z := by rw [hm_cancel, one_mul]
  rw [hprod]
  obtain ⟨hexp1, hexp2⟩ := one_add_softminResidualQ_rpow_ge_exp hp hz
  obtain ⟨hq_nonneg, -⟩ := softminResidualQ_bounds hp hz
  refine ⟨mul_le_mul_of_nonneg_right (hexp1.trans hexp2) hzmin_pos.le, ?_⟩
  have hle1 : (1 + softminResidualQ p z) ^ (-1 / p) ≤ 1 := by
    have h := rpow_le_rpow_of_nonpos (s := -1 / p) zero_lt_one
      (by linarith : (1 : ℝ) ≤ 1 + softminResidualQ p z)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
    rwa [Real.one_rpow] at h
  calc
    (1 + softminResidualQ p z) ^ (-1 / p) * coordMin z ≤ 1 * coordMin z :=
      mul_le_mul_of_nonneg_right hle1 hzmin_pos.le
    _ = coordMin z := one_mul _

/-- `powerSoftmin p z` under-approximates `coordMin z` on the positive orthant for all `0 < p`. -/
theorem powerSoftmin_le_coordMin {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    powerSoftmin p z ≤ coordMin z := by
  have hm_ge_one : (1 : ℝ) ≤ (activeMinSet z).card := by
    exact_mod_cast one_le_card_activeMinSet z
  have hm_rpow : 1 ≤ ((activeMinSet z).card : ℝ) ^ (1 / p) :=
    Real.one_le_rpow hm_ge_one (by positivity)
  calc
    powerSoftmin p z = 1 * powerSoftmin p z := (one_mul _).symm
    _ ≤ ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z :=
        mul_le_mul_of_nonneg_right hm_rpow (powerSoftmin_pos hz).le
    _ ≤ coordMin z := (powerSoftmin_value_bounds hp hz).2

/-- Dimension-dependent multiplicative upper bound `coordMin z ≤ n^{1/p} * powerSoftmin p z` on
the positive orthant for all `0 < p`. -/
theorem coordMin_le_dim_rpow_mul_powerSoftmin {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    coordMin z ≤ (n : ℝ) ^ (1 / p) * powerSoftmin p z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hsum_pos : 0 < ∑ i : Fin n, (z i) ^ (-p) :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hz i) (-p)) Finset.univ_nonempty
  have hsum_le : ∑ i : Fin n, (z i) ^ (-p) ≤ (n : ℝ) * (coordMin z) ^ (-p) := by
    calc
      ∑ i : Fin n, (z i) ^ (-p) ≤ ∑ _i : Fin n, (coordMin z) ^ (-p) :=
        Finset.sum_le_sum fun i _ ↦
          rpow_le_rpow_of_nonpos hzmin_pos (coordMin_le z i) (neg_nonpos.2 hp.le)
      _ = (n : ℝ) * (coordMin z) ^ (-p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow_le : ((n : ℝ) * (coordMin z) ^ (-p)) ^ (-1 / p) ≤ powerSoftmin p z := by
    rw [powerSoftmin_def]
    exact rpow_le_rpow_of_nonpos hsum_pos hsum_le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  have hlhs : ((n : ℝ) * (coordMin z) ^ (-p)) ^ (-1 / p) =
      (n : ℝ) ^ (-1 / p) * coordMin z := by
    rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hzmin_pos.le (-p)),
      ← Real.rpow_mul hzmin_pos.le, show (-p) * (-1 / p) = 1 by field_simp [hp.ne'],
      Real.rpow_one]
  rw [hlhs] at hpow_le
  have hmul := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hn_pos.le (1 / p))
  have hcancel : (n : ℝ) ^ (1 / p) * ((n : ℝ) ^ (-1 / p) * coordMin z) = coordMin z := by
    rw [← mul_assoc, ← Real.rpow_add hn_pos, show 1 / p + (-1 / p) = 0 by ring,
      Real.rpow_zero, one_mul]
  rwa [hcancel] at hmul

/-- Lower bound on the cosine of the angle between `∇ (powerSoftmin p) z` and the nominal Clarke
generalized gradient `nominalMinGrad z`. -/
theorem powerSoftmin_gradient_cosine_lower_bound {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
        (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))) ≤
      ⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ /
        (‖∇ (powerSoftmin p) z‖ * ‖nominalMinGrad z‖) := by
  obtain ⟨i₀, hi₀⟩ := activeMinSet_nonempty z
  rw [gradient_cosine_eq_inv_sqrt_sum_ratio hp hz hi₀]
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hgap_nonneg : 0 ≤ minGap z := minGap_nonneg z
  have hbase_pos : 0 < 1 + minGap z / coordMin z := by positivity
  have hm_le_n : ((activeMinSet z).card : ℝ) ≤ n := by exact_mod_cast card_activeMinSet_le z
  set r : ℝ := ((n : ℝ) - ((activeMinSet z).card : ℝ)) /
    (((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))
  have hr_nonneg : 0 ≤ r :=
    div_nonneg (sub_nonneg.2 hm_le_n) (mul_pos hm_pos (Real.rpow_pos_of_pos hbase_pos _)).le
  have hsum_pos : 0 < (1 / ((activeMinSet z).card : ℝ)) *
      ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 := by
    refine mul_pos (by positivity) (Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩)
    have hg₀_pos : 0 < (∇ (powerSoftmin p) z) i₀ := by
      rw [gradient_powerSoftmin_apply hp hz i₀]
      exact Real.rpow_pos_of_pos (div_pos (powerSoftmin_pos hz) (hz i₀)) (p + 1)
    rw [div_self hg₀_pos.ne', one_pow]
    exact zero_lt_one
  have hbound : (1 / ((activeMinSet z).card : ℝ)) *
      ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2 ≤ 1 + r := by
    have hmul := mul_le_mul_of_nonneg_left (sum_gradient_ratio_sq_le hp hz hi₀) (by positivity :
      0 ≤ (1 : ℝ) / ((activeMinSet z).card : ℝ))
    have hrew : (1 / ((activeMinSet z).card : ℝ)) *
        (((activeMinSet z).card : ℝ) + ((n : ℝ) - ((activeMinSet z).card : ℝ)) *
          (1 + minGap z / coordMin z) ^ (-2 * p - 2)) = 1 + r := by
      rw [show -2 * p - 2 = -(2 * p + 2) by ring, Real.rpow_neg hbase_pos.le]
      dsimp only [r]
      field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hbase_pos (2 * p + 2)).ne']
    rwa [hrew] at hmul
  have hrpow : (1 + r) ^ (-(1 : ℝ) / 2) ≤
      ((1 / ((activeMinSet z).card : ℝ)) *
        ∑ i : Fin n, ((∇ (powerSoftmin p) z) i / (∇ (powerSoftmin p) z) i₀) ^ 2) ^
        (-(1 : ℝ) / 2) :=
    rpow_le_rpow_of_nonpos hsum_pos hbound (by norm_num)
  have hexp : Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
      (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))) ≤
      (1 + r) ^ (-(1 : ℝ) / 2) := by
    have hstep := exp_neg_mul_le_one_add_rpow hr_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)
    have harg : -(((1 : ℝ) / 2) * r) =
        (((activeMinSet z).card : ℝ) - (n : ℝ)) /
          (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2)) := by
      dsimp only [r]
      field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hbase_pos (2 * p + 2)).ne']
      ring
    rw [harg, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at hstep
    exact hstep
  exact hexp.trans hrpow

/-- Joint value and gradient-cosine error bounds for the smooth `ℓ_{-p}` minimum approximation
`powerSoftmin p z` on the positive orthant (Theorem 1). -/
theorem powerSoftmin_value_and_gradient_bounds {n : ℕ} [NeZero n] {p : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    (Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
          (p * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ p)) *
        coordMin z ≤ ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z ∧
      ((activeMinSet z).card : ℝ) ^ (1 / p) * powerSoftmin p z ≤ coordMin z) ∧
    Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
        (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))) ≤
      ⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ /
        (‖∇ (powerSoftmin p) z‖ * ‖nominalMinGrad z‖) :=
  ⟨powerSoftmin_value_bounds hp hz, powerSoftmin_gradient_cosine_lower_bound hp hz⟩

/-- Asymptotic value convergence `powerSoftmin p z → coordMin z` as `p → ∞` on the positive
orthant. -/
theorem tendsto_powerSoftmin_coordMin_atTop {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    Tendsto (fun p : ℝ ↦ powerSoftmin p z) atTop (𝓝 (coordMin z)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hexp_zero : Tendsto (fun p : ℝ ↦ -1 / p) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_div, one_div, neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hrpow_one : Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (-1 / p)) atTop (𝓝 (1 : ℝ)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (n : ℝ) ^ t) 0 :=
      Real.continuousAt_const_rpow hn_pos.ne'
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hexp_zero
  have hlow_lim :
      Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (-1 / p) * coordMin z) atTop (𝓝 (coordMin z)) := by
    simpa only [one_mul] using hrpow_one.mul_const (coordMin z)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hle := coordMin_le_dim_rpow_mul_powerSoftmin hp hz
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_pos.le (-1 / p))
    have hcancel : (n : ℝ) ^ (-1 / p) * ((n : ℝ) ^ (1 / p) * powerSoftmin p z) =
        powerSoftmin p z := by
      rw [← mul_assoc, ← Real.rpow_add hn_pos, show -1 / p + 1 / p = 0 by ring,
        Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact powerSoftmin_le_coordMin hp hz

/-- Asymptotic gradient alignment `⟪∇ φ_p(z), v^⋆⟫ / (‖∇ φ_p(z)‖ ‖v^⋆‖) → 1` as `p → ∞` on the
positive orthant. -/
theorem tendsto_powerSoftmin_gradient_cosine_one_atTop {n : ℕ} [NeZero n]
    {z : EuclideanSpace ℝ (Fin n)} (hz : IsPositiveOrthant z) :
    Tendsto (fun p : ℝ ↦
      ⟪∇ (powerSoftmin p) z, nominalMinGrad z⟫_ℝ /
        (‖∇ (powerSoftmin p) z‖ * ‖nominalMinGrad z‖))
      atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (activeMinSet z).card := Nat.cast_pos.2 (card_activeMinSet_pos z)
  have hzmin_pos : 0 < coordMin z := coordMin_pos hz
  have hexp_lim : Tendsto (fun p : ℝ ↦
      Real.exp ((((activeMinSet z).card : ℝ) - (n : ℝ)) /
        (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))))
      atTop (𝓝 1) := by
    rcases (card_activeMinSet_le z).eq_or_lt with hcard_eq | hcard_lt
    · simp only [hcard_eq, sub_self, zero_div, Real.exp_zero]
      exact tendsto_const_nhds
    · have hgap_pos : 0 < minGap z := minGap_pos_of_card_lt hcard_lt
      have hbase_gt : 1 < 1 + minGap z / coordMin z := by
        linarith [div_pos hgap_pos hzmin_pos]
      have hlin : Tendsto (fun p : ℝ ↦ 2 * p + 2) atTop atTop :=
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
      have hpow : Tendsto (fun p : ℝ ↦ (1 + minGap z / coordMin z) ^ (2 * p + 2)) atTop atTop :=
        (tendsto_const_rpow_atTop_of_one_lt hbase_gt).comp hlin
      have hden : Tendsto (fun p : ℝ ↦
          2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2))
          atTop atTop :=
        hpow.const_mul_atTop (by positivity)
      have harg : Tendsto (fun p : ℝ ↦
          (((activeMinSet z).card : ℝ) - (n : ℝ)) /
            (2 * ((activeMinSet z).card : ℝ) * (1 + minGap z / coordMin z) ^ (2 * p + 2)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp harg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact powerSoftmin_gradient_cosine_lower_bound hp hz
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hden_pos : 0 < ‖∇ (powerSoftmin p) z‖ * ‖nominalMinGrad z‖ :=
      mul_pos (norm_gradient_powerSoftmin_pos hp hz) (norm_nominalMinGrad_pos z)
    rw [div_le_one hden_pos]
    exact real_inner_le_norm (∇ (powerSoftmin p) z) (nominalMinGrad z)

end Papers.arxiv_2609_40201
