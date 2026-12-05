module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Zero-error expectation
   equals amortized query complexity", arXiv:2608.04152, https://arxiv.org/abs/2608.04152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04152.LowerBounds
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Upper Bounds and Main Asymptotic Theorem (`arXiv:2608.04152`, Sections 5–6)

Formalization of Section 5 (`Proof_upper-bounds.tex`) and Section 6 (`Asymptotics.tex`, Theorem 1)
of Daiki Suruga, *Zero-error expectation equals amortized query complexity* (`arXiv:2608.04152`).

## Main results

* `iidSimplex_chebyshev`: finite-sum Chebyshev inequality for sums of independent coordinate
  functions under `iidSimplex`.
* `exists_dist_upper_worst`, `exists_dist_upper_expected`, `distWorstComplexity_pow_le`,
  `expDistComplexity_pow_le` (Lemma `Lem_algo_CD`, `Proof_upper-bounds.tex:4-16`).
* `exists_rand_upper_worst`, `exists_rand_upper_expected`, `randWorstComplexity_pow_le`,
  `expRandComplexity_pow_le` (Lemma `Lem_algo_CR`, `Proof_upper-bounds.tex:42-55`).
* `expDistComplexity_asymptotics`, `tendsto_expRandComplexity_pow_div`,
  `distWorstComplexity_asymptotics`, `randWorstComplexity_asymptotics`, `thm_asymptotics`
  (Theorem `Thm_asymptotics` / `Thm1`, `Asymptotics.tex:4-27`, `Introduction.tex:93-116`).
-/

public section

namespace Papers.arxiv_2608_04152

open Cslib Convexity Filter Topology Finset Asymptotics
open scoped BigOperators

/-! ### Finite-sum Chebyshev inequality and expected-vs-worst comparisons -/

section ChebyshevAndHelpers

/-- Finite-sum Chebyshev upper-tail inequality for sums of independent bounded functions under
`iidSimplex n p`. -/
theorem iidSimplex_chebyshev {α : Type*} {n : ℕ} (p : StdSimplex ℝ α)
    (X : Fin n → α → ℝ) {t : ℝ} (ht : 0 < t) :
    let m : Fin n → ℝ := fun i ↦ p.weights.sum fun a w ↦ w * X i a
    let v : Fin n → ℝ := fun i ↦ p.weights.sum fun a w ↦ w * (X i a - m i) ^ 2
    ((iidSimplex n p).weights.sum fun z w ↦
      w * if ∑ i : Fin n, m i + t ≤ ∑ i : Fin n, X i (z i) then 1 else 0) ≤
      (∑ i : Fin n, v i) / t ^ 2 := by
  classical
  intro m v
  let Y : Fin n → α → ℝ := fun i a ↦ X i a - m i
  have hY_mean : ∀ i : Fin n, (p.weights.sum fun a w ↦ w * Y i a) = 0 := by
    intro i
    simp only [Y, mul_sub, Finsupp.sum, Finset.sum_sub_distrib]
    have hconst : ∑ a ∈ p.weights.support, p.weights a * m i = m i := by
      rw [← Finset.sum_mul, show ∑ a ∈ p.weights.support, p.weights a = 1 from p.total, one_mul]
    rw [hconst]
    exact sub_self (m i)
  have hvar : ((iidSimplex n p).weights.sum fun z w ↦
      w * (∑ i : Fin n, Y i (z i)) ^ 2) = ∑ i : Fin n, v i := by
    have hsq : ∀ z : Fin n → α, (∑ i : Fin n, Y i (z i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, Y i (z i) * Y j (z j) := fun z ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    simp only [Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin n,
        ∑ z ∈ (iidSimplex n p).weights.support,
          (iidSimplex n p).weights z * (Y i (z i) * Y j (z j)) =
        if j = i then v i else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [ite_true]
        have h1 := sum_weights_iidSimplex_eval p j (fun a ↦ (Y j a) ^ 2)
        simpa only [Finsupp.sum, sq, v, Y] using h1
      · simp only [hji, ite_false]
        have h1 := sum_weights_iidSimplex_mul_of_ne p (Ne.symm hji) (Y i) (Y j)
        rw [hY_mean i, zero_mul] at h1
        simpa only [Finsupp.sum] using h1
    simp_rw [hterm]
    simp
  have hmarkov : t ^ 2 * ((iidSimplex n p).weights.sum fun z w ↦
      w * if ∑ i : Fin n, m i + t ≤ ∑ i : Fin n, X i (z i) then 1 else 0) ≤
      (iidSimplex n p).weights.sum fun z w ↦ w * (∑ i : Fin n, Y i (z i)) ^ 2 := by
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hw : 0 ≤ (iidSimplex n p).weights z := (iidSimplex n p).weights_nonneg z
    by_cases hge : ∑ i : Fin n, m i + t ≤ ∑ i : Fin n, X i (z i)
    · simp only [hge, ite_true, mul_one]
      have hdiff : t ≤ ∑ i : Fin n, Y i (z i) := by
        have hsub : ∑ i : Fin n, Y i (z i) = (∑ i : Fin n, X i (z i)) - ∑ i : Fin n, m i := by
          simp [Y, Finset.sum_sub_distrib]
        linarith
      have hsq_le : t ^ 2 ≤ (∑ i : Fin n, Y i (z i)) ^ 2 :=
        pow_le_pow_left₀ ht.le hdiff 2
      calc t ^ 2 * (iidSimplex n p).weights z
          = (iidSimplex n p).weights z * t ^ 2 := mul_comm _ _
        _ ≤ (iidSimplex n p).weights z * (∑ i : Fin n, Y i (z i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le hw
    · simp only [hge, ite_false, mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  rw [le_div_iff₀ (pow_pos ht 2), mul_comm]
  exact hmarkov.trans hvar.le

/-- Variance of a function bounded in `[0, C]` on `p.weights.support` is at most `C ^ 2`. -/
private theorem simplex_var_le_sq {α : Type*} (p : StdSimplex ℝ α) (g : α → ℝ) {C : ℝ}
    (h0 : ∀ a ∈ p.weights.support, 0 ≤ g a) (hC : ∀ a ∈ p.weights.support, g a ≤ C) :
    let m := p.weights.sum fun a w ↦ w * g a
    (p.weights.sum fun a w ↦ w * (g a - m) ^ 2) ≤ C ^ 2 := by
  intro m
  have hm_nonneg : 0 ≤ m :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (p.weights_nonneg a) (h0 a ha)
  have hvar_eq : (p.weights.sum fun a w ↦ w * (g a - m) ^ 2) =
      (p.weights.sum fun a w ↦ w * (g a) ^ 2) - m ^ 2 := by
    have h1 : ∀ a : α, p.weights a * (g a - m) ^ 2 =
        p.weights a * (g a) ^ 2 - 2 * m * (p.weights a * g a) + p.weights a * m ^ 2 := fun a ↦ by
      ring
    simp only [Finsupp.sum, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have htot : ∑ a ∈ p.weights.support, p.weights a = 1 := p.total
    rw [htot, one_mul]
    change (∑ a ∈ p.weights.support, p.weights a * (g a) ^ 2) - 2 * m * m + m ^ 2 =
      (∑ a ∈ p.weights.support, p.weights a * (g a) ^ 2) - m ^ 2
    ring
  rw [hvar_eq]
  have h2 : (p.weights.sum fun a w ↦ w * (g a) ^ 2) ≤ C ^ 2 := by
    calc (p.weights.sum fun a w ↦ w * (g a) ^ 2)
        ≤ p.weights.sum fun a w ↦ w * C ^ 2 :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 a ha) (hC a ha) 2) (p.weights_nonneg a)
      _ = C ^ 2 := by
          rw [← Finsupp.sum_mul, p.total, one_mul]
  linarith [sq_nonneg m]

/-- `a + b * √n = o(n)` as `n → ∞`. -/
private theorem isLittleO_add_sqrt_nat (a b : ℝ) :
    (fun n : ℕ ↦ a + b * Real.sqrt n) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop 0] with n hn h0
    exact absurd (Nat.cast_eq_zero.mp h0) hn.ne')]
  have hdiv : ∀ᶠ n : ℕ in atTop,
      (a + b * Real.sqrt n) / (n : ℝ) = a * ((n : ℝ)⁻¹) + b * ((Real.sqrt n)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hpos.le
    have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hpos
    have hdiv_sqrt : Real.sqrt n / (n : ℝ) = (Real.sqrt n)⁻¹ := by
      rw [div_eq_iff hpos.ne', eq_inv_mul_iff_mul_eq₀ hspos.ne', hsq]
    rw [add_div, div_eq_mul_inv, mul_div_assoc, hdiv_sqrt]
  refine Tendsto.congr' (hdiv.mono fun _ h ↦ h.symm) ?_
  have h1 : Tendsto (fun n : ℕ ↦ a * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a
  have h2 : Tendsto (fun n : ℕ ↦ b * ((Real.sqrt n)⁻¹)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul b
  simpa only [add_zero] using h1.add h2

/-- If `u n ≤ L + r n / n` eventually with `r = o(n)` and `u` bounded below, then
`limsup u ≤ L`. -/
theorem limsup_le_of_add_isLittleO {u r : ℕ → ℝ} {L : ℝ}
    (hr : r =o[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hle : ∀ᶠ n : ℕ in atTop, u n ≤ L + r n / n)
    (hu_ge : IsBoundedUnder (· ≥ ·) atTop u) :
    limsup u atTop ≤ L := by
  have hlim_r : Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) atTop (𝓝 0) :=
    hr.tendsto_div_nhds_zero
  have hb : Tendsto (fun n : ℕ ↦ L + r n / (n : ℝ)) atTop (𝓝 L) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim_r
  rw [← hb.limsup_eq]
  exact limsup_le_limsup hle hu_ge.isCoboundedUnder_le hb.isBoundedUnder_le

end ChebyshevAndHelpers

/-! ### Lemma `Lem_algo_CD`: Distributional upper bounds (`Proof_upper-bounds.tex`) -/

section DistUpperBounds

variable {ι Z : Type*} [Finite ι] [Finite Z]

/-- **Lemma (`Lem_algo_CD`, worst-case part, `Proof_upper-bounds.tex:4-9`):**
for any `ε > 0`, there is a function `r = o(n)` and, for every `n`, a deterministic algorithm
`t_n` solving `f^n` under `μ^n` with error at most `ε` and worst-case cost at most
`n * D̄^μ_0(f) + r n`. -/
theorem exists_dist_upper_worst {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, ∃ t : DecisionTree (Fin n × ι) (Fin n → Z),
        detRelErrorProb t (prodDist n μ) (powRel f n) ≤ ε ∧
          (t.depth : ℝ) ≤ n * expDistComplexity f μ 0 + r n := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  obtain ⟨z₀, _⟩ := hf x₀ (hμ x₀ hx₀)
  obtain ⟨t₀, ht₀_err, ht₀_depth, ht₀_cost⟩ := exists_det_eq_expDistComplexity_zero hμ hf
  have ht₀_zero : ∀ x ∈ μ.weights.support, f x (t₀.eval x) := by
    intro x hx
    have hsum : ∑ y ∈ μ.weights.support, μ.weights y * (if f y (t₀.eval y) then 0 else 1) = 0 := by
      rwa [detRelErrorProb_eq_sum] at ht₀_err
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (μ.weights_nonneg y) (by split_ifs <;> norm_num)] at hsum
    have h0 := (mul_eq_zero.mp (hsum x hx)).resolve_left (Finsupp.mem_support_iff.mp hx)
    by_contra hnf
    simp [hnf] at h0
  let C : ℝ := Fintype.card ι
  let k : ℝ := 1 / Real.sqrt ε
  have hk_pos : 0 < k := div_pos one_pos (Real.sqrt_pos.mpr hε)
  let r : ℕ → ℝ := fun n ↦ 1 + (k * C) * Real.sqrt n
  refine ⟨r, isLittleO_add_sqrt_nat 1 (k * C), fun n ↦ ?_⟩
  let d : ℕ := Nat.ceil (n * expDistComplexity f μ 0 + k * C * Real.sqrt n)
  let T : DecisionTree (Fin n × ι) (Fin n → Z) := seqProd fun _ ↦ t₀
  let T' : DecisionTree (Fin n × ι) (Fin n → Z) := truncate d (fun _ ↦ z₀) T
  have hD_nonneg : 0 ≤ expDistComplexity f μ 0 :=
    expDistAbortComplexity_nonneg hμ hf le_rfl le_rfl
  have hd_le : (d : ℝ) ≤ n * expDistComplexity f μ 0 + r n := by
    have harg : 0 ≤ n * expDistComplexity f μ 0 + k * C * Real.sqrt n := by positivity
    have hlt := Nat.ceil_lt_add_one harg
    dsimp only [d, r]
    linarith
  have hdepth : (T'.depth : ℝ) ≤ n * expDistComplexity f μ 0 + r n :=
    (Nat.cast_le.mpr (depth_truncate_le d (fun _ ↦ z₀) T)).trans hd_le
  refine ⟨T', ?_, hdepth⟩
  -- Error bound: only inputs with `d < T.cost y` can err.
  have herr_le_trunc : detRelErrorProb T' (prodDist n μ) (powRel f n) ≤
      (iidSimplex n μ).weights.sum fun z w ↦
        w * if (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ) then 1 else 0 := by
    rw [detRelErrorProb_eq_sum, sum_weights_prodDist, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_le_sum fun z hz ↦
      mul_le_mul_of_nonneg_left ?_ ((iidSimplex n μ).weights_nonneg z)
    have hcost_eq : (T.cost (unblock z) : ℝ) = ∑ i : Fin n, (t₀.cost (z i) : ℝ) := by
      simp [T, cost_seqProd, block_unblock]
    by_cases hgt : (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ)
    · simp only [hgt, ite_true]
      split_ifs <;> norm_num
    · simp only [hgt, ite_false]
      have hle : T.cost (unblock z) ≤ d :=
        Nat.cast_le.mp (hcost_eq.trans_le (not_lt.mp hgt))
      have heval : T'.eval (unblock z) = T.eval (unblock z) := eval_truncate_of_cost_le hle
      have hok : powRel f n (unblock z) (T'.eval (unblock z)) := by
        rw [heval]
        intro i
        simp only [T, eval_seqProd, block_unblock]
        exact ht₀_zero (z i) ((mem_support_iidSimplex_iff.mp hz) i)
      simp [hok]
  refine herr_le_trunc.trans ?_
  -- Handle degenerate `n = 0` or `C = 0` directly; otherwise apply Chebyshev.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ((iidSimplex 0 μ).weights.sum fun z w ↦
        w * if (d : ℝ) < ∑ i : Fin 0, (t₀.cost (z i) : ℝ) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [not_lt.mpr (Nat.cast_nonneg d)]
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hC0 | hCpos
  · have hzero : ((iidSimplex n μ).weights.sum fun z w ↦
        w * if (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hsum0 : ∑ i : Fin n, (t₀.cost (z i) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hle0 : t₀.cost (z i) ≤ 0 := (t₀.cost_le_depth (z i)).trans (ht₀_depth.trans hC0.le)
        simp [Nat.eq_zero_of_le_zero hle0]
      dsimp only
      rw [hsum0]
      simp [not_lt.mpr (Nat.cast_nonneg d)]
    linarith
  -- Main case: `n > 0` and `C > 0`.
  have hC_pos : 0 < C := Nat.cast_pos.mpr hCpos
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let thresh : ℝ := k * C * Real.sqrt n
  have hthresh_pos : 0 < thresh := by positivity
  let Xf : Fin n → (ι → Bool) → ℝ := fun _ x ↦ (t₀.cost x : ℝ)
  have hmean : ∀ i : Fin n, (μ.weights.sum fun x w ↦ w * Xf i x) = expDistComplexity f μ 0 := by
    intro i
    rw [← ht₀_cost, ← distExpectedCost_single, distExpectedCost_eq_sum]
    refine Finsupp.sum_congr fun x _ ↦ ?_
    simp [Xf, RandomizedDecisionTree.expectedCost_single]
  have hsum_mean : ∑ i : Fin n, (μ.weights.sum fun x w ↦ w * Xf i x) =
      n * expDistComplexity f μ 0 := by
    simp [hmean]
  have hmono : ((iidSimplex n μ).weights.sum fun z w ↦
      w * if (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ) then 1 else 0) ≤
      (iidSimplex n μ).weights.sum fun z w ↦
        w * if (∑ i : Fin n, (μ.weights.sum fun x u ↦ u * Xf i x)) + thresh ≤
            ∑ i : Fin n, Xf i (z i) then 1 else 0 := by
    refine Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left ?_ ((iidSimplex n μ).weights_nonneg z)
    by_cases hgt : (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ)
    · have hceil : n * expDistComplexity f μ 0 + thresh ≤ d := Nat.le_ceil _
      have hge : (∑ i : Fin n, (μ.weights.sum fun x u ↦ u * Xf i x)) + thresh ≤
          ∑ i : Fin n, Xf i (z i) := by
        rw [hsum_mean]
        exact hceil.trans hgt.le
      simp [hgt, hge]
    · simp only [hgt, ite_false]
      split_ifs <;> norm_num
  have hcheb := iidSimplex_chebyshev μ Xf hthresh_pos
  have hvar_bound : ∑ i : Fin n,
      (μ.weights.sum fun x w ↦ w * (Xf i x - (μ.weights.sum fun y u ↦ u * Xf i y)) ^ 2) ≤
      n * C ^ 2 := by
    calc ∑ i : Fin n,
          (μ.weights.sum fun x w ↦ w * (Xf i x - (μ.weights.sum fun y u ↦ u * Xf i y)) ^ 2)
        ≤ ∑ _i : Fin n, C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ simplex_var_le_sq μ (Xf i)
            (fun x _ ↦ Nat.cast_nonneg _)
            (fun x _ ↦ Nat.cast_le.mpr ((t₀.cost_le_depth x).trans ht₀_depth))
      _ = n * C ^ 2 := by simp
  have hthresh_sq : thresh ^ 2 = (n * C ^ 2) / ε := by
    dsimp only [thresh, k]
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hnR_pos.le]
    ring
  calc ((iidSimplex n μ).weights.sum fun z w ↦
          w * if (d : ℝ) < ∑ i : Fin n, (t₀.cost (z i) : ℝ) then 1 else 0)
      ≤ _ := hmono
    _ ≤ _ := hcheb
    _ ≤ (n * C ^ 2) / thresh ^ 2 := div_le_div_of_nonneg_right hvar_bound (sq_nonneg thresh)
    _ = ε := by
        rw [hthresh_sq]
        have hnc : (n : ℝ) * C ^ 2 ≠ 0 := by positivity
        field_simp [hnc, hε.ne']

/-- Consequence of Lemma `Lem_algo_CD` (worst-case part): `D^{μ^n}_ε(f^n) ≤ n D̄^μ_0(f) + o(n)`. -/
theorem distWorstComplexity_pow_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) ≤
        n * expDistComplexity f μ 0 + r n := by
  obtain ⟨r, hr, hbuild⟩ := exists_dist_upper_worst hμ hf hε
  refine ⟨r, hr, fun n ↦ ?_⟩
  obtain ⟨t, ht_err, ht_depth⟩ := hbuild n
  have hle : distWorstComplexity (powRel f n) (prodDist n μ) ε ≤ t.depth :=
    distWorstComplexity_le ht_err fun y _ ↦ t.cost_le_depth y
  exact (Nat.cast_le.mpr hle).trans ht_depth

/-- **Lemma (`Lem_algo_CD`, expected-cost part, `Proof_upper-bounds.tex:11-16`):**
for any `n : ℕ` and `ε ∈ [0, 1]`, there is `A ∈ [f^n, μ^n, ε]` with
`E_{μ^n}[|A|] ≤ n (1 - ε) D̄^μ_0(f)`. -/
theorem exists_dist_upper_expected {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∃ A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z),
      ValidDist A (powRel f n) (prodDist n μ) ε ∧
        distExpectedCost A (prodDist n μ) ≤ n * (1 - ε) * expDistComplexity f μ 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  obtain ⟨z₀, _⟩ := hf x₀ (hμ x₀ hx₀)
  obtain ⟨t₀, ht₀_err, _, ht₀_cost⟩ := exists_det_eq_expDistComplexity_zero hμ hf
  have ht₀_zero : ∀ x ∈ μ.weights.support, f x (t₀.eval x) := by
    intro x hx
    have hsum : ∑ y ∈ μ.weights.support, μ.weights y * (if f y (t₀.eval y) then 0 else 1) = 0 := by
      rwa [detRelErrorProb_eq_sum] at ht₀_err
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (μ.weights_nonneg y) (by split_ifs <;> norm_num)] at hsum
    have h0 := (mul_eq_zero.mp (hsum x hx)).resolve_left (Finsupp.mem_support_iff.mp hx)
    by_contra hnf
    simp [hnf] at h0
  let T : DecisionTree (Fin n × ι) (Fin n → Z) := seqProd fun _ ↦ t₀
  let T₀ : DecisionTree (Fin n × ι) (Fin n → Z) := .leaf fun _ ↦ z₀
  let A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z) :=
    simplexMix (StdSimplex.single T) (StdSimplex.single T₀) (sub_nonneg.mpr hε1)
      (sub_le_self 1 hε0)
  have hT_err : detRelErrorProb T (prodDist n μ) (powRel f n) = 0 := by
    rw [detRelErrorProb_eq_sum, sum_weights_prodDist, Finsupp.sum]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hok : powRel f n (unblock z) (T.eval (unblock z)) := fun i ↦ by
      simp only [T, eval_seqProd, block_unblock]
      exact ht₀_zero (z i) ((mem_support_iidSimplex_iff.mp hz) i)
    simp [hok]
  have hT₀_err : detRelErrorProb T₀ (prodDist n μ) (powRel f n) ≤ 1 := by
    rw [detRelErrorProb_eq_sum]
    calc ((prodDist n μ).weights.sum fun y w ↦ w * if powRel f n y (T₀.eval y) then 0 else 1)
        ≤ (prodDist n μ).weights.sum fun y w ↦ w * 1 :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((prodDist n μ).weights_nonneg y)
      _ = 1 := by rw [← Finsupp.sum_mul, (prodDist n μ).total, one_mul]
  have hA_err : ValidDist A (powRel f n) (prodDist n μ) ε := by
    change distRelErrorProb A (prodDist n μ) (powRel f n) ≤ ε
    rw [distRelErrorProb_eq_sum]
    have hmix : ((prodDist n μ).weights.sum fun y w ↦ w * relErrorProb A (powRel f n) y) =
        (1 - ε) * distRelErrorProb (StdSimplex.single T) (prodDist n μ) (powRel f n) +
          (1 - (1 - ε)) * distRelErrorProb (StdSimplex.single T₀) (prodDist n μ) (powRel f n) := by
      simp only [A, relErrorProb_simplexMix, Finsupp.sum, mul_add, Finset.sum_add_distrib]
      rw [distRelErrorProb_eq_sum, distRelErrorProb_eq_sum, Finsupp.sum, Finsupp.sum,
        Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmix, distRelErrorProb_single, distRelErrorProb_single, hT_err]
    nlinarith
  have hT_cost : distExpectedCost (StdSimplex.single T) (prodDist n μ) =
      n * expDistComplexity f μ 0 := by
    rw [distExpectedCost_eq_sum, sum_weights_prodDist]
    have hpt : ∀ z : Fin n → (ι → Bool),
        RandomizedDecisionTree.expectedCost (StdSimplex.single T) (unblock z) =
          ∑ i : Fin n, (t₀.cost (z i) : ℝ) := by
      intro z
      rw [RandomizedDecisionTree.expectedCost_single]
      simp [T, cost_seqProd, block_unblock]
    simp_rw [hpt]
    rw [sum_weights_iidSimplex_sum μ (fun _ x ↦ (t₀.cost x : ℝ))]
    have hcoord : (μ.weights.sum fun x w ↦ w * (t₀.cost x : ℝ)) = expDistComplexity f μ 0 := by
      rw [← ht₀_cost, ← distExpectedCost_single, distExpectedCost_eq_sum]
      refine Finsupp.sum_congr fun x _ ↦ ?_
      simp [RandomizedDecisionTree.expectedCost_single]
    simp [hcoord]
  have hT₀_cost : distExpectedCost (StdSimplex.single T₀) (prodDist n μ) = 0 := by
    rw [distExpectedCost_eq_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [RandomizedDecisionTree.expectedCost_single, T₀]
  refine ⟨A, hA_err, ?_⟩
  rw [distExpectedCost_simplexMix, hT_cost, hT₀_cost]
  linarith

/-- Consequence of Lemma `Lem_algo_CD` (expected-cost part):
`D̄^{μ^n}_ε(f^n) ≤ n (1 - ε) D̄^μ_0(f)`. -/
theorem expDistComplexity_pow_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    expDistComplexity (powRel f n) (prodDist n μ) ε ≤ n * (1 - ε) * expDistComplexity f μ 0 := by
  obtain ⟨A, hA, hc⟩ := exists_dist_upper_expected hμ hf hε0 hε1 n
  exact (expDistComplexity_le hA).trans hc

end DistUpperBounds

/-! ### Lemma `Lem_algo_CR`: Randomized upper bounds (`Proof_upper-bounds.tex`) -/

section RandUpperBounds

variable {ι Z : Type*} [Finite ι]

/-- **Lemma (`Lem_algo_CR`, worst-case part, `Proof_upper-bounds.tex:42-47`):**
for any `ε > 0`, there is `r = o(n)` and, for every `n`, a randomized algorithm `A ∈ [f^n, ε]`
with worst-case query depth at most `n R̄_0(f) + r n`. -/
theorem exists_rand_upper_worst {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, ∃ A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z),
        ValidRand A (powRel f n) (powDomain X n) ε ∧
          ∀ u ∈ A.weights.support, ∀ y ∈ powDomain X n,
            (u.cost y : ℝ) ≤ n * expRandComplexity f X 0 + r n := by
  classical
  have := Fintype.ofFinite ι
  have ⟨x₀, hx₀⟩ := hX
  obtain ⟨z₀, _⟩ := hf x₀ hx₀
  let C : ℝ := Fintype.card ι
  let k : ℝ := 1 / Real.sqrt ε
  have hk_pos : 0 < k := div_pos one_pos (Real.sqrt_pos.mpr hε)
  let r : ℕ → ℝ := fun n ↦ 2 + (k * C) * Real.sqrt n
  refine ⟨r, isLittleO_add_sqrt_nat 2 (k * C), fun n ↦ ?_⟩
  let γ : ℝ := 1 / ((n : ℝ) + 1)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨B₀, hB₀_val, hB₀_cost⟩ := exists_validRand_cost_lt hX hf le_rfl hγ_pos
  -- Prune every tree in `B₀` so every supported tree has depth `≤ card ι`.
  let B : RandomizedDecisionTree ι Z := B₀.map prune
  have hB_zero : ∀ t ∈ B.weights.support, ∀ x ∈ X, f x (t.eval x) := by
    intro t ht x hx
    obtain ⟨s, hs, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    rw [eval_prune]
    have h0 : relErrorProb B₀ f x = 0 := le_antisymm (hB₀_val x hx) (relErrorProb_nonneg B₀ f x)
    have hsum : ∑ u ∈ B₀.weights.support, B₀.weights u * (if f x (u.eval x) then 0 else 1) = 0 := by
      rwa [relErrorProb_eq_sum] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (B₀.weights_nonneg u) (by split_ifs <;> norm_num)] at hsum
    have hs0 := (mul_eq_zero.mp (hsum s hs)).resolve_left (Finsupp.mem_support_iff.mp hs)
    by_contra hnf
    simp [hnf] at hs0
  have hB_depth : ∀ t ∈ B.weights.support, t.depth ≤ Fintype.card ι := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact depth_prune_le_card s
  have hB_cost : ∀ x ∈ X, B.expectedCost x ≤ expRandComplexity f X 0 + γ := by
    intro x hx
    calc B.expectedCost x
        = B₀.weights.sum fun s w ↦ w * ((prune s).cost x : ℝ) := by
          rw [RandomizedDecisionTree.expectedCost_eq_sum]
          exact sum_weights_map B₀ prune fun t ↦ (t.cost x : ℝ)
      _ ≤ B₀.weights.sum fun s w ↦ w * (s.cost x : ℝ) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost_prune_le s x)) (B₀.weights_nonneg s)
      _ = B₀.expectedCost x := (RandomizedDecisionTree.expectedCost_eq_sum B₀ x).symm
      _ ≤ expRandComplexity f X 0 + γ := hB₀_cost x hx
  -- Independent `n`-fold repetition, truncated at threshold `d`.
  let d : ℕ := Nat.ceil (n * (expRandComplexity f X 0 + γ) + k * C * Real.sqrt n)
  let Bn : RandomizedDecisionTree (Fin n × ι) (Fin n → Z) := (iidSimplex n B).map seqProd
  let A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z) := Bn.map (truncate d (fun _ ↦ z₀))
  have hR_nonneg : 0 ≤ expRandComplexity f X 0 := expRandComplexity_nonneg hX hf le_rfl
  have hnγ_le : (n : ℝ) * γ ≤ 1 := by
    dsimp only [γ]
    rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith
  have hd_le : (d : ℝ) ≤ n * expRandComplexity f X 0 + r n := by
    have harg : 0 ≤ n * (expRandComplexity f X 0 + γ) + k * C * Real.sqrt n := by positivity
    have hlt := Nat.ceil_lt_add_one harg
    dsimp only [d, r]
    linarith
  refine ⟨A, fun y hy ↦ ?_, fun u hu y _ ↦ ?_⟩
  · -- Error bound on `y ∈ powDomain X n`.
    have herr_eq : relErrorProb A (powRel f n) y ≤
        (iidSimplex n B).weights.sum fun T w ↦
          w * if (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ) then 1 else 0 := by
      rw [relErrorProb_eq_sum]
      dsimp only [A, Bn]
      rw [sum_weights_map, sum_weights_map, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_le_sum fun T hT ↦
        mul_le_mul_of_nonneg_left ?_ ((iidSimplex n B).weights_nonneg T)
      have hcost_eq : ((seqProd T).cost y : ℝ) = ∑ i : Fin n, ((T i).cost (block y i) : ℝ) := by
        simp [cost_seqProd]
      by_cases hgt : (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ)
      · simp only [hgt, ite_true]
        split_ifs <;> norm_num
      · simp only [hgt, ite_false]
        have hle : (seqProd T).cost y ≤ d :=
          Nat.cast_le.mp (hcost_eq.trans_le (not_lt.mp hgt))
        have heval : (truncate d (fun _ ↦ z₀) (seqProd T)).eval y = (seqProd T).eval y :=
          eval_truncate_of_cost_le hle
        have hok : powRel f n y ((truncate d (fun _ ↦ z₀) (seqProd T)).eval y) := by
          rw [heval]
          intro i
          simp only [eval_seqProd]
          exact hB_zero (T i) ((mem_support_iidSimplex_iff.mp hT) i) (block y i) (hy i)
        simp [hok]
    refine herr_eq.trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hzero : ((iidSimplex 0 B).weights.sum fun T w ↦
          w * if (d : ℝ) < ∑ i : Fin 0, ((T i).cost (block y i) : ℝ) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        simp [not_lt.mpr (Nat.cast_nonneg d)]
      linarith
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hC0 | hCpos
    · have hzero : ((iidSimplex n B).weights.sum fun T w ↦
          w * if (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        have hsum0 : ∑ i : Fin n, ((T i).cost (block y i) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hle0 : (T i).cost (block y i) ≤ 0 :=
            ((T i).cost_le_depth _).trans
              ((hB_depth (T i) ((mem_support_iidSimplex_iff.mp hT) i)).trans hC0.le)
          simp [Nat.eq_zero_of_le_zero hle0]
        dsimp only
        rw [hsum0]
        simp [not_lt.mpr (Nat.cast_nonneg d)]
      linarith
    -- Main case: `n > 0` and `C > 0`.
    have hC_pos : 0 < C := Nat.cast_pos.mpr hCpos
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let thresh : ℝ := k * C * Real.sqrt n
    have hthresh_pos : 0 < thresh := by positivity
    let Xf : Fin n → DecisionTree ι Z → ℝ := fun i t ↦ (t.cost (block y i) : ℝ)
    have hsum_mean_le : ∑ i : Fin n, (B.weights.sum fun t w ↦ w * Xf i t) ≤
        n * (expRandComplexity f X 0 + γ) := by
      calc ∑ i : Fin n, (B.weights.sum fun t w ↦ w * Xf i t)
          = ∑ i : Fin n, B.expectedCost (block y i) :=
            Finset.sum_congr rfl fun i _ ↦
              (RandomizedDecisionTree.expectedCost_eq_sum B (block y i)).symm
        _ ≤ ∑ _i : Fin n, (expRandComplexity f X 0 + γ) :=
            Finset.sum_le_sum fun i _ ↦ hB_cost (block y i) (hy i)
        _ = n * (expRandComplexity f X 0 + γ) := by simp [mul_add]
    have hmono : ((iidSimplex n B).weights.sum fun T w ↦
        w * if (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ) then 1 else 0) ≤
        (iidSimplex n B).weights.sum fun T w ↦
          w * if (∑ i : Fin n, (B.weights.sum fun t u ↦ u * Xf i t)) + thresh ≤
              ∑ i : Fin n, Xf i (T i) then 1 else 0 := by
      refine Finset.sum_le_sum fun T _ ↦
        mul_le_mul_of_nonneg_left ?_ ((iidSimplex n B).weights_nonneg T)
      by_cases hgt : (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ)
      · have hceil : n * (expRandComplexity f X 0 + γ) + thresh ≤ d := Nat.le_ceil _
        have hge : (∑ i : Fin n, (B.weights.sum fun t u ↦ u * Xf i t)) + thresh ≤
            ∑ i : Fin n, Xf i (T i) := by
          dsimp only [Xf] at hsum_mean_le ⊢
          linarith
        simp [hgt, hge]
      · simp only [hgt, ite_false]
        split_ifs <;> norm_num
    have hcheb := iidSimplex_chebyshev B Xf hthresh_pos
    have hvar_bound : ∑ i : Fin n,
        (B.weights.sum fun t w ↦ w * (Xf i t - (B.weights.sum fun s u ↦ u * Xf i s)) ^ 2) ≤
        n * C ^ 2 := by
      calc ∑ i : Fin n,
            (B.weights.sum fun t w ↦ w * (Xf i t - (B.weights.sum fun s u ↦ u * Xf i s)) ^ 2)
          ≤ ∑ _i : Fin n, C ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ simplex_var_le_sq B (Xf i)
              (fun t _ ↦ Nat.cast_nonneg _)
              (fun t ht ↦ Nat.cast_le.mpr ((t.cost_le_depth _).trans (hB_depth t ht)))
        _ = n * C ^ 2 := by simp
    have hthresh_sq : thresh ^ 2 = (n * C ^ 2) / ε := by
      dsimp only [thresh, k]
      rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hε.le, Real.sq_sqrt hnR_pos.le]
      ring
    calc ((iidSimplex n B).weights.sum fun T w ↦
            w * if (d : ℝ) < ∑ i : Fin n, ((T i).cost (block y i) : ℝ) then 1 else 0)
        ≤ _ := hmono
      _ ≤ _ := hcheb
      _ ≤ (n * C ^ 2) / thresh ^ 2 := div_le_div_of_nonneg_right hvar_bound (sq_nonneg thresh)
      _ = ε := by
          rw [hthresh_sq]
          have hnc : (n : ℝ) * C ^ 2 ≠ 0 := by positivity
          field_simp [hnc, hε.ne']
  · -- Cost bound for every supported tree `u ∈ A.weights.support`.
    obtain ⟨v, _, rfl⟩ := StdSimplex.exists_of_mem_support_map hu
    have hcost_le : (truncate d (fun _ ↦ z₀) v).cost y ≤ d :=
      ((truncate d (fun _ ↦ z₀) v).cost_le_depth y).trans (depth_truncate_le d (fun _ ↦ z₀) v)
    exact (Nat.cast_le.mpr hcost_le).trans hd_le

/-- Consequence of Lemma `Lem_algo_CR` (worst-case part): `R_ε(f^n) ≤ n R̄_0(f) + o(n)`. -/
theorem randWorstComplexity_pow_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) ≤
        n * expRandComplexity f X 0 + r n := by
  obtain ⟨r, hr, hbuild⟩ := exists_rand_upper_worst hX hf hε
  refine ⟨fun n ↦ r n + 1, hr.add (isLittleO_add_sqrt_nat 1 0 |> fun h ↦ by simpa using h),
    fun n ↦ ?_⟩
  obtain ⟨A, hA, hcost⟩ := hbuild n
  have hbound : ∀ u ∈ A.weights.support, ∀ y ∈ powDomain X n,
      u.cost y ≤ Nat.floor (n * expRandComplexity f X 0 + r n) := by
    intro u hu y hy
    exact Nat.le_floor (hcost u hu y hy)
  have hle : randWorstComplexity (powRel f n) (powDomain X n) ε ≤
      Nat.floor (n * expRandComplexity f X 0 + r n) :=
    randWorstComplexity_le hA hbound
  have hnonneg : 0 ≤ n * expRandComplexity f X 0 + r n := by
    obtain ⟨u, hu⟩ := A.support_weights_nonempty
    obtain ⟨y, hy⟩ := powDomain_nonempty hX n
    exact (Nat.cast_nonneg (u.cost y)).trans (hcost u hu y hy)
  calc (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ)
      ≤ (Nat.floor (n * expRandComplexity f X 0 + r n) : ℝ) := Nat.cast_le.mpr hle
    _ ≤ n * expRandComplexity f X 0 + r n := Nat.floor_le hnonneg
    _ ≤ n * expRandComplexity f X 0 + (r n + 1) := by linarith

/-- **Lemma (`Lem_algo_CR`, expected-cost part, `Proof_upper-bounds.tex:49-55`):**
for any `ε ∈ [0, 1]`, there is `r = o(n)` and, for every `n`, `A ∈ [f^n, ε]` with
`E_R[|A_R(y)|] ≤ n (1 - ε) R̄_0(f) + r n` for every `y ∈ X^n`. -/
theorem exists_rand_upper_expected {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, ∃ A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z),
        ValidRand A (powRel f n) (powDomain X n) ε ∧
          ∀ y ∈ powDomain X n, A.expectedCost y ≤ n * (1 - ε) * expRandComplexity f X 0 + r n := by
  classical
  have ⟨x₀, hx₀⟩ := hX
  obtain ⟨z₀, _⟩ := hf x₀ hx₀
  refine ⟨fun _ ↦ 1, by simpa using isLittleO_add_sqrt_nat 1 0, fun n ↦ ?_⟩
  let γ : ℝ := 1 / ((n : ℝ) + 1)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨B, hB_val, hB_cost⟩ := exists_validRand_cost_lt hX hf le_rfl hγ_pos
  have hB_zero : ∀ t ∈ B.weights.support, ∀ x ∈ X, f x (t.eval x) := by
    intro t ht x hx
    have h0 : relErrorProb B f x = 0 := le_antisymm (hB_val x hx) (relErrorProb_nonneg B f x)
    have hsum : ∑ u ∈ B.weights.support, B.weights u * (if f x (u.eval x) then 0 else 1) = 0 := by
      rwa [relErrorProb_eq_sum] at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (B.weights_nonneg u) (by split_ifs <;> norm_num)] at hsum
    have ht0 := (mul_eq_zero.mp (hsum t ht)).resolve_left (Finsupp.mem_support_iff.mp ht)
    by_contra hnf
    simp [hnf] at ht0
  let Bn : RandomizedDecisionTree (Fin n × ι) (Fin n → Z) := (iidSimplex n B).map seqProd
  let T₀ : DecisionTree (Fin n × ι) (Fin n → Z) := .leaf fun _ ↦ z₀
  let A : RandomizedDecisionTree (Fin n × ι) (Fin n → Z) :=
    simplexMix Bn (StdSimplex.single T₀) (sub_nonneg.mpr hε1) (sub_le_self 1 hε0)
  have hBn_err : ∀ y ∈ powDomain X n, relErrorProb Bn (powRel f n) y = 0 := by
    intro y hy
    rw [relErrorProb_eq_sum]
    dsimp only [Bn]
    rw [sum_weights_map, Finsupp.sum]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hok : powRel f n y ((seqProd T).eval y) := fun i ↦ by
      simp only [eval_seqProd]
      exact hB_zero (T i) ((mem_support_iidSimplex_iff.mp hT) i) (block y i) (hy i)
    rw [ite_eq_left hok, mul_zero]
  have hBn_cost : ∀ y ∈ powDomain X n, Bn.expectedCost y ≤ n * (expRandComplexity f X 0 + γ) := by
    intro y hy
    rw [RandomizedDecisionTree.expectedCost_eq_sum]
    dsimp only [Bn]
    rw [sum_weights_map]
    have hpt : ∀ T : Fin n → DecisionTree ι Z,
        ((seqProd T).cost y : ℝ) = ∑ i : Fin n, ((T i).cost (block y i) : ℝ) := fun T ↦ by
      simp [cost_seqProd]
    simp_rw [hpt]
    rw [sum_weights_iidSimplex_sum B (fun i t ↦ (t.cost (block y i) : ℝ))]
    calc ∑ i : Fin n, (B.weights.sum fun t w ↦ w * (t.cost (block y i) : ℝ))
        = ∑ i : Fin n, B.expectedCost (block y i) :=
          Finset.sum_congr rfl fun i _ ↦
            (RandomizedDecisionTree.expectedCost_eq_sum B (block y i)).symm
      _ ≤ ∑ _i : Fin n, (expRandComplexity f X 0 + γ) :=
          Finset.sum_le_sum fun i _ ↦ hB_cost (block y i) (hy i)
      _ = n * (expRandComplexity f X 0 + γ) := by simp [mul_add]
  refine ⟨A, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [relErrorProb_simplexMix, hBn_err y hy, mul_zero, zero_add]
    have hle1 : relErrorProb (StdSimplex.single T₀) (powRel f n) y ≤ 1 := by
      rw [relErrorProb_eq_sum, Finsupp.sum]
      calc ∑ t ∈ (StdSimplex.single T₀).weights.support,
              (StdSimplex.single T₀).weights t * (if powRel f n y (t.eval y) then (0 : ℝ) else 1)
          ≤ ∑ t ∈ (StdSimplex.single T₀).weights.support, (StdSimplex.single T₀).weights t * 1 :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                ((StdSimplex.single T₀).weights_nonneg t)
        _ = 1 := by
            simp [StdSimplex.weights_single]
    nlinarith
  · rw [RandomizedDecisionTree.expectedCost_eq_sum, sum_weights_simplexMix,
      ← RandomizedDecisionTree.expectedCost_eq_sum, ← RandomizedDecisionTree.expectedCost_eq_sum,
      RandomizedDecisionTree.expectedCost_single]
    simp only [T₀, DecisionTree.cost_leaf, Nat.cast_zero, mul_zero, add_zero]
    have hnγ : (n : ℝ) * γ ≤ 1 := by
      dsimp only [γ]
      rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    have h1 : (1 - ε) * Bn.expectedCost y ≤ (1 - ε) * (n * (expRandComplexity f X 0 + γ)) :=
      mul_le_mul_of_nonneg_left (hBn_cost y hy) (sub_nonneg.mpr hε1)
    nlinarith

/-- Consequence of Lemma `Lem_algo_CR` (expected-cost part):
`R̄_ε(f^n) ≤ n (1 - ε) R̄_0(f) + o(n)`. -/
theorem expRandComplexity_pow_le {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    (hX : X.Nonempty) (hf : TotalOn f X) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ r : ℕ → ℝ, r =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, expRandComplexity (powRel f n) (powDomain X n) ε ≤
        n * (1 - ε) * expRandComplexity f X 0 + r n := by
  obtain ⟨r, hr, hbuild⟩ := exists_rand_upper_expected hX hf hε0 hε1
  refine ⟨r, hr, fun n ↦ ?_⟩
  obtain ⟨A, hA, hc⟩ := hbuild n
  exact expRandComplexity_le (powDomain_nonempty hX n) hA hc

end RandUpperBounds

/-! ### Theorem `Thm_asymptotics` (`Asymptotics.tex` / `Introduction.tex` Theorem 1) -/

section MainTheorem

variable {ι Z : Type*} [Finite ι] [Finite Z]

/-- **Theorem 1, part (1) (`Thm_asymptotics`, `Asymptotics.tex:6-10`):**
per-distribution expected-cost amortized bounds for every `ε ∈ [0, 1]`:
`D̄^μ_0(f) - ε R̄_0(f) ≤ liminf D̄^{μ^n}_ε(f^n)/n ≤ limsup D̄^{μ^n}_ε(f^n)/n ≤ (1 - ε) D̄^μ_0(f)`.
-/
theorem expDistComplexity_asymptotics {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ∧
    liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
      limsup (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ∧
    limsup (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
      (1 - ε) * expDistComplexity f μ 0 := by
  have := Fintype.ofFinite ι
  let u : ℕ → ℝ := fun n ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n
  obtain ⟨hu_le, hu_ge⟩ := isBoundedUnder_of_mem_Icc (expDistComplexity_pow_div_mem_Icc hμ hf hε0)
  refine ⟨?_, liminf_le_limsup hu_le hu_ge, ?_⟩
  · rcases eq_or_lt_of_le hε1 with rfl | hlt
    · have h0 : 0 ≤ liminf u atTop :=
        le_liminf_of_tendsto_le tendsto_const_nhds
          (Eventually.of_forall fun n ↦ (expDistComplexity_pow_div_mem_Icc hμ hf hε0 n).1) hu_le
      have hle := expDistComplexity_le_expRandComplexity hμ hf le_rfl
      linarith
    · exact expDistComplexity_sub_le_liminf hμ hf hε0 hlt
  · refine limsup_le_of_add_isLittleO (r := fun _ ↦ 0) (isLittleO_zero _ _) ?_ hu_ge
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hup := expDistComplexity_pow_le hμ hf hε0 hε1 n
    rw [zero_div, add_zero, div_le_iff₀ hnR]
    linarith

/-- **Theorem 1, part (2) (`Thm_asymptotics`, `Asymptotics.tex:11-13`):**
exact convergence of amortized expected randomized query complexity for every total relation `f`
and every `ε ∈ [0, 1]`:
`lim_{n → ∞} R̄_ε(f^n) / n = (1 - ε) R̄_0(f)`. -/
theorem tendsto_expRandComplexity_pow_div {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Tendsto (fun n : ℕ ↦ expRandComplexity (powRel f n) (powDomain X n) ε / n) atTop
      (𝓝 ((1 - ε) * expRandComplexity f X 0)) := by
  have := Fintype.ofFinite ι
  let u : ℕ → ℝ := fun n ↦ expRandComplexity (powRel f n) (powDomain X n) ε / n
  obtain ⟨hu_le, hu_ge⟩ := isBoundedUnder_of_mem_Icc (expRandComplexity_pow_div_mem_Icc hX hf hε0)
  have hlow : (1 - ε) * expRandComplexity f X 0 ≤ liminf u atTop := by
    rcases eq_or_lt_of_le hε1 with rfl | hlt
    · simp only [sub_self, zero_mul]
      exact le_liminf_of_tendsto_le tendsto_const_nhds
        (Eventually.of_forall fun n ↦ (expRandComplexity_pow_div_mem_Icc hX hf hε0 n).1) hu_le
    · exact one_sub_mul_expRandComplexity_le_liminf hX hf hε0 hlt
  have hup : limsup u atTop ≤ (1 - ε) * expRandComplexity f X 0 := by
    obtain ⟨r, hr, hbound⟩ := expRandComplexity_pow_le hX hf hε0 hε1
    refine limsup_le_of_add_isLittleO hr ?_ hu_ge
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hbound n
    dsimp only [u]
    rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hlow hup hu_le hu_ge

/-- **Theorem 1, part (3) (`Thm_asymptotics`, `Asymptotics.tex:17-20`):**
per-distribution worst-case amortized bounds for every `ε ∈ (0, 1]`:
`D̄^μ_0(f) - ε R̄_0(f) ≤ liminf D^{μ^n}_ε(f^n)/n ≤ limsup D^{μ^n}_ε(f^n)/n ≤ D̄^μ_0(f)`. -/
theorem distWorstComplexity_asymptotics {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ∧
    liminf (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ≤
      limsup (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ∧
    limsup (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ≤
      expDistComplexity f μ 0 := by
  have := Fintype.ofFinite ι
  let u : ℕ → ℝ := fun n ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n
  obtain ⟨hu_le, hu_ge⟩ :=
    isBoundedUnder_of_mem_Icc (distWorstComplexity_pow_div_mem_Icc hμ hf hε0.le)
  obtain ⟨_, hE_ge⟩ :=
    isBoundedUnder_of_mem_Icc (expDistComplexity_pow_div_mem_Icc hμ hf hε0.le)
  refine ⟨?_, liminf_le_limsup hu_le hu_ge, ?_⟩
  · have hE := (expDistComplexity_asymptotics hμ hf hε0.le hε1).1
    have hdom : liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
        liminf u atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hE_ge hu_le.isCoboundedUnder_ge
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [u]
      · exact div_le_div_of_nonneg_right
          (expDistComplexity_le_distWorstComplexity (hμ.prodDist n) (hf.pow n) hε0.le)
          (Nat.cast_nonneg n)
    exact hE.trans hdom
  · obtain ⟨r, hr, hbound⟩ := distWorstComplexity_pow_le hμ hf hε0
    refine limsup_le_of_add_isLittleO hr ?_ hu_ge
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hbound n
    rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
    linarith

/-- Lower bound `(1 - ε) R̄_0(f) ≤ liminf R_ε(f^n) / n` valid for all `ε ∈ [0, 1]`
(including `ε = 0`). -/
theorem one_sub_mul_expRandComplexity_le_liminf_randWorst
    {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop := by
  have := Fintype.ofFinite ι
  obtain ⟨hu_le, _⟩ := isBoundedUnder_of_mem_Icc (randWorstComplexity_pow_div_mem_Icc hX hf hε0)
  have hE := tendsto_expRandComplexity_pow_div hX hf hε0 hε1
  refine le_liminf_of_tendsto_le hE (Eventually.of_forall fun n ↦ ?_) hu_le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_le_div_of_nonneg_right
      (expRandComplexity_le_randWorstComplexity (powDomain_nonempty hX n) (hf.pow n) hε0)
      (Nat.cast_nonneg n)

/-- **Theorem 1, part (4) (`Thm_asymptotics`, `Asymptotics.tex:21-26`):**
randomized worst-case amortized bounds for every `ε ∈ (0, 1]`:
`(1 - ε) R̄_0(f) ≤ liminf R_ε(f^n)/n ≤ limsup R_ε(f^n)/n ≤ R̄_0(f)`. -/
theorem randWorstComplexity_asymptotics {f : (ι → Bool) → Z → Prop}
    {X : Set (ι → Bool)} (hX : X.Nonempty) (hf : TotalOn f X)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 - ε) * expRandComplexity f X 0 ≤
      liminf (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ∧
    liminf (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ≤
      limsup (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ∧
    limsup (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ≤
      expRandComplexity f X 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨hu_le, hu_ge⟩ :=
    isBoundedUnder_of_mem_Icc (randWorstComplexity_pow_div_mem_Icc hX hf hε0.le)
  refine ⟨one_sub_mul_expRandComplexity_le_liminf_randWorst hX hf hε0.le hε1,
    liminf_le_limsup hu_le hu_ge, ?_⟩
  obtain ⟨r, hr, hbound⟩ := randWorstComplexity_pow_le hX hf hε0
  refine limsup_le_of_add_isLittleO hr ?_ hu_ge
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := hbound n
  rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
  linarith

/-- **Main Theorem 1 (`Thm_asymptotics`, `Asymptotics.tex:4-27`, `Introduction.tex:93-116`):**
complete assembly of all four expected-cost and worst-case amortized query-complexity chains for
any total relation `f` on nonempty finite domain `X` and distribution `μ` supported on `X`. -/
theorem thm_asymptotics {f : (ι → Bool) → Z → Prop} {X : Set (ι → Bool)}
    {μ : StdSimplex ℝ (ι → Bool)} (hμ : SupportedOn μ X) (hf : TotalOn f X) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤
          liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ∧
        liminf (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
          limsup (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ∧
        limsup (fun n : ℕ ↦ expDistComplexity (powRel f n) (prodDist n μ) ε / n) atTop ≤
          (1 - ε) * expDistComplexity f μ 0) ∧
      Tendsto (fun n : ℕ ↦ expRandComplexity (powRel f n) (powDomain X n) ε / n) atTop
        (𝓝 ((1 - ε) * expRandComplexity f X 0))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (expDistComplexity f μ 0 - ε * expRandComplexity f X 0 ≤
          liminf (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n)
            atTop ∧
        liminf (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ≤
          limsup (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n)
            atTop ∧
        limsup (fun n : ℕ ↦ (distWorstComplexity (powRel f n) (prodDist n μ) ε : ℝ) / n) atTop ≤
          expDistComplexity f μ 0) ∧
      ((1 - ε) * expRandComplexity f X 0 ≤
          liminf (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n)
            atTop ∧
        liminf (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ≤
          limsup (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n)
            atTop ∧
        limsup (fun n : ℕ ↦ (randWorstComplexity (powRel f n) (powDomain X n) ε : ℝ) / n) atTop ≤
          expRandComplexity f X 0)) := by
  obtain ⟨x₀, hx₀⟩ := μ.support_weights_nonempty
  have hX : X.Nonempty := ⟨x₀, hμ x₀ hx₀⟩
  exact ⟨fun ε h0 h1 ↦ ⟨expDistComplexity_asymptotics hμ hf h0 h1,
      tendsto_expRandComplexity_pow_div hX hf h0 h1⟩,
    fun ε h0 h1 ↦ ⟨distWorstComplexity_asymptotics hμ hf h0 h1,
      randWorstComplexity_asymptotics hX hf h0 h1⟩⟩

end MainTheorem

end Papers.arxiv_2608_04152
