/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.PointwiseHessianNoise
public import Papers.arxiv_2602_06824.PointwiseConstrainedNoise
public import Papers.arxiv_2602_06824.ErrorRecursion

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Pointwise `(L₀, L₁)` Momentum Error Recursion for RanSOM-E and RanSOM-B

Formalizes inductive pointwise `(L₀, L₁)` trajectory integrability, the split-filtration
first-moment error bound, the Cesàro averaged error bound, the main-text `L₁ = 0` specialization,
and the constrained RanSOM-B averaged error bound under standard Lean axioms.

## Source correspondence

Section 4.1 of `preprint.tex` and
Appendix C.8
of `appendix_body.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Private algebraic, geometric-sum, martingale, and unrolling helpers -/

private lemma nonempty_of_prob {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] : Nonempty Ω' := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1; exact zero_ne_one h1

private lemma expMeasure_one_add_div_rpow_eq_abs {η q : ℝ} (hη : 0 < η) :
    ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) =
      ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) :=
  integral_congr_ae <| (TauCeti.Probability.ae_pos_expMeasure (1 / η)).mono fun s hs ↦ by
    dsimp only; rw [abs_of_pos (by positivity)]

private lemma expMeasure_one_add_div_rpow_nonneg_er {η q : ℝ} (hη : 0 < η) :
    0 ≤ ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) := by
  rw [expMeasure_one_add_div_rpow_eq_abs hη]
  exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q

private lemma expMeasure_one_add_div_rpow_le_five_er {η q : ℝ} (hη : 0 < η) (hq1 : 1 < q)
    (hq2 : q ≤ 2) : ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ 5 := by
  rw [expMeasure_one_add_div_rpow_eq_abs hη]
  exact expMeasure_steinPlusStepMoment_le_five hη hq1 hq2

private lemma two_rpow_le_eight {a : ℝ} (ha : a ≤ 3) : (2 : ℝ) ^ a ≤ 8 := by
  simpa [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] using
    Real.rpow_le_rpow_of_exponent_le one_le_two ha

private lemma path_const_nonneg {κ ρ L₀ L₁ q η Mws : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hq1 : 1 < q) (hη : 0 < η)
    (hqu : q * (L₁ * ρ * η) ≤ 1 / 2)
    (hMws : ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ Mws) :
    0 ≤ pathSigma κ ρ L₀ q (L₁ * ρ * η) Mws ∧ 0 ≤ pathAlpha κ ρ L₁ q (L₁ * ρ * η) := by
  have hqu_lt : q * (L₁ * ρ * η) < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hu_nn : 0 ≤ L₁ * ρ * η := mul_nonneg (mul_nonneg hL₁ hρ) hη.le
  have hCA := steinTildeCA_nonneg (by linarith : -1 / 2 < q) hu_nn hqu_lt
    ((expMeasure_one_add_div_rpow_nonneg_er hη).trans hMws)
  have hCB := steinTildeCB_nonneg (by linarith : -1 < q) hqu_lt
  exact ⟨by rw [pathSigma_def]; positivity, by rw [pathAlpha_def]; positivity⟩

private lemma geom_c_sum_rpow_root_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (n : ℕ) :
    (∑ j ∈ Finset.range n, (β * (1 - β) ^ (n - 1 - j)) ^ r) ^ (1 / r) ≤
      (2 : ℝ) ^ (1 / r) * (β ^ (1 - 1 / r) / r ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1; have h1β : 0 ≤ 1 - β := by linarith
  have hrew : ∑ j ∈ Finset.range n, (β * (1 - β) ^ (n - 1 - j)) ^ r =
      β ^ r * ∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦ β ^ r * ((1 - β) ^ r) ^ k) n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.mul_rpow hβ0.le (pow_nonneg h1β _), ← Real.rpow_natCast, ← Real.rpow_mul h1β,
      mul_comm ((n - 1 - j : ℕ) : ℝ) r, Real.rpow_mul h1β, Real.rpow_natCast]
  rw [hrew, Real.mul_rpow (Real.rpow_nonneg hβ0.le r)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Real.rpow_nonneg h1β r) _),
    ← Real.rpow_mul hβ0.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (geom_series_rpow_root_le hβ0 hβ12 hr1 hr2 n) hβ0.le
    ).trans_eq ?_
  rw [Real.mul_rpow hr0.le hβ0.le, Real.rpow_neg hr0.le, Real.rpow_neg hβ0.le,
    show β ^ (1 - 1 / r) = β * (β ^ (1 / r))⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add hβ0, Real.rpow_one, Real.rpow_neg hβ0.le],
    div_eq_mul_inv]; ring

private lemma geom_d_sum_rpow_root_le {β r : ℝ} (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hr1 : 1 < r) (hr2 : r ≤ 2) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((1 - β) ^ (n - j)) ^ r) ^ (1 / r) ≤
      (2 : ℝ) ^ (1 / r) * (β ^ (-(1 / r)) / r ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr1; have h1β : 0 ≤ 1 - β := by linarith
  have hsum_le : ∑ j ∈ Finset.range n, ((1 - β) ^ (n - j)) ^ r ≤
      ∑ k ∈ Finset.range n, ((1 - β) ^ r) ^ k := by
    rw [← Finset.sum_range_reflect (fun k ↦ ((1 - β) ^ r) ^ k) n]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.1 hj
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1β, mul_comm ((n - j : ℕ) : ℝ) r,
      Real.rpow_mul h1β, Real.rpow_natCast]
    exact pow_le_pow_of_le_one (Real.rpow_nonneg h1β r)
      (Real.rpow_le_one h1β (by linarith) hr0.le) (by omega)
  refine ((Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (pow_nonneg h1β _) r) hsum_le
      (one_div_nonneg.2 hr0.le)).trans (geom_series_rpow_root_le hβ0 hβ12 hr1 hr2 n)).trans_eq ?_
  rw [Real.mul_rpow hr0.le hβ0.le, Real.rpow_neg hr0.le, div_eq_mul_inv]; ring

private lemma sum_range_split_first {T : ℕ} (hT : 1 ≤ T) (a : ℕ → ℝ) :
    ∑ t ∈ Finset.range T, a t = a 0 + ∑ t ∈ Finset.range (T - 1), a (t + 1) := by
  have hT_eq : T = (T - 1) + 1 := by omega
  conv_lhs => rw [hT_eq, Finset.sum_range_succ']
  rw [add_comm]

private lemma double_geom_pow_le_inv_sum {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : ℕ → ℝ} (hG : ∀ j, 0 ≤ G j) {T : ℕ} (hT : 1 ≤ T) (d k : ℕ) (hk : k ≤ 1) :
    ∑ t ∈ Finset.range (T - 1), ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + d - j) * G (j + k) ≤
      (1 / β) * ∑ t ∈ Finset.range T, G t := by
  have hle : ∑ t ∈ Finset.range (T - 1), ∑ j ∈ Finset.range (t + 1),
        (1 - β) ^ (t + d - j) * G (j + k) ≤ ∑ t ∈ Finset.range (T - 1),
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1 - (1 - k)) :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j hj ↦ by
      have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [show j + 1 - (1 - k) = j + k by omega]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (sub_nonneg.2 hβ1) (by linarith) (by omega)) (hG (j + k))
  have hsum_le : ∑ j ∈ Finset.range (T - 1), G (j + 1 - (1 - k)) ≤ ∑ t ∈ Finset.range T, G t := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · have hT_eq : T = (T - 1) + 1 := by omega
      conv_rhs => rw [hT_eq, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]; linarith [hG (T - 1)]
    · simp only [Nat.sub_self, Nat.sub_zero]; rw [sum_range_split_first hT G]; linarith [hG 0]
  exact hle.trans ((double_geom_sum_le_inv_mul hβ0 hβ1 (fun m ↦ hG (m - (1 - k))) (T - 1)).trans
    (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hβ0.le)))

private lemma cesaro_geom_const_le {β e0 C R : ℝ} {eNorm : ℕ → ℝ} {T : ℕ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (he0 : 0 ≤ e0) (hC : 0 ≤ C) (hT : 1 ≤ T) (he0_eq : eNorm 0 = e0)
    (hsum : ∑ t ∈ Finset.range (T - 1), eNorm (t + 1) ≤
      (∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1) * e0) + ((T - 1 : ℕ) : ℝ) * C + R) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, eNorm t ≤
      e0 * min 1 (1 / (β * (T : ℝ))) + C + (1 / (T : ℝ)) * R := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have h1β0 : 0 ≤ 1 - β := sub_nonneg.2 hβ1; have h1β1 : 1 - β < 1 := by linarith
  have hsum_T : ∑ k ∈ Finset.range T, (1 - β) ^ k ≤ (T : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ h1β0 h1β1.le).trans_eq (by simp)
  have hinit_le : (1 / (T : ℝ)) * (e0 + ∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1) * e0) ≤
      e0 * min 1 (1 / (β * (T : ℝ))) := by
    rw [show e0 + ∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1) * e0 =
        (∑ k ∈ Finset.range T, (1 - β) ^ k) * e0 by
      rw [← Finset.sum_mul, sum_range_split_first hT (fun k ↦ (1 - β) ^ k), pow_zero]; ring,
      mul_min_of_nonneg _ _ he0]
    exact le_min ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_T he0)
        (by positivity)).trans_eq (by field_simp [hTpos.ne']))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by simpa only [sub_sub_cancel] using geom_sum_le_inv_one_sub h1β0 h1β1 T) he0)
        (by positivity)).trans_eq (by field_simp [hTpos.ne', hβ0.ne']))
  have hconst_le : (1 / (T : ℝ)) * (((T - 1 : ℕ) : ℝ) * C) ≤ C :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le T 1)) hC)
      (by positivity)).trans_eq (by field_simp [hTpos.ne'])
  have htot := mul_le_mul_of_nonneg_left
    (show ∑ t ∈ Finset.range T, eNorm t ≤ (e0 + ∑ t ∈ Finset.range (T - 1),
        (1 - β) ^ (t + 1) * e0) + ((T - 1 : ℕ) : ℝ) * C + R by
      linarith [sum_range_split_first hT eNorm, he0_eq]) (one_div_nonneg.2 hTpos.le)
  linarith

private lemma weighted_batched_affine_mds_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r a b C_geom : ℝ} {B n : ℕ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hB : 1 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℕ → ℝ} (hc : ∀ j < n, 0 ≤ c j)
    (hgeom : (∑ j ∈ Finset.range n, c j ^ r) ^ (1 / r) ≤ (2 : ℝ) ^ (1 / r) * C_geom)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < n, StronglyMeasurable[𝒢 (j + 1)] (ξ j))
    (hξ_int : ∀ j < n, Integrable (fun ω ↦ ‖ξ j ω‖ ^ r) P)
    (hξ_zero : ∀ j < n, P[ξ j | 𝒢 j] =ᵐ[P] 0)
    {Y : ℕ → Ω → ℝ} (hY_sm : ∀ j < n, StronglyMeasurable[𝒢 j] (Y j))
    (hY_nn : ∀ j < n, ∀ ω, 0 ≤ Y j ω) (hY_int : ∀ j < n, Integrable (Y j) P)
    (hcond : ∀ j < n, P[fun ω ↦ ‖ξ j ω‖ ^ r | 𝒢 j] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ (2 - r) / (B : ℝ) ^ (r - 1) * (a ^ r + b ^ r * Y j ω ^ r)) :
    ∫ ω, ‖∑ j ∈ Finset.range n, c j • ξ j ω‖ ∂P ≤ 8 * (a / (B : ℝ) ^ ((r - 1) / r)) * C_geom +
        (2 * b / (B : ℝ) ^ ((r - 1) / r)) * ∑ j ∈ Finset.range n, c j * ∫ ω, Y j ω ∂P := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hC_nn : 0 ≤ C_geom := nonneg_of_mul_nonneg_right
    ((Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg
      (hc j (Finset.mem_range.1 hj)) r) _).trans hgeom) (Real.rpow_pos_of_pos zero_lt_two _)
  let σ : ℝ := (2 : ℝ) ^ ((2 - r) / r) * a / (B : ℝ) ^ ((r - 1) / r)
  let α : ℝ := (2 : ℝ) ^ ((2 - r) / r) * b / (B : ℝ) ^ ((r - 1) / r)
  have hmds := weighted_affine_martingale_sum_sharp (ℱ := 𝒢) (T := n) (σ := σ) (α := α) hr1 hr2
    (by dsimp [σ]; positivity) (by dsimp [α]; positivity) hc (ξ := ξ) hξ_sm hξ_int hξ_zero
    (Y := Y) hY_sm hY_nn hY_int fun j hj ↦ (hcond j hj).trans_eq (ae_of_all _ fun _ ↦ by
      dsimp only [σ, α]
      rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) ha) (by positivity),
        Real.div_rpow (mul_nonneg (Real.rpow_nonneg zero_le_two _) hb) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) ha,
        Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hb, ← Real.rpow_mul zero_le_two,
        div_mul_cancel₀ _ hr0.ne', ← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hr0.ne']; ring)
  have h1 : (2 : ℝ) ^ ((2 - r) / r) * σ * (∑ j ∈ Finset.range n, c j ^ r) ^ (1 / r) ≤
      8 * (a / (B : ℝ) ^ ((r - 1) / r)) * C_geom := by
    have h8 : (2 : ℝ) ^ ((2 - r) / r) * (2 : ℝ) ^ ((2 - r) / r) * (2 : ℝ) ^ (1 / r) ≤ 8 := by
      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      exact two_rpow_le_eight (by
        rw [show (2 - r) / r + (2 - r) / r + 1 / r = (5 - 2 * r) / r by ring, div_le_iff₀ hr0]
        linarith)
    exact (mul_le_mul_of_nonneg_left hgeom (by dsimp [σ]; positivity)).trans
      (le_trans (le_of_eq (by dsimp only [σ]; ring))
        ((mul_le_mul_of_nonneg_right h8
          (by positivity : 0 ≤ (a / (B : ℝ) ^ ((r - 1) / r)) * C_geom)).trans_eq (by ring)))
  have h2 : α * ∑ j ∈ Finset.range n, c j * ∫ ω, Y j ω ∂P ≤
      (2 * b / (B : ℝ) ^ ((r - 1) / r)) * ∑ j ∈ Finset.range n, c j * ∫ ω, Y j ω ∂P := by
    have h2' : (2 : ℝ) ^ ((2 - r) / r) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        ((div_le_one hr0).2 (by linarith : 2 - r ≤ r))
    exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by dsimp only [α]; ring))
      ((mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ b / (B : ℝ) ^ ((r - 1) / r))).trans_eq
        (by ring))) (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hc j (Finset.mem_range.1 hj))
          (integral_nonneg (hY_nn j (Finset.mem_range.1 hj))))
  linarith

private lemma weighted_const_batched_mds_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r a C_geom : ℝ} {B n : ℕ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hB : 1 ≤ B) (ha : 0 ≤ a) {c : ℕ → ℝ} (hc : ∀ j < n, 0 ≤ c j)
    (hgeom : (∑ j ∈ Finset.range n, c j ^ r) ^ (1 / r) ≤ (2 : ℝ) ^ (1 / r) * C_geom)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < n, StronglyMeasurable[𝒢 (j + 1)] (ξ j))
    (hξ_int : ∀ j < n, Integrable (fun ω ↦ ‖ξ j ω‖ ^ r) P) (hξ_zero : ∀ j < n, P[ξ j | 𝒢 j] =ᵐ[P] 0)
    (hcond : ∀ j < n, P[fun ω ↦ ‖ξ j ω‖ ^ r | 𝒢 j] ≤ᵐ[P]
      fun _ ↦ (2 : ℝ) ^ (2 - r) / (B : ℝ) ^ (r - 1) * a ^ r) :
    ∫ ω, ‖∑ j ∈ Finset.range n, c j • ξ j ω‖ ∂P ≤ 8 * (a / (B : ℝ) ^ ((r - 1) / r)) * C_geom := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  simpa only [mul_zero, zero_div, zero_mul, add_zero] using weighted_batched_affine_mds_le (𝒢 := 𝒢)
    hr1 hr2 hB ha le_rfl hc hgeom hξ_sm hξ_int hξ_zero (Y := fun _ _ ↦ (0 : ℝ))
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ integrable_const 0)
    fun j hj ↦ (hcond j hj).trans_eq (ae_of_all _ fun _ ↦ by
      rw [Real.zero_rpow hr0.ne', zero_mul, add_zero])

private lemma weighted_unbatched_affine_mds_le {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℕ mΩ} {r σ α C_geom : ℝ} {n : ℕ}
    (hr1 : 1 < r) (hr2 : r ≤ 2) (hσ : 0 ≤ σ) (hα : 0 ≤ α) {c : ℕ → ℝ} (hc : ∀ j < n, 0 ≤ c j)
    (hgeom : (∑ j ∈ Finset.range n, c j ^ r) ^ (1 / r) ≤ (2 : ℝ) ^ (1 / r) * C_geom)
    {ξ : ℕ → Ω → E} (hξ_sm : ∀ j < n, StronglyMeasurable[𝒢 (j + 1)] (ξ j))
    (hξ_int : ∀ j < n, Integrable (fun ω ↦ ‖ξ j ω‖ ^ r) P) (hξ_zero : ∀ j < n, P[ξ j | 𝒢 j] =ᵐ[P] 0)
    {Y : ℕ → Ω → ℝ} (hY_sm : ∀ j < n, StronglyMeasurable[𝒢 j] (Y j))
    (hY_nn : ∀ j < n, ∀ ω, 0 ≤ Y j ω) (hY_int : ∀ j < n, Integrable (Y j) P)
    (hcond : ∀ j < n, P[fun ω ↦ ‖ξ j ω‖ ^ r | 𝒢 j] ≤ᵐ[P] fun ω ↦ σ ^ r + α ^ r * Y j ω ^ r) :
    ∫ ω, ‖∑ j ∈ Finset.range n, c j • ξ j ω‖ ∂P ≤
      8 * σ * C_geom + α * ∑ j ∈ Finset.range n, c j * ∫ ω, Y j ω ∂P := by
  have hC_nn : 0 ≤ C_geom := nonneg_of_mul_nonneg_right
    ((Real.rpow_nonneg (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg
      (hc j (Finset.mem_range.1 hj)) r) _).trans hgeom) (Real.rpow_pos_of_pos zero_lt_two _)
  have hmds := weighted_affine_martingale_sum_sharp (ℱ := 𝒢) (T := n) hr1 hr2 hσ hα hc
    (ξ := ξ) hξ_sm hξ_int hξ_zero (Y := Y) hY_sm hY_nn hY_int hcond
  have h8 : (2 : ℝ) ^ ((2 - r) / r) * (2 : ℝ) ^ (1 / r) ≤ 8 := by
    rw [← Real.rpow_add zero_lt_two]
    exact two_rpow_le_eight (by
      rw [show (2 - r) / r + 1 / r = (3 - r) / r by ring, div_le_iff₀ (zero_lt_one.trans hr1)]
      linarith)
  have h1 : (2 : ℝ) ^ ((2 - r) / r) * σ * (∑ j ∈ Finset.range n, c j ^ r) ^ (1 / r) ≤
      8 * σ * C_geom :=
    (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans (le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right h8 (mul_nonneg hσ hC_nn)).trans_eq (by ring)))
  linarith

omit [CompleteSpace E] in
private lemma error_unroll_integral_le {P : Measure Ω} {β : ℝ} (hβ1 : β ≤ 1) (t : ℕ)
    (e ξg T1 T2 : ℕ → Ω → E)
    (hstep : ∀ k ω, e (k + 1) ω = (1 - β) • e k ω + β • ξg (k + 1) ω + (1 - β) • (T1 k ω + T2 k ω))
    (he0_int : Integrable (fun ω ↦ ‖e 0 ω‖) P) (het_int : Integrable (fun ω ↦ ‖e (t + 1) ω‖) P)
    (hξg_int : ∀ j < t + 1, Integrable (ξg (j + 1)) P)
    (hT1_int : ∀ j < t + 1, Integrable (T1 j) P) (hT2_int : ∀ j < t + 1, Integrable (T2 j) P) :
    ∫ ω, ‖e (t + 1) ω‖ ∂P ≤ (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξg (j + 1) ω‖ ∂P +
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • T1 j ω‖ ∂P +
      ∫ ω, ‖∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • T2 j ω‖ ∂P := by
  let M1 : Ω → E := fun ω ↦ ∑ j ∈ Finset.range (t + 1), (β * (1 - β) ^ (t - j)) • ξg (j + 1) ω
  let M2 : Ω → E := fun ω ↦ ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • T1 j ω
  let M3 : Ω → E := fun ω ↦ ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • T2 j ω
  have hM1 : Integrable (fun ω ↦ ‖M1 ω‖) P := (integrable_finsetSum _ fun j hj ↦
    (hξg_int j (Finset.mem_range.1 hj)).smul (β * (1 - β) ^ (t - j))).norm
  have hM2 : Integrable (fun ω ↦ ‖M2 ω‖) P := (integrable_finsetSum _ fun j hj ↦
    (hT1_int j (Finset.mem_range.1 hj)).smul ((1 - β) ^ (t + 1 - j))).norm
  have hM3 : Integrable (fun ω ↦ ‖M3 ω‖) P := (integrable_finsetSum _ fun j hj ↦
    (hT2_int j (Finset.mem_range.1 hj)).smul ((1 - β) ^ (t + 1 - j))).norm
  have h12 : Integrable (fun ω ↦ (1 - β) ^ (t + 1) * ‖e 0 ω‖ + ‖M1 ω‖) P :=
    (he0_int.const_mul ((1 - β) ^ (t + 1))).add hM1
  have h123 : Integrable (fun ω ↦ (1 - β) ^ (t + 1) * ‖e 0 ω‖ + ‖M1 ω‖ + ‖M2 ω‖) P := h12.add hM2
  have h1234 : Integrable (fun ω ↦ (1 - β) ^ (t + 1) * ‖e 0 ω‖ + ‖M1 ω‖ + ‖M2 ω‖ + ‖M3 ω‖) P :=
    h123.add hM3
  have hmono := integral_mono het_int h1234 fun ω ↦ by
    have hun := error_recursion_unroll (β := β) (e := fun k ↦ e k ω) (ξ := fun k ↦ ξg k ω)
      (Ψ := fun k ↦ T1 (k - 1) ω + T2 (k - 1) ω)
      (fun k ↦ by simpa only [Nat.add_sub_cancel] using hstep k ω) (t + 1)
    simp only [Nat.add_sub_cancel] at hun
    rw [hun, show ∑ j ∈ Finset.range (t + 1), ((1 - β) ^ (t + 1 - j)) • (T1 j ω + T2 j ω) =
      M2 ω + M3 ω by simp only [smul_add, Finset.sum_add_distrib, M2, M3]]
    have h1 := norm_add_le (((1 - β) ^ (t + 1)) • e 0 ω + M1 ω) (M2 ω + M3 ω)
    have h2 := norm_add_le (((1 - β) ^ (t + 1)) • e 0 ω) (M1 ω)
    have h3 := norm_add_le (M2 ω) (M3 ω)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hβ1) _)] at h2; linarith
  rwa [integral_add h123 hM3, integral_add h12 hM2,
    integral_add (he0_int.const_mul _) hM1, integral_const_mul] at hmono

omit [CompleteSpace E] in
private lemma ransome_x_succ_sm_post {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    {ρ β : ℝ} {η : ℕ → ℝ} (traj : RanSomeTrajectory P ℱ N ρ η β) (j : ℕ) :
    StronglyMeasurable[postStepFiltration ℱ traj.s j] (traj.x (j + 1)) := by
  rw [show traj.x (j + 1) =
    fun ω ↦ traj.x j ω + traj.s j ω • traj.d j ω from funext (traj.x_step j)]
  exact ((traj.x_adapted j).mono (le_postStepFiltration ℱ traj.s j)).add
    (((comap_measurable (traj.s j)).stronglyMeasurable.mono
      (le_sup_right : MeasurableSpace.comap (traj.s j) inferInstance ≤
        postStepFiltration ℱ traj.s j)).smul
      ((traj.d_adapted j).mono (le_postStepFiltration ℱ traj.s j)))

private lemma ransome_path_residual_stronglyMeasurable {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {N : Seminorm ℝ E} {ρ β : ℝ} {η : ℕ → ℝ} (traj : RanSomeTrajectory P ℱ N ρ η β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (ransomePathResidual traj f t) :=
  (((((continuous_hess_two hf).comp continuous_fst).clm_apply
    continuous_snd).comp_stronglyMeasurable
    ((traj.x_adapted (t + 1)).prodMk ((traj.d_adapted t).mono (ℱ.mono (Nat.le_succ t))))).const_smul
    (η t)).sub (((continuous_grad_two hf).comp_stronglyMeasurable (traj.x_adapted (t + 1))).sub
      ((continuous_grad_two hf).comp_stronglyMeasurable
        ((traj.x_adapted t).mono (ℱ.mono (Nat.le_succ t)))))

private lemma ransome_path_residual_moment_le_of_L1_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ ρ β q Mws : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ 0 f)
    (t : ℕ) (hq1 : 1 < q) (hη : 0 < η t)
    (hMws : ∫ s, (1 + s / η t) ^ q ∂(ProbabilityTheory.expMeasure (1 / η t)) ≤ Mws) :
    let T2 : Ω → E := ransomePathResidual traj f t
    Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P ∧ Integrable T2 P ∧
      P[fun ω ↦ ‖T2 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦ η t ^ q * pathSigma κ ρ L₀ q 0 Mws ^ q := by
  intro T2; have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hL₀ : 0 ≤ L₀ := hf.L0_nonneg; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr : 0 < 1 / η t := one_div_pos.2 hη
  have hadd_P : Integrable (fun ω ↦ (1 + traj.s t ω / η t) ^ q) P := by
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η t)) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
    have hq_int : Integrable (fun s : ℝ ↦ (s / η t) ^ q) (ProbabilityTheory.expMeasure (1 / η t)) :=
      (((TauCeti.Probability.integrable_rpow_expMeasure_iff hr q).2 (by linarith)).const_mul
        (η t ^ q)⁻¹).congr ((TauCeti.Probability.ae_pos_expMeasure (1 / η t)).mono fun s hs ↦ by
          dsimp only; rw [Real.div_rpow hs.le hη.le, div_eq_mul_inv, mul_comm])
    exact (traj.step_law t).integrable_comp (((h0.add hq_int).const_mul ((2 : ℝ) ^ (q - 1))).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
        (continuous_const.add (continuous_id.div_const (η t))).stronglyMeasurable
        |>.aestronglyMeasurable)
          ((TauCeti.Probability.ae_pos_expMeasure (1 / η t)).mono fun s hs ↦ by
          simp only [Pi.add_apply, id_eq]
          rw [Real.norm_of_nonneg
            (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hs.le hη.le)) q)]
          simpa [Real.one_rpow] using
            add_rpow_le_two_rpow_mul zero_le_one (div_nonneg hs.le hη.le) hq1.le))
  have hT2_ae : ∀ᵐ ω ∂P, ‖T2 ω‖ ^ q ≤ (κ * ρ * L₀ * η t) ^ q * (1 + traj.s t ω / η t) ^ q := by
    filter_upwards [hasLaw_ae_pos_exp (traj.step_law t)] with ω hs_pos
    have hd := (traj.lmo_spec t ω).1
    have hhess : ‖fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ≤ κ * ρ * L₀ :=
      ((hN.norm_le_mul_dualNorm _).trans (mul_le_mul_of_nonneg_left
        (dualNorm_apply_le_geomOpNorm hN_zero hN _ _) hκ0)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul (by simpa using hf.hessian_le (traj.x (t + 1) ω))
          hd (apply_nonneg N _) hL₀) hκ0).trans_eq (by ring))
    have hsub := hf.ray_grad_sub_norm_le (x := traj.x t ω) hN_zero hN hd hs_pos.le
    rw [← traj.x_step t ω] at hsub; simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at hsub
    have h1 : ‖η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ≤ η t * (κ * ρ * L₀) :=
      by rw [norm_smul, Real.norm_of_nonneg hη.le]; exact mul_le_mul_of_nonneg_left hhess hη.le
    exact (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_sub_le _ _).trans ((add_le_add h1 hsub).trans_eq (by field_simp [hη.ne'])))
      hq0.le).trans_eq (Real.mul_rpow (by positivity) (by positivity))
  have hT2_sm := (ransome_path_residual_stronglyMeasurable traj hf.contDiff t).mono (ℱ.le (t + 1))
  have hT2q_int : Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P :=
    (hadd_P.const_mul ((κ * ρ * L₀ * η t) ^ q)).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable hT2_sm.norm).aestronglyMeasurable
      (hT2_ae.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)])
  refine ⟨hT2q_int, integrable_of_norm_rpow_ge hq1.le hT2_sm.aestronglyMeasurable hT2q_int, ?_⟩
  have hMws_nn : 0 ≤ Mws := (expMeasure_one_add_div_rpow_nonneg_er hη).trans hMws
  have hps_pow : η t ^ q * pathSigma κ ρ L₀ q 0 Mws ^ q =
      (2 : ℝ) ^ (2 * (q - 1)) * ((κ * ρ * L₀ * η t) ^ q * Mws) := by
    have h2qm : 0 ≤ (2 : ℝ) ^ (q - 1) := Real.rpow_nonneg zero_le_two _
    rw [pathSigma_def, steinTildeCA_def, Real.zero_rpow hq0.ne', zero_mul, add_zero,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg h2qm hMws_nn) _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
      div_mul_cancel₀ _ hq0.ne', ← Real.rpow_mul (mul_nonneg h2qm hMws_nn),
      one_div_mul_cancel hq0.ne', Real.rpow_one, Real.mul_rpow (by positivity) hη.le,
      show (2 : ℝ) ^ (2 * (q - 1)) = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q - 1) by
        rw [← Real.rpow_add zero_lt_two]; congr 1; ring]; ring
  have hcoef_nn : 0 ≤ (κ * ρ * L₀ * η t) ^ q := Real.rpow_nonneg (by positivity) q
  filter_upwards [MeasureTheory.condExp_mono hT2q_int (hadd_P.const_mul _) hT2_ae (m := ℱ t),
    MeasureTheory.condExp_smul (μ := P) ((κ * ρ * L₀ * η t) ^ q)
      (fun ω ↦ (1 + traj.s t ω / η t) ^ q) (ℱ t),
    condExp_indep_comp_eq_integral (traj.step_law t)
      ((traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl) (ℱ t) (ℱ.le t) (traj.step_indep t)
      (((continuous_const.add (continuous_id.div_const (η t))).rpow_const
        fun _ ↦ Or.inr hq0.le).measurable) (φ := fun s ↦ (1 + s / η t) ^ q)] with ω hm hsm hphi
  have hsm' : P[fun ω' ↦ (κ * ρ * L₀ * η t) ^ q * (1 + traj.s t ω' / η t) ^ q | ℱ t] ω =
      (κ * ρ * L₀ * η t) ^ q * P[fun ω' ↦ (1 + traj.s t ω' / η t) ^ q | ℱ t] ω := hsm
  rw [hsm', hphi] at hm; rw [hps_pow]
  exact (hm.trans (mul_le_mul_of_nonneg_left hMws hcoef_nn)).trans
    (le_mul_of_one_le_left (mul_nonneg hcoef_nn hMws_nn)
      (Real.one_le_rpow one_le_two (by linarith)))

/-! ### Part 1: Pointwise `(L₀, L₁)` Inductive Integrability for RanSOM-E -/

/-- **Pointwise `(L₀, L₁)` Inductive `L^r` Gradient-Norm Integrability**:
for any `1 ≤ r` and step-size schedule `η : ℕ → ℝ` with `0 < η t` and `r * (L₁ * ρ * η t) < 1`,
`L^r` integrability of `dualNorm N (gradient f (traj.x 0 ·))` propagates inductively to all `t`. -/
theorem ransome_pointwise_grad_rpow_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β r : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hr1 : 1 ≤ r) (hη : ∀ t, 0 < η t) (hstep : ∀ t, r * (L₁ * ρ * η t) < 1)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hgrad0_r : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ r) P) :
    ∀ t : ℕ, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ r) P := by
  have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec 0 (Classical.arbitrary Ω)).1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hcont := (Real.continuous_rpow_const hr0.le).comp
    ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff))
  intro t; induction t with
  | zero => exact hgrad0_r
  | succ k ih =>
    have hlam : (r * (L₁ * ρ)) * η k < 1 := by simpa [mul_assoc] using hstep k
    let hexp_s : ℝ → ℝ := fun s ↦ Real.exp (r * L₁ * ρ * s)
    let hsr_s : ℝ → ℝ := fun s ↦ s ^ r * Real.exp (r * L₁ * ρ * s)
    have hprod_int := (condExp_mul_indep_comp_eq (traj.step_law k)
      ((traj.s_adapted k).mono (ℱ.le (k + 1)) le_rfl) (ℱ k) (ℱ.le k) (traj.step_indep k)
      (hcont.comp_stronglyMeasurable (traj.x_adapted k)) ih (φ := hexp_s)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      (by simpa [hexp_s, mul_assoc] using integrable_exp_mul_expMeasure_inv (hη k) hlam)).1
    have hsr_P : Integrable (fun ω ↦ hsr_s (traj.s k ω)) P := (traj.step_law k).integrable_comp
      (show Integrable hsr_s (ProbabilityTheory.expMeasure (1 / η k)) by
        simpa [hsr_s, mul_assoc] using
          integrable_rpow_mul_exp_expMeasure (hη k) hlam (by linarith : -1 < r))
    refine ((hprod_int.add (hsr_P.const_mul (L₀ ^ r * ρ ^ r))).const_mul ((2 : ℝ) ^ (r - 1))).mono'
      (hcont.comp_stronglyMeasurable ((traj.x_adapted (k + 1)).mono (ℱ.le (k + 1)))
        |>.aestronglyMeasurable) ?_
    filter_upwards [hasLaw_ae_pos_exp (traj.step_law k)] with ω hs_pos
    have hgn0 := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x k ω)))
    have hgn1 := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x (k + 1) ω)))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hgn1 r)]
    have hray := hf.ray_grad_dualNorm_le (x :=
      traj.x k ω) hN_zero hN (traj.lmo_spec k ω).1 hs_pos.le
    rw [← traj.x_step k ω] at hray
    have hL0ρs : 0 ≤ L₀ * ρ * traj.s k ω := mul_nonneg (mul_nonneg hf.L0_nonneg hρ) hs_pos.le
    have hrpow := Real.rpow_le_rpow hgn1 hray hr0.le
    rw [Real.mul_rpow (Real.exp_pos _).le (add_nonneg hgn0 hL0ρs),
      show (Real.exp (L₁ * ρ * traj.s k ω)) ^ r = hexp_s (traj.s k ω) by
        dsimp only [hexp_s]; rw [← Real.exp_mul]; congr 1; ring] at hrpow
    refine (hrpow.trans (mul_le_mul_of_nonneg_left
      (add_rpow_le_two_rpow_mul hgn0 hL0ρs hr1) (Real.exp_pos _).le)).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hf.L0_nonneg hρ) hs_pos.le, Real.mul_rpow hf.L0_nonneg hρ]
    simp only [Pi.add_apply, Function.comp_apply, hexp_s, hsr_s]; ring

/-- **Pointwise `(L₀, L₁)` Inductive Trajectory Integrability for RanSOM-E**:
under `HasPointwiseL0L1HessianBound`, `q * (L₁ * ρ * η t) ≤ 1 / 2`, `RanSomeOracleIntegrable`,
and `L₁ = 0 ∨ L^q`-integrability of the initial dual gradient norm, establishes integrability of
objective, dual gradient norm, momentum, error, oracle residuals, and path residual `q`-th power. -/
theorem ransome_pointwise_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β p q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hp1 : 1 < p) (hq1 : 1 < q) (hη : ∀ t, 0 < η t) (hqu : ∀ t, q * (L₁ * ρ * η t) ≤ 1 / 2)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hint : RanSomeOracleIntegrable P ℱ N ρ η β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) :
    ∀ t : ℕ,
      Integrable (fun ω ↦ f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω‖) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P ∧
      Integrable (fun ω ↦ traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)) P ∧
      Integrable (fun ω ↦ traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)) P ∧
      Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P ∧
      Integrable (fun ω ↦ ‖ransomePathResidual traj f t ω‖ ^ q) P := by
  have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec 0 (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hstep1 : ∀ t, 1 * (L₁ * ρ * η t) < 1 := fun t ↦ by
    have : 0 ≤ L₁ * ρ * η t := mul_nonneg (mul_nonneg hf.L1_nonneg hρ) (hη t).le
    nlinarith [hqu t, hq1]
  have hgrad_all : ∀ t, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P := fun t ↦ by
    simpa only [Real.rpow_one] using ransome_pointwise_grad_rpow_integrable hN_zero hN le_rfl
      hη hstep1 traj hf (by simpa only [Real.rpow_one] using hint.grad0_int) t
  have hgrad_vec : ∀ t, Integrable (fun ω ↦ gradient f (traj.x t ω)) P := fun t ↦
    ((hgrad_all t).const_mul κ).mono' ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
      ((traj.x_adapted t).mono (ℱ.le t))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hN.norm_le_mul_dualNorm _)
  have hf_all : ∀ t, Integrable (fun ω ↦ f (traj.x t ω)) P := fun t ↦ by
    induction t with
    | zero => exact hint.f0_int
    | succ k ih => exact (ransome_descent_pointwise_step2 hN_zero hN traj hf k (hη k)
        (by simpa only [one_mul] using hstep1 k) ih (hgrad_all k)).1
  have hgdiff_all : ∀ t,
      Integrable (fun ω ↦ traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)) P :=
    fun t ↦ ransome_grad_diff_integrable hp1.le traj hf.contDiff (hint.gBar_int t)
  have hhess_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)) := fun t ↦
    (((continuous_hess_two hf.contDiff).comp continuous_fst).clm_apply continuous_snd)
      |>.comp_stronglyMeasurable
        ((traj.x_adapted (t + 1)).prodMk ((traj.d_adapted t).mono (ℱ.mono (Nat.le_succ t))))
  have hhdiff_all : ∀ t, Integrable (fun ω ↦ traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)) P := fun t ↦
    integrable_of_norm_rpow_ge hq1.le
      (((traj.hBar_adapted t).sub (hhess_sm t)).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (hint.hBar_int t)
  have hhess_exact : ∀ t,
      Integrable (fun ω ↦ fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)) P := fun t ↦
    (((integrable_const L₀).add ((hgrad_all (t + 1)).const_mul L₁)).const_mul (κ * ρ)).mono'
      ((hhess_sm t).mono (ℱ.le (t + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        have hL_nn : 0 ≤ L₀ + L₁ * dualNorm N (gradient f (traj.x (t + 1) ω)) :=
          add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg (dualNorm_nonneg (hN.bddAbove _)))
        simp only [Pi.add_apply]
        exact ((hN.norm_le_mul_dualNorm _).trans (mul_le_mul_of_nonneg_left
          (dualNorm_apply_le_geomOpNorm hN_zero hN _ _) hκ0)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul (hf.hessian_le _) (traj.lmo_spec t ω).1
            (apply_nonneg N _) hL_nn) hκ0).trans_eq (by ring)))
  have hm_vec : ∀ t, Integrable (traj.m t) P := fun t ↦ by
    induction t with
    | zero =>
      exact (integrable_norm_iff ((traj.m_adapted 0).mono (ℱ.le 0)).aestronglyMeasurable).1
        hint.m0_int
    | succ k ih =>
      have hgBar : Integrable (traj.gBar (k + 1)) P :=
        ((hgdiff_all k).add (hgrad_vec (k + 1))).congr (ae_of_all _ fun _ ↦ by simp)
      have hhBar : Integrable (traj.hBar (k + 1)) P :=
        ((hhdiff_all k).add (hhess_exact k)).congr (ae_of_all _ fun _ ↦ by simp)
      rw [show traj.m (k + 1) = fun ω ↦
          (1 - β) • (traj.m k ω + η k • traj.hBar (k + 1) ω) + β • traj.gBar (k + 1) ω from
        funext (traj.m_step k)]
      exact ((ih.add (hhBar.smul (η k))).smul (1 - β)).add (hgBar.smul β)
  have hpath_q : ∀ t, Integrable (fun ω ↦ ‖ransomePathResidual traj f t ω‖ ^ q) P := fun t ↦ by
    rcases hgrad0_q with rfl | hq0
    · exact (ransome_path_residual_moment_le_of_L1_zero hN_zero hN traj hf t hq1 (hη t) le_rfl).1
    · exact (ransome_path_residual_moment_le hN_zero hN traj hf t hq1 (hη t) (hqu t)
        (ransome_pointwise_grad_rpow_integrable hN_zero hN hq1.le hη
          (fun k ↦ lt_of_le_of_lt (hqu k) (by norm_num)) traj hf hq0 t)).1
  exact fun t ↦ ⟨hf_all t, hgrad_all t, (hm_vec t).norm, ((hm_vec t).sub (hgrad_vec t)).norm,
    hgdiff_all t, hhdiff_all t, hint.hBar_int t, hpath_q t⟩

/-! ### Part 2: Pointwise `(L₀, L₁)` Error Bound -/

/-- **Pointwise `(L₀, L₁)` Momentum Error Bound for RanSOM-E (parametric `Mws`,
`eq:app:error-bound`)**:
splits the unrolled momentum error into initialization, post-step-conditioned gradient noise,
post-step-conditioned HVP oracle noise, and `ℱ`-conditioned Stein path residual. -/
theorem ransome_pointwise_error_bound_of_bound
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ ρ η β p q σg αg σh αh Mws : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η)
    (hqu : q * (L₁ * ρ * η) ≤ 1 / 2) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P)
    (hMws : ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ Mws) (t : ℕ) :
    let u := L₁ * ρ * η
    ∫ ω, ‖traj.m (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P +
      convESigmaG p σg B * β ^ (1 - 1 / p) +
      convELambdaG p αg B * ∑ j ∈ Finset.range (t + 1), β * (1 - β) ^ (t - j) *
        ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
      convESigmaH κ ρ L₀ σh q u Mws B * η * β ^ (-(1 / q)) +
      (2 * η * ρ * αh / (B : ℝ) ^ ((q - 1) / q)) *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) *
          ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
      η * pathAlpha κ ρ L₁ q u *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) *
          ∫ ω, dualNorm N (gradient f (traj.x j ω)) ∂P := by
  intro u; have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec 0 (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hp1 := hnoise.p_gt_one; have hp2 := hnoise.p_le_two
  have hq1 := hnoise.q_gt_one; have hq2 := hnoise.q_le_two
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hstep1 : L₁ * ρ * η < 1 := by
    have : 0 ≤ u := mul_nonneg (mul_nonneg hf.L1_nonneg hρ) hη.le; nlinarith
  obtain ⟨hps_nn, hpa_nn⟩ := path_const_nonneg hκ0 hρ hf.L0_nonneg hf.L1_nonneg hq1 hη hqu hMws
  have hall := ransome_pointwise_integrable hN_zero hN hp1 hq1
    (fun _ ↦ hη) (fun _ ↦ hqu) traj hf hint hgrad0_q
  let ℋ := postStepFiltrationSeq ℱ traj.s traj.s_adapted
  let T1 : ℕ → Ω → E := fun j ω ↦
    η • (traj.hBar (j + 1) ω - fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω))
  have hstep : ∀ k ω, traj.m (k + 1) ω - gradient f (traj.x (k + 1) ω) =
      (1 - β) • (traj.m k ω - gradient f (traj.x k ω)) +
        β • (traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)) +
        (1 - β) • (T1 k ω + ransomePathResidual traj f k ω) := fun k ω ↦ by
    have hrec := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
      (η • traj.hBar (k + 1) ω) (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
    rw [show traj.m (k + 1) ω - ((1 - β) • (traj.m k ω + η • traj.hBar (k + 1) ω) +
      β • traj.gBar (k + 1) ω) = 0 by rw [traj.m_step k ω, sub_self], add_zero] at hrec
    rw [hrec]; congr 2; dsimp only [T1]; rw [smul_sub, sub_add_sub_cancel]
  have hT2_int : ∀ j, Integrable (ransomePathResidual traj f j) P := fun j ↦
    integrable_of_norm_rpow_ge hq1.le ((ransome_path_residual_stronglyMeasurable traj hf.contDiff j
      ).mono (ℱ.le (j + 1))).aestronglyMeasurable (hall j).2.2.2.2.2.2.2
  have hunroll := error_unroll_integral_le (by linarith : β ≤ 1) t
    (fun k ω ↦ traj.m k ω - gradient f (traj.x k ω))
    (fun k ω ↦ traj.gBar k ω - gradient f (traj.x k ω)) T1 (fun k ↦ ransomePathResidual traj f k)
    hstep (hall 0).2.2.2.1 (hall (t + 1)).2.2.2.1 (fun j _ ↦ (hall j).2.2.2.2.1)
    (fun j _ ↦ (hall j).2.2.2.2.2.1.smul η) (fun j _ ↦ hT2_int j)
  have hY1_sm : ∀ j < t + 1, StronglyMeasurable[ℋ j]
      (fun ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω))) := fun j _ ↦
    ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff)).comp_stronglyMeasurable
      (ransome_x_succ_sm_post traj j)
  have hMgrad := weighted_batched_affine_mds_le (𝒢 := ℋ) hp1 hp2 hnoise.batch_pos hnoise.σg_nonneg
    hnoise.αg_nonneg (c := fun j ↦ β * (1 - β) ^ (t - j))
    (fun _ _ ↦ mul_nonneg hβ0.le (pow_nonneg (by linarith) _))
    (by simpa only [Nat.add_sub_cancel] using geom_c_sum_rpow_root_le hβ0 hβ12 hp1 hp2 (t + 1))
    (ξ := fun j ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω))
    (fun j _ ↦ ((traj.gBar_adapted j).sub ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
      (traj.x_adapted (j + 1)))).mono (le_postStepFiltration ℱ traj.s (j + 1)))
    (fun j _ ↦ hint.gBar_int j) (fun j _ ↦ hnoise.grad_unbiased j)
    (Y := fun j ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω))) hY1_sm
    (fun _ _ _ ↦ dualNorm_nonneg (hN.bddAbove _)) (fun j _ ↦ (hall (j + 1)).2.1)
    (fun j _ ↦ hnoise.grad_moment j)
  have hpost := fun j ↦ ransome_batched_oracle_residual_condExp_post_le hN traj hnoise j hη
    (hint.hBar_int j)
  have hMorc := weighted_batched_affine_mds_le (𝒢 := ℋ) hq1 hq2 hnoise.batch_pos
    (mul_nonneg (mul_nonneg hη.le hρ) hnoise.σh_nonneg)
    (mul_nonneg (mul_nonneg hη.le hρ) hnoise.αh_nonneg) (c := fun j ↦ (1 - β) ^ (t + 1 - j))
    (fun _ _ ↦ pow_nonneg (by linarith) _) (geom_d_sum_rpow_root_le hβ0 hβ12 hq1 hq2 (t + 1))
    (ξ := T1) (fun j _ ↦ (((traj.hBar_adapted j).sub ((((continuous_hess_two hf.contDiff).comp
      continuous_fst).clm_apply continuous_snd).comp_stronglyMeasurable ((traj.x_adapted (j + 1)
        ).prodMk ((traj.d_adapted j).mono (ℱ.mono (Nat.le_succ j)))))).const_smul η).mono
      (le_postStepFiltration ℱ traj.s (j + 1))) (fun j _ ↦ (hpost j).1) (fun j _ ↦ by
      filter_upwards [MeasureTheory.condExp_smul (μ := P) η (fun ω ↦ traj.hBar (j + 1) ω -
        fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.d j ω)) (ℋ j), hnoise.hess_unbiased j]
        with ω hsm h0
      simp only [Pi.smul_apply, Pi.zero_apply] at hsm h0 ⊢
      change P[η • (fun ω' ↦ traj.hBar (j + 1) ω' -
        fderiv ℝ (gradient f) (traj.x (j + 1) ω') (traj.d j ω')) | ℋ j] ω = 0
      rw [hsm]; dsimp only [ℋ]; rw [postStepFiltrationSeq_apply, h0, smul_zero])
    (Y := fun j ω ↦ dualNorm N (gradient f (traj.x (j + 1) ω))) hY1_sm
    (fun _ _ _ ↦ dualNorm_nonneg (hN.bddAbove _)) (fun j _ ↦ (hall (j + 1)).2.1)
    (fun j _ ↦ (hpost j).2.trans_eq (ae_of_all _ fun _ ↦ by
      rw [Real.mul_rpow (mul_nonneg hη.le hρ) hnoise.σh_nonneg,
        Real.mul_rpow (mul_nonneg hη.le hρ) hnoise.αh_nonneg, Real.mul_rpow hη.le hρ]; ring))
  have hMpath := weighted_unbatched_affine_mds_le (𝒢 := ℱ) hq1 hq2 (mul_nonneg hη.le hps_nn)
    (mul_nonneg hη.le hpa_nn) (c := fun j ↦ (1 - β) ^ (t + 1 - j))
    (fun _ _ ↦ pow_nonneg (by linarith) _) (geom_d_sum_rpow_root_le hβ0 hβ12 hq1 hq2 (t + 1))
    (ξ := fun j ↦ ransomePathResidual traj f j)
    (fun j _ ↦ ransome_path_residual_stronglyMeasurable traj hf.contDiff j)
    (fun j _ ↦ (hall j).2.2.2.2.2.2.2) (fun j _ ↦ ransome_stein_condExp_eq_zero_of_pointwise hN_zero
      hN traj hη hstep1 hf j (hT2_int j)) (Y := fun j ω ↦ dualNorm N (gradient f (traj.x j ω)))
    (fun j _ ↦ ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff)
      ).comp_stronglyMeasurable (traj.x_adapted j)) (fun _ _ _ ↦ dualNorm_nonneg (hN.bddAbove _))
    (fun j _ ↦ (hall j).2.1) fun j _ ↦ by
      rcases hgrad0_q with rfl | hq0_int
      · refine (ransome_path_residual_moment_le_of_L1_zero hN_zero hN traj hf j hq1 hη hMws
          ).2.2.trans_eq (ae_of_all _ fun _ ↦ ?_)
        have hps0 : 0 ≤ pathSigma κ ρ L₀ q 0 Mws := by simpa [u] using hps_nn
        simp only [zero_mul, pathAlpha_def, mul_zero, Real.zero_rpow hq0.ne', add_zero,
          Real.mul_rpow hη.le hps0]
      · refine (ransome_path_residual_moment_le_of_bound hN_zero hN traj hf j hq1 hη hqu hMws
          (ransome_pointwise_grad_rpow_integrable hN_zero hN hq1.le (fun _ ↦ hη)
            (fun _ ↦ hqu_lt) traj hf hq0_int j)).2.2.trans_eq (ae_of_all _ fun _ ↦ ?_)
        dsimp only [u]; rw [Real.mul_rpow hη.le hps_nn, Real.mul_rpow hη.le hpa_nn]; ring
  have hgrad_eq : 8 * (σg / (B : ℝ) ^ ((p - 1) / p)) * (β ^ (1 - 1 / p) / p ^ (1 / p)) =
      convESigmaG p σg B * β ^ (1 - 1 / p) := by rw [convESigmaG_def]; ring
  rw [show 2 * αg / (B : ℝ) ^ ((p - 1) / p) = convELambdaG p αg B by rw [convELambdaG_def]]
    at hMgrad
  have hcorr_eq : 8 * (η * ρ * σh / (B : ℝ) ^ ((q - 1) / q)) * (β ^ (-(1 / q)) / q ^ (1 / q)) +
        8 * (η * pathSigma κ ρ L₀ q u Mws) * (β ^ (-(1 / q)) / q ^ (1 / q)) =
      convESigmaH κ ρ L₀ σh q u Mws B * η * β ^ (-(1 / q)) := by rw [convESigmaH_def]; ring
  rw [show 2 * (η * ρ * αh) / (B : ℝ) ^ ((q - 1) / q) = 2 * η * ρ * αh / (B : ℝ) ^ ((q - 1) / q)
    by ring] at hMorc
  linarith

/-- **Pointwise `(L₀, L₁)` Momentum Error Bound for RanSOM-E with `Mws = 5`
(`\label{lem:app:error}`, `eq:app:error-bound`)**. -/
theorem ransome_pointwise_error_bound_five
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ ρ η β p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η)
    (hqu : q * (L₁ * ρ * η) ≤ 1 / 2) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) (t : ℕ) :
    let u := L₁ * ρ * η
    ∫ ω, ‖traj.m (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P +
      convESigmaG p σg B * β ^ (1 - 1 / p) +
      convELambdaG p αg B * ∑ j ∈ Finset.range (t + 1), β * (1 - β) ^ (t - j) *
        ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
      convESigmaH κ ρ L₀ σh q u 5 B * η * β ^ (-(1 / q)) +
      (2 * η * ρ * αh / (B : ℝ) ^ ((q - 1) / q)) *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) *
          ∫ ω, dualNorm N (gradient f (traj.x (j + 1) ω)) ∂P +
      η * pathAlpha κ ρ L₁ q u *
        ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) *
          ∫ ω, dualNorm N (gradient f (traj.x j ω)) ∂P :=
  ransome_pointwise_error_bound_of_bound hN_zero hN hβ0 hβ12 hη hqu traj hf hnoise hint hgrad0_q
    (expMeasure_one_add_div_rpow_le_five_er hη hnoise.q_gt_one hnoise.q_le_two) t

/-! ### Part 3: Averaged Error Bound & Main-Text Lemma -/

/-- **Pointwise `(L₀, L₁)` Averaged Error Bound for RanSOM-E (parametric `Mws`,
`eq:app:avg-error`)**:
averages `ransome_pointwise_error_bound_of_bound` over `t = 0, …, T - 1` (`1 ≤ T`) so only
gradients at `x_0, …, x_{T - 1}` enter the right-hand side. -/
theorem ransome_pointwise_average_error_bound_of_bound
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ ρ η β p q σg αg σh αh Mws : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η)
    (hqu : q * (L₁ * ρ * η) ≤ 1 / 2) (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P)
    (hMws : ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ Mws) :
    let u := L₁ * ρ * η
    let G_avg := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P ≤
      (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
      convESigmaG p σg B * β ^ (1 - 1 / p) + convELambdaG p αg B * G_avg +
      convESigmaH κ ρ L₀ σh q u Mws B * η * β ^ (-(1 / q)) +
      (convELambdaH κ ρ L₁ αh q u B * η / β) * G_avg := by
  intro u G_avg; have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec 0 (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hq0 : 0 < q := zero_lt_one.trans hnoise.q_gt_one
  have hp0 : 0 < p := zero_lt_one.trans hnoise.p_gt_one
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hβ1 : β ≤ 1 := by linarith
  obtain ⟨hps_nn, hpa_nn⟩ := path_const_nonneg hκ0 hρ hf.L0_nonneg hf.L1_nonneg
    hnoise.q_gt_one hη hqu hMws
  let eNorm : ℕ → ℝ := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P
  have hG_nn : ∀ j, 0 ≤ G j := fun _ ↦ integral_nonneg fun _ ↦ dualNorm_nonneg (hN.bddAbove _)
  let C_const : ℝ :=
    convESigmaG p σg B * β ^ (1 - 1 / p) + convESigmaH κ ρ L₀ σh q u Mws B * η * β ^ (-(1 / q))
  have hC_nn : 0 ≤ C_const := by
    dsimp [C_const]; rw [convESigmaG_def, convESigmaH_def]
    have := hnoise.σg_nonneg; have := hnoise.σh_nonneg; positivity
  let c1 : ℝ := convELambdaG p αg B * β
  let c2 : ℝ := 2 * η * ρ * αh / (B : ℝ) ^ ((q - 1) / q)
  let c3 : ℝ := η * pathAlpha κ ρ L₁ q u
  let S1 : ℝ := ∑ t ∈ Finset.range (T - 1),
    ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1)
  let S2 : ℝ := ∑ t ∈ Finset.range (T - 1),
    ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) * G (j + 1)
  let S3 : ℝ := ∑ t ∈ Finset.range (T - 1), ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) * G j
  have hsum_step : ∑ t ∈ Finset.range (T - 1), eNorm (t + 1) ≤
      (∑ t ∈ Finset.range (T - 1), (1 - β) ^ (t + 1) * eNorm 0) +
      ((T - 1 : ℕ) : ℝ) * C_const + c1 * S1 + c2 * S2 + c3 * S3 := by
    calc ∑ t ∈ Finset.range (T - 1), eNorm (t + 1)
        ≤ ∑ t ∈ Finset.range (T - 1), ((1 - β) ^ (t + 1) * eNorm 0 + C_const +
            c1 * (∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1)) +
            c2 * (∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) * G (j + 1)) +
            c3 * (∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t + 1 - j) * G j)) :=
          Finset.sum_le_sum fun t _ ↦ by
            have hb := ransome_pointwise_error_bound_of_bound hN_zero hN hβ0 hβ12 hη hqu traj hf
              hnoise hint hgrad0_q hMws t
            have hfac : ∑ j ∈ Finset.range (t + 1), β * (1 - β) ^ (t - j) * G (j + 1) =
                β * ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * G (j + 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            dsimp only [eNorm, G, C_const, c1, c2, c3, u] at hb hfac ⊢; rw [hfac] at hb; linarith
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, S1, S2, S3]
  have hscale : ∀ {c S : ℝ}, 0 ≤ c → S ≤ (1 / β) * ∑ t ∈ Finset.range T, G t →
      (1 / (T : ℝ)) * (c * S) ≤ (c / β) * G_avg := fun hc hS ↦
    ((mul_le_mul_of_nonneg_left hS (mul_nonneg (one_div_nonneg.2 hTpos.le) hc)).trans_eq
      (by dsimp only [G_avg, G]; field_simp [hTpos.ne', hβ0.ne'])).trans_eq' (by ring)
  have haff1 : (1 / (T : ℝ)) * (c1 * S1) ≤ convELambdaG p αg B * G_avg :=
    (hscale (by dsimp [c1]; rw [convELambdaG_def]; have := hnoise.αg_nonneg; positivity)
      (by simpa only [add_zero] using double_geom_pow_le_inv_sum hβ0 hβ1 hG_nn hT 0 1 le_rfl)
      ).trans_eq (by dsimp only [c1]; field_simp [hβ0.ne'])
  have haff2 : (1 / (T : ℝ)) * (c2 * S2) ≤
      (2 * ρ * αh / (B : ℝ) ^ ((q - 1) / q) * η / β) * G_avg :=
    (hscale (by dsimp [c2]; have := hnoise.αh_nonneg; positivity)
      (double_geom_pow_le_inv_sum hβ0 hβ1 hG_nn hT 1 1 le_rfl)).trans_eq (by dsimp only [c2]; ring)
  have haff3 : (1 / (T : ℝ)) * (c3 * S3) ≤ (pathAlpha κ ρ L₁ q u * η / β) * G_avg :=
    (hscale (mul_nonneg hη.le hpa_nn) (by
      simpa only [add_zero] using double_geom_pow_le_inv_sum hβ0 hβ1 hG_nn hT 1 0 (Nat.zero_le 1))
    ).trans_eq (by ring)
  have hces := cesaro_geom_const_le (e0 := eNorm 0) (R := c1 * S1 + c2 * S2 + c3 * S3) hβ0 hβ1
    (integral_nonneg fun _ ↦ norm_nonneg _) hC_nn hT rfl (by linarith [hsum_step])
  have hcomb : (2 * ρ * αh / (B : ℝ) ^ ((q - 1) / q) * η / β) * G_avg +
      (pathAlpha κ ρ L₁ q u * η / β) * G_avg = (convELambdaH κ ρ L₁ αh q u B * η / β) * G_avg := by
    rw [convELambdaH_def]; ring
  dsimp only [eNorm, C_const] at hces; linarith

/-- **Pointwise `(L₀, L₁)` Averaged Error Bound for RanSOM-E with `Mws = 5`
(`\label{lem:app:avg-error}`, `eq:app:avg-error`)**. -/
theorem ransome_pointwise_average_error_bound_five
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ ρ η β p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η)
    (hqu : q * (L₁ * ρ * η) ≤ 1 / 2) (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q)
    (hgrad0_q : L₁ = 0 ∨ Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω)) ^ q) P) :
    let u := L₁ * ρ * η
    let G_avg := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P ≤
      (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
      convESigmaG p σg B * β ^ (1 - 1 / p) + convELambdaG p αg B * G_avg +
      convESigmaH κ ρ L₀ σh q u 5 B * η * β ^ (-(1 / q)) +
      (convELambdaH κ ρ L₁ αh q u B * η / β) * G_avg :=
  ransome_pointwise_average_error_bound_of_bound hN_zero hN hβ0 hβ12 hη hqu hT traj hf hnoise hint
    hgrad0_q (expMeasure_one_add_div_rpow_le_five_er hη hnoise.q_gt_one hnoise.q_le_two)

/-- **Effective-`h` Envelope for `convESigmaH` in the Main-Text Setting (`u = 0`, `Mws = 5`,
`B = 1`)**: `convESigmaH κ ρ L₀ σh q 0 5 1 ≤ (40 / q^(1/q)) * ρ * effectiveHessH κ L₀ σh`. -/
theorem convESigmaH_zero_five_one_le {κ ρ L₀ σh q : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh) (hq1 : 1 < q) :
    convESigmaH κ ρ L₀ σh q 0 5 1 ≤ (40 / q ^ (1 / q)) * ρ * effectiveHessH κ L₀ σh := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hps : pathSigma κ ρ L₀ q 0 5 ≤ 5 * (κ * ρ * L₀) := by
    rw [pathSigma_def, steinTildeCA_def, Real.zero_rpow hq0.ne', zero_mul, add_zero,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by norm_num : (0 : ℝ) ≤ 5),
      ← Real.rpow_mul zero_le_two]
    have hfac : (2 : ℝ) ^ ((q - 1) / q) * (2 : ℝ) ^ ((q - 1) * (1 / q)) * (5 : ℝ) ^ (1 / q) ≤ 5 :=
      by
      rw [← Real.rpow_add zero_lt_two,
        show (q - 1) / q + (q - 1) * (1 / q) = 2 - 2 / q by field_simp [hq0.ne']; ring,
        sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_two,
        show -(2 / q) = (2 : ℝ) * -(1 / q) by ring, Real.rpow_mul zero_le_two, Real.rpow_two,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2 ^ 2), mul_assoc,
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        ← Real.mul_rpow (by norm_num) (by norm_num : (0 : ℝ) ≤ 5)]
      have hpow : (((2 : ℝ) ^ 2)⁻¹ * 5) ^ (1 / q) ≤ ((2 : ℝ) ^ 2)⁻¹ * 5 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ ((2 : ℝ) ^ 2)⁻¹ * 5) ((div_le_one hq0).2 hq1.le)
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hκ hρ) hL₀)]
  rw [convESigmaH_def, effectiveHessH_def, Nat.cast_one, Real.one_rpow, div_one]
  exact (mul_le_mul_of_nonneg_left
    (show ρ * σh + pathSigma κ ρ L₀ q 0 5 ≤ 5 * (ρ * (σh + κ * L₀)) by linarith [mul_nonneg hρ hσh])
    (by positivity : 0 ≤ 8 / q ^ (1 / q))).trans_eq (by ring)

/-- **Main-Text Unconstrained Momentum Error Lemma (`\label{lemma:main_error}`,
`preprint.tex:310-317`, exact `convESigmaG`/`convESigmaH` form)**:
for `HasGlobalHessianBound N L₀ f`, `αg = αh = 0`, `B = 1`, any `η > 0` (with NO upper cap on `η`)
and `β ∈ (0, 1/2]`, bounds `(1 / T) ∑_{t < T} E‖e_t‖_2`. -/
theorem ransome_main_error_bound [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ ρ η β p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η) (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P ≤
      (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
      convESigmaG p σg 1 * β ^ (1 - 1 / p) +
      convESigmaH κ ρ L₀ σh q 0 5 1 * η * β ^ (-(1 / q)) := by
  have havg := ransome_pointwise_average_error_bound_five hN_zero hN hβ0 hβ12 hη
    (by norm_num : q * ((0 : ℝ) * ρ * η) ≤ 1 / 2) hT traj
    ((hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf) hnoise hint (Or.inl rfl)
  simpa only [zero_mul, convELambdaG_def, convELambdaH_def, pathAlpha_def, mul_zero, zero_div,
    add_zero] using havg

/-- **Main-Text Unconstrained Momentum Error Lemma (`\label{lemma:main_error}`,
`preprint.tex:310-317`, `effectiveHessH` form)**:
expresses the correction-noise term in terms of `h = effectiveHessH κ L₀ σh = σh + κ L₀`. -/
theorem ransome_main_error_bound_effectiveH
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ ρ η β p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη : 0 < η) (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β) {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P ≤
      (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
      (8 / p ^ (1 / p)) * σg * β ^ (1 - 1 / p) +
      (40 / q ^ (1 / q)) * ρ * effectiveHessH κ L₀ σh * η * β ^ (-(1 / q)) := by
  have _ : Nonempty Ω := nonempty_of_prob P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec 0 (Classical.arbitrary Ω)).1
  have hbase := ransome_main_error_bound hN_zero hN hβ0 hβ12 hη hT traj hf hnoise hint
  have hg_eq : convESigmaG p σg 1 * β ^ (1 - 1 / p) = (8 / p ^ (1 / p)) * σg * β ^ (1 - 1 / p) := by
    rw [convESigmaG_def, Nat.cast_one, Real.one_rpow, mul_one]; ring
  have hh_le := mul_le_mul_of_nonneg_right
    (convESigmaH_zero_five_one_le (zero_le_one.trans hN.one_le) hρ hf.1 hnoise.σh_nonneg
      hnoise.q_gt_one) (mul_nonneg hη.le (Real.rpow_nonneg hβ0.le (-(1 / q))))
  linarith

/-! ### Part 4: Constrained Averaged Error Bound -/

/-- **Constrained Averaged Momentum Error Bound for RanSOM-B**:
over a compact convex set `C` of `N`-diameter `≤ D` with gradient bound `Gc`, for `0 < η ≤ 1/2`,
`0 < β ≤ 1/2`, and `1 ≤ T`, averages the `ℱ`-conditioned oracle and path residual bounds together
with the `ℋ`-conditioned gradient-noise bound to control `(1 / T) ∑_{t < T} E‖e_t‖_2`. -/
theorem ransomb_pointwise_average_error_bound
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ D Gc η β p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hT : 1 ≤ T)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P ≤
      (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (1 / (β * (T : ℝ))) +
      convBSigmaG p σg αg Gc B * β ^ (1 - 1 / p) +
      convBSigmaH κ D L₀ L₁ σh αh Gc q B * η * β ^ (-(1 / q)) := by
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hp1 := hnoise.p_gt_one; have hp2 := hnoise.p_le_two; have hp0 : 0 < p :=
    zero_lt_one.trans hp1
  have hq1 := hnoise.q_gt_one; have hq2 := hnoise.q_le_two; have hq0 : 0 < q :=
    zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  let ξg : ℕ → Ω → E := fun k ω ↦ traj.gBar k ω - gradient f (traj.x k ω)
  let diffH : ℕ → Ω → E := fun k ω ↦
    traj.hBar (k + 1) ω - fderiv ℝ (gradient f) (traj.x (k + 1) ω) (traj.v k ω - traj.x k ω)
  let ζ : ℕ → Ω → E := fun k ω ↦ ((1 - traj.s k ω) / (1 / η - 1)) • diffH k ω
  let T2B : ℕ → Ω → E := fun k ω ↦ ransombPathResidual traj f k ω
  have hhess_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)]
      (fun ω ↦ fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)) := fun j ↦
    (((continuous_hess_two hf.contDiff).comp continuous_fst).clm_apply continuous_snd)
      |>.comp_stronglyMeasurable ((traj.x_adapted (j + 1)).prodMk
        (((traj.v_adapted j).sub (traj.x_adapted j)).mono (ℱ.mono (Nat.le_succ j))))
  have hw_sm_F : ∀ j, StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ (1 - traj.s j ω) / (1 / η - 1)) :=
    fun j ↦ ((measurable_const.sub (traj.s_adapted j)).div_const (1 / η - 1)).stronglyMeasurable
  have hξg_int1 : ∀ j, Integrable (ξg (j + 1)) P := fun j ↦ integrable_of_norm_rpow_ge hp1.le
    (((traj.gBar_adapted j).sub ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
      (traj.x_adapted (j + 1)))).mono (ℱ.le (j + 1))).aestronglyMeasurable (hg_int j)
  have hdiff_int1 : ∀ j, Integrable (diffH j) P := fun j ↦ integrable_of_norm_rpow_ge hq1.le
    (((traj.hBar_adapted j).sub (hhess_sm j)).mono (ℱ.le (j + 1))).aestronglyMeasurable (hh_int j)
  have horc_hat := fun j ↦ ransomb_oracle_residual_moment_le_hat hC_conv hN hdiam traj hGc hnoise
    j hη0 hη_half (hh_int j)
  have hpath_hat := fun j ↦ ransomb_path_residual_moment_le_hat hC_conv hN_zero hN hdiam traj hf
    hGc j hη0 hη_half hq1 hq2
  have hζ_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ζ j) := fun j ↦
    (hw_sm_F j).smul ((traj.hBar_adapted j).sub (hhess_sm j))
  have hζ_int1 : ∀ j, Integrable (ζ j) P := fun j ↦ integrable_of_norm_rpow_ge hq1.le
    ((hζ_sm j).mono (ℱ.le (j + 1))).aestronglyMeasurable (horc_hat j).1
  have hT2B_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (T2B j) := fun j ↦
    ((hw_sm_F j).smul (hhess_sm j)).sub
      (((continuous_grad_two hf.contDiff).comp_stronglyMeasurable (traj.x_adapted (j + 1))).sub
        ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
          ((traj.x_adapted j).mono (ℱ.mono (Nat.le_succ j)))))
  have hζ_zero : ∀ j, P[ζ j | ℱ j] =ᵐ[P] 0 := fun j ↦ by
    have hw_post : StronglyMeasurable[postStepFiltration ℱ traj.s j]
        (fun ω ↦ (1 - traj.s j ω) / (1 / η - 1)) :=
      ((((measurable_const.sub (comap_measurable (traj.s j))).div_const (1 / η - 1)) :
        Measurable[MeasurableSpace.comap (traj.s j) inferInstance] _).mono
        (le_sup_right : MeasurableSpace.comap (traj.s j) inferInstance ≤
          postStepFiltration ℱ traj.s j) le_rfl).stronglyMeasurable
    have hpost : P[ζ j | postStepFiltration ℱ traj.s j] =ᵐ[P] 0 := by
      filter_upwards [MeasureTheory.condExp_smul_of_aestronglyMeasurable_left
        hw_post.aestronglyMeasurable (hζ_int1 j) (hdiff_int1 j), hnoise.hess_unbiased j]
        with ω hp h0
      simp only [Pi.zero_apply] at h0 ⊢
      change P[(fun ω' ↦ (1 - traj.s j ω') / (1 / η - 1)) • diffH j |
        postStepFiltration ℱ traj.s j] ω = 0
      rw [hp, Pi.smul_apply', h0, smul_zero]
    exact (MeasureTheory.condExp_condExp_of_le (μ := P) (le_postStepFiltration ℱ traj.s j)
      (postStepFiltration_le ℱ traj.s j (traj.s_adapted j))).symm.trans
      ((MeasureTheory.condExp_congr_ae hpost).trans
        (ae_of_all _ fun ω ↦ congr_fun (MeasureTheory.condExp_zero (μ := P) (m := ℱ j)) ω))
  have hstep : ∀ k ω, traj.m (k + 1) ω - gradient f (traj.x (k + 1) ω) =
      (1 - β) • (traj.m k ω - gradient f (traj.x k ω)) +
        β • ξg (k + 1) ω + (1 - β) • (ζ k ω + T2B k ω) := fun k ω ↦ by
    have hrec := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
      (((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω)
      (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
    rw [show traj.m (k + 1) ω - ((1 - β) • (traj.m k ω + ((1 - traj.s k ω) / (1 / η - 1)) •
      traj.hBar (k + 1) ω) + β • traj.gBar (k + 1) ω) = 0 by rw [traj.m_step k ω, sub_self],
      add_zero] at hrec
    rw [hrec]; congr 2; dsimp only [ζ, diffH, T2B]; rw [smul_sub, sub_add_sub_cancel]
  have he_int : ∀ k, Integrable (fun ω ↦ ‖traj.m k ω - gradient f (traj.x k ω)‖) P := fun k ↦ by
    induction k with
    | zero => exact (((integrable_norm_iff ((traj.m_adapted 0).mono (ℱ.le 0)).aestronglyMeasurable
        ).1 hm0_int).sub (integrable_of_continuous_comp_ae_mem hC_comp
          (continuous_grad_two hf.contDiff) ((traj.x_adapted 0).mono (ℱ.le 0)) (hx_mem 0))).norm
    | succ j ih =>
      have hej : Integrable (fun ω ↦ traj.m j ω - gradient f (traj.x j ω)) P :=
        (integrable_norm_iff (((traj.m_adapted j).sub ((continuous_grad_two hf.contDiff
          ).comp_stronglyMeasurable (traj.x_adapted j))).mono (ℱ.le j)).aestronglyMeasurable).1 ih
      simp_rw [hstep j]
      exact (((hej.smul (1 - β)).add ((hξg_int1 j).smul β)).add
        (((hζ_int1 j).add (hpath_hat j).2.1).smul (1 - β))).norm
  let eNorm : ℕ → ℝ := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P
  let C_const : ℝ := convBSigmaG p σg αg Gc B * β ^ (1 - 1 / p) +
    convBSigmaH κ D L₀ L₁ σh αh Gc q B * η * β ^ (-(1 / q))
  have hstep_bound : ∀ t, eNorm (t + 1) ≤ (1 - β) ^ (t + 1) * eNorm 0 + C_const := fun t ↦ by
    have hunroll := error_unroll_integral_le (by linarith : β ≤ 1) t
      (fun k ω ↦ traj.m k ω - gradient f (traj.x k ω)) ξg ζ T2B hstep (he_int 0) (he_int (t + 1))
      (fun j _ ↦ hξg_int1 j) (fun j _ ↦ hζ_int1 j) (fun j _ ↦ (hpath_hat j).2.1)
    let sg : ℝ := (σg ^ p + αg ^ p * Gc ^ p) ^ (1 / p)
    have hsg_nn : 0 ≤ sg := by have := hnoise.σg_nonneg; have := hnoise.αg_nonneg; positivity
    have hMgrad := weighted_const_batched_mds_le (𝒢 :=
      postStepFiltrationSeq ℱ traj.s traj.s_adapted)
      hp1 hp2 hnoise.batch_pos hsg_nn (c := fun j ↦ β * (1 - β) ^ (t - j))
      (fun _ _ ↦ mul_nonneg hβ0.le (pow_nonneg (by linarith) _))
      (by simpa only [Nat.add_sub_cancel] using geom_c_sum_rpow_root_le hβ0 hβ12 hp1 hp2 (t + 1))
      (ξ := fun j ↦ ξg (j + 1))
      (fun j _ ↦ ((traj.gBar_adapted j).sub ((continuous_grad_two hf.contDiff
        ).comp_stronglyMeasurable (traj.x_adapted (j + 1)))).mono
        (le_postStepFiltration ℱ traj.s (j + 1)))
      (fun j _ ↦ hg_int j) (fun j _ ↦ hnoise.grad_unbiased j) fun j _ ↦ by
        filter_upwards [hnoise.grad_moment j, hx_mem (j + 1)] with ω hω hx1
        have hgl := Real.rpow_le_rpow (dualNorm_nonneg (hN.bddAbove _)) (hGc _ hx1) hp0.le
        refine (hω.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hgl (Real.rpow_nonneg hnoise.αg_nonneg p)))
          (by positivity))).trans_eq ?_
        dsimp only [sg]; rw [← Real.rpow_mul
          (by have := hnoise.σg_nonneg; have := hnoise.αg_nonneg; positivity),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
    let sh : ℝ := (σh ^ q + αh ^ q * Gc ^ q) ^ (1 / q)
    have hsh_nn : 0 ≤ sh := by have := hnoise.σh_nonneg; have := hnoise.αh_nonneg; positivity
    have hMw_nn : 0 ≤ betaMwHat q := by rw [betaMwHat_def]; positivity
    have hMorc := weighted_const_batched_mds_le (𝒢 := ℱ) hq1 hq2 hnoise.batch_pos
      (by positivity : 0 ≤ D * sh * (betaMwHat q) ^ (1 / q) * η)
      (c := fun j ↦ (1 - β) ^ (t + 1 - j)) (fun _ _ ↦ pow_nonneg (by linarith) _)
      (geom_d_sum_rpow_root_le hβ0 hβ12 hq1 hq2 (t + 1)) (ξ := ζ) (fun j _ ↦ hζ_sm j)
      (fun j _ ↦ (horc_hat j).1) (fun j _ ↦ hζ_zero j) fun j _ ↦
        (horc_hat j).2.trans_eq (ae_of_all _ fun _ ↦ by
          dsimp only [sh]
          rw [Real.mul_rpow (by positivity) hη0.le,
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hMw_nn _), Real.mul_rpow hD hsh_nn,
            ← Real.rpow_mul (by have := hnoise.σh_nonneg; have := hnoise.αh_nonneg; positivity),
            one_div_mul_cancel hq0.ne', Real.rpow_one,
            ← Real.rpow_mul hMw_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]; ring)
    have hL_nn : 0 ≤ L₀ + L₁ * Gc := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
    have hMws_nn : 0 ≤ betaMwsHat q := by rw [betaMwsHat_def]; positivity
    have hMpath := weighted_unbatched_affine_mds_le (𝒢 := ℱ) hq1 hq2
      (by positivity : 0 ≤ κ * D * (L₀ + L₁ * Gc) * (betaMwsHat q) ^ (1 / q) * η) le_rfl
      (c := fun j ↦ (1 - β) ^ (t + 1 - j)) (fun _ _ ↦ pow_nonneg (by linarith) _)
      (geom_d_sum_rpow_root_le hβ0 hβ12 hq1 hq2 (t + 1)) (ξ := T2B) (fun j _ ↦ hT2B_sm j)
      (fun j _ ↦ (hpath_hat j).1)
      (fun j _ ↦ ransomb_stein_condExp_eq_zero traj hη0 hη1 hf.contDiff j (hpath_hat j).2.1)
      (Y := fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ le_rfl)
      (fun _ _ ↦ integrable_const 0) fun j _ ↦ (hpath_hat j).2.2.trans_eq (ae_of_all _ fun _ ↦ by
        rw [Real.zero_rpow hq0.ne', zero_mul, add_zero, Real.mul_rpow (by positivity) hη0.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hMws_nn _),
          Real.mul_rpow (mul_nonneg hκ0 hD) hL_nn, Real.mul_rpow hκ0 hD,
          ← Real.rpow_mul hMws_nn, one_div_mul_cancel hq0.ne', Real.rpow_one])
    simp only [zero_mul, add_zero] at hMpath
    have hgrad_eq : 8 * (sg / (B : ℝ) ^ ((p - 1) / p)) * (β ^ (1 - 1 / p) / p ^ (1 / p)) =
        convBSigmaG p σg αg Gc B * β ^ (1 - 1 / p) := by rw [convBSigmaG_def]; dsimp only [sg]; ring
    have hcorr_eq : 8 * (D * sh * (betaMwHat q) ^ (1 / q) * η / (B : ℝ) ^ ((q - 1) / q)) *
          (β ^ (-(1 / q)) / q ^ (1 / q)) + 8 * (κ * D * (L₀ + L₁ * Gc) * (betaMwsHat q) ^ (1 / q) *
            η) * (β ^ (-(1 / q)) / q ^ (1 / q)) =
        convBSigmaH κ D L₀ L₁ σh αh Gc q B * η * β ^ (-(1 / q)) := by
      rw [convBSigmaH_def]; dsimp only [sh]; ring
    dsimp only [eNorm, C_const]; linarith
  have hC_nn : 0 ≤ C_const := by
    dsimp [C_const]; rw [convBSigmaG_def, convBSigmaH_def, betaMwHat_def, betaMwsHat_def]
    have := hnoise.σg_nonneg; have := hnoise.αg_nonneg; have := hnoise.σh_nonneg
    have := hnoise.αh_nonneg; have := hf.L0_nonneg; have := hf.L1_nonneg; positivity
  exact (cesaro_geom_const_le (e0 := eNorm 0) (R := 0) hβ0 (by linarith)
    (integral_nonneg fun _ ↦ norm_nonneg _) hC_nn hT rfl
    ((Finset.sum_le_sum fun t _ ↦ hstep_bound t).trans_eq
      (by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        add_zero]))).trans_eq (by dsimp only [eNorm, C_const]; ring)

end Papers.arxiv_2602_06824
