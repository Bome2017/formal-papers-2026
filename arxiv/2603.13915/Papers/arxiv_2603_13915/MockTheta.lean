module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.PartialTheta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Mock Theta Specialization of Andrews' Partial Theta Identity

Derives the $A \to 0$ limit of Theorem `\label{APT}` and applies it with $q \mapsto q^2$,
$a = -q^{-1}$, $b = q$, $B = q^2$ to establish the Section 4 transformation (`MexNew6.tex`,
lines 1045–1065) into Ramanujan's third-order mock theta function $\nu(-q)$.

## Main declarations

- `andrews_partial_theta_limit_A_zero`: the $A \to 0$ specialization of `andrews_partial_theta`.
- `section4_mock_theta_identity`: exact transformation from the final series of `\eqref{eqn2}` to
  the right-hand side of `\eqref{thm_abarod1}` (`MexNew6.tex`, lines 1048–1065).

## Source correspondence

Corresponds to the partial-theta / mock-theta transformation block in Section 4 (`\label{sec4}`,
lines 1045–1065) of `MexNew6.tex` (`arXiv:2603.13915v1`).
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∏ i ∈ s, f i k) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The $A \to 0$ limit of Andrews' partial theta identity `\label{APT}`, used in Section 4
(`MexNew6.tex`, line 1045). -/
theorem andrews_partial_theta_limit_A_zero {B a b q : ℂ}
    (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (ha : a ≠ 0)
    (ha_ne : ∀ k : ℤ, -a * q ^ k ≠ 1)
    (hb_ne : ∀ k : ℕ, -b * q ^ (k + 1) ≠ 1)
    (hBa_ne : ∀ k : ℕ, -(B / a) * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer B q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
      -(a⁻¹ * TauCeti.qPochhammerInf B q /
        (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
        (∑' m : ℕ, (-b * q / a) ^ m * q ^ (m * (m - 1) / 2) /
          TauCeti.qPochhammer (-B / a) q (m + 1)) +
      (1 + b) * ∑' m : ℕ,
        TauCeti.qPochhammer (-a⁻¹) q (m + 1) /
          TauCeti.qPochhammer (-B / a) q (m + 1) * (-b) ^ m := by
  let Aseq : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)⁻¹
  have hA0 : Tendsto Aseq atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp ht
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv,
      Complex.ofReal_natCast, Aseq] using hcomp
  have hAne : ∀ k : ℕ, Aseq k ≠ 0 := fun k ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hqpow0 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  let M_bqa : ℝ := max 1 ‖b * q / a‖
  have hMbqa : 0 < M_bqa := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp
    (hqpow0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * M_bqa) by positivity)))
  have hsmallA : ∀ᶠ k in atTop,
      ‖Aseq k‖ ≤ 1 / (4 * M_bqa) ∧ ‖Aseq k * b * q‖ ≤ 1 / 2 ∧
      ‖Aseq k * b * q / a‖ ≤ 1 / 2 ∧ ‖Aseq k * B * q / a‖ ≤ 1 / 2 := by
    have h1 : ∀ᶠ k in atTop, ‖Aseq k‖ < 1 / (4 * M_bqa) :=
      hA0.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
    have h2 : ∀ᶠ k in atTop, ‖Aseq k * b * q‖ < 1 / 2 := by
      have ht : Tendsto (fun k ↦ ‖Aseq k‖ * ‖b * q‖) atTop (𝓝 0) := by
        simpa using hA0.norm.mul_const ‖b * q‖
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      simpa [mul_assoc, norm_mul] using hk
    have h3 : ∀ᶠ k in atTop, ‖Aseq k * b * q / a‖ < 1 / 2 := by
      have ht : Tendsto (fun k ↦ ‖Aseq k‖ * ‖b * q / a‖) atTop (𝓝 0) := by
        simpa using hA0.norm.mul_const ‖b * q / a‖
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have : Aseq k * b * q / a = Aseq k * (b * q / a) := by ring
      simpa [this, norm_mul] using hk
    have h4 : ∀ᶠ k in atTop, ‖Aseq k * B * q / a‖ < 1 / 2 := by
      have ht : Tendsto (fun k ↦ ‖Aseq k‖ * ‖B * q / a‖) atTop (𝓝 0) := by
        simpa using hA0.norm.mul_const ‖B * q / a‖
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
      have : Aseq k * B * q / a = Aseq k * (B * q / a) := by ring
      simpa [this, norm_mul] using hk
    filter_upwards [h1, h2, h3, h4] with k h1 h2 h3 h4
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  let lhsK : ℕ → ℂ := fun k ↦
    ∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-Aseq k * b * q) q n /
      (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n
  let t1K : ℕ → ℂ := fun k ↦
    -(a⁻¹ * TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-Aseq k * b * q) q /
      (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
      ∑' m : ℕ, TauCeti.qPochhammer (Aseq k)⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
        (Aseq k * b * q / a) ^ m
  let t2K : ℕ → ℂ := fun k ↦
    (1 + b) * ∑' m : ℕ,
      TauCeti.qPochhammer (-a⁻¹) q (m + 1) * TauCeti.qPochhammer (-(Aseq k * B * q / a)) q m /
        (TauCeti.qPochhammer (-B / a) q (m + 1) *
          TauCeti.qPochhammer (Aseq k * b * q / a) q (m + 1)) * (-b) ^ m
  have heq_ev : ∀ᶠ k in atTop, lhsK k = t1K k + t2K k := by
    filter_upwards [hsmallA] with k ⟨_, _, h3, _⟩
    have hAbqa_ne : ∀ j : ℕ, (Aseq k * b * q / a) * q ^ j ≠ 1 := fun j heq ↦ by
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, norm_pow] at hn
      have : ‖q‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      nlinarith [norm_nonneg (Aseq k * b * q / a)]
    exact andrews_partial_theta hq hb (hAne k) ha (by linarith) ha_ne hb_ne hBa_ne hAbqa_ne
  have ha_nat : ∀ j : ℕ, (-a * q) * q ^ j ≠ 1 := fun j ↦ by
    have := ha_ne ((j + 1 : ℕ) : ℤ)
    rwa [zpow_natCast, pow_succ', ← mul_assoc] at this
  obtain ⟨ca, hca, hca_le⟩ := qPochhammer_norm_ge_of_ne hq ha_nat
  obtain ⟨cb, hcb, hcb_le⟩ := qPochhammer_norm_ge_of_ne hq (a := -b * q)
    (fun j ↦ by simpa [mul_assoc, ← pow_succ'] using hb_ne j)
  obtain ⟨cB, hcB, hcB_le⟩ := qPochhammer_norm_ge_of_ne hq (a := -B / a)
    (fun j ↦ by simpa [neg_div] using hBa_ne j)
  let ch := TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖
  have hch : 0 < ch := qPochhammerInf_half_pos hq
  -- Limit of LHS as A = Aseq k → 0
  have htend_L : Tendsto lhsK atTop
      (𝓝 (∑' n : ℕ, TauCeti.qPochhammer B q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n ↦ (Real.exp (‖B‖ / (1 - ‖q‖)) * Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) /
        (ca * cb)) * ‖q‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) (fun n ↦ ?_) ?_
    · have hcont : Tendsto (fun k ↦ TauCeti.qPochhammer (-Aseq k * b * q) q n) atTop (𝓝 1) := by
        simp_rw [TauCeti.qPochhammer_def]
        have := tendsto_finset_prod_atTop (Finset.range n) fun j _ ↦
          (tendsto_const_nhds (x := (1 : ℂ))).sub
            (((hA0.neg.mul_const b).mul_const q).mul_const (q ^ j))
        simpa using this
      have := (((tendsto_const_nhds (x := TauCeti.qPochhammer B q n)).mul hcont).div_const
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n)).mul_const (q ^ n)
      simpa using this
    · filter_upwards [hsmallA] with k ⟨_, h2, _, _⟩ n
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
      gcongr
      · exact qPochhammer_norm_le hq n
      · refine (qPochhammer_norm_le hq n).trans (Real.exp_le_exp.mpr ?_)
        have : ‖-Aseq k * b * q‖ = ‖Aseq k * b * q‖ := by
          rw [show -Aseq k * b * q = -(Aseq k * b * q) by ring, norm_neg]
        rw [this]
        exact div_le_div_of_nonneg_right h2 (by linarith)
      · exact hca_le n
      · exact hcb_le n
  -- Limit of (-Aseq k * b * q; q)_∞ → 1
  have htend_inf : Tendsto (fun k ↦ TauCeti.qPochhammerInf (-Aseq k * b * q) q) atTop (𝓝 1) := by
    have hlim : Tendsto (fun k ↦ TauCeti.qPochhammerInf (-Aseq k * b * q) q - 1) atTop (𝓝 0) := by
      have hbound : ∀ x : ℂ, ‖TauCeti.qPochhammerInf x q - 1‖ ≤
          Real.exp (‖x‖ / (1 - ‖q‖)) - 1 := fun x ↦ by
        have hstep : ∀ n : ℕ, ‖TauCeti.qPochhammer x q n - 1‖ ≤
            Real.exp (‖x‖ / (1 - ‖q‖)) - 1 := fun n ↦ by
          have hind : ∀ m : ℕ, ‖TauCeti.qPochhammer x q m - 1‖ ≤
              (∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j)) - 1 := by
            intro m
            induction m with
            | zero => simp [TauCeti.qPochhammer_zero]
            | succ m ih =>
              rw [TauCeti.qPochhammer_succ, Finset.prod_range_succ]
              have heq : TauCeti.qPochhammer x q m * (1 - x * q ^ m) - 1 =
                  (TauCeti.qPochhammer x q m - 1) * (1 - x * q ^ m) - x * q ^ m := by ring
              rw [heq]
              have h1 : ‖1 - x * q ^ m‖ ≤ 1 + ‖x‖ * ‖q‖ ^ m := by
                calc ‖1 - x * q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖x * q ^ m‖ := norm_sub_le _ _
                  _ = 1 + ‖x‖ * ‖q‖ ^ m := by rw [norm_one, norm_mul, norm_pow]
              have h2 : ‖x * q ^ m‖ = ‖x‖ * ‖q‖ ^ m := by rw [norm_mul, norm_pow]
              have hprod_ge1 : 1 ≤ ∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j) := by
                calc (1 : ℝ) = ∏ _ ∈ Finset.range m, (1 : ℝ) := by simp
                  _ ≤ ∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j) :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
                        have : 0 ≤ ‖x‖ * ‖q‖ ^ j := by positivity
                        linarith
              calc ‖(TauCeti.qPochhammer x q m - 1) * (1 - x * q ^ m) - x * q ^ m‖
                  ≤ ‖TauCeti.qPochhammer x q m - 1‖ * ‖1 - x * q ^ m‖ + ‖x * q ^ m‖ := by
                    calc _ ≤ ‖(TauCeti.qPochhammer x q m - 1) * (1 - x * q ^ m)‖ + ‖x * q ^ m‖ :=
                          norm_sub_le _ _
                      _ = _ := by rw [norm_mul]
                _ ≤ ((∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j)) - 1) * (1 + ‖x‖ * ‖q‖ ^ m) +
                      ‖x‖ * ‖q‖ ^ m := by
                    rw [h2]
                    have hmul_le : ‖TauCeti.qPochhammer x q m - 1‖ * ‖1 - x * q ^ m‖ ≤
                        ((∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j)) - 1) *
                          (1 + ‖x‖ * ‖q‖ ^ m) :=
                      mul_le_mul ih h1 (norm_nonneg _) (by linarith)
                    linarith
                _ = (∏ j ∈ Finset.range m, (1 + ‖x‖ * ‖q‖ ^ j)) * (1 + ‖x‖ * ‖q‖ ^ m) - 1 := by
                    ring
          refine (hind n).trans ?_
          have hprod_le : (∏ j ∈ Finset.range n, (1 + ‖x‖ * ‖q‖ ^ j)) ≤
              Real.exp (‖x‖ / (1 - ‖q‖)) := by
            calc (∏ j ∈ Finset.range n, (1 + ‖x‖ * ‖q‖ ^ j))
                ≤ ∏ j ∈ Finset.range n, Real.exp (‖x‖ * ‖q‖ ^ j) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
                    linarith [Real.add_one_le_exp (‖x‖ * ‖q‖ ^ j)]
              _ = Real.exp (∑ j ∈ Finset.range n, ‖x‖ * ‖q‖ ^ j) := (Real.exp_sum _ _).symm
              _ ≤ Real.exp (‖x‖ / (1 - ‖q‖)) := by
                  apply Real.exp_le_exp.mpr
                  have hs : Summable fun j : ℕ ↦ ‖x‖ * ‖q‖ ^ j :=
                    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖x‖
                  calc (∑ j ∈ Finset.range n, ‖x‖ * ‖q‖ ^ j)
                      ≤ ∑' j : ℕ, ‖x‖ * ‖q‖ ^ j := hs.sum_le_tsum _ fun _ _ ↦ by positivity
                    _ = ‖x‖ / (1 - ‖q‖) := by
                        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq,
                          div_eq_mul_inv]
          linarith
        exact le_of_tendsto' ((TauCeti.tendsto_qPochhammer hq x).sub tendsto_const_nhds).norm hstep
      refine squeeze_zero_norm (fun k ↦ hbound (-Aseq k * b * q)) ?_
      have ht : Tendsto (fun k ↦ ‖-Aseq k * b * q‖ / (1 - ‖q‖)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ -Aseq k * b * q) atTop (𝓝 0) := by
          simpa using (hA0.neg.mul_const b).mul_const q
        simpa using h1.norm.div_const (1 - ‖q‖)
      have hexp := ((Real.continuous_exp.tendsto 0).comp ht).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [Function.comp_def] using hexp
    simpa using hlim.add (tendsto_const_nhds (x := (1 : ℂ)))
  -- Limit of T1 as A = Aseq k → 0
  have htend_T1 : Tendsto t1K atTop
      (𝓝 (-(a⁻¹ * TauCeti.qPochhammerInf B q /
        (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
        ∑' m : ℕ, (-b * q / a) ^ m * q ^ (m * (m - 1) / 2) /
          TauCeti.qPochhammer (-B / a) q (m + 1))) := by
    have hpref : Tendsto (fun k ↦ -(a⁻¹ * TauCeti.qPochhammerInf B q *
        TauCeti.qPochhammerInf (-Aseq k * b * q) q /
        (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q))) atTop
        (𝓝 (-(a⁻¹ * TauCeti.qPochhammerInf B q /
          (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)))) := by
      have := ((((tendsto_const_nhds (x := a⁻¹ * TauCeti.qPochhammerInf B q)).mul
        htend_inf).div_const
        (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)).neg)
      simpa [mul_assoc] using this
    let C0 : ℝ := ∏ j ∈ Finset.range K0, max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j)
    have hC0 : 0 ≤ C0 := Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left zero_le_one
    have hser : Tendsto (fun k ↦ ∑' m : ℕ, TauCeti.qPochhammer (Aseq k)⁻¹ q m /
        TauCeti.qPochhammer (-B / a) q (m + 1) * (Aseq k * b * q / a) ^ m) atTop
        (𝓝 (∑' m : ℕ, (-b * q / a) ^ m * q ^ (m * (m - 1) / 2) /
          TauCeti.qPochhammer (-B / a) q (m + 1))) := by
      have hrew : ∀ k m : ℕ,
          TauCeti.qPochhammer (Aseq k)⁻¹ q m * (Aseq k * b * q / a) ^ m =
          (∏ j ∈ Finset.range m, (Aseq k - q ^ j)) * (b * q / a) ^ m := fun k m ↦ by
        have hpow_prod : Aseq k ^ m = ∏ _ ∈ Finset.range m, Aseq k := by
          rw [Finset.prod_const, Finset.card_range]
        rw [TauCeti.qPochhammer_def, show Aseq k * b * q / a = Aseq k * (b * q / a) by ring,
          mul_pow, ← mul_assoc, hpow_prod, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne := hAne k
        rw [sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hne, one_mul]
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun m ↦ (C0 * (2 * M_bqa) ^ K0 / cB) * (1 / 2 : ℝ) ^ m)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun m ↦ ?_) ?_
      · have hprod_lim : Tendsto (fun k ↦ ∏ j ∈ Finset.range m, (Aseq k - q ^ j)) atTop
            (𝓝 ((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2))) := by
          have ht := tendsto_finset_prod_atTop (Finset.range m) fun j _ ↦
            hA0.sub (tendsto_const_nhds (x := q ^ j))
          have hval : (∏ j ∈ Finset.range m, ((0 : ℂ) - q ^ j)) =
              (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) := by
            have h1 : ∀ j : ℕ, (0 : ℂ) - q ^ j = (-1 : ℂ) * q ^ j := fun j ↦ by ring
            simp_rw [h1]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
              Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
          rwa [hval] at ht
        have heq_f : (fun k ↦ TauCeti.qPochhammer (Aseq k)⁻¹ q m /
            TauCeti.qPochhammer (-B / a) q (m + 1) * (Aseq k * b * q / a) ^ m) =
            fun k ↦ (∏ j ∈ Finset.range m, (Aseq k - q ^ j)) * (b * q / a) ^ m /
              TauCeti.qPochhammer (-B / a) q (m + 1) := by
          ext k; rw [div_mul_eq_mul_div, hrew k m]
        rw [heq_f]
        have hres := (hprod_lim.mul_const ((b * q / a) ^ m)).div_const
          (TauCeti.qPochhammer (-B / a) q (m + 1))
        have hlim_eq : (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * (b * q / a) ^ m /
            TauCeti.qPochhammer (-B / a) q (m + 1) =
            (-b * q / a) ^ m * q ^ (m * (m - 1) / 2) /
              TauCeti.qPochhammer (-B / a) q (m + 1) := by
          congr 1
          rw [show (-b * q / a) = (-1 : ℂ) * (b * q / a) by ring, mul_pow]
          ring
        rwa [hlim_eq] at hres
      · filter_upwards [hsmallA] with k ⟨h1, _, _, _⟩ m
        rw [div_mul_eq_mul_div, hrew k m, norm_div, norm_mul, norm_prod, norm_pow]
        have hprod_bound : (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) * ‖b * q / a‖ ^ m ≤
            C0 * (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := by
          have hb_le : ‖b * q / a‖ ≤ M_bqa := le_max_right _ _
          have h1_le_M : (1 : ℝ) ≤ M_bqa := le_max_left _ _
          have hfac_le : ∀ j : ℕ, ‖Aseq k - q ^ j‖ ≤ 1 / (4 * M_bqa) + ‖q‖ ^ j := fun j ↦ by
            calc ‖Aseq k - q ^ j‖ ≤ ‖Aseq k‖ + ‖q ^ j‖ := norm_sub_le _ _
              _ = ‖Aseq k‖ + ‖q‖ ^ j := by rw [norm_pow]
              _ ≤ 1 / (4 * M_bqa) + ‖q‖ ^ j := by linarith
          by_cases hm : m ≤ K0
          · have hsub : Finset.range m ⊆ Finset.range K0 := Finset.range_mono hm
            have hp1 : (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) ≤ C0 := by
              have hrest_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range K0 \ Finset.range m,
                  max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j) := by
                calc (1 : ℝ) = ∏ _ ∈ Finset.range K0 \ Finset.range m, (1 : ℝ) := by simp
                  _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_max_left _ _
              calc (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖)
                  ≤ ∏ j ∈ Finset.range m, max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j) :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                      fun j _ ↦ (hfac_le j).trans (le_max_right _ _)
                _ = (∏ j ∈ Finset.range m, max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j)) * 1 :=
                    (mul_one _).symm
                _ ≤ (∏ j ∈ Finset.range m, max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j)) *
                    (∏ j ∈ Finset.range K0 \ Finset.range m,
                      max 1 (1 / (4 * M_bqa) + ‖q‖ ^ j)) :=
                    mul_le_mul_of_nonneg_left hrest_ge1
                      (Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left zero_le_one)
                _ = C0 := by rw [mul_comm, Finset.prod_sdiff hsub]
            have hp2 : ‖b * q / a‖ ^ m ≤ (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := by
              have hle1 : M_bqa ^ m ≤ M_bqa ^ K0 := pow_le_pow_right₀ h1_le_M hm
              have hle2 : (1 : ℝ) ≤ 2 ^ (K0 - m) := one_le_pow₀ (by norm_num)
              have hexp : (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m = M_bqa ^ K0 * 2 ^ (K0 - m) := by
                have h2K : (2 : ℝ) ^ K0 = 2 ^ (K0 - m) * 2 ^ m := by
                  rw [← pow_add, Nat.sub_add_cancel hm]
                have hcancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
                  rw [← mul_pow]; norm_num
                calc (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m
                    = M_bqa ^ K0 * 2 ^ K0 * (1 / 2 : ℝ) ^ m := by rw [mul_pow]; ring
                  _ = M_bqa ^ K0 * 2 ^ (K0 - m) * (2 ^ m * (1 / 2 : ℝ) ^ m) := by
                      rw [h2K]; ring
                  _ = M_bqa ^ K0 * 2 ^ (K0 - m) := by rw [hcancel, mul_one]
              calc ‖b * q / a‖ ^ m ≤ M_bqa ^ m := pow_le_pow_left₀ (norm_nonneg _) hb_le m
                _ ≤ M_bqa ^ K0 * 1 := by linarith
                _ ≤ M_bqa ^ K0 * 2 ^ (K0 - m) := by gcongr
                _ = (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := hexp.symm
            calc (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) * ‖b * q / a‖ ^ m
                ≤ C0 * ((2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m) :=
                  mul_le_mul hp1 hp2 (by positivity) hC0
              _ = C0 * (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := by ring
          · have hlt : K0 ≤ m := by omega
            have hsub : Finset.range K0 ⊆ Finset.range m := Finset.range_mono hlt
            have hp_split : (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) ≤
                C0 * (1 / (2 * M_bqa)) ^ (m - K0) := by
              rw [← Finset.prod_sdiff hsub, mul_comm]
              have hp_head : (∏ j ∈ Finset.range K0, ‖Aseq k - q ^ j‖) ≤ C0 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                  fun j _ ↦ (hfac_le j).trans (le_max_right _ _)
              have hcard : (Finset.range m \ Finset.range K0).card = m - K0 := by
                rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
              have hp_tail : (∏ j ∈ Finset.range m \ Finset.range K0, ‖Aseq k - q ^ j‖) ≤
                  (1 / (2 * M_bqa)) ^ (m - K0) := by
                calc (∏ j ∈ Finset.range m \ Finset.range K0, ‖Aseq k - q ^ j‖)
                    ≤ ∏ _ ∈ Finset.range m \ Finset.range K0, (1 / (2 * M_bqa)) :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
                        have hjK : K0 ≤ j := by
                          have := (Finset.mem_sdiff.mp hj).2
                          rw [Finset.mem_range] at this; omega
                        have hqj : ‖q‖ ^ j < 1 / (4 * M_bqa) := hK0 j hjK
                        calc ‖Aseq k - q ^ j‖ ≤ 1 / (4 * M_bqa) + ‖q‖ ^ j := hfac_le j
                          _ ≤ 1 / (4 * M_bqa) + 1 / (4 * M_bqa) := by linarith
                          _ = 1 / (2 * M_bqa) := by ring
                  _ = (1 / (2 * M_bqa)) ^ (m - K0) := by rw [Finset.prod_const, hcard]
              exact mul_le_mul hp_head hp_tail (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC0
            have hpow_comb : (1 / (2 * M_bqa)) ^ (m - K0) * M_bqa ^ m =
                (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := by
              have hM_split : M_bqa ^ m = M_bqa ^ (m - K0) * M_bqa ^ K0 := by
                rw [← pow_add, Nat.sub_add_cancel hlt]
              have hhalf_split : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - K0) * (1 / 2 : ℝ) ^ K0 := by
                rw [← pow_add, Nat.sub_add_cancel hlt]
              have hne : M_bqa ≠ 0 := hMbqa.ne'
              have h1 : (1 / (2 * M_bqa)) ^ (m - K0) * M_bqa ^ (m - K0) =
                  (1 / 2 : ℝ) ^ (m - K0) := by
                rw [← mul_pow]; congr 1; field_simp [hne]
              have h2 : (2 : ℝ) ^ K0 * (1 / 2 : ℝ) ^ K0 = 1 := by
                rw [← mul_pow]; norm_num
              rw [hM_split, hhalf_split, mul_pow]
              calc (1 / (2 * M_bqa)) ^ (m - K0) * (M_bqa ^ (m - K0) * M_bqa ^ K0)
                  = ((1 / (2 * M_bqa)) ^ (m - K0) * M_bqa ^ (m - K0)) * M_bqa ^ K0 * 1 := by ring
                _ = (1 / 2 : ℝ) ^ (m - K0) * M_bqa ^ K0 * (2 ^ K0 * (1 / 2 : ℝ) ^ K0) := by
                    rw [h1, h2]
                _ = 2 ^ K0 * M_bqa ^ K0 * ((1 / 2 : ℝ) ^ (m - K0) * (1 / 2 : ℝ) ^ K0) := by ring
            calc (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) * ‖b * q / a‖ ^ m
                ≤ (C0 * (1 / (2 * M_bqa)) ^ (m - K0)) * M_bqa ^ m :=
                  mul_le_mul hp_split (pow_le_pow_left₀ (norm_nonneg _) hb_le m)
                    (by positivity) (by positivity)
              _ = C0 * ((1 / (2 * M_bqa)) ^ (m - K0) * M_bqa ^ m) := by ring
              _ = C0 * (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m := by rw [hpow_comb, mul_assoc]
        have hden : cB ≤ ‖TauCeti.qPochhammer (-B / a) q (m + 1)‖ := hcB_le (m + 1)
        calc (∏ j ∈ Finset.range m, ‖Aseq k - q ^ j‖) * ‖b * q / a‖ ^ m /
            ‖TauCeti.qPochhammer (-B / a) q (m + 1)‖
            ≤ (C0 * (2 * M_bqa) ^ K0 * (1 / 2 : ℝ) ^ m) / cB := by gcongr
          _ = C0 * (2 * M_bqa) ^ K0 / cB * (1 / 2 : ℝ) ^ m := by ring
    exact hpref.mul hser
  -- Limit of T2 as A = Aseq k → 0
  have htend_T2 : Tendsto t2K atTop
      (𝓝 ((1 + b) * ∑' m : ℕ,
        TauCeti.qPochhammer (-a⁻¹) q (m + 1) /
          TauCeti.qPochhammer (-B / a) q (m + 1) * (-b) ^ m)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m ↦ (Real.exp (‖-a⁻¹‖ / (1 - ‖q‖)) * Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) /
        (cB * ch)) * ‖b‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left _) (fun m ↦ ?_) ?_
    · have hnum : Tendsto (fun k ↦ TauCeti.qPochhammer (-(Aseq k * B * q / a)) q m)
          atTop (𝓝 1) := by
        simp_rw [TauCeti.qPochhammer_def]
        have := tendsto_finset_prod_atTop (Finset.range m) fun j _ ↦
          (tendsto_const_nhds (x := (1 : ℂ))).sub
            (((((hA0.mul_const B).mul_const q).div_const a).neg).mul_const (q ^ j))
        simpa using this
      have hden : Tendsto (fun k ↦ TauCeti.qPochhammer (Aseq k * b * q / a) q (m + 1))
          atTop (𝓝 1) := by
        simp_rw [TauCeti.qPochhammer_def]
        have := tendsto_finset_prod_atTop (Finset.range (m + 1)) fun j _ ↦
          (tendsto_const_nhds (x := (1 : ℂ))).sub
            ((((hA0.mul_const b).mul_const q).div_const a).mul_const (q ^ j))
        simpa using this
      have hB_ne : TauCeti.qPochhammer (-B / a) q (m + 1) ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ by simpa [neg_div] using hBa_ne j
      have := (((tendsto_const_nhds (x := TauCeti.qPochhammer (-a⁻¹) q (m + 1))).mul hnum).div
        ((tendsto_const_nhds (x := TauCeti.qPochhammer (-B / a) q (m + 1))).mul hden)
        (mul_ne_zero hB_ne one_ne_zero)).mul_const ((-b) ^ m)
      simpa [Pi.div_def] using this
    · filter_upwards [hsmallA] with k ⟨_, _, h3, h4⟩ m
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg]
      gcongr
      · exact qPochhammer_norm_le hq (m + 1)
      · refine (qPochhammer_norm_le hq m).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_neg]
        exact div_le_div_of_nonneg_right h4 (by linarith)
      · exact hcB_le (m + 1)
      · exact qPochhammer_norm_ge_half hq h3 (m + 1)
  have htend_rhs := htend_T1.add htend_T2
  exact tendsto_nhds_unique htend_L (htend_rhs.congr' (heq_ev.mono fun _ h ↦ h.symm))

/-- **Section 4 Mock Theta Identity (`MexNew6.tex`, lines 1045–1065)**:
Applying `andrews_partial_theta_limit_A_zero` with $q \mapsto q^2$, $a = -q^{-1}$, $b = q$,
$B = q^2$ transforms the final series of `\eqref{eqn2}` into the exact mock-theta expression in
`\eqref{thm_abarod1}` involving Ramanujan's third-order mock theta function $\nu(-q)$. -/
theorem section4_mock_theta_identity {q : ℂ} (hq : ‖q‖ < 1) :
    q ^ 2 * TauCeti.qPochhammerInf (-q) (q ^ 2) /
        ((1 + q) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
      (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m) /
        (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m)) =
      q / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) * (ramanujanNu (-q) - 1 / (1 - q)) +
      q ^ 2 * TauCeti.qPochhammerInf (-q) (q ^ 2) /
        ((1 + q) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2)) *
        ∑' m : ℕ, q ^ (3 * m) / (1 + q ^ (2 * m + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [ramanujanNu_neg]
    have hnu0 :
        (∑' n : ℕ, (0 : ℂ) ^ (n * (n + 1)) / TauCeti.qPochhammer 0 (0 ^ 2) (n + 1)) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have : 0 < n * (n + 1) := by
          have : 1 ≤ n := Nat.pos_of_ne_zero hn; nlinarith
        simp [zero_pow this.ne']
    rw [hnu0]
    simp
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
    have h1q : 1 + q ≠ 0 := by
      intro h; have : q = -1 := by linear_combination h
      simp [this] at hq
    have h1subq : 1 - q ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hq)
    have ha_ne : ∀ k : ℤ, -(-q⁻¹) * (q ^ 2) ^ k ≠ 1 := fun k heq ↦ by
      have hpow : -(-q⁻¹) * (q ^ 2) ^ k = q ^ (2 * k - 1) := by
        rw [neg_neg, ← zpow_neg_one, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1; ring
      rw [hpow] at heq
      have hn := congrArg norm heq
      rw [norm_one, norm_zpow] at hn
      have hne0 : 2 * k - 1 ≠ 0 := by omega
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · let mNat : ℕ := (-(2 * k - 1)).toNat
        have hmNat : 1 ≤ mNat := by simp only [mNat]; omega
        have h1 : 2 * k - 1 = -(mNat : ℤ) := by simp only [mNat]; omega
        rw [h1, zpow_neg, zpow_natCast] at hn
        have hlt : ‖q‖ ^ mNat < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
        have : ‖q‖ ^ mNat = 1 := inv_eq_one.mp hn
        linarith
      · let mNat : ℕ := (2 * k - 1).toNat
        have hmNat : 1 ≤ mNat := by simp only [mNat]; omega
        have h1 : 2 * k - 1 = (mNat : ℤ) := by simp only [mNat]; omega
        rw [h1, zpow_natCast] at hn
        have hlt : ‖q‖ ^ mNat < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith
    have hb_ne : ∀ k : ℕ, -q * (q ^ 2) ^ (k + 1) ≠ 1 := fun k heq ↦ by
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, norm_neg, norm_pow] at hn
      have : ‖q ^ 2‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
      nlinarith [norm_nonneg q]
    have hBa_ne : ∀ k : ℕ, -(q ^ 2 / -q⁻¹) * (q ^ 2) ^ k ≠ 1 := fun k heq ↦ by
      have h1 : -(q ^ 2 / -q⁻¹) = q ^ 3 := by field_simp [hq0]
      rw [h1] at heq
      have hn := congrArg norm heq
      rw [norm_one, norm_mul, norm_pow, norm_pow] at hn
      have : ‖q ^ 2‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
      have hq3 : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      nlinarith [pow_nonneg (norm_nonneg q) 3]
    have hapt := andrews_partial_theta_limit_A_zero (B := q ^ 2) (a := -q⁻¹) (b := q) (q := q ^ 2)
      hq2 hq (neg_ne_zero.mpr (inv_ne_zero hq0)) ha_ne hb_ne hBa_ne
    have hp1 : -(-q⁻¹) * q ^ 2 = q := by field_simp [hq0]
    have hp2 : -q * q ^ 2 = -q ^ 3 := by ring
    have hp3 : -(-q⁻¹)⁻¹ = q := by simp
    have hp4 : -(q ^ 2) / -q⁻¹ = q ^ 3 := by field_simp [hq0]
    have hp5 : -q ^ 3 / -q⁻¹ = q ^ 4 := by field_simp [hq0]
    have hp6 : (-q⁻¹)⁻¹ = -q := by simp
    rw [hp1, hp2, hp3, hp4, hp5, hp6] at hapt
    have hlhs_eq : (∑' m : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) m * q ^ (2 * m) /
        (TauCeti.qPochhammer q (q ^ 2) m * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) m)) =
        ∑' n : ℕ, TauCeti.qPochhammer (q ^ 2) (q ^ 2) n /
          (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n) *
          (q ^ 2) ^ n := by
      refine tsum_congr fun m ↦ ?_
      rw [← pow_mul, div_mul_eq_mul_div]
    rw [hlhs_eq, hapt]
    have hser1 : (∑' m : ℕ, (q ^ 4) ^ m * (q ^ 2) ^ (m * (m - 1) / 2) /
        TauCeti.qPochhammer (q ^ 3) (q ^ 2) (m + 1)) =
        (1 - q) / q ^ 2 * (ramanujanNu (-q) - 1 / (1 - q)) := by
      rw [ramanujanNu_neg]
      have hnu_sum : Summable fun n : ℕ ↦ q ^ (n * (n + 1)) /
          TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
        obtain ⟨c, hc, hc_le⟩ := qPochhammer_norm_ge_of_ne hq2 (a := q) fun k heq ↦ by
          have hn := congrArg norm heq
          rw [norm_one, norm_mul, norm_pow] at hn
          have : ‖q ^ 2‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
          nlinarith [norm_nonneg q]
        refine Summable.of_norm_bounded (g := fun n ↦ c⁻¹ * ‖q‖ ^ n)
          ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) fun n ↦ ?_
        rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm]
        have hpow_le : ‖q‖ ^ (n * (n + 1)) ≤ ‖q‖ ^ n :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
        have hinv_le : ‖TauCeti.qPochhammer q (q ^ 2) (n + 1)‖⁻¹ ≤ c⁻¹ :=
          inv_anti₀ hc (hc_le (n + 1))
        exact mul_le_mul hinv_le hpow_le (by positivity) (by positivity)
      rw [hnu_sum.tsum_eq_zero_add]
      have h0 : q ^ (0 * (0 + 1)) / TauCeti.qPochhammer q (q ^ 2) 1 = 1 / (1 - q) := by
        simp [TauCeti.qPochhammer_one]
      rw [h0, add_sub_cancel_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hexp : (q ^ 4) ^ m * (q ^ 2) ^ (m * (m - 1) / 2) = q ^ (m ^ 2 + 3 * m) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        have hdiv : 2 ∣ m * (m - 1) := by
          cases m with
          | zero => simp
          | succ k => simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
        have h2 := Nat.mul_div_cancel' hdiv
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel] at h2 ⊢; nlinarith
      rw [hexp, TauCeti.qPochhammer_succ_left q (q ^ 2) (m + 1)]
      have h3 : q * q ^ 2 = q ^ 3 := by ring
      rw [h3]
      have hexp2 : q ^ ((m + 1) * (m + 1 + 1)) = q ^ (m ^ 2 + 3 * m) * q ^ 2 := by
        rw [← pow_add]; congr 1; ring
      rw [hexp2]
      have hden_ne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) (m + 1) ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ heq ↦ by
          have h1 : -(q ^ 2 / -q⁻¹) = q ^ 3 := by field_simp [hq0]
          exact hBa_ne k (by rw [h1]; exact heq)
      field_simp [h1subq, hq0, hden_ne]
    have hser2 : (1 + q) * (∑' m : ℕ,
        TauCeti.qPochhammer q (q ^ 2) (m + 1) /
          TauCeti.qPochhammer (q ^ 3) (q ^ 2) (m + 1) * (-q) ^ m) =
        (1 - q ^ 2) * ∑' n : ℕ, q ^ (3 * n) / (1 + q ^ (2 * n + 1)) := by
      have hstep_m : ∀ m : ℕ,
          TauCeti.qPochhammer q (q ^ 2) (m + 1) /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) (m + 1) * (-q) ^ m =
          (1 - q) * ((-q) ^ m / (1 - q ^ (2 * m + 3))) := fun m ↦ by
        rw [TauCeti.qPochhammer_succ_left q (q ^ 2) m,
          TauCeti.qPochhammer_succ (q ^ 3) (q ^ 2) m]
        have h3 : q * q ^ 2 = q ^ 3 := by ring
        have hexp : q ^ 3 * (q ^ 2) ^ m = q ^ (2 * m + 3) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        rw [h3, hexp]
        have hne1 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) m ≠ 0 :=
          TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ heq ↦ by
            have h1 : -(q ^ 2 / -q⁻¹) = q ^ 3 := by field_simp [hq0]
            exact hBa_ne k (by rw [h1]; exact heq)
        have hne2 : 1 - q ^ (2 * m + 3) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have hn := congrArg norm h.symm
          rw [norm_one, norm_pow] at hn
          have : ‖q‖ ^ (2 * m + 3) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
          linarith
        field_simp [hne1, hne2]
      simp_rw [hstep_m, tsum_mul_left, ← mul_assoc]
      have h1q2 : (1 + q) * (1 - q) = 1 - q ^ 2 := by ring
      rw [h1q2]
      congr 1
      let f : ℕ → ℕ → ℂ := fun m n ↦ (-q) ^ m * (q ^ (2 * m + 3)) ^ n
      have hF_norm : Summable (Function.uncurry fun m n ↦ ‖f m n‖) := by
        have hle : ∀ p : ℕ × ℕ, ‖f p.1 p.2‖ ≤ ‖q‖ ^ p.1 * (‖q‖ ^ 3) ^ p.2 := fun ⟨m, n⟩ ↦ by
          simp only [f, norm_mul, norm_pow, norm_neg]
          have hbase : ‖q‖ ^ (2 * m + 3) ≤ ‖q‖ ^ 3 :=
            pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          have hpow : (‖q‖ ^ (2 * m + 3)) ^ n ≤ (‖q‖ ^ 3) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
        have hq3 : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
        have hprod_sum : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * (‖q‖ ^ 3) ^ p.2 :=
          Summable.mul_of_nonneg (summable_geometric_of_lt_one (norm_nonneg q) hq)
            (summable_geometric_of_lt_one (by positivity) hq3)
            (fun _ ↦ by positivity) (fun _ ↦ by positivity)
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hprod_sum
      have hF : Summable (Function.uncurry f) := hF_norm.of_norm
      have hrow : ∀ m : ℕ, (-q) ^ m / (1 - q ^ (2 * m + 3)) = ∑' n : ℕ, f m n := fun m ↦ by
        simp only [f, tsum_mul_left]
        have hqm : ‖q ^ (2 * m + 3)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
        rw [tsum_geometric_of_norm_lt_one hqm, div_eq_mul_inv]
      have hcol : ∀ n : ℕ, q ^ (3 * n) / (1 + q ^ (2 * n + 1)) = ∑' m : ℕ, f m n := fun n ↦ by
        have hrew_m : (fun m : ℕ ↦ f m n) =
            fun m : ℕ ↦ q ^ (3 * n) * (-q ^ (2 * n + 1)) ^ m := by
          ext m; simp only [f]
          rw [show (-q : ℂ) = (-1 : ℂ) * q by ring,
            show (-q ^ (2 * n + 1) : ℂ) = (-1 : ℂ) * q ^ (2 * n + 1) by ring,
            mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have : q ^ m * q ^ ((2 * m + 3) * n) = q ^ (3 * n) * q ^ ((2 * n + 1) * m) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          calc ((-1 : ℂ) ^ m * q ^ m) * q ^ ((2 * m + 3) * n)
              = (-1 : ℂ) ^ m * (q ^ m * q ^ ((2 * m + 3) * n)) := by ring
            _ = (-1 : ℂ) ^ m * (q ^ (3 * n) * q ^ ((2 * n + 1) * m)) := by rw [this]
            _ = q ^ (3 * n) * ((-1 : ℂ) ^ m * q ^ ((2 * n + 1) * m)) := by ring
        rw [hrew_m, tsum_mul_left]
        have hqn : ‖-q ^ (2 * n + 1)‖ < 1 := by
          rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
        rw [tsum_geometric_of_norm_lt_one hqn, sub_neg_eq_add, div_eq_mul_inv]
      simp_rw [hrow, hcol]
      exact hF.tsum_comm.symm
    rw [hser1, hser2]
    have hshift1 : TauCeti.qPochhammerInf (-q) (q ^ 2) =
        (1 + q) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) := by
      have := TauCeti.qPochhammerInf_eq_mul_shift hq2 (-q)
      simpa [sub_neg_eq_add, show -q * q ^ 2 = -q ^ 3 by ring] using this
    have hshift2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) := by
      have := TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2)
      simpa [show q ^ 2 * q ^ 2 = q ^ 4 by ring] using this
    have hshift3 : TauCeti.qPochhammerInf q (q ^ 2) =
        (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
      have := TauCeti.qPochhammerInf_eq_mul_shift hq2 q
      simpa [show q * q ^ 2 = q ^ 3 by ring] using this
    have hne_q4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    have hne_q3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    have hne_mq3 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2
        (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    have h1subq2 : 1 - q ^ 2 ≠ 0 := by
      rw [show (1 - q ^ 2 : ℂ) = (1 - q) * (1 + q) by ring]
      exact mul_ne_zero h1subq h1q
    rw [hshift1, hshift2, hshift3]
    set S2 := ∑' n : ℕ, q ^ (3 * n) / (1 + q ^ (2 * n + 1))
    field_simp

end Papers.arxiv_2603_13915
