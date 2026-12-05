module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.SBQPDual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Main SBQP Lower Bound Theorem (`t:sbqp-lb`)

This module formalizes Theorem `t:sbqp-lb` (`sbqp-lower-bound.tex:92-209`) of `arXiv:2607.08888`,
constructing the relaxed SBQP dual $\Phi$ for $\mathrm{AND}_m \circ f^m$ from a large-error dual
$\varphi$ for $f$, a one-sided dual $\psi$ for $\mathrm{AND}_m$, and Sherstov's polynomial $p_k$,
and proving all four dual properties (Sherstov Claims 6.2, 6.3, Eq. 6.7, Eq. 6.8).
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString PaperLib.QueryComplexity

namespace Papers.arxiv_2607_08888

private lemma sum_abs_eq_half_of_l1_bal {α : Type*} [Fintype α] {φ : α → ℝ}
    (hl1 : ∑ a : α, |φ a| = 1) (hbal : ∑ a : α, φ a = 0) :
    (∑ a : α with 0 < φ a, |φ a| = 1 / 2) ∧ (∑ a : α with φ a < 0, |φ a| = 1 / 2) := by
  have hpos_eq : ∑ a : α with 0 < φ a, |φ a| = ∑ a : α with 0 < φ a, φ a :=
    Finset.sum_congr rfl fun a ha => abs_of_pos (Finset.mem_filter.mp ha).2
  have hneg_eq : ∑ a : α with φ a < 0, |φ a| = -(∑ a : α with φ a < 0, φ a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha => abs_of_neg (Finset.mem_filter.mp ha).2
  have hsplit_abs : ∑ a : α, |φ a| =
      (∑ a : α with 0 < φ a, |φ a|) + (∑ a : α with φ a < 0, |φ a|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α => 0 < φ a)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : α => φ a < 0)]
    have h0 : ∑ a ∈ (Finset.univ.filter fun a => ¬ 0 < φ a).filter (fun a => ¬ φ a < 0), |φ a| =
      0 :=
      Finset.sum_eq_zero fun a ha => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h2 := (Finset.mem_filter.mp ha).2
        have : φ a = 0 := by linarith
        simp [this]
    rw [h0, add_zero]
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  have hsplit_val : ∑ a : α, φ a =
      (∑ a : α with 0 < φ a, φ a) + (∑ a : α with φ a < 0, φ a) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α => 0 < φ a)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a : α => φ a < 0)]
    have h0 : ∑ a ∈ (Finset.univ.filter fun a => ¬ 0 < φ a).filter (fun a => ¬ φ a < 0), φ a = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h2 := (Finset.mem_filter.mp ha).2; linarith
    rw [h0, add_zero]
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by linarith, h⟩
  constructor <;> linarith

/-- **Theorem 3.4 (Dual Construction)** (`t:sbqp-lb`, `sbqp-lower-bound.tex:92-209`):
given `m, n, d, d_ψ, k : ℕ` (`k ≤ d_ψ`, `Even k`), `f : BitString n → Bool`, `η ∈ (0, 1)`,
`γ, ε, M > 0` with `signApproxDegree (1 - η) f > d` and `oneSidedApproxDegree γ (andFun m) > d_ψ`
satisfying Eq. (3.1)–(3.2), there exists a relaxed `(M, ε, (d + 1) * (d_ψ + 1 - k) - 1)`-SBQP
dual `Φ` for `AND_m ∘ f^m` with `‖Φ‖₁ = 1`. -/
theorem sbqp_lb_dual {m n d d_ψ k : ℕ} (hk : Even k) (hdk : k ≤ d_ψ)
    {f : BooleanFunction n} {η γ ε M : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hε : 0 < ε)
    (heq1 : ε ≤ γ / 2 - η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ))
    (heq2 : η ^ (k + 1) / (2 * (1 - η) ^ m) * (Nat.choose m (k + 1) : ℝ) ≤ ε / M)
    (hf : d < signApproxDegree (1 - η) f)
    (hAnd : d_ψ < oneSidedApproxDegree γ (andFun m)) :
    ∃ Φ : BitString (m * n) → ℝ,
      l1Norm Φ = 1 ∧
      RelaxedSBQPDual M ε ((d + 1) * (d_ψ + 1 - k) - 1) (blockComp (andFun m) f) Φ := by
  classical
  have hγ_pos : 0 < γ := by
    have h0 : 0 ≤ η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ) :=
      mul_nonneg (div_nonneg (pow_nonneg hη0.le _) (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
    linarith
  obtain ⟨ψ, hψ_phd, hψ_l1, hψ_corr_raw, hψ_os⟩ :=
    (lt_oneSidedApproxDegree_iff hγ_pos.le (andFun m)).mp hAnd
  obtain ⟨φ, hφ_phd, hφ_l1, hφ_corr_raw⟩ :=
    (lt_signApproxDegree_iff (by linarith) f).mp hf
  have hψ_corr : γ < innerSum (signFun (andFun m)) ψ := by
    rw [innerSum_comm]; exact hψ_corr_raw
  have hφ_corr : 1 - η < innerSum (signFun f) φ := by
    rw [innerSum_comm]; exact hφ_corr_raw
  have hψ_bal : ∑ z : BitString m, ψ z = 0 := pureHighDegree_sum_eq_zero hψ_phd
  have hφ_bal : ∑ y : BitString n, φ y = 0 := pureHighDegree_sum_eq_zero hφ_phd
  have hφ_pos_half : ∑ y : BitString n with 0 < φ y, |φ y| = 1 / 2 :=
    (sum_abs_eq_half_of_l1_bal (l1Norm_eq_sum φ ▸ hφ_l1) hφ_bal).1
  have hφ_neg_half : ∑ y : BitString n with φ y < 0, |φ y| = 1 / 2 :=
    (sum_abs_eq_half_of_l1_bal (l1Norm_eq_sum φ ▸ hφ_l1) hφ_bal).2
  have hψ_pos_half : ∑ z : BitString m with 0 < ψ z, ψ z = 1 / 2 := by
    have h1 := (sum_abs_eq_half_of_l1_bal (l1Norm_eq_sum ψ ▸ hψ_l1) hψ_bal).1
    have h2 : ∑ z : BitString m with 0 < ψ z, |ψ z| = ∑ z : BitString m with 0 < ψ z, ψ z :=
      Finset.sum_congr rfl fun z hz => abs_of_pos (Finset.mem_filter.mp hz).2
    linarith
  let sgnφ (y : BitString n) : Bool := decide (φ y < 0)
  let ηp : ℝ := 2 * ∑ y : BitString n with 0 < φ y ∧ f y = true, |φ y|
  let ηm : ℝ := 2 * ∑ y : BitString n with φ y < 0 ∧ f y = false, |φ y|
  have hη_sum : ηp + ηm < η := by
    have hcorr_eq : innerSum (signFun f) φ = 1 - (ηp + ηm) := by
      have h1 : l1Norm φ - innerSum (signFun f) φ = ηp + ηm := by
        rw [l1Norm_eq_sum, innerSum_eq_sum, ← Finset.sum_sub_distrib]
        simp only [ηp, ηm]
        have hpt : ∀ y : BitString n, |φ y| - signFun f y * φ y =
            2 * (if 0 < φ y ∧ f y = true then |φ y| else 0) +
            2 * (if φ y < 0 ∧ f y = false then |φ y| else 0) := by
          intro y
          cases hfy : f y <;>
            simp only [signFun_eq_signVal, hfy, signVal_false, signVal_true, one_mul, neg_one_mul]
          · by_cases hφ : φ y < 0
            · rw [abs_of_neg hφ]; simp [hφ, show ¬ (0 < φ y) by linarith]; ring
            · rw [abs_of_nonneg (not_lt.mp hφ)]; simp [hφ]
          · by_cases hφ : 0 < φ y
            · rw [abs_of_pos hφ]; simp [hφ, show ¬ (φ y < 0) by linarith]; ring
            · rw [abs_of_nonpos (not_lt.mp hφ)]; simp [hφ]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_filter, ← Finset.sum_filter]
      linarith [hφ_l1]
    linarith [hφ_corr]
  have hηp_nn : 0 ≤ ηp := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hηm_nn : 0 ≤ ηm := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hηp_lt : ηp < η := by linarith
  have hηm_lt : ηm < η := by linarith
  let α : BitString n → ℝ := fun y =>
    if f y = true ∧ φ y < 0 then (1 - 2 * η + ηm) / (1 - ηm)
    else if f y = false ∧ 0 < φ y then (1 - 2 * η + ηp) / (1 - ηp)
    else -1
  have hα_range : ∀ y, -1 ≤ α y ∧ α y ≤ 1 := by
    intro y
    simp only [α]
    split_ifs with h1 h2
    · have hd_pos : 0 < 1 - ηm := by linarith
      constructor
      · rw [le_div_iff₀ hd_pos]; linarith
      · rw [div_le_one hd_pos]; linarith
    · have hd_pos : 0 < 1 - ηp := by linarith
      constructor
      · rw [le_div_iff₀ hd_pos]; linarith
      · rw [div_le_one hd_pos]; linarith
    · exact ⟨le_rfl, by norm_num⟩
  have hcond_mass : ∀ b : Bool, ∑ y : BitString n with sgnφ y = b, |φ y| = 1 / 2 := by
    intro b; cases b
    · have hsub : ∑ y : BitString n with sgnφ y = false, |φ y| =
          ∑ y : BitString n with 0 < φ y, |φ y| := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun y => 0 < φ y)
          (s₂ := Finset.univ.filter fun y => sgnφ y = false)]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sgnφ,
            decide_eq_false_iff_not] at hy ⊢
          linarith
        · intro y hy hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sgnφ,
            decide_eq_false_iff_not] at hy hnot
          have : φ y = 0 := by linarith
          simp [this]
      rw [hsub, hφ_pos_half]
    · simpa [sgnφ] using hφ_neg_half
  have hcond_exp_α : ∀ b : Bool,
      ∑ y : BitString n with sgnφ y = b, (2 * |φ y|) * α y = 1 - 2 * η := by
    intro b; cases b
    · have h1 : ∑ y : BitString n with sgnφ y = false, (2 * |φ y|) * α y =
          (∑ y : BitString n with 0 < φ y ∧ f y = false,
            (2 * |φ y|) * ((1 - 2 * η + ηp) / (1 - ηp))) +
          (∑ y : BitString n with 0 < φ y ∧ f y = true, (2 * |φ y|) * (-1)) := by
        have hdrop : ∑ y : BitString n with sgnφ y = false, (2 * |φ y|) * α y =
            ∑ y : BitString n with 0 < φ y, (2 * |φ y|) * α y := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sgnφ,
              decide_eq_false_iff_not] at hy ⊢; linarith
          · intro y hy hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sgnφ,
              decide_eq_false_iff_not] at hy hnot
            have : φ y = 0 := by linarith
            simp [this]
        rw [hdrop, ← Finset.sum_filter_add_sum_filter_not _ (fun y => f y = false)]
        congr 1
        · refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
          rcases (Finset.mem_filter.mp hy).2 with ⟨hpos, hf0⟩
          simp [α, hf0, hpos]
        · refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
          rcases (Finset.mem_filter.mp hy).2 with ⟨hpos, hf1⟩
          simp [α, hf1, show ¬ (φ y < 0) by linarith]
      have hsum_false : ∑ y : BitString n with 0 < φ y ∧ f y = false, 2 * |φ y| = 1 - ηp := by
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y => 0 < φ y)
          (fun y => f y = true) (fun y => 2 * |φ y|)
        have htot : ∑ y : BitString n with 0 < φ y, 2 * |φ y| = 1 := by
          rw [← Finset.mul_sum, hφ_pos_half]; norm_num
        rw [htot] at hpart
        have hA : ∑ y ∈ (Finset.univ.filter fun y => 0 < φ y).filter (fun y => f y = true),
            2 * |φ y| = ηp := by
          rw [← Finset.mul_sum]; simp only [ηp]; congr 1
          refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        have hB : ∑ y ∈ (Finset.univ.filter fun y => 0 < φ y).filter (fun y => ¬ f y = true),
            2 * |φ y| = ∑ y : BitString n with 0 < φ y ∧ f y = false, 2 * |φ y| :=
          Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        linarith
      rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, hsum_false]
      have hsum_true : ∑ y : BitString n with 0 < φ y ∧ f y = true, 2 * |φ y| = ηp := by
        rw [← Finset.mul_sum]
      rw [hsum_true, mul_div_cancel₀ _ (by linarith : 1 - ηp ≠ 0)]
      ring
    · have h1 : ∑ y : BitString n with sgnφ y = true, (2 * |φ y|) * α y =
          (∑ y : BitString n with φ y < 0 ∧ f y = true,
            (2 * |φ y|) * ((1 - 2 * η + ηm) / (1 - ηm))) +
          (∑ y : BitString n with φ y < 0 ∧ f y = false, (2 * |φ y|) * (-1)) := by
        have hdrop : (Finset.univ.filter fun y => sgnφ y = true) =
            Finset.univ.filter fun y => φ y < 0 := by ext y; simp [sgnφ]
        rw [hdrop, ← Finset.sum_filter_add_sum_filter_not _ (fun y => f y = true)]
        congr 1
        · refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
          rcases (Finset.mem_filter.mp hy).2 with ⟨hneg, hf1⟩
          simp [α, hf1, hneg]
        · refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
          rcases (Finset.mem_filter.mp hy).2 with ⟨hneg, hf0⟩
          simp [α, hf0, show ¬ (0 < φ y) by linarith]
      have hsum_true : ∑ y : BitString n with φ y < 0 ∧ f y = true, 2 * |φ y| = 1 - ηm := by
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y => φ y < 0)
          (fun y => f y = false) (fun y => 2 * |φ y|)
        have htot : ∑ y : BitString n with φ y < 0, 2 * |φ y| = 1 := by
          rw [← Finset.mul_sum, hφ_neg_half]; norm_num
        rw [htot] at hpart
        have hA : ∑ y ∈ (Finset.univ.filter fun y => φ y < 0).filter (fun y => f y = false),
            2 * |φ y| = ηm := by
          rw [← Finset.mul_sum]; simp only [ηm]; congr 1
          refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        have hB : ∑ y ∈ (Finset.univ.filter fun y => φ y < 0).filter (fun y => ¬ f y = false),
            2 * |φ y| = ∑ y : BitString n with φ y < 0 ∧ f y = true, 2 * |φ y| :=
          Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        linarith
      rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, hsum_true]
      have hsum_false : ∑ y : BitString n with φ y < 0 ∧ f y = false, 2 * |φ y| = ηm := by
        rw [← Finset.mul_sum]
      rw [hsum_false, mul_div_cancel₀ _ (by linarith : 1 - ηm ≠ 0)]
      ring
  let β : ℝ := sherstovPoly k (fun _ : Fin m => 1 - 2 * η)
  have hpk1 : sherstovPoly k (fun _ : Fin m => (1 : ℝ)) = (Nat.factorial k : ℝ) := by
    have h0 := sherstovPoly_signVal (m := m) (k := k) (fun _ => false)
    have hw0 : weight (fun _ : Fin m => false) = 0 := by simp [weight]
    simp only [signVal_false] at h0; rw [h0, hw0]; simp only [Nat.cast_zero]
    have h1 : ∀ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) := fun i _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul]
    have hfac : ∀ r : ℕ, ∏ i ∈ Finset.Icc 1 r, (i : ℝ) = (Nat.factorial r : ℝ) := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp), ihr, Nat.factorial_succ]; push_cast; ring
    exact hfac k
  have hβ_ge : (1 - η) ^ m * (Nat.factorial k : ℝ) ≤ β := by
    let w : Fin m → Bool → ℝ := fun _ b => if b then η else 1 - η
    have hw_prob : ∀ j, ∑ b : Bool, w j b = 1 := fun _ => by simp [w]
    have hmean : ∀ j, ∑ b : Bool, w j b * signVal b = 1 - 2 * η := fun _ => by
      simp [w, signVal]; ring
    have hexp := sherstovPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
    simp_rw [hmean] at hexp
    change (1 - η) ^ m * (Nat.factorial k : ℝ) ≤ sherstovPoly k (fun _ : Fin m => 1 - 2 * η)
    rw [← hexp]
    have hterm : (1 - η) ^ m * (Nat.factorial k : ℝ) =
        (∏ j : Fin m, w j false) *
          sherstovPoly k (fun j => signVal ((fun _ : Fin m => false) j)) := by
      simp [w, hpk1]
    rw [hterm]
    refine Finset.single_le_sum (f := fun y : BitString m =>
        (∏ j : Fin m, w j (y j)) * sherstovPoly k (fun j => signVal (y j))) ?_ (Finset.mem_univ _)
    intro y _
    refine mul_nonneg (Finset.prod_nonneg fun j _ => ?_) ((sherstov_polynomial hk).1 _ fun j => ?_)
    · cases y j <;> simp [w] <;> linarith
    · cases y j <;> simp [signVal]
  have hβ_pos : 0 < β :=
    lt_of_lt_of_le
      (mul_pos (pow_pos (by linarith) m) (Nat.cast_pos.mpr (Nat.factorial_pos k))) hβ_ge
  let unflat (x : BitString (m * n)) : Fin m → BitString n := fun i j => x (finProdFinEquiv (i, j))
  let flat (X : Fin m → BitString n) : BitString (m * n) :=
    fun p => X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let eFlat : BitString (m * n) ≃ (Fin m → BitString n) :=
    { toFun := unflat
      invFun := flat
      left_inv := fun x => by
        funext p; simp only [unflat, flat, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun X => by
        funext i j; simp only [unflat, flat, Equiv.symm_apply_apply] }
  let Φ : BitString (m * n) → ℝ := fun x =>
    ((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (unflat x i)) *
      sherstovPoly k (fun i => α (unflat x i)) * ∏ i : Fin m, |φ (unflat x i)|
  have hcond_pk : ∀ z : BitString m,
      ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
        (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)) = β := by
    intro z
    let wZ : Fin m → BitString n → ℝ := fun i y => if sgnφ y = z i then 2 * |φ y| else 0
    have hwZ : ∀ i, ∑ y : BitString n, wZ i y = 1 := fun i => by
      simp only [wZ, ← Finset.sum_filter, ← Finset.mul_sum, hcond_mass (z i)]; norm_num
    have hmeanZ : ∀ i, ∑ y : BitString n, wZ i y * α y = 1 - 2 * η := fun i => by
      simp only [wZ, ite_mul, zero_mul, ← Finset.sum_filter, hcond_exp_α (z i)]
    have hexp := sherstovPoly_expect_prob (k := k) wZ hwZ (fun _ y => α y)
    simp_rw [hmeanZ] at hexp
    dsimp only [β]
    rw [← hexp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hX : (fun i => sgnφ (X i)) = z
    · have hall : ∀ i, sgnφ (X i) = z i := congr_fun hX
      simp only [↓reduceIte, wZ, hall]
    · simp only [hX, ↓reduceIte]
      have hex : ∃ i, sgnφ (X i) ≠ z i := by
        by_contra hall; push Not at hall; exact hX (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [wZ, hi₀]), zero_mul]
  have heq68 : ∀ z : BitString m,
      (1 - η) ^ m * (Nat.factorial k : ℝ) ≤
        ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z),
          (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)) := by
    intro z
    let cZ (b : Bool) : ℝ :=
      if b then (1 - 2 * η + ηm) / (1 - ηm) else (1 - 2 * η + ηp) / (1 - ηp)
    let mZ (b : Bool) : ℝ := if b then 1 - ηm else 1 - ηp
    have hmZ_pos : ∀ b, 0 < mZ b := fun b => by cases b <;> simp [mZ] <;> linarith
    have hα_const : ∀ X : Fin m → BitString n,
        (fun i => sgnφ (X i)) = z → (fun i => f (X i)) = z →
        (∀ i, φ (X i) ≠ 0) → (fun i => α (X i)) = fun i => cZ (z i) := by
      intro X hs hf hnz; funext i
      have hsi := congr_fun hs i; have hfi := congr_fun hf i
      cases hzi : z i
      · rw [hzi] at hsi hfi
        have hpos : 0 < φ (X i) := by
          simp only [sgnφ, decide_eq_false_iff_not, not_lt] at hsi
          exact lt_of_le_of_ne hsi (Ne.symm (hnz i))
        simp [α, cZ, hfi, hpos]
      · rw [hzi] at hsi hfi
        have hneg : φ (X i) < 0 := by simpa [sgnφ] using hsi
        simp [α, cZ, hfi, hneg]
    have hmass_z : ∀ i, ∑ y : BitString n with sgnφ y = z i ∧ f y = z i, 2 * |φ y| = mZ (z i) := by
      intro i; cases z i
      · simp only [mZ, Bool.false_eq_true, ↓reduceIte]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y => 0 < φ y)
          (fun y => f y = true) (fun y => 2 * |φ y|)
        have htot : ∑ y : BitString n with 0 < φ y, 2 * |φ y| = 1 := by
          rw [← Finset.mul_sum, hφ_pos_half]; norm_num
        rw [htot] at hpart
        have hA : ∑ y ∈ (Finset.univ.filter fun y => 0 < φ y).filter (fun y => f y = true),
            2 * |φ y| = ηp := by
          rw [← Finset.mul_sum]; simp only [ηp]; congr 1
          refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        have hB : ∑ y ∈ (Finset.univ.filter fun y => 0 < φ y).filter (fun y => ¬ f y = true),
            2 * |φ y| = ∑ y : BitString n with sgnφ y = false ∧ f y = false, 2 * |φ y| := by
          refine Finset.sum_subset ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨by simp [sgnφ]; linarith [hy.1], Bool.eq_false_iff.mpr hy.2⟩
          · intro y hy hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sgnφ, decide_eq_false_iff_not,
              not_lt] at hy hnot
            have : φ y = 0 := by
              by_contra hne
              exact hnot ⟨lt_of_le_of_ne hy.1 (Ne.symm hne), by simp [hy.2]⟩
            simp [this]
        linarith
      · simp only [mZ, ↓reduceIte]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y => φ y < 0)
          (fun y => f y = false) (fun y => 2 * |φ y|)
        have htot : ∑ y : BitString n with φ y < 0, 2 * |φ y| = 1 := by
          rw [← Finset.mul_sum, hφ_neg_half]; norm_num
        rw [htot] at hpart
        have hA : ∑ y ∈ (Finset.univ.filter fun y => φ y < 0).filter (fun y => f y = false),
            2 * |φ y| = ηm := by
          rw [← Finset.mul_sum]; simp only [ηm]; congr 1
          refine Finset.sum_congr (by ext y; simp) fun _ _ => rfl
        have hB : ∑ y ∈ (Finset.univ.filter fun y => φ y < 0).filter (fun y => ¬ f y = false),
            2 * |φ y| = ∑ y : BitString n with sgnφ y = true ∧ f y = true, 2 * |φ y| := by
          refine Finset.sum_congr (by ext y; simp [sgnφ]) fun _ _ => rfl
        linarith
    have hsum_eq : ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z),
          (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)) =
        (∏ i : Fin m, mZ (z i)) * sherstovPoly k (fun i => cZ (z i)) := by
      have hterm : ∀ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z),
          (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)) =
          (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => cZ (z i)) := by
        intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨hs, hf⟩
        by_cases hnz : ∀ i, φ (X i) ≠ 0
        · rw [hα_const X hs hf hnz]
        · push Not at hnz; obtain ⟨i₀, hi₀⟩ := hnz
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      rw [Finset.sum_filter]
      trans ∑ X : Fin m → BitString n,
          ∏ i : Fin m, (if sgnφ (X i) = z i ∧ f (X i) = z i then 2 * |φ (X i)| else 0)
      · refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hX : (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z
        · have hall : ∀ i, sgnφ (X i) = z i ∧ f (X i) = z i := fun i =>
            ⟨congr_fun hX.1 i, congr_fun hX.2 i⟩
          simp [hall]
        · simp only [hX, ↓reduceIte]
          have hex : ∃ i, ¬ (sgnφ (X i) = z i ∧ f (X i) = z i) := by
            by_contra hall; push Not at hall
            exact hX ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
          obtain ⟨i₀, hi₀⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
      · rw [← Fintype.prod_sum (fun (i : Fin m) (y : BitString n) =>
          if sgnφ y = z i ∧ f y = z i then 2 * |φ y| else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]; exact hmass_z i
    rw [hsum_eq]
    let wB : Fin m → Bool → ℝ := fun i b => if b then (1 - cZ (z i)) / 2 else (1 + cZ (z i)) / 2
    have hwB_prob : ∀ i, ∑ b : Bool, wB i b = 1 := fun i => by simp [wB]; ring
    have hcZ : ∀ b, -1 ≤ cZ b ∧ cZ b ≤ 1 := fun b => by
      cases b <;> simp only [cZ, Bool.false_eq_true, ↓reduceIte]
      · have hd : 0 < 1 - ηp := by linarith
        exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_one hd).mpr (by linarith)⟩
      · have hd : 0 < 1 - ηm := by linarith
        exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_one hd).mpr (by linarith)⟩
    have hwB_nn : ∀ i b, 0 ≤ wB i b := fun i b => by
      cases b <;> simp only [wB, Bool.false_eq_true, ↓reduceIte] <;>
        linarith [(hcZ (z i)).1, (hcZ (z i)).2]
    have hmeanB : ∀ i, ∑ b : Bool, wB i b * signVal b = cZ (z i) := fun i => by
      simp [wB, signVal]; ring
    have hexpB := sherstovPoly_expect_prob (k := k) wB hwB_prob (fun _ b => signVal b)
    simp_rw [hmeanB] at hexpB
    rw [← hexpB]
    have hprod_cancel : (∏ i : Fin m, mZ (z i)) * ((∏ i : Fin m, wB i false) *
        sherstovPoly k (fun i => signVal ((fun _ : Fin m => false) i))) =
        (1 - η) ^ m * (Nat.factorial k : ℝ) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      have hcoord : ∀ i : Fin m, mZ (z i) * wB i false = 1 - η := by
        intro i; cases hzi : z i <;> simp only [mZ, wB, cZ, hzi, Bool.false_eq_true, ↓reduceIte]
        · have hd : 1 - ηp ≠ 0 := by linarith
          field_simp [hd]; ring
        · have hd : 1 - ηm ≠ 0 := by linarith
          field_simp [hd]; ring
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin, signVal_false, hpk1]
    rw [← hprod_cancel]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (hmZ_pos (z i)).le)
    refine Finset.single_le_sum (f := fun y : BitString m =>
        (∏ i : Fin m, wB i (y i)) * sherstovPoly k (fun i => signVal (y i))) ?_ (Finset.mem_univ _)
    intro y _
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hwB_nn i (y i))
      ((sherstov_polynomial hk).1 _ fun i => by cases y i <;> simp [signVal])
  have hΦ_l1 : l1Norm Φ = 1 := by
    rw [l1Norm_eq_sum]
    simp only [Φ]
    refine (Fintype.sum_equiv eFlat _ (fun X => abs (((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (X i)) *
        sherstovPoly k (fun i => α (X i)) * ∏ i : Fin m, |φ (X i)|)) (fun _ => rfl)).trans ?_
    have hpt : ∀ X : Fin m → BitString n,
        abs (((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (X i)) *
          sherstovPoly k (fun i => α (X i)) * ∏ i : Fin m, |φ (X i)|) =
        (1 / β) * |ψ (fun i => sgnφ (X i))| *
          ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
      intro X
      have hpk_nn : 0 ≤ sherstovPoly k (fun i => α (X i)) :=
        (sherstov_polynomial hk).1 _ fun i => hα_range (X i)
      have hprod_nn : 0 ≤ ∏ i : Fin m, |φ (X i)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
      have h2m : (2 : ℝ) ^ m * ∏ i : Fin m, |φ (X i)| = ∏ i : Fin m, (2 * |φ (X i)|) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) hβ_pos),
        abs_of_nonneg hpk_nn, abs_of_nonneg hprod_nn, ← h2m]
      ring
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun X : Fin m → BitString n => fun i => sgnφ (X i))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hgrp : ∀ z : BitString m,
        ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
          (1 / β) * |ψ (fun i => sgnφ (X i))| *
            ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) = |ψ z| := by
      intro z
      rw [Finset.sum_congr rfl fun X hX => by rw [(Finset.mem_filter.mp hX).2],
        ← Finset.mul_sum, hcond_pk z]
      field_simp [hβ_pos.ne']
    rw [Finset.sum_congr rfl fun z _ => hgrp z]
    exact l1Norm_eq_sum ψ ▸ hψ_l1
  have hratio : 1 - (1 - η) ^ m * (Nat.factorial k : ℝ) / β ≤
      η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ) := by
    have hsh := (sherstov_polynomial (m := m) hk).2 η hη0.le hη1
    rw [hpk1] at hsh
    set R := η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ)
    have hR_nn : 0 ≤ R := by positivity
    have h1 : (Nat.factorial k : ℝ) * (1 - η) ^ m / β ≥ 1 / (1 + R) := by
      rw [ge_iff_le, div_le_div_iff₀ (by linarith) hβ_pos, one_mul]
      simpa [β, R, mul_comm] using hsh
    have h2 : 1 - 1 / (1 + R) ≤ R := by
      have hpos : 0 < 1 + R := by linarith
      nlinarith [div_mul_cancel₀ (1 : ℝ) hpos.ne']
    rw [mul_comm ((1 - η) ^ m)]
    linarith
  have hΦ_corr : 2 * ε < innerSum (signFun (blockComp (andFun m) f)) Φ := by
    have hdiff : innerSum (signFun (andFun m)) ψ -
        innerSum (signFun (blockComp (andFun m) f)) Φ ≤
        2 * (1 - (1 - η) ^ m * (Nat.factorial k : ℝ) / β) := by
      have hΦ_sum : innerSum (signFun (blockComp (andFun m) f)) Φ =
          (1 / β) * ∑ z : BitString m, ψ z *
            ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
              signFun (blockComp (andFun m) f) (flat X) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
        rw [innerSum_eq_sum]
        simp only [Φ]
        rw [Fintype.sum_equiv eFlat _ (fun X => signFun (blockComp (andFun m) f) (flat X) *
            (((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (X i)) *
              sherstovPoly k (fun i => α (X i)) * ∏ i : Fin m, |φ (X i)|))
          (fun x => by
            have hfx : flat (eFlat x) = x := eFlat.left_inv x
            rw [hfx]; rfl)]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (g := fun X : Fin m → BitString n => fun i => sgnφ (X i))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X hX => ?_
        have h2m : (2 : ℝ) ^ m * ∏ i : Fin m, |φ (X i)| = ∏ i : Fin m, (2 * |φ (X i)|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [(Finset.mem_filter.mp hX).2, ← h2m]; ring
      have hψ_sum : innerSum (signFun (andFun m)) ψ =
          (1 / β) * ∑ z : BitString m, ψ z *
            ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
              signFun (andFun m) z *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
        rw [innerSum_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, hcond_pk z]
        field_simp [hβ_pos.ne']
      rw [hψ_sum, hΦ_sum, ← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ z : BitString m,
          ψ z * (∑ X ∈ Finset.univ.filter
              (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
              signFun (andFun m) z *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)))) -
          ψ z * (∑ X ∈ Finset.univ.filter
              (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
              signFun (blockComp (andFun m) f) (flat X) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)))) ≤
          2 * |ψ z| * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) := by
        intro z
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hdiff_X : ∑ X ∈ Finset.univ.filter
              (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
            (signFun (andFun m) z *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) -
             signFun (blockComp (andFun m) f) (flat X) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)))) =
            ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
              (signFun (andFun m) z - signFun (blockComp (andFun m) f) (flat X)) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) :=
          Finset.sum_congr rfl fun _ _ => by ring
        have habs_le : |∑ X ∈ Finset.univ.filter
              (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
            (signFun (andFun m) z - signFun (blockComp (andFun m) f) (flat X)) *
              ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)))| ≤
            2 * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) := by
          have htri := Finset.abs_sum_le_sum_abs (fun X : Fin m → BitString n =>
            (signFun (andFun m) z - signFun (blockComp (andFun m) f) (flat X)) *
              ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))))
            (Finset.univ.filter fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z)
          have hbound_X : ∀ X : Fin m → BitString n,
              |(signFun (andFun m) z - signFun (blockComp (andFun m) f) (flat X)) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)))| ≤
              (if (fun i => f (X i)) = z then 0 else 2) *
                ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
            intro X
            have hnn : 0 ≤ (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i)) :=
              mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
                ((sherstov_polynomial hk).1 _ fun i => hα_range (X i))
            rw [abs_mul, abs_of_nonneg hnn]
            refine mul_le_mul_of_nonneg_right ?_ hnn
            by_cases hfX : (fun i => f (X i)) = z
            · have hcomp : blockComp (andFun m) f (flat X) = andFun m z := by
                rw [blockComp_apply]; congr 1; rw [← hfX]; funext i; congr 1; funext j
                simp only [flat, Equiv.symm_apply_apply]
              simp only [signFun_eq_signVal, hcomp, sub_self, abs_zero, hfX, ↓reduceIte, le_refl]
            · simp only [hfX, ↓reduceIte]
              have h1 : |signFun (andFun m) z| = 1 := abs_signVal _
              have h2 : |signFun (blockComp (andFun m) f) (flat X)| = 1 := abs_signVal _
              linarith [abs_sub (signFun (andFun m) z)
                (signFun (blockComp (andFun m) f) (flat X))]
          calc |∑ X ∈ Finset.univ.filter
                  (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z), _|
              ≤ ∑ X ∈ Finset.univ.filter
                  (fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z),
                  (if (fun i => f (X i)) = z then 0 else 2) *
                    ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) :=
                htri.trans (Finset.sum_le_sum fun X _ => hbound_X X)
            _ = 2 * (β - ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
                    (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z),
                  (∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
                rw [← hcond_pk z]
                have hA : ∑ X ∈ (Finset.univ.filter fun X : Fin m → BitString n =>
                      (fun i => sgnφ (X i)) = z).filter (fun X => (fun i => f (X i)) = z),
                    (if (fun i => f (X i)) = z then (0 : ℝ) else 2) *
                      ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) = 0 :=
                  Finset.sum_eq_zero fun X hX => by simp [(Finset.mem_filter.mp hX).2]
                have hB : ∑ X ∈ (Finset.univ.filter fun X : Fin m → BitString n =>
                      (fun i => sgnφ (X i)) = z).filter (fun X => ¬ (fun i => f (X i)) = z),
                    (if (fun i => f (X i)) = z then (0 : ℝ) else 2) *
                      ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) =
                    2 * ∑ X ∈ (Finset.univ.filter fun X : Fin m → BitString n =>
                      (fun i => sgnφ (X i)) = z).filter (fun X => ¬ (fun i => f (X i)) = z),
                      ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun X hX => by simp [(Finset.mem_filter.mp hX).2]
                conv_lhs =>
                  rw [← Finset.sum_filter_add_sum_filter_not _ (fun X => (fun i => f (X i)) = z)]
                conv_rhs =>
                  rw [← Finset.sum_filter_add_sum_filter_not
                    (Finset.univ.filter fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z)
                    (fun X => (fun i => f (X i)) = z)]
                rw [hA, zero_add, hB]
                have hfilt : (Finset.univ.filter fun X : Fin m → BitString n =>
                      (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z) =
                    (Finset.univ.filter fun X : Fin m → BitString n =>
                      (fun i => sgnφ (X i)) = z).filter (fun X => (fun i => f (X i)) = z) := by
                  ext X; simp
                rw [hfilt]; ring
            _ ≤ 2 * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) := by linarith [heq68 z]
        rw [hdiff_X]
        calc ψ z * _ ≤ |ψ z * _| := le_abs_self _
          _ = |ψ z| * |_| := abs_mul _ _
          _ ≤ |ψ z| * (2 * (β - (1 - η) ^ m * (Nat.factorial k : ℝ))) :=
              mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
          _ = 2 * |ψ z| * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) := by ring
      calc (1 / β) * ∑ z : BitString m, _
          ≤ (1 / β) * ∑ z : BitString m,
              2 * |ψ z| * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hterm z) (by positivity)
        _ = (1 / β) * (2 * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) * l1Norm ψ) := by
            congr 1; rw [l1Norm_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
        _ = 2 * (1 - (1 - η) ^ m * (Nat.factorial k : ℝ) / β) := by
            rw [hψ_l1, mul_one]; field_simp [hβ_pos.ne']
    linarith [hψ_corr, hdiff, hratio, heq1]
  have hΦ_phd : PureHighDegree Φ ((d + 1) * (d_ψ + 1 - k) - 1) := by
    rw [pureHighDegree_iff_fourierCoeff]
    intro S hS
    rw [fourierCoeff_eq_sum]
    suffices hnum : ∑ x : BitString (m * n), Φ x * chi ℝ S x = 0 by rw [hnum, zero_div]
    simp only [Φ]
    rw [Fintype.sum_equiv eFlat _ (fun X => (((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (X i)) *
        sherstovPoly k (fun i => α (X i)) * ∏ i : Fin m, |φ (X i)|) * chi ℝ S (flat X))
      (fun x => by
        have hfx : flat (eFlat x) = x := eFlat.left_inv x
        rw [hfx]; rfl)]
    have hψ_exp : ∀ z : BitString m,
        ψ z = ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin m) => d_ψ < U.card),
          fourierCoeff ψ U * chi ℝ U z := by
      intro z
      rw [← sum_fourierCoeff_mul_chi ψ z]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun U _ hnot => ?_).symm
      have hUle : U.card ≤ d_ψ :=
        not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have h0 : fourierCoeff ψ U = 0 := (pureHighDegree_iff_fourierCoeff ψ d_ψ).mp hψ_phd U hUle
      simp [h0]
    have hchi_S : ∀ X : Fin m → BitString n,
        chi ℝ S (flat X) = ∏ i : Fin m, chi ℝ (Finset.univ.filter fun j : Fin n =>
          finProdFinEquiv (i, j) ∈ S) (X i) := by
      intro X
      simp only [chi_eq_prod_signVal]
      rw [← Finset.univ_inter S, ← Finset.prod_ite_mem]
      rw [Fintype.prod_equiv finProdFinEquiv.symm _ (fun p =>
          if finProdFinEquiv (p.1, p.2) ∈ S then signVal (X p.1 p.2) else 1)
        (fun p => by dsimp only [flat]; rw [Prod.mk.eta, Equiv.apply_symm_apply])]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Finset.univ_inter, ← Finset.prod_filter]
    let Si (i : Fin m) : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n => finProdFinEquiv (i, j) ∈ S
    have hcard_Si : ∑ i : Fin m, (Si i).card = S.card := by
      have h1 : ∀ i : Fin m, (Si i).card =
          ∑ j : Fin n, if finProdFinEquiv (i, j) ∈ S then 1 else 0 :=
        fun i => by simp only [Si, Finset.card_filter]
      simp_rw [h1, ← Fintype.sum_prod_type', Fintype.sum_equiv finProdFinEquiv _
        (fun p => if p ∈ S then (1 : ℕ) else 0) (fun _ => rfl)]
      simp
    have hexpand : ∀ X : Fin m → BitString n,
        (((2 : ℝ) ^ m / β) * ψ (fun i => sgnφ (X i)) *
          sherstovPoly k (fun i => α (X i)) * ∏ i : Fin m, |φ (X i)|) * chi ℝ S (flat X) =
        ((2 : ℝ) ^ m / β * (Nat.factorial k : ℝ)) *
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin m) => d_ψ < U.card),
            ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset (Fin m) => T.card ≤ k),
              (fourierCoeff ψ U * (-1 : ℝ) ^ (k - T.card)) *
                ∏ i : Fin m, ((if i ∈ U then signVal (sgnφ (X i)) else 1) *
                  (if i ∈ T then (1 - α (X i)) / 2 else 1) * |φ (X i)| * chi ℝ (Si i) (X i)) := by
      intro X
      rw [hψ_exp, hchi_S, sherstovPoly_eq_sum]
      simp only [Finset.mul_sum, Finset.sum_mul, chi_eq_prod_signVal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      refine Finset.sum_congr rfl fun T _ => ?_
      have hprod : ∏ i : Fin m, ((if i ∈ U then signVal (sgnφ (X i)) else 1) *
            (if i ∈ T then (1 - α (X i)) / 2 else 1) * |φ (X i)| *
              ∏ j ∈ Si i, signVal (X i j)) =
          (∏ i ∈ U, signVal (sgnφ (X i))) * (∏ i ∈ T, ((1 - α (X i)) / 2)) *
            (∏ i : Fin m, |φ (X i)|) * (∏ i : Fin m, ∏ j ∈ Si i, signVal (X i j)) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
      rw [hprod]; dsimp only [Si]; ring
    simp_rw [hexpand, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero_U : ∀ U ∈ Finset.univ.filter (fun U : Finset (Fin m) => d_ψ < U.card),
        ∑ X : Fin m → BitString n,
          ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset (Fin m) => T.card ≤ k),
            (fourierCoeff ψ U * (-1 : ℝ) ^ (k - T.card)) *
              ∏ i : Fin m, ((if i ∈ U then signVal (sgnφ (X i)) else 1) *
                (if i ∈ T then (1 - α (X i)) / 2 else 1) * |φ (X i)| * chi ℝ (Si i) (X i)) = 0 := by
      intro U hU
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Fin m) (y : BitString n) =>
        (if i ∈ U then signVal (sgnφ y) else 1) *
        (if i ∈ T then (1 - α y) / 2 else 1) * |φ y| * chi ℝ (Si i) y)]
      have hUgt : d_ψ < U.card := (Finset.mem_filter.mp hU).2
      have hTle : T.card ≤ k := (Finset.mem_filter.mp hT).2
      have hdiff_ge : d_ψ + 1 - k ≤ (U \ T).card := by
        have h1 := Finset.card_sdiff_add_card_inter U T
        have h2 : (U ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hex_small : ∃ i ∈ U \ T, (Si i).card ≤ d := by
        by_contra hall; push Not at hall
        have hge : (d + 1) * (U \ T).card ≤ ∑ i ∈ U \ T, (Si i).card := by
          calc (d + 1) * (U \ T).card = ∑ _i ∈ U \ T, (d + 1) := by simp [mul_comm]
            _ ≤ ∑ i ∈ U \ T, (Si i).card := Finset.sum_le_sum fun i hi => hall i hi
        have hle_S : ∑ i ∈ U \ T, (Si i).card ≤ S.card := by
          rw [← hcard_Si]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have h1 : (d + 1) * (d_ψ + 1 - k) ≤ (d + 1) * (U \ T).card :=
          Nat.mul_le_mul_left _ hdiff_ge
        have hpos : 1 ≤ (d + 1) * (d_ψ + 1 - k) := Nat.mul_pos (Nat.succ_pos d) (by omega)
        omega
      obtain ⟨i₀, hi₀, hSid⟩ := hex_small
      rcases Finset.mem_sdiff.mp hi₀ with ⟨hiU, hiT⟩
      have hfac0 : ∑ y : BitString n,
          (if i₀ ∈ U then signVal (sgnφ y) else 1) *
          (if i₀ ∈ T then (1 - α y) / 2 else 1) * |φ y| * chi ℝ (Si i₀) y = 0 := by
        simp only [hiU, hiT, ↓reduceIte, mul_one]
        have hsign_abs : ∀ y : BitString n, signVal (sgnφ y) * |φ y| = φ y := by
          intro y; simp only [sgnφ]
          by_cases h : φ y < 0
          · simp [h, abs_of_neg h]
          · simp [h, abs_of_nonneg (not_lt.mp h)]
        simp_rw [hsign_abs]
        exact innerSum_eq_sum φ (chi ℝ (Si i₀)) ▸
          pureHighDegree_innerSum_eq_zero hφ_phd (lowDegree_mono hSid (chi_mem_lowDegree _))
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0, mul_zero]
    rw [Finset.sum_eq_zero hzero_U, mul_zero]
  have hΦ_os : ∑ x : BitString (m * n) with blockComp (andFun m) f x = true ∧ 0 < Φ x, Φ x ≤
      ε / M := by
    have hsum_le : ∑ x : BitString (m * n) with blockComp (andFun m) f x = true ∧ 0 < Φ x, Φ x ≤
        (1 / β) * ∑ z : BitString m with 0 < ψ z, ψ z *
          ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
              (fun i => sgnφ (X i)) = z ∧ blockComp (andFun m) f (flat X) = true),
            ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
      rw [Finset.sum_filter]
      rw [Fintype.sum_equiv eFlat _ (fun X =>
        if blockComp (andFun m) f (flat X) = true ∧ 0 < Φ (flat X) then Φ (flat X) else 0)
        (fun x => by
          have hfx : flat (eFlat x) = x := eFlat.left_inv x
          rw [hfx])]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (g := fun X : Fin m → BitString n => fun i => sgnφ (X i))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hψz : 0 < ψ z
      · simp only [hψz, ↓reduceIte, Finset.mul_sum]
        rw [show (Finset.univ.filter fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ blockComp (andFun m) f (flat X) = true) =
          (Finset.univ.filter fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z).filter (fun X => blockComp (andFun m) f (flat X) = true) by
          ext X; simp]
        conv_lhs => rw [← Finset.sum_filter, Finset.sum_filter]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X hX => ?_
        have hXz : (fun i => sgnφ (X i)) = z := (Finset.mem_filter.mp hX).2
        have hpk_nn : 0 ≤ sherstovPoly k (fun i => α (X i)) :=
          (sherstov_polynomial hk).1 _ fun i => hα_range (X i)
        have h2m : (2 : ℝ) ^ m * ∏ i : Fin m, |φ (X i)| = ∏ i : Fin m, (2 * |φ (X i)|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hΦeq : Φ (flat X) = (1 / β) * ψ z *
            ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) := by
          simp only [Φ, show unflat (flat X) = X from eFlat.right_inv X, hXz, ← h2m]; ring
        by_cases hF : blockComp (andFun m) f (flat X) = true
        · simp only [hF, true_and, ↓reduceIte]
          split_ifs
          · rw [hΦeq]; ring_nf; exact le_rfl
          · exact mul_nonneg (by positivity) (mul_nonneg hψz.le
              (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
                hpk_nn))
        · simp [hF]
      · simp only [hψz, ↓reduceIte, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun X hX => ?_)
        have hXz : (fun i => sgnφ (X i)) = z := (Finset.mem_filter.mp hX).2
        have hΦle : Φ (flat X) ≤ 0 := by
          simp only [Φ, show unflat (flat X) = X from eFlat.right_inv X, hXz]
          have h1 : (2 : ℝ) ^ m / β * ψ z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hψz)
          have h2 : 0 ≤ sherstovPoly k (fun i => α (X i)) :=
            (sherstov_polynomial hk).1 _ fun i => hα_range (X i)
          have h3 : 0 ≤ ∏ i : Fin m, |φ (X i)| := Finset.prod_nonneg fun _ _ => abs_nonneg _
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3
        simp [show ¬ (0 < Φ (flat X)) by linarith]
    have hinner_le : ∀ z : BitString m, 0 < ψ z →
        ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ blockComp (andFun m) f (flat X) = true),
          ((∏ i : Fin m, (2 * |φ (X i)|)) * sherstovPoly k (fun i => α (X i))) ≤
        β - (1 - η) ^ m * (Nat.factorial k : ℝ) := by
      intro z hψz
      have hand_false : andFun m z = false := by
        by_contra h
        have htrue : andFun m z = true := Bool.eq_true_of_not_eq_false h
        linarith [hψ_os z htrue]
      have hsub : (Finset.univ.filter fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ blockComp (andFun m) f (flat X) = true) ⊆
          (Finset.univ.filter fun X : Fin m → BitString n =>
            (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) ≠ z) := by
        intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨hs, hF⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, fun hfz => ?_⟩
        have : blockComp (andFun m) f (flat X) = andFun m z := by
          rw [blockComp_apply]; congr 1; rw [← hfz]; funext i; congr 1; funext j
          simp only [flat, Equiv.symm_apply_apply]
        rw [this, hand_false] at hF; exact Bool.false_ne_true hF
      calc ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
              (fun i => sgnφ (X i)) = z ∧ blockComp (andFun m) f (flat X) = true), _
          ≤ ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
              (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) ≠ z), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun X _ _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (abs_nonneg _))
                ((sherstov_polynomial hk).1 _ fun i => hα_range (X i))
        _ = β - ∑ X ∈ Finset.univ.filter (fun X : Fin m → BitString n =>
              (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z), _ := by
            rw [← hcond_pk z, ← Finset.sum_filter_add_sum_filter_not
              (Finset.univ.filter fun X : Fin m → BitString n => (fun i => sgnφ (X i)) = z)
              (fun X => (fun i => f (X i)) = z)]
            have h1 : (Finset.univ.filter fun X : Fin m → BitString n =>
                  (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) ≠ z) =
                (Finset.univ.filter fun X : Fin m → BitString n =>
                  (fun i => sgnφ (X i)) = z).filter (fun X => ¬ (fun i => f (X i)) = z) := by
              ext X; simp
            have h2 : (Finset.univ.filter fun X : Fin m → BitString n =>
                  (fun i => sgnφ (X i)) = z ∧ (fun i => f (X i)) = z) =
                (Finset.univ.filter fun X : Fin m → BitString n =>
                  (fun i => sgnφ (X i)) = z).filter (fun X => (fun i => f (X i)) = z) := by
              ext X; simp
            rw [h1, h2]; ring
        _ ≤ β - (1 - η) ^ m * (Nat.factorial k : ℝ) := by linarith [heq68 z]
    calc ∑ x : BitString (m * n) with blockComp (andFun m) f x = true ∧ 0 < Φ x, Φ x
        ≤ (1 / β) * ∑ z : BitString m with 0 < ψ z,
            ψ z * (β - (1 - η) ^ m * (Nat.factorial k : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (hinner_le z (Finset.mem_filter.mp hz).2)
              (le_of_lt (Finset.mem_filter.mp hz).2)) (by positivity))
      _ = (1 / β) * ((∑ z : BitString m with 0 < ψ z, ψ z) *
            (β - (1 - η) ^ m * (Nat.factorial k : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = (1 / 2) * (1 - (1 - η) ^ m * (Nat.factorial k : ℝ) / β) := by
          rw [hψ_pos_half]; field_simp [hβ_pos.ne']
      _ ≤ (1 / 2) * (η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = η ^ (k + 1) / (2 * (1 - η) ^ m) * (Nat.choose m (k + 1) : ℝ) := by ring
      _ ≤ ε / M := heq2
  exact ⟨Φ, hΦ_l1, ⟨hΦ_corr, hΦ_l1.le, hΦ_phd, hΦ_os⟩⟩

/-- **Theorem 3.4** (`t:sbqp-lb`, `sbqp-lower-bound.tex:92-101`): under the premises of
`sbqp_lb_dual`, every `(M, ε)`-SBQP approximation to `AND_m ∘ f^m` has degree strictly greater
than `(d + 1) * (d_ψ + 1 - k) - 1`. -/
theorem sbqp_lb {m n d d_ψ k : ℕ} (hk : Even k) (hdk : k ≤ d_ψ)
    {f : BooleanFunction n} {η γ ε M : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hε : 0 < ε) (hM : 0 < M)
    (heq1 : ε ≤ γ / 2 - η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ))
    (heq2 : η ^ (k + 1) / (2 * (1 - η) ^ m) * (Nat.choose m (k + 1) : ℝ) ≤ ε / M)
    (hf : d < signApproxDegree (1 - η) f)
    (hAnd : d_ψ < oneSidedApproxDegree γ (andFun m)) :
    ¬ HasSBQPApproxDeg ((d + 1) * (d_ψ + 1 - k) - 1) M ε (blockComp (andFun m) f) := by
  obtain ⟨Φ, _, hdual⟩ := sbqp_lb_dual hk hdk hη0 hη1 hε heq1 heq2 hf hAnd
  exact sbqp_dual hM hε.le hdual

end Papers.arxiv_2607_08888
