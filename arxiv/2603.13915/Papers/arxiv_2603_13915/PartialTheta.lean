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

public import Papers.arxiv_2603_13915.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Andrews' Partial Theta Identity (`\label{APT}`)

Proves Theorem `\label{APT}` (Andrews 1981, Theorem 1) under standard Lean axioms via an exact
telescoping difference equation in $a \mapsto a / q$ iterated along $a_M = a q^{-M}$.

## Main declarations

- `qPochhammer_norm_le`, `qPochhammer_norm_ge_half`, `qPochhammer_norm_ge_of_ne`: uniform upper
  and lower norm bounds on finite $q$-Pochhammer products on `‖q‖ < 1`.
- `andrews_partial_theta`: Theorem `\label{APT}` (`MexNew6.tex`, lines 501–506).

## Source correspondence

Corresponds to Theorem `\label{APT}` in Section 2 (`\label{sec1}`, lines 501–506) of
`MexNew6.tex` (`arXiv:2603.13915v1`).
-/

public section

open Filter Finset Complex
open scoped Topology

namespace Papers.arxiv_2603_13915

/-! ### 1. Uniform Norm Bounds on $q$-Pochhammer Products -/

/-- Upper norm bound `‖(a; q)_n‖ ≤ exp(‖a‖ / (1 - ‖q‖))` uniform in `n : ℕ` on `‖q‖ < 1`. -/
theorem qPochhammer_norm_le {a q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammer a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  have hstep : ∀ k ∈ Finset.range n, ‖1 - a * q ^ k‖ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := fun k _ ↦ by
    calc ‖1 - a * q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ k‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖q‖ ^ k := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := by linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)]
  calc (∏ k ∈ Finset.range n, ‖1 - a * q ^ k‖)
      ≤ ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
        gcongr with k hk; exact hstep k hk
    _ = Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
        apply Real.exp_le_exp.mpr
        have hsum : Summable fun k : ℕ ↦ ‖a‖ * ‖q‖ ^ k :=
          (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
        calc (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k)
            ≤ ∑' k : ℕ, ‖a‖ * ‖q‖ ^ k := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
          _ = ‖a‖ / (1 - ‖q‖) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]

/-- Positivity of `(1/2; ‖q‖)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_half_pos {q : ℂ} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ := by
  have hq' : ‖‖q‖‖ < 1 := by simpa using hq
  have hne : TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq' (by norm_num)
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq' (1 / 2 : ℝ)) fun n ↦
      (TauCeti.qPochhammer_pos (by norm_num) (norm_nonneg q) hq.le n).le
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma qPochhammerInf_half_le_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ ≤ TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ n := by
  have hq' : ‖‖q‖‖ < 1 := by simpa using hq
  have hanti : Antitone (TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hpos : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ m :=
      (TauCeti.qPochhammer_pos (by norm_num) (norm_nonneg q) hq.le m).le
    have hle1 : 1 - (1 / 2 : ℝ) * ‖q‖ ^ m ≤ 1 := by
      have : 0 ≤ (1 / 2 : ℝ) * ‖q‖ ^ m := by positivity
      linarith
    nlinarith
  exact le_of_tendsto (TauCeti.tendsto_qPochhammer hq' (1 / 2 : ℝ))
    (eventually_atTop.mpr ⟨n, fun m hm ↦ hanti hm⟩)

/-- Uniform lower norm bound `0 < (1/2; ‖q‖)_∞ ≤ ‖(a; q)_n‖` whenever `‖a‖ ≤ 1/2` and `‖q‖ < 1`. -/
theorem qPochhammer_norm_ge_half {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ 1 / 2) (n : ℕ) :
    TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  refine (qPochhammerInf_half_le_qPochhammer hq n).trans ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  have hnonneg : ∀ k ∈ Finset.range n, (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) * ‖q‖ ^ k := fun k _ ↦ by
    have := pow_le_one₀ (norm_nonneg q) hq.le (n := k)
    linarith
  refine Finset.prod_le_prod₀ hnonneg fun k _ ↦ ?_
  have htri := norm_sub_norm_le (1 : ℂ) (a * q ^ k)
  rw [norm_one, norm_mul, norm_pow] at htri
  have hmul : ‖a‖ * ‖q‖ ^ k ≤ (1 / 2 : ℝ) * ‖q‖ ^ k := by gcongr
  linarith

/-- Uniform positive lower norm bound on `‖(a; q)_n‖` whenever `∀ k, a * q ^ k ≠ 1`. -/
theorem qPochhammer_norm_ge_of_ne {a q : ℂ} (hq : ‖q‖ < 1)
    (ha : ∀ k : ℕ, a * q ^ k ≠ 1) :
    ∃ c > 0, ∀ n : ℕ, c ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hL : 0 < ‖TauCeti.qPochhammerInf a q‖ :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero hq ha)
  have htend : Tendsto (fun n ↦ ‖TauCeti.qPochhammer a q n‖) atTop
      (𝓝 ‖TauCeti.qPochhammerInf a q‖) :=
    (TauCeti.tendsto_qPochhammer hq a).norm
  have hev : ∀ᶠ n in atTop, ‖TauCeti.qPochhammerInf a q‖ / 2 ≤ ‖TauCeti.qPochhammer a q n‖ :=
    htend.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let f : ℕ → ℝ := fun n ↦ if n < N then ‖TauCeti.qPochhammer a q n‖ else
    ‖TauCeti.qPochhammerInf a q‖ / 2
  have hS : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.range (N + 1)) f hS
  refine ⟨f m, ?_, ?_⟩
  · dsimp only [f]
    split_ifs
    · exact norm_pos_iff.mpr (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ ha k)
    · linarith
  · intro n
    by_cases hn : n < N
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      simpa [f, hn] using hm n hmem
    · have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have h1 : f m ≤ ‖TauCeti.qPochhammerInf a q‖ / 2 := by simpa [f] using hm N hmem
      exact h1.trans (hN n (by omega))

private lemma qPochhammer_shift_uniform_lower {a q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : a ≠ 0)
    (ha_ne : ∀ k : ℤ, -a * q ^ k ≠ 1) :
    ∃ c > 0, ∀ M n : ℕ, c ≤ ‖TauCeti.qPochhammer (-a * q ^ (1 - (M : ℤ))) q n‖ := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hpow0 : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp
    (hpow0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ‖a‖) by positivity)))
  obtain ⟨K2_0, hK2_0⟩ := eventually_atTop.mp
    (hpow0.eventually (gt_mem_nhds (show (0 : ℝ) < ‖a‖ / 2 by positivity)))
  let K2 : ℕ := K2_0 + 1
  have hK2 : ∀ b ≥ K2, ‖q‖ ^ b < ‖a‖ / 2 := fun b hb ↦ hK2_0 b (by simp only [K2] at hb; omega)
  have hK1K2 : -(K2 : ℤ) < (K1 : ℤ) := by simp only [K2]; omega
  let S : Finset ℤ := Finset.Ioo (-(K2 : ℤ)) (K1 : ℤ)
  let c1 : ℝ := ∏ k ∈ S, min 1 ‖1 + a * q ^ k‖
  let c2 : ℝ := TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖
  have hc1 : 0 < c1 := by
    refine Finset.prod_pos fun k _ ↦ lt_min zero_lt_one ?_
    rw [norm_pos_iff]
    intro h0
    exact ha_ne k (by linear_combination -h0)
  have hc2 : 0 < c2 := qPochhammerInf_half_pos hq
  refine ⟨c1 * c2, mul_pos hc1 hc2, fun M n ↦ ?_⟩
  rw [TauCeti.qPochhammer_def, norm_prod]
  let idx : ℕ → ℤ := fun j ↦ (j : ℤ) + 1 - (M : ℤ)
  have hfac : ∀ j : ℕ, ‖1 - (-a * q ^ (1 - (M : ℤ))) * q ^ j‖ = ‖1 + a * q ^ (idx j)‖ := by
    intro j
    have heq : 1 - (-a * q ^ (1 - (M : ℤ))) * q ^ j = 1 + a * q ^ (idx j) := by
      have : q ^ (1 - (M : ℤ)) * q ^ j = q ^ (idx j) := by
        rw [← zpow_natCast q j, ← zpow_add₀ hq0]
        congr 1; simp [idx]; ring
      linear_combination a * this
    rw [heq]
  simp_rw [hfac]
  have hsplit : (∏ j ∈ Finset.range n, ‖1 + a * q ^ (idx j)‖) =
      (∏ j ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)), ‖1 + a * q ^ (idx j)‖) *
      (∏ j ∈ (Finset.range n).filter (fun j ↦ -(K2 : ℤ) < idx j ∧ idx j < (K1 : ℤ)),
        ‖1 + a * q ^ (idx j)‖) *
      (∏ j ∈ (Finset.range n).filter (fun j ↦ (K1 : ℤ) ≤ idx j), ‖1 + a * q ^ (idx j)‖) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n) (fun j ↦ (K1 : ℤ) ≤ idx j)]
    rw [mul_comm]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not
      ((Finset.range n).filter fun j ↦ ¬((K1 : ℤ) ≤ idx j)) (fun j ↦ idx j ≤ -(K2 : ℤ))]
    congr 1
    · congr 1; ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, _⟩, h2⟩; exact ⟨hj, h2⟩
      · rintro ⟨hj, h2⟩; exact ⟨⟨hj, by omega⟩, h2⟩
    · congr 1; ext j; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hj, h1⟩, h2⟩; exact ⟨hj, by omega, by omega⟩
      · rintro ⟨hj, h2, h3⟩; exact ⟨⟨hj, by omega⟩, by omega⟩
  rw [hsplit]
  have hP1 : 1 ≤ ∏ j ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)),
      ‖1 + a * q ^ (idx j)‖ := by
    have hle_elem : ∀ j ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)),
        (1 : ℝ) ≤ ‖1 + a * q ^ (idx j)‖ := by
      intro j hj
      have hle : idx j ≤ -(K2 : ℤ) := (Finset.mem_filter.mp hj).2
      have hnorm_a : 2 ≤ ‖a * q ^ (idx j)‖ := by
        rw [norm_mul, norm_zpow]
        let kNat : ℕ := (-idx j).toNat
        have hk : K2 ≤ kNat := by simp only [kNat]; omega
        have hpow_le : ‖q‖ ^ kNat ≤ ‖q‖ ^ K2 :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le hk
        have hzpow : ‖q‖ ^ (idx j) = (‖q‖ ^ kNat)⁻¹ := by
          have h1 : idx j = -(kNat : ℤ) := by simp only [kNat]; omega
          rw [h1, zpow_neg, zpow_natCast]
        rw [hzpow]
        have hqK2 : ‖q‖ ^ K2 < ‖a‖ / 2 := hK2 K2 le_rfl
        have hpos_pow : 0 < ‖q‖ ^ kNat := pow_pos hqn _
        have hlt : ‖q‖ ^ kNat < ‖a‖ / 2 := hpow_le.trans_lt hqK2
        have : 2 * ‖q‖ ^ kNat ≤ ‖a‖ := by linarith
        exact (le_mul_inv_iff₀ hpos_pow).mpr this
      have htri := norm_sub_norm_le (a * q ^ (idx j)) (-1 : ℂ)
      rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at htri
      linarith
    calc (1 : ℝ) = ∏ _ ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)), (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)), ‖1 + a * q ^ (idx j)‖ := by
          gcongr with j hj; exact hle_elem j hj
  have hP2 : c1 ≤ ∏ j ∈ (Finset.range n).filter (fun j ↦ -(K2 : ℤ) < idx j ∧ idx j < (K1 : ℤ)),
      ‖1 + a * q ^ (idx j)‖ := by
    let T := (Finset.range n).filter (fun j ↦ -(K2 : ℤ) < idx j ∧ idx j < (K1 : ℤ))
    have hinj : Set.InjOn idx (T : Set ℕ) := fun x _ y _ hxy ↦ by simp [idx] at hxy; omega
    have hsub : T.image idx ⊆ S := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hj).2
    have hrest_le : (∏ k ∈ S \ T.image idx, min 1 ‖1 + a * q ^ k‖) ≤ 1 := by
      calc (∏ k ∈ S \ T.image idx, min 1 ‖1 + a * q ^ k‖)
          ≤ ∏ _ ∈ S \ T.image idx, (1 : ℝ) :=
            Finset.prod_le_prod₀
              (fun _ _ ↦ le_min zero_le_one (norm_nonneg _)) (fun _ _ ↦ min_le_left _ _)
        _ = 1 := by simp
    calc c1 = (∏ k ∈ T.image idx, min 1 ‖1 + a * q ^ k‖) *
          (∏ k ∈ S \ T.image idx, min 1 ‖1 + a * q ^ k‖) :=
          (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
      _ ≤ (∏ k ∈ T.image idx, min 1 ‖1 + a * q ^ k‖) * 1 :=
          mul_le_mul_of_nonneg_left hrest_le
            (Finset.prod_nonneg fun _ _ ↦ le_min zero_le_one (norm_nonneg _))
      _ = ∏ j ∈ T, min 1 ‖1 + a * q ^ (idx j)‖ := by rw [mul_one, Finset.prod_image hinj]
      _ ≤ ∏ j ∈ T, ‖1 + a * q ^ (idx j)‖ :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ le_min zero_le_one (norm_nonneg _)) (fun _ _ ↦ min_le_right _ _)
  have hP3 : c2 ≤ ∏ j ∈ (Finset.range n).filter (fun j ↦ (K1 : ℤ) ≤ idx j),
      ‖1 + a * q ^ (idx j)‖ := by
    let U := (Finset.range n).filter (fun j ↦ (K1 : ℤ) ≤ idx j)
    let shift : ℕ → ℕ := fun j ↦ (idx j - (K1 : ℤ)).toNat
    have hinj : Set.InjOn shift (U : Set ℕ) := by
      intro x hx y hy hxy
      have hx' : (K1 : ℤ) ≤ idx x := (Finset.mem_filter.mp hx).2
      have hy' : (K1 : ℤ) ≤ idx y := (Finset.mem_filter.mp hy).2
      have hcast : ((shift x : ℕ) : ℤ) = ((shift y : ℕ) : ℤ) := congrArg Nat.cast hxy
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hx'),
        Int.toNat_of_nonneg (sub_nonneg.mpr hy')] at hcast
      simp [idx] at hcast; omega
    have hsub : U.image shift ⊆ Finset.range (n + 1) := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hj1 : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hj2 : (K1 : ℤ) ≤ idx j := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]
      simp only [shift, idx] at *; omega
    have hqK1 : ‖a‖ * ‖q‖ ^ K1 ≤ 1 / 2 := by
      have hlt : ‖q‖ ^ K1 < 1 / (2 * ‖a‖) := hK1 K1 le_rfl
      have : ‖q‖ ^ K1 * (2 * ‖a‖) < 1 := (lt_div_iff₀ (by positivity)).mp hlt
      linarith
    have hfac_nonneg : ∀ s : ℕ, (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) * ‖q‖ ^ s := fun s ↦ by
      have := pow_le_one₀ (norm_nonneg q) hq.le (n := s)
      linarith
    have hrest_le :
        (∏ s ∈ Finset.range (n + 1) \ U.image shift, (1 - (1 / 2 : ℝ) * ‖q‖ ^ s)) ≤ 1 := by
      calc (∏ s ∈ Finset.range (n + 1) \ U.image shift, (1 - (1 / 2 : ℝ) * ‖q‖ ^ s))
          ≤ ∏ _ ∈ Finset.range (n + 1) \ U.image shift, (1 : ℝ) :=
            Finset.prod_le_prod₀
              (fun s _ ↦ hfac_nonneg s) fun s _ ↦ by
              have : 0 ≤ (1 / 2 : ℝ) * ‖q‖ ^ s := by positivity
              linarith
        _ = 1 := by simp
    calc c2 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ (n + 1) :=
          qPochhammerInf_half_le_qPochhammer hq (n + 1)
      _ = (∏ s ∈ U.image shift, (1 - (1 / 2 : ℝ) * ‖q‖ ^ s)) *
          (∏ s ∈ Finset.range (n + 1) \ U.image shift, (1 - (1 / 2 : ℝ) * ‖q‖ ^ s)) := by
          rw [TauCeti.qPochhammer_def, mul_comm, Finset.prod_sdiff hsub]
      _ ≤ (∏ s ∈ U.image shift, (1 - (1 / 2 : ℝ) * ‖q‖ ^ s)) * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (Finset.prod_nonneg fun s _ ↦ hfac_nonneg s)
      _ = ∏ j ∈ U, (1 - (1 / 2 : ℝ) * ‖q‖ ^ (shift j)) := by
          rw [mul_one, Finset.prod_image hinj]
      _ ≤ ∏ j ∈ U, ‖1 + a * q ^ (idx j)‖ :=
          Finset.prod_le_prod₀ (fun j _ ↦ hfac_nonneg (shift j)) fun j hj ↦ by
            have hge : (K1 : ℤ) ≤ idx j := (Finset.mem_filter.mp hj).2
            have hidx : idx j = ((K1 + shift j : ℕ) : ℤ) := by simp only [shift]; omega
            rw [hidx, zpow_natCast]
            have htri := norm_sub_norm_le (1 : ℂ) (-(a * q ^ (K1 + shift j)))
            rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, norm_pow, pow_add] at htri
            have hbound : ‖a‖ * (‖q‖ ^ K1 * ‖q‖ ^ shift j) ≤ (1 / 2 : ℝ) * ‖q‖ ^ shift j := by
              calc ‖a‖ * (‖q‖ ^ K1 * ‖q‖ ^ shift j)
                  = (‖a‖ * ‖q‖ ^ K1) * ‖q‖ ^ shift j := by ring
                _ ≤ (1 / 2 : ℝ) * ‖q‖ ^ shift j := by gcongr
            linarith
  calc c1 * c2 = 1 * c1 * c2 := by ring
    _ ≤ (∏ j ∈ (Finset.range n).filter (fun j ↦ idx j ≤ -(K2 : ℤ)), ‖1 + a * q ^ (idx j)‖) *
        (∏ j ∈ (Finset.range n).filter (fun j ↦ -(K2 : ℤ) < idx j ∧ idx j < (K1 : ℤ)),
          ‖1 + a * q ^ (idx j)‖) *
        (∏ j ∈ (Finset.range n).filter (fun j ↦ (K1 : ℤ) ≤ idx j), ‖1 + a * q ^ (idx j)‖) := by
        gcongr

/-! ### 2. Telescoping Proof of Theorem `\label{APT}` (Andrews 1981, Theorem 1) -/

private noncomputable def aptLHS (A B a b q : ℂ) : ℂ :=
  ∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
    (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n

private noncomputable def aptT1 (A B a b q : ℂ) : ℂ :=
  -(a⁻¹ * TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q /
    (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
    ∑' m : ℕ, TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
      (A * b * q / a) ^ m

private noncomputable def aptT2 (A B a b q : ℂ) : ℂ :=
  (1 + b) * ∑' m : ℕ,
    TauCeti.qPochhammer (-a⁻¹) q (m + 1) * TauCeti.qPochhammer (-(A * B * q / a)) q m /
      (TauCeti.qPochhammer (-B / a) q (m + 1) *
        TauCeti.qPochhammer (A * b * q / a) q (m + 1)) * (-b) ^ m

private noncomputable def aptC0 (A B a b q : ℂ) : ℂ :=
  (1 + b) * (1 + a⁻¹) / ((1 + B / a) * (1 - A * b * q / a))

private noncomputable def aptC1 (A B a b q : ℂ) : ℂ :=
  (-b) * (1 + a⁻¹) * (1 + A * B * q / a) / ((1 + B / a) * (1 - A * b * q / a))

private lemma apt_summable_all {A B a b q : ℂ}
    (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hAbqa : ‖A * b * q / a‖ < 1)
    (ha_ne : ∀ k : ℕ, -a * q ^ (k + 1) ≠ 1) (hb_ne : ∀ k : ℕ, -b * q ^ (k + 1) ≠ 1)
    (hBa_ne : ∀ k : ℕ, -(B / a) * q ^ k ≠ 1)
    (hAbqa_ne : ∀ k : ℕ, (A * b * q / a) * q ^ k ≠ 1) :
    (Summable fun n : ℕ ↦ TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
      (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) ∧
    (Summable fun m : ℕ ↦ TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
      (A * b * q / a) ^ m) ∧
    (Summable fun m : ℕ ↦
      TauCeti.qPochhammer (-a⁻¹) q (m + 1) * TauCeti.qPochhammer (-(A * B * q / a)) q m /
        (TauCeti.qPochhammer (-B / a) q (m + 1) *
          TauCeti.qPochhammer (A * b * q / a) q (m + 1)) * (-b) ^ m) := by
  have ha_ne' : ∀ k : ℕ, (-a * q) * q ^ k ≠ 1 := fun k ↦ by
    simpa [mul_assoc, ← pow_succ'] using ha_ne k
  have hb_ne' : ∀ k : ℕ, (-b * q) * q ^ k ≠ 1 := fun k ↦ by
    simpa [mul_assoc, ← pow_succ'] using hb_ne k
  have hBa_ne' : ∀ k : ℕ, (-B / a) * q ^ k ≠ 1 := fun k ↦ by
    simpa [neg_div] using hBa_ne k
  obtain ⟨ca, hca, hca_le⟩ := qPochhammer_norm_ge_of_ne hq ha_ne'
  obtain ⟨cb, hcb, hcb_le⟩ := qPochhammer_norm_ge_of_ne hq hb_ne'
  obtain ⟨cB, hcB, hcB_le⟩ := qPochhammer_norm_ge_of_ne hq hBa_ne'
  obtain ⟨cA, hcA, hcA_le⟩ := qPochhammer_norm_ge_of_ne hq hAbqa_ne
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded (g := fun n ↦
      (Real.exp (‖B‖ / (1 - ‖q‖)) * Real.exp (‖-A * b * q‖ / (1 - ‖q‖)) / (ca * cb)) * ‖q‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) fun n ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
    gcongr
    · exact qPochhammer_norm_le hq n
    · exact qPochhammer_norm_le hq n
    · exact hca_le n
    · exact hcb_le n
  · refine Summable.of_norm_bounded (g := fun m ↦
      (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / cB) * ‖A * b * q / a‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg _) hAbqa).mul_left _) fun m ↦ ?_
    rw [norm_mul, norm_div, norm_pow]
    gcongr
    · exact qPochhammer_norm_le hq m
    · exact hcB_le (m + 1)
  · refine Summable.of_norm_bounded (g := fun m ↦
      (Real.exp (‖-a⁻¹‖ / (1 - ‖q‖)) * Real.exp (‖-(A * B * q / a)‖ / (1 - ‖q‖)) / (cB * cA)) *
        ‖b‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left _) fun m ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg]
    gcongr
    · exact qPochhammer_norm_le hq (m + 1)
    · exact qPochhammer_norm_le hq m
    · exact hcB_le (m + 1)
    · exact hcA_le (m + 1)

private lemma apt_step_equation {A B a b q : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hb : ‖b‖ < 1) (hA : A ≠ 0) (ha : a ≠ 0)
    (hAbqa : ‖A * b * q / a‖ < 1)
    (ha_ne : ∀ k : ℤ, -a * q ^ k ≠ 1)
    (hb_ne : ∀ k : ℕ, -b * q ^ (k + 1) ≠ 1)
    (hBa_ne : ∀ k : ℕ, -(B / a) * q ^ k ≠ 1)
    (hAbqa_ne : ∀ k : ℕ, (A * b * q / a) * q ^ k ≠ 1) :
    (aptLHS A B a b q - aptT1 A B a b q - aptT2 A B a b q) =
      aptC1 A B a b q *
        (aptLHS A B (a / q) b q - aptT1 A B (a / q) b q - aptT2 A B (a / q) b q) := by
  have ha_ne0 : 1 + a ≠ 0 := by
    have := ha_ne 0; rw [zpow_zero, mul_one] at this; intro h; exact this (by linear_combination -h)
  have h1Ba : 1 + B / a ≠ 0 := by
    have := hBa_ne 0; rw [pow_zero, mul_one] at this
    intro h; exact this (by linear_combination -h)
  have h1Abqa : 1 - A * b * q / a ≠ 0 := by
    have := hAbqa_ne 0; rw [pow_zero, mul_one] at this
    exact sub_ne_zero.mpr this.symm
  have ha_nat : ∀ k : ℕ, -a * q ^ (k + 1) ≠ 1 := fun k ↦ by
    have := ha_ne ((k + 1 : ℕ) : ℤ)
    rwa [zpow_natCast] at this
  have haq_nat : ∀ k : ℕ, -(a / q) * q ^ (k + 1) ≠ 1 := fun k ↦ by
    have heq : -(a / q) * q ^ (k + 1) = -a * q ^ (k : ℤ) := by
      rw [zpow_natCast, pow_succ]; field_simp [hq0]
    rw [heq]; exact ha_ne k
  have hBaq_nat : ∀ k : ℕ, -(B / (a / q)) * q ^ k ≠ 1 := fun k ↦ by
    have heq : -(B / (a / q)) * q ^ k = -(B / a) * q ^ (k + 1) := by
      rw [pow_succ]; field_simp [ha, hq0]
    rw [heq]; exact hBa_ne (k + 1)
  have hAbqaq_nat : ∀ k : ℕ, (A * b * q / (a / q)) * q ^ k ≠ 1 := fun k ↦ by
    have heq : (A * b * q / (a / q)) * q ^ k = (A * b * q / a) * q ^ (k + 1) := by
      rw [pow_succ]; field_simp [ha, hq0]
    rw [heq]; exact hAbqa_ne (k + 1)
  have hAbqaq : ‖A * b * q / (a / q)‖ < 1 := by
    have heq : A * b * q / (a / q) = (A * b * q / a) * q := by field_simp [ha, hq0]
    rw [heq, norm_mul]
    calc ‖A * b * q / a‖ * ‖q‖ ≤ ‖A * b * q / a‖ * 1 := by gcongr
      _ < 1 := by linarith
  obtain ⟨hS_L, hS_1, hS_2⟩ := apt_summable_all hq hb hAbqa ha_nat hb_ne hBa_ne hAbqa_ne
  obtain ⟨hS_Lq, hS_1q, _⟩ :=
    apt_summable_all hq hb hAbqaq haq_nat hb_ne hBaq_nat hAbqaq_nat
  -- Identity 1: T2(a) - c1 * T2(a/q) = c0
  have hT2 : aptT2 A B a b q - aptC1 A B a b q * aptT2 A B (a / q) b q = aptC0 A B a b q := by
    unfold aptT2 aptC1 aptC0
    rw [hS_2.tsum_eq_zero_add]
    have h0 : (1 + b) * (TauCeti.qPochhammer (-a⁻¹) q 1 *
        TauCeti.qPochhammer (-(A * B * q / a)) q 0 /
        (TauCeti.qPochhammer (-B / a) q 1 * TauCeti.qPochhammer (A * b * q / a) q 1) *
        (-b) ^ 0) = (1 + b) * (1 + a⁻¹) / ((1 + B / a) * (1 - A * b * q / a)) := by
      simp only [TauCeti.qPochhammer_one, TauCeti.qPochhammer_zero, pow_zero, mul_one,
        sub_neg_eq_add, neg_div]
      ring
    have htail : (∑' m : ℕ,
        TauCeti.qPochhammer (-a⁻¹) q (m + 2) * TauCeti.qPochhammer (-(A * B * q / a)) q (m + 1) /
          (TauCeti.qPochhammer (-B / a) q (m + 2) *
            TauCeti.qPochhammer (A * b * q / a) q (m + 2)) * (-b) ^ (m + 1)) =
        ((-b) * (1 + a⁻¹) * (1 + A * B * q / a) / ((1 + B / a) * (1 - A * b * q / a))) *
          ∑' m : ℕ,
            TauCeti.qPochhammer (-(a / q)⁻¹) q (m + 1) *
              TauCeti.qPochhammer (-(A * B * q / (a / q))) q m /
              (TauCeti.qPochhammer (-B / (a / q)) q (m + 1) *
                TauCeti.qPochhammer (A * b * q / (a / q)) q (m + 1)) * (-b) ^ m := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [TauCeti.qPochhammer_succ_left (-a⁻¹), TauCeti.qPochhammer_succ_left (-(A * B * q / a)),
        TauCeti.qPochhammer_succ_left (-B / a), TauCeti.qPochhammer_succ_left (A * b * q / a),
        pow_succ']
      have e1 : -a⁻¹ * q = -(a / q)⁻¹ := by field_simp [ha, hq0]
      have e2 : -(A * B * q / a) * q = -(A * B * q / (a / q)) := by field_simp [ha, hq0]
      have e3 : (-B / a) * q = -B / (a / q) := by field_simp [ha, hq0]
      have e4 : (A * b * q / a) * q = A * b * q / (a / q) := by field_simp [ha, hq0]
      rw [e1, e2, e3, e4]
      have hneg1 : 1 - -a⁻¹ = 1 + a⁻¹ := by ring
      have hneg2 : 1 - -(A * B * q / a) = 1 + A * B * q / a := by ring
      have hneg3 : 1 - -B / a = 1 + B / a := by ring
      rw [hneg1, hneg2, hneg3]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [mul_add, h0, htail]
    ring
  let Pinf : ℂ := TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q /
    (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)
  have hPinf_shift :
      TauCeti.qPochhammerInf (-a) q = (1 + a) * TauCeti.qPochhammerInf (-a * q) q := by
    have := TauCeti.qPochhammerInf_eq_mul_shift hq (-a)
    simpa [sub_neg_eq_add] using this
  -- Identity 2: LHS(a) - c1 * LHS(a/q) = c0 - Pinf / (a * (1 + B/a) * (1 - Abq/a))
  have hLHS : aptLHS A B a b q - aptC1 A B a b q * aptLHS A B (a / q) b q =
      aptC0 A B a b q - Pinf / (a * (1 + B / a) * (1 - A * b * q / a)) := by
    let P : ℕ → ℂ := fun n ↦
      TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n)
    let g : ℕ → ℂ := fun n ↦
      -P n * (1 + a * q ^ n) * (1 + b * q ^ n) / (a * (1 + B / a) * (1 - A * b * q / a))
    have hstep : ∀ n : ℕ,
        P n * q ^ n - aptC1 A B a b q *
          (TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
            (TauCeti.qPochhammer (-(a / q) * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
        g (n + 1) - g n := by
      intro n
      have haq_mul : -(a / q) * q = -a := by field_simp [hq0]
      rw [haq_mul]
      have hshift_a : TauCeti.qPochhammer (-a) q n * (1 + a * q ^ n) =
          (1 + a) * TauCeti.qPochhammer (-a * q) q n := by
        have h1 := TauCeti.qPochhammer_succ (-a) q n
        have h2 := TauCeti.qPochhammer_succ_left (-a) q n
        rw [h1] at h2
        simpa [sub_neg_eq_add] using h2
      have hne_an : TauCeti.qPochhammer (-a * q) q n ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
          simpa [mul_assoc, ← pow_succ'] using ha_nat k
      have hne_a : TauCeti.qPochhammer (-a) q n ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
          simpa [zpow_natCast] using ha_ne k
      have hne_b : TauCeti.qPochhammer (-b * q) q n ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
          simpa [mul_assoc, ← pow_succ'] using hb_ne k
      have hne_a1 : 1 + a * q ^ (n + 1) ≠ 0 := by
        have := ha_nat n; intro h; exact this (by linear_combination -h)
      have hne_b1 : 1 + b * q ^ (n + 1) ≠ 0 := by
        have := hb_ne n; intro h; exact this (by linear_combination -h)
      have hP_succ : P (n + 1) * (1 + a * q ^ (n + 1)) * (1 + b * q ^ (n + 1)) =
          P n * (1 - B * q ^ n) * (1 + A * b * q * q ^ n) := by
        simp only [P, TauCeti.qPochhammer_succ]
        have he1 : 1 - (-a * q) * q ^ n = 1 + a * q ^ (n + 1) := by rw [pow_succ']; ring
        have he2 : 1 - (-b * q) * q ^ n = 1 + b * q ^ (n + 1) := by rw [pow_succ']; ring
        have he3 : 1 - (-A * b * q) * q ^ n = 1 + A * b * q * q ^ n := by ring
        rw [he1, he2, he3]
        field_simp [hne_an, hne_b, hne_a1, hne_b1]
      have hq_ratio : TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
          (TauCeti.qPochhammer (-a) q n * TauCeti.qPochhammer (-b * q) q n) =
          P n * (1 + a * q ^ n) / (1 + a) := by
        simp only [P]
        rw [div_eq_div_iff (mul_ne_zero hne_a hne_b) ha_ne0,
          div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hne_an hne_b)]
        linear_combination TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n *
          TauCeti.qPochhammer (-b * q) q n * hshift_a.symm
      rw [hq_ratio]
      simp only [g, aptC1]
      have h1 : -P (n + 1) * (1 + a * q ^ (n + 1)) * (1 + b * q ^ (n + 1)) =
          -(P n * (1 - B * q ^ n) * (1 + A * b * q * q ^ n)) := by
        linear_combination -hP_succ
      rw [h1]
      have hden_g : a * (1 + B / a) * (1 - A * b * q / a) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha h1Ba) h1Abqa
      have hden_c1 : (1 + B / a) * (1 - A * b * q / a) ≠ 0 := mul_ne_zero h1Ba h1Abqa
      rw [← sub_div]
      apply mul_right_cancel₀ (mul_ne_zero ha_ne0 hden_g)
      have hc1_eq : (-b) * (1 + a⁻¹) * (1 + A * B * q / a) /
          ((1 + B / a) * (1 - A * b * q / a)) *
          (P n * (1 + a * q ^ n) / (1 + a) * q ^ n) *
          ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a))) =
          (-b) * (a + 1) * (a + A * B * q) * P n * (1 + a * q ^ n) * q ^ n / a := by
        have h1a_inv : (1 + a⁻¹) * a = a + 1 := by
          rw [add_mul, one_mul, inv_mul_cancel₀ ha, add_comm]
        have h1AB : (1 + A * B * q / a) * a = a + A * B * q := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ ha]
        calc (-b) * (1 + a⁻¹) * (1 + A * B * q / a) /
              ((1 + B / a) * (1 - A * b * q / a)) *
              (P n * (1 + a * q ^ n) / (1 + a) * q ^ n) *
              ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)))
            = (-b) * (1 + a⁻¹) * (1 + A * B * q / a) * a *
                (((1 + B / a) * (1 - A * b * q / a))⁻¹ *
                  ((1 + B / a) * (1 - A * b * q / a))) *
                (P n * (1 + a * q ^ n) * ((1 + a)⁻¹ * (1 + a)) * q ^ n) := by
              simp only [div_eq_mul_inv]; ring
          _ = (-b) * ((1 + a⁻¹) * a) * (1 + A * B * q / a) *
                (P n * (1 + a * q ^ n) * q ^ n) := by
              rw [inv_mul_cancel₀ hden_c1, inv_mul_cancel₀ ha_ne0]; ring
          _ = (-b) * (a + 1) * ((1 + A * B * q / a) * a) * P n * (1 + a * q ^ n) * q ^ n / a := by
              rw [h1a_inv, mul_div_assoc]; field_simp [ha]
          _ = (-b) * (a + 1) * (a + A * B * q) * P n * (1 + a * q ^ n) * q ^ n / a := by
              rw [h1AB]
      have hden_exp : a * (1 + B / a) * (1 - A * b * q / a) =
          (a + B) * (a - A * b * q) / a := by
        apply mul_right_cancel₀ ha
        rw [div_mul_cancel₀ _ ha]
        have hB : a * (1 + B / a) = a + B := by rw [mul_add, mul_one, mul_div_cancel₀ _ ha]
        have hA' : (1 - A * b * q / a) * a = a - A * b * q := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ ha]
        rw [hB, mul_assoc, hA']
      have hrhs_eq : (-(P n * (1 - B * q ^ n) * (1 + A * b * q * q ^ n)) -
          -P n * (1 + a * q ^ n) * (1 + b * q ^ n)) /
          (a * (1 + B / a) * (1 - A * b * q / a)) *
          ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a))) =
          (-(P n * (1 - B * q ^ n) * (1 + A * b * q * q ^ n)) -
            -P n * (1 + a * q ^ n) * (1 + b * q ^ n)) * (1 + a) := by
        rw [mul_comm (1 + a), ← mul_assoc, div_mul_cancel₀ _ hden_g]
      have hlhs_1 : P n * q ^ n * ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a))) * a =
          P n * q ^ n * (1 + a) * (a + B) * (a - A * b * q) := by
        rw [hden_exp]
        calc P n * q ^ n * ((1 + a) * ((a + B) * (a - A * b * q) / a)) * a
            = P n * q ^ n * (1 + a) * (((a + B) * (a - A * b * q) / a) * a) := by ring
          _ = P n * q ^ n * (1 + a) * (a + B) * (a - A * b * q) := by
              rw [div_mul_cancel₀ _ ha]; ring
      rw [sub_mul, hc1_eq, hrhs_eq]
      change P n * q ^ n * ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a))) -
        -b * (a + 1) * (a + A * B * q) * P n * (1 + a * q ^ n) * q ^ n / a = _
      apply mul_right_cancel₀ ha
      rw [sub_mul, hlhs_1, div_mul_cancel₀ _ ha]
      ring
    have hsum_diff : HasSum (fun n : ℕ ↦ g (n + 1) - g n)
        (aptLHS A B a b q - aptC1 A B a b q * aptLHS A B (a / q) b q) := by
      have h := hS_L.hasSum.sub (hS_Lq.hasSum.mul_left (aptC1 A B a b q))
      exact h.congr_fun fun n ↦ (hstep n).symm
    have htend1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (g (n + 1) - g n)) atTop
        (𝓝 (aptLHS A B a b q - aptC1 A B a b q * aptLHS A B (a / q) b q)) :=
      hsum_diff.tendsto_sum_nat
    have htend_P : Tendsto P atTop (𝓝 Pinf) := by
      have hnum := (TauCeti.tendsto_qPochhammer hq B).mul
        (TauCeti.tendsto_qPochhammer hq (-A * b * q))
      have hden := (TauCeti.tendsto_qPochhammer hq (-a * q)).mul
        (TauCeti.tendsto_qPochhammer hq (-b * q))
      have hden_ne : TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q ≠ 0 :=
        mul_ne_zero
          (TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
            simpa [mul_assoc, ← pow_succ'] using ha_nat k)
          (TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
            simpa [mul_assoc, ← pow_succ'] using hb_ne k)
      exact hnum.div hden hden_ne
    have htend_g : Tendsto g atTop
        (𝓝 (-Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))) := by
      have h1a : Tendsto (fun n : ℕ ↦ 1 + a * q ^ n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a)
      have h1b : Tendsto (fun n : ℕ ↦ 1 + b * q ^ n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul b)
      have := ((htend_P.neg.mul h1a).mul h1b).div_const (a * (1 + B / a) * (1 - A * b * q / a))
      simpa [g] using this
    have hg0 : -g 0 = aptC0 A B a b q := by
      simp only [g, P, aptC0, TauCeti.qPochhammer_zero, pow_zero, mul_one, div_one]
      have hden_g : a * (1 + B / a) * (1 - A * b * q / a) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha h1Ba) h1Abqa
      rw [← neg_div, div_eq_div_iff hden_g (mul_ne_zero h1Ba h1Abqa)]
      have h1a_inv : (1 + a⁻¹) * a = 1 + a := by rw [add_mul, one_mul, inv_mul_cancel₀ ha]; ring
      calc -(-1 * (1 + a) * (1 + b)) * ((1 + B / a) * (1 - A * b * q / a))
          = (1 + a) * (1 + b) * ((1 + B / a) * (1 - A * b * q / a)) := by ring
        _ = ((1 + a⁻¹) * a) * (1 + b) * ((1 + B / a) * (1 - A * b * q / a)) := by rw [h1a_inv]
        _ = (1 + b) * (1 + a⁻¹) * (a * (1 + B / a) * (1 - A * b * q / a)) := by ring
    have htend2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (g (n + 1) - g n)) atTop
        (𝓝 (aptC0 A B a b q - Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))) := by
      have heq : (fun N ↦ ∑ n ∈ Finset.range N, (g (n + 1) - g n)) = fun N ↦ g N - g 0 := by
        ext N; exact Finset.sum_range_sub g N
      rw [heq]
      have := htend_g.sub (tendsto_const_nhds (x := g 0))
      simpa [sub_eq_add_neg, hg0, add_comm, neg_div] using this
    exact tendsto_nhds_unique htend1 htend2
  -- Identity 3: T1(a) - c1 * T1(a/q) = -Pinf / (a * (1 + B/a) * (1 - Abq/a))
  have hT1 : aptT1 A B a b q - aptC1 A B a b q * aptT1 A B (a / q) b q =
      -Pinf / (a * (1 + B / a) * (1 - A * b * q / a)) := by
    let f : ℕ → ℂ := fun m ↦
      TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B * q / a) q m * (A * b * q / a) ^ m
    let u : ℕ → ℂ := fun m ↦ -(Pinf / (a * (1 + B / a) * (1 - A * b * q / a))) * f m
    have hPinf_q :
        -( (a / q)⁻¹ * TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q /
          (TauCeti.qPochhammerInf (-(a / q) * q) q * TauCeti.qPochhammerInf (-b * q) q)) =
        -(q / (a * (1 + a))) * Pinf := by
      have haq_mul : -(a / q) * q = -a := by field_simp [hq0]
      rw [haq_mul, hPinf_shift]
      simp only [Pinf]
      have hne1 : TauCeti.qPochhammerInf (-a * q) q ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by simpa [mul_assoc, ← pow_succ'] using ha_nat k
      have hne2 : TauCeti.qPochhammerInf (-b * q) q ≠ 0 :=
        TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by simpa [mul_assoc, ← pow_succ'] using hb_ne k
      field_simp [ha, hq0, ha_ne0, hne1, hne2]
    have hT1_a : aptT1 A B a b q = -(a⁻¹ * Pinf) *
        ∑' m : ℕ, TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
          (A * b * q / a) ^ m := by
      unfold aptT1; simp only [Pinf]; ring
    have hT1_q : aptT1 A B (a / q) b q = -(q / (a * (1 + a)) * Pinf) *
        ∑' m : ℕ, TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / (a / q)) q (m + 1) *
          (A * b * q / (a / q)) ^ m := by
      unfold aptT1
      rw [hPinf_q]
      ring
    have hstep : ∀ m : ℕ,
        -(a⁻¹ * Pinf) * (TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
          (A * b * q / a) ^ m) -
        aptC1 A B a b q * (-(q / (a * (1 + a)) * Pinf) *
          (TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / (a / q)) q (m + 1) *
            (A * b * q / (a / q)) ^ m)) = u m - u (m + 1) := by
      intro m
      have hne_f : TauCeti.qPochhammer (-B * q / a) q m ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
          have heq : (-B * q / a) * q ^ k = -(B / a) * q ^ (k + 1) := by
            rw [pow_succ']; ring
          rw [heq]; exact hBa_ne (k + 1)
      have hne_m1 : 1 + B * q * q ^ m / a ≠ 0 := by
        have heq : -(B / a) * q ^ (m + 1) = -(B * q * q ^ m / a) := by rw [pow_succ']; ring
        have := hBa_ne (m + 1); rw [heq] at this
        intro h; exact this (by linear_combination -h)
      have h1 : TauCeti.qPochhammer (-B / a) q (m + 1) =
          (1 + B / a) * TauCeti.qPochhammer (-B * q / a) q m := by
        rw [TauCeti.qPochhammer_succ_left]
        congr 1
        · ring
        · congr 1; ring
      have h2 : TauCeti.qPochhammer (-B / (a / q)) q (m + 1) =
          TauCeti.qPochhammer (-B * q / a) q m * (1 + B * q * q ^ m / a) := by
        have heq : -B / (a / q) = -B * q / a := by field_simp [ha, hq0]
        rw [heq, TauCeti.qPochhammer_succ]
        congr 1; ring
      have h3 : (A * b * q / (a / q)) ^ m = (A * b * q / a) ^ m * q ^ m := by
        rw [← mul_pow]; congr 1; field_simp [ha, hq0]
      have h4 : f (m + 1) = f m * ((1 - A⁻¹ * q ^ m) * (A * b * q / a) /
          (1 + B * q * q ^ m / a)) := by
        simp only [f, TauCeti.qPochhammer_succ, pow_succ]
        have heq : 1 - (-B * q / a) * q ^ m = 1 + B * q * q ^ m / a := by ring
        rw [heq]
        field_simp [hne_f, hne_m1]
      have ht_a : TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
          (A * b * q / a) ^ m = f m / (1 + B / a) := by
        rw [h1]; simp only [f]; field_simp [h1Ba, hne_f]
      have ht_q : TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / (a / q)) q (m + 1) *
          (A * b * q / (a / q)) ^ m = f m * (q ^ m / (1 + B * q * q ^ m / a)) := by
        rw [h2, h3]; simp only [f]; field_simp [hne_m1, hne_f]
      rw [ht_a, ht_q]
      simp only [u, h4, aptC1]
      have h1a_inv : 1 + a⁻¹ = (1 + a) / a := by rw [add_div, div_self ha, one_div]; ring
      have hA_mul : (1 - A⁻¹ * q ^ m) * (A * b * q / a) = (A - q ^ m) * b * q / a := by
        have : (1 - A⁻¹ * q ^ m) * A = A - q ^ m := by
          rw [sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hA, one_mul]
        calc (1 - A⁻¹ * q ^ m) * (A * b * q / a)
            = ((1 - A⁻¹ * q ^ m) * A) * b * q / a := by ring
          _ = (A - q ^ m) * b * q / a := by rw [this]
      rw [h1a_inv, hA_mul]
      have hden_g : a * (1 + B / a) * (1 - A * b * q / a) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha h1Ba) h1Abqa
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha_ne0 hden_g) hne_m1)
      set X := Pinf * f m
      have t1 : -(a⁻¹ * Pinf) * (f m / (1 + B / a)) *
          ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a)) =
          -X * (1 + a) * (1 - A * b * q / a) * (1 + B * q * q ^ m / a) := by
        simp only [X, div_eq_mul_inv]
        calc -(a⁻¹ * Pinf) * (f m * (1 + B / a)⁻¹) *
              ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a))
            = -(Pinf * f m) * (a⁻¹ * a) * ((1 + B / a)⁻¹ * (1 + B / a)) *
                (1 + a) * (1 - A * b * q / a) * (1 + B * q * q ^ m / a) := by ring
          _ = -(Pinf * f m) * (1 + a) * (1 - A * b * q / a) * (1 + B * q * q ^ m / a) := by
              rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ h1Ba]; ring
      have t2 : (-b) * ((1 + a) / a) * (1 + A * B * q / a) /
          ((1 + B / a) * (1 - A * b * q / a)) *
          (-(q / (a * (1 + a)) * Pinf) * (f m * (q ^ m / (1 + B * q * q ^ m / a)))) *
          ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a)) =
          X * (1 + a) * (b * q * q ^ m / a) * (1 + A * B * q / a) := by
        simp only [X, div_eq_mul_inv, mul_inv]
        calc (-b) * ((1 + a) * a⁻¹) * (1 + A * B * q / a) *
              ((1 + B / a)⁻¹ * (1 - A * b * q / a)⁻¹) *
              (-(q * (a⁻¹ * (1 + a)⁻¹) * Pinf) *
                (f m * (q ^ m * (1 + B * q * q ^ m / a)⁻¹))) *
              ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a))
            = Pinf * f m * (1 + a) * (b * q * q ^ m * a⁻¹) * (1 + A * B * q / a) *
                (a⁻¹ * a) * ((1 + a)⁻¹ * (1 + a)) *
                ((1 + B / a)⁻¹ * (1 + B / a)) *
                ((1 - A * b * q / a)⁻¹ * (1 - A * b * q / a)) *
                ((1 + B * q * q ^ m / a)⁻¹ * (1 + B * q * q ^ m / a)) := by ring
          _ = Pinf * f m * (1 + a) * (b * q * q ^ m * a⁻¹) * (1 + A * B * q / a) := by
              rw [inv_mul_cancel₀ ha, inv_mul_cancel₀ ha_ne0, inv_mul_cancel₀ h1Ba,
                inv_mul_cancel₀ h1Abqa, inv_mul_cancel₀ hne_m1]; ring
      have t3 : (-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a))) * f m -
          -(Pinf / (a * (1 + B / a) * (1 - A * b * q / a))) *
            (f m * (((A - q ^ m) * b * q / a) / (1 + B * q * q ^ m / a)))) *
          ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a)) =
          X * (1 + a) * (-(1 + B * q * q ^ m / a) + (A - q ^ m) * b * q / a) := by
        simp only [X, div_eq_mul_inv]
        calc (-(Pinf * (a * (1 + B / a) * (1 - A * b * q / a))⁻¹) * f m -
              -(Pinf * (a * (1 + B / a) * (1 - A * b * q / a))⁻¹) *
                (f m * ((A - q ^ m) * b * q * a⁻¹ * (1 + B * q * q ^ m / a)⁻¹))) *
              ((1 + a) * (a * (1 + B / a) * (1 - A * b * q / a)) * (1 + B * q * q ^ m / a))
            = Pinf * f m * (1 + a) *
                ((a * (1 + B / a) * (1 - A * b * q / a))⁻¹ *
                  (a * (1 + B / a) * (1 - A * b * q / a))) *
                (-(1 + B * q * q ^ m / a) +
                  (A - q ^ m) * b * q * a⁻¹ *
                    ((1 + B * q * q ^ m / a)⁻¹ * (1 + B * q * q ^ m / a))) := by ring
          _ = Pinf * f m * (1 + a) *
                (-(1 + B * q * q ^ m / a) + (A - q ^ m) * b * q * a⁻¹) := by
              rw [inv_mul_cancel₀ hden_g, inv_mul_cancel₀ hne_m1]; ring
      rw [sub_mul, t1, t2, t3]
      simp only [div_eq_mul_inv]
      ring
    have hsum_diff : HasSum (fun m : ℕ ↦ u m - u (m + 1))
        (aptT1 A B a b q - aptC1 A B a b q * aptT1 A B (a / q) b q) := by
      rw [hT1_a, hT1_q]
      have h := (hS_1.hasSum.mul_left (-(a⁻¹ * Pinf))).sub
        ((hS_1q.hasSum.mul_left (-(q / (a * (1 + a)) * Pinf))).mul_left (aptC1 A B a b q))
      exact h.congr_fun fun m ↦ (hstep m).symm
    have htend1 : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, (u m - u (m + 1))) atTop
        (𝓝 (aptT1 A B a b q - aptC1 A B a b q * aptT1 A B (a / q) b q)) :=
      hsum_diff.tendsto_sum_nat
    have htend_u : Tendsto u atTop (𝓝 0) := by
      have hBaq_ne : ∀ k : ℕ, (-B * q / a) * q ^ k ≠ 1 := fun k ↦ by
        have heq : (-B * q / a) * q ^ k = -(B / a) * q ^ (k + 1) := by rw [pow_succ']; ring
        rw [heq]; exact hBa_ne (k + 1)
      obtain ⟨c, hc, hc_le⟩ := qPochhammer_norm_ge_of_ne hq hBaq_ne
      refine squeeze_zero_norm (a := fun m ↦
        (‖-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))‖ *
          (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / c)) * ‖A * b * q / a‖ ^ m) (fun m ↦ ?_) ?_
      · dsimp only [u, f]
        rw [norm_mul, norm_mul, norm_div, norm_pow]
        have hfrac : ‖TauCeti.qPochhammer A⁻¹ q m‖ / ‖TauCeti.qPochhammer (-B * q / a) q m‖ ≤
            Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / c := by
          gcongr
          · exact qPochhammer_norm_le hq m
          · exact hc_le m
        calc ‖-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))‖ *
              (‖TauCeti.qPochhammer A⁻¹ q m‖ / ‖TauCeti.qPochhammer (-B * q / a) q m‖ *
                ‖A * b * q / a‖ ^ m)
            = ‖-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))‖ *
                (‖TauCeti.qPochhammer A⁻¹ q m‖ / ‖TauCeti.qPochhammer (-B * q / a) q m‖) *
                ‖A * b * q / a‖ ^ m := by ring
          _ ≤ (‖-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))‖ *
                (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / c)) * ‖A * b * q / a‖ ^ m := by gcongr
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hAbqa).const_mul
          (‖-(Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))‖ *
            (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / c))
    have htend2 : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, (u m - u (m + 1))) atTop
        (𝓝 (-Pinf / (a * (1 + B / a) * (1 - A * b * q / a)))) := by
      have heq : (fun M ↦ ∑ m ∈ Finset.range M, (u m - u (m + 1))) = fun M ↦ u 0 - u M := by
        ext M; exact Finset.sum_range_sub' u M
      rw [heq]
      have hu0 : u 0 = -Pinf / (a * (1 + B / a) * (1 - A * b * q / a)) := by
        simp [u, f, TauCeti.qPochhammer_zero, neg_div]
      rw [← hu0]
      simpa using (tendsto_const_nhds (x := u 0)).sub htend_u
    exact tendsto_nhds_unique htend1 htend2
  linear_combination hLHS - hT1 - hT2

/-- **Theorem `\label{APT}` (Andrews 1981, Theorem 1)**:
for `‖q‖ < 1`, `‖b‖ < 1`, `‖A b q / a‖ < 1`, `A ≠ 0`, `a ≠ 0`, and non-vanishing denominators,
$$\sum_{n=0}^{\infty}\frac{(B;q)_n (-Abq;q)_n q^n}{(-aq;q)_n (-bq;q)_n}
= -\frac{a^{-1}(B;q)_\infty (-Abq;q)_\infty}{(-aq;q)_\infty (-bq;q)_\infty}
  \sum_{m=0}^{\infty}\frac{(A^{-1};q)_m (Abq/a)^m}{(-B/a;q)_{m+1}}
+ (1+b)\sum_{m=0}^{\infty}\frac{(-a^{-1};q)_{m+1}(-ABq/a;q)_m (-b)^m}
  {(-B/a;q)_{m+1}(Abq/a;q)_{m+1}}.$$ -/
theorem andrews_partial_theta {A B a b q : ℂ}
    (hq : ‖q‖ < 1) (hb : ‖b‖ < 1) (hA : A ≠ 0) (ha : a ≠ 0)
    (hAbqa : ‖A * b * q / a‖ < 1)
    (ha_ne : ∀ k : ℤ, -a * q ^ k ≠ 1)
    (hb_ne : ∀ k : ℕ, -b * q ^ (k + 1) ≠ 1)
    (hBa_ne : ∀ k : ℕ, -(B / a) * q ^ k ≠ 1)
    (hAbqa_ne : ∀ k : ℕ, (A * b * q / a) * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
        (TauCeti.qPochhammer (-a * q) q n * TauCeti.qPochhammer (-b * q) q n) * q ^ n) =
      -(a⁻¹ * TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q /
        (TauCeti.qPochhammerInf (-a * q) q * TauCeti.qPochhammerInf (-b * q) q)) *
        (∑' m : ℕ, TauCeti.qPochhammer A⁻¹ q m / TauCeti.qPochhammer (-B / a) q (m + 1) *
          (A * b * q / a) ^ m) +
      (1 + b) * ∑' m : ℕ,
        TauCeti.qPochhammer (-a⁻¹) q (m + 1) * TauCeti.qPochhammer (-(A * B * q / a)) q m /
          (TauCeti.qPochhammer (-B / a) q (m + 1) *
            TauCeti.qPochhammer (A * b * q / a) q (m + 1)) * (-b) ^ m := by
  by_cases hq0 : q = 0
  · subst hq0
    have h1Ba : 1 + B / a ≠ 0 := by
      have := hBa_ne 0; rw [pow_zero, mul_one] at this
      intro h; exact this (by linear_combination -h)
    have haB_ne : a + B ≠ 0 := by
      intro h; apply h1Ba; field_simp [ha]; linear_combination h
    have h1b : 1 + b ≠ 0 := by
      intro h
      have : ‖b‖ = 1 := by
        have : b = -1 := by linear_combination h
        simp [this]
      linarith
    have hL : (∑' n : ℕ, TauCeti.qPochhammer B 0 n * TauCeti.qPochhammer (-A * b * 0) 0 n /
        (TauCeti.qPochhammer (-a * 0) 0 n * TauCeti.qPochhammer (-b * 0) 0 n) * 0 ^ n) = 1 := by
      rw [tsum_eq_single 0]
      · simp [TauCeti.qPochhammer_zero]
      · intro n hn; simp [zero_pow hn]
    have hT1 : (∑' m : ℕ, TauCeti.qPochhammer A⁻¹ 0 m / TauCeti.qPochhammer (-B / a) 0 (m + 1) *
        (A * b * 0 / a) ^ m) = (1 + B / a)⁻¹ := by
      rw [tsum_eq_single 0]
      · simp [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, sub_neg_eq_add, neg_div]
      · intro m hm; simp [zero_pow hm]
    have hT2 : (∑' m : ℕ,
        TauCeti.qPochhammer (-a⁻¹) 0 (m + 1) * TauCeti.qPochhammer (-(A * B * 0 / a)) 0 m /
          (TauCeti.qPochhammer (-B / a) 0 (m + 1) *
            TauCeti.qPochhammer (A * b * 0 / a) 0 (m + 1)) * (-b) ^ m) =
        ((1 + a⁻¹) / (1 + B / a)) * (1 + b)⁻¹ := by
      have hcongr : ∀ m : ℕ,
          TauCeti.qPochhammer (-a⁻¹) 0 (m + 1) * TauCeti.qPochhammer (-(A * B * 0 / a)) 0 m /
            (TauCeti.qPochhammer (-B / a) 0 (m + 1) *
              TauCeti.qPochhammer (A * b * 0 / a) 0 (m + 1)) * (-b) ^ m =
          ((1 + a⁻¹) / (1 + B / a)) * (-b) ^ m := fun m ↦ by
        simp only [mul_zero, zero_div, neg_zero, TauCeti.qPochhammer_zero_left,
          TauCeti.qPochhammer_zero_right_succ, mul_one, sub_zero, sub_neg_eq_add, neg_div]
      simp_rw [hcongr]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by simpa using hb)]
      simp [sub_neg_eq_add]
    rw [hL, hT1, hT2]
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_right, sub_zero, mul_one, div_one]
    field_simp
    ring
  · change aptLHS A B a b q = aptT1 A B a b q + aptT2 A B a b q
    suffices hD : aptLHS A B a b q - aptT1 A B a b q - aptT2 A B a b q = 0 by
      linear_combination hD
    let D : ℂ → ℂ := fun x ↦ aptLHS A B x b q - aptT1 A B x b q - aptT2 A B x b q
    let aSeq : ℕ → ℂ := fun k ↦ a * q ^ (-(k : ℤ))
    have haSeq_step : ∀ k : ℕ, aSeq k / q = aSeq (k + 1) := fun k ↦ by
      simp only [aSeq]
      rw [div_eq_mul_inv, mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq0]
      congr 2; push_cast; ring
    have haSeq_hyps : ∀ k : ℕ,
        aSeq k ≠ 0 ∧ ‖A * b * q / aSeq k‖ < 1 ∧
        (∀ j : ℤ, -(aSeq k) * q ^ j ≠ 1) ∧
        (∀ j : ℕ, -(B / aSeq k) * q ^ j ≠ 1) ∧
        (∀ j : ℕ, (A * b * q / aSeq k) * q ^ j ≠ 1) := fun k ↦ by
      have hk0 : aSeq k ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hq0)
      refine ⟨hk0, ?_, ?_, ?_, ?_⟩
      · have heq : A * b * q / aSeq k = (A * b * q / a) * q ^ k := by
          simp only [aSeq]; rw [zpow_neg, zpow_natCast]; field_simp [ha, pow_ne_zero k hq0]
        rw [heq, norm_mul, norm_pow]
        calc ‖A * b * q / a‖ * ‖q‖ ^ k ≤ ‖A * b * q / a‖ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg _)
          _ < 1 := by linarith
      · intro j
        have heq : -(aSeq k) * q ^ j = -a * q ^ (j - (k : ℤ)) := by
          simp only [aSeq]; rw [neg_mul, neg_mul, mul_assoc, ← zpow_add₀ hq0]
          congr 2; ring
        rw [heq]; exact ha_ne _
      · intro j
        have heq : -(B / aSeq k) * q ^ j = -(B / a) * q ^ (j + k) := by
          simp only [aSeq]; rw [zpow_neg, zpow_natCast, pow_add]; field_simp [ha, pow_ne_zero k hq0]
        rw [heq]; exact hBa_ne _
      · intro j
        have heq : (A * b * q / aSeq k) * q ^ j = (A * b * q / a) * q ^ (j + k) := by
          simp only [aSeq]; rw [zpow_neg, zpow_natCast, pow_add]; field_simp [ha, pow_ne_zero k hq0]
        rw [heq]; exact hAbqa_ne _
    have hiter : ∀ M : ℕ, D a = (∏ k ∈ Finset.range M, aptC1 A B (aSeq k) b q) * D (aSeq M) := by
      intro M
      induction M with
      | zero => simp [aSeq]
      | succ M ih =>
        rw [Finset.prod_range_succ, mul_assoc, ih]
        obtain ⟨hk0, hAbk, hak_ne, hBak_ne, hAbk_ne⟩ := haSeq_hyps M
        have hstep := apt_step_equation hq hq0 hb hA hk0 hAbk hak_ne hb_ne hBak_ne hAbk_ne
        rw [haSeq_step M] at hstep
        exact congrArg ((∏ k ∈ Finset.range M, aptC1 A B (aSeq k) b q) * ·) hstep
    have hinv_tend : Tendsto (fun M : ℕ ↦ (aSeq M)⁻¹) atTop (𝓝 0) := by
      have h1 : (fun M : ℕ ↦ (aSeq M)⁻¹) = fun M : ℕ ↦ a⁻¹ * q ^ M := by
        ext M; simp [aSeq, zpow_neg, zpow_natCast, mul_comm]
      rw [h1]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a⁻¹
    have hsmall : ∀ᶠ M in atTop,
        ‖(aSeq M)⁻¹‖ ≤ 1 / 2 ∧ ‖B / aSeq M‖ ≤ 1 / 2 ∧
        ‖A * b * q / aSeq M‖ ≤ 1 / 2 ∧ ‖A * B * q / aSeq M‖ ≤ 1 / 2 := by
      have h1 : ∀ᶠ M in atTop, ‖(aSeq M)⁻¹‖ < 1 / 2 :=
        hinv_tend.norm.eventually (gt_mem_nhds (by norm_num))
      have h2 : ∀ᶠ M in atTop, ‖B / aSeq M‖ < 1 / 2 := by
        have ht : Tendsto (fun M ↦ ‖B‖ * ‖(aSeq M)⁻¹‖) atTop (𝓝 0) := by
          simpa using hinv_tend.norm.const_mul ‖B‖
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hM
        simpa [div_eq_mul_inv, norm_mul] using hM
      have h3 : ∀ᶠ M in atTop, ‖A * b * q / aSeq M‖ < 1 / 2 := by
        have ht : Tendsto (fun M ↦ ‖A * b * q‖ * ‖(aSeq M)⁻¹‖) atTop (𝓝 0) := by
          simpa using hinv_tend.norm.const_mul ‖A * b * q‖
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hM
        simpa [div_eq_mul_inv, norm_mul] using hM
      have h4 : ∀ᶠ M in atTop, ‖A * B * q / aSeq M‖ < 1 / 2 := by
        have ht : Tendsto (fun M ↦ ‖A * B * q‖ * ‖(aSeq M)⁻¹‖) atTop (𝓝 0) := by
          simpa using hinv_tend.norm.const_mul ‖A * B * q‖
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with M hM
        simpa [div_eq_mul_inv, norm_mul] using hM
      filter_upwards [h1, h2, h3, h4] with M h1 h2 h3 h4
      exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    obtain ⟨M0, hM0⟩ := eventually_atTop.mp hsmall
    obtain ⟨ca, hca, hca_le⟩ := qPochhammer_shift_uniform_lower hq hq0 ha ha_ne
    obtain ⟨cb, hcb, hcb_le⟩ := qPochhammer_norm_ge_of_ne hq (a := -b * q)
      (fun k ↦ by simpa [mul_assoc, ← pow_succ'] using hb_ne k)
    let ch := TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖
    have hch : 0 < ch := qPochhammerInf_half_pos hq
    let C_L := Real.exp (‖B‖ / (1 - ‖q‖)) * Real.exp (‖-A * b * q‖ / (1 - ‖q‖)) /
      (ca * cb) * (1 - ‖q‖)⁻¹
    let C_1 := (1 / 2) * ‖TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q‖ /
      (ca * ‖TauCeti.qPochhammerInf (-b * q) q‖) *
      (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / ch * 2)
    let C_2 := ‖1 + b‖ * (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) *
      Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (ch * ch) * (1 - ‖b‖)⁻¹)
    have hD_bound : ∀ M ≥ M0, ‖D (aSeq M)‖ ≤ C_L + C_1 + C_2 := by
      intro M hM
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hM0 M hM
      have h_aq : -(aSeq M) * q = -a * q ^ (1 - (M : ℤ)) := by
        simp only [aSeq]
        rw [neg_mul, neg_mul, mul_assoc, ← zpow_add_one₀ hq0]
        congr 2; ring
      have hca_inf : ca ≤ ‖TauCeti.qPochhammerInf (-(aSeq M) * q) q‖ := by
        rw [h_aq]
        exact ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq (-a * q ^ (1 - (M : ℤ)))).norm
          (fun n ↦ hca_le M n)
      have hL_le : ‖aptLHS A B (aSeq M) b q‖ ≤ C_L := by
        unfold aptLHS
        have hdom : Summable fun n : ℕ ↦
            (Real.exp (‖B‖ / (1 - ‖q‖)) * Real.exp (‖-A * b * q‖ / (1 - ‖q‖)) / (ca * cb)) *
              ‖q‖ ^ n :=
          (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
        have hle_n : ∀ n : ℕ,
            ‖TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
              (TauCeti.qPochhammer (-(aSeq M) * q) q n * TauCeti.qPochhammer (-b * q) q n) *
              q ^ n‖ ≤
            (Real.exp (‖B‖ / (1 - ‖q‖)) * Real.exp (‖-A * b * q‖ / (1 - ‖q‖)) / (ca * cb)) *
              ‖q‖ ^ n := fun n ↦ by
          rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, h_aq]
          gcongr
          · exact qPochhammer_norm_le hq n
          · exact qPochhammer_norm_le hq n
          · exact hca_le M n
          · exact hcb_le n
        have hsn : Summable fun n : ℕ ↦
            ‖TauCeti.qPochhammer B q n * TauCeti.qPochhammer (-A * b * q) q n /
              (TauCeti.qPochhammer (-(aSeq M) * q) q n * TauCeti.qPochhammer (-b * q) q n) *
              q ^ n‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n hdom
        calc ‖∑' n, _‖ ≤ ∑' n, ‖_‖ := norm_tsum_le_tsum_norm hsn
          _ ≤ ∑' n, _ := hsn.tsum_le_tsum hle_n hdom
          _ = C_L := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
      have h1_le : ‖aptT1 A B (aSeq M) b q‖ ≤ C_1 := by
        unfold aptT1
        rw [norm_mul, norm_neg]
        have hpref : ‖(aSeq M)⁻¹ * TauCeti.qPochhammerInf B q *
            TauCeti.qPochhammerInf (-A * b * q) q /
            (TauCeti.qPochhammerInf (-(aSeq M) * q) q * TauCeti.qPochhammerInf (-b * q) q)‖ ≤
            (1 / 2) * ‖TauCeti.qPochhammerInf B q * TauCeti.qPochhammerInf (-A * b * q) q‖ /
              (ca * ‖TauCeti.qPochhammerInf (-b * q) q‖) := by
          have hb_inf : 0 < ‖TauCeti.qPochhammerInf (-b * q) q‖ :=
            norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
              simpa [mul_assoc, ← pow_succ'] using hb_ne k)
          rw [mul_assoc, norm_div, norm_mul,
            norm_mul (TauCeti.qPochhammerInf (-(aSeq M) * q) q)]
          gcongr
        have hser : ‖∑' m : ℕ, TauCeti.qPochhammer A⁻¹ q m /
            TauCeti.qPochhammer (-B / aSeq M) q (m + 1) * (A * b * q / aSeq M) ^ m‖ ≤
            Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / ch * 2 := by
          have hdom : Summable fun m : ℕ ↦ (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / ch) * (1 / 2 : ℝ) ^ m :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hle_m : ∀ m : ℕ,
              ‖TauCeti.qPochhammer A⁻¹ q m /
                TauCeti.qPochhammer (-B / aSeq M) q (m + 1) * (A * b * q / aSeq M) ^ m‖ ≤
              (Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / ch) * (1 / 2 : ℝ) ^ m := fun m ↦ by
            rw [norm_mul, norm_div, norm_pow]
            gcongr
            · exact qPochhammer_norm_le hq m
            · exact qPochhammer_norm_ge_half hq (by simpa [neg_div] using hs2) (m + 1)
          have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m hdom
          calc ‖∑' m, _‖ ≤ ∑' m, ‖_‖ := norm_tsum_le_tsum_norm hsn
            _ ≤ ∑' m, _ := hsn.tsum_le_tsum hle_m hdom
            _ = Real.exp (‖A⁻¹‖ / (1 - ‖q‖)) / ch * 2 := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        exact mul_le_mul hpref hser (norm_nonneg _) (by positivity)
      have h2_le : ‖aptT2 A B (aSeq M) b q‖ ≤ C_2 := by
        unfold aptT2
        rw [norm_mul]
        have hdom : Summable fun m : ℕ ↦
            (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) * Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) /
              (ch * ch)) * ‖b‖ ^ m :=
          (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left _
        have hle_m : ∀ m : ℕ,
            ‖TauCeti.qPochhammer (-(aSeq M)⁻¹) q (m + 1) *
              TauCeti.qPochhammer (-(A * B * q / aSeq M)) q m /
              (TauCeti.qPochhammer (-B / aSeq M) q (m + 1) *
                TauCeti.qPochhammer (A * b * q / aSeq M) q (m + 1)) * (-b) ^ m‖ ≤
            (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) * Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) /
              (ch * ch)) * ‖b‖ ^ m := fun m ↦ by
          rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg]
          gcongr
          · refine (qPochhammer_norm_le hq (m + 1)).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_neg]; exact div_le_div_of_nonneg_right hs1 (by linarith)
          · refine (qPochhammer_norm_le hq m).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_neg]; exact div_le_div_of_nonneg_right hs4 (by linarith)
          · exact qPochhammer_norm_ge_half hq (by simpa [neg_div] using hs2) (m + 1)
          · exact qPochhammer_norm_ge_half hq hs3 (m + 1)
        have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_m hdom
        have hser : ‖∑' m, TauCeti.qPochhammer (-(aSeq M)⁻¹) q (m + 1) *
            TauCeti.qPochhammer (-(A * B * q / aSeq M)) q m /
            (TauCeti.qPochhammer (-B / aSeq M) q (m + 1) *
              TauCeti.qPochhammer (A * b * q / aSeq M) q (m + 1)) * (-b) ^ m‖ ≤
            Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) *
              Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (ch * ch) * (1 - ‖b‖)⁻¹ := by
          calc _ ≤ ∑' m, ‖TauCeti.qPochhammer (-(aSeq M)⁻¹) q (m + 1) *
                TauCeti.qPochhammer (-(A * B * q / aSeq M)) q m /
                (TauCeti.qPochhammer (-B / aSeq M) q (m + 1) *
                  TauCeti.qPochhammer (A * b * q / aSeq M) q (m + 1)) * (-b) ^ m‖ :=
                norm_tsum_le_tsum_norm hsn
            _ ≤ ∑' m, (Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) *
                Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (ch * ch)) * ‖b‖ ^ m :=
                hsn.tsum_le_tsum hle_m hdom
            _ = Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) *
                Real.exp ((1 / 2 : ℝ) / (1 - ‖q‖)) / (ch * ch) * (1 - ‖b‖)⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg b) hb]
        exact mul_le_mul_of_nonneg_left hser (norm_nonneg _)
      calc ‖D (aSeq M)‖
          ≤ ‖aptLHS A B (aSeq M) b q‖ + ‖aptT1 A B (aSeq M) b q‖ + ‖aptT2 A B (aSeq M) b q‖ := by
            have := norm_sub_le (aptLHS A B (aSeq M) b q - aptT1 A B (aSeq M) b q)
              (aptT2 A B (aSeq M) b q)
            have := norm_sub_le (aptLHS A B (aSeq M) b q) (aptT1 A B (aSeq M) b q)
            linarith
        _ ≤ C_L + C_1 + C_2 := by linarith
    have hc1_tend : Tendsto (fun k : ℕ ↦ aptC1 A B (aSeq k) b q) atTop (𝓝 (-b)) := by
      unfold aptC1
      have h1 : Tendsto (fun k ↦ 1 + (aSeq k)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv_tend
      have h2 : Tendsto (fun k ↦ 1 + A * B * q / aSeq k) atTop (𝓝 1) := by
        have ht : Tendsto (fun k ↦ (A * B * q) * (aSeq k)⁻¹) atTop (𝓝 0) := by
          simpa using hinv_tend.const_mul (A * B * q)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add ht
      have h3 : Tendsto (fun k ↦ 1 + B / aSeq k) atTop (𝓝 1) := by
        have ht : Tendsto (fun k ↦ B * (aSeq k)⁻¹) atTop (𝓝 0) := by
          simpa using hinv_tend.const_mul B
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add ht
      have h4 : Tendsto (fun k ↦ 1 - A * b * q / aSeq k) atTop (𝓝 1) := by
        have ht : Tendsto (fun k ↦ (A * b * q) * (aSeq k)⁻¹) atTop (𝓝 0) := by
          simpa using hinv_tend.const_mul (A * b * q)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub ht
      have hnum := (h1.const_mul (-b)).mul h2
      have hden := h3.mul h4
      have hdiv := hnum.div hden (by norm_num)
      dsimp only [Pi.div_def] at hdiv
      simpa using hdiv
    let r : ℝ := (1 + ‖b‖) / 2
    have hr_lt : r < 1 := by simp only [r]; linarith
    have hr_pos : 0 ≤ r := by simp only [r]; linarith [norm_nonneg b]
    obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hc1_tend.norm.eventually
      (gt_mem_nhds (show ‖-b‖ < r by rw [norm_neg]; simp only [r]; linarith)))
    let M_base := max M0 M1
    have hprod_zero : Tendsto (fun _ : ℕ ↦ ‖D a‖) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun M ↦
        (∏ k ∈ Finset.range M_base, ‖aptC1 A B (aSeq k) b q‖) * r ^ (M - M_base) *
          (max 0 (C_L + C_1 + C_2)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop M_base] with M hM
        rw [hiter M, norm_mul, norm_prod]
        have hM0_le : M0 ≤ M := (le_max_left M0 M1).trans hM
        have hprod_le : (∏ k ∈ Finset.range M, ‖aptC1 A B (aSeq k) b q‖) ≤
            (∏ k ∈ Finset.range M_base, ‖aptC1 A B (aSeq k) b q‖) * r ^ (M - M_base) := by
          have hsub : Finset.range M_base ⊆ Finset.range M := Finset.range_mono hM
          rw [← Finset.prod_sdiff hsub, mul_comm]
          gcongr
          have hcard : (Finset.range M \ Finset.range M_base).card = M - M_base := by
            rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
          calc (∏ k ∈ Finset.range M \ Finset.range M_base, ‖aptC1 A B (aSeq k) b q‖)
              ≤ ∏ _ ∈ Finset.range M \ Finset.range M_base, r :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ by
                  have hk1 : M1 ≤ k := (le_max_right M0 M1).trans (by
                    have := (Finset.mem_sdiff.mp hk).2
                    rw [Finset.mem_range] at this; omega)
                  exact (hM1 k hk1).le
            _ = r ^ (M - M_base) := by rw [Finset.prod_const, hcard]
        exact mul_le_mul hprod_le ((hD_bound M hM0_le).trans (le_max_right _ _)) (norm_nonneg _)
          (by positivity)
      · have hshift : Tendsto (fun M : ℕ ↦ r ^ (M - M_base)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos hr_lt).comp
            (tendsto_sub_atTop_nat M_base)
        simpa using
          (hshift.const_mul (∏ k ∈ Finset.range M_base, ‖aptC1 A B (aSeq k) b q‖)).mul_const
            (max 0 (C_L + C_1 + C_2))
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hprod_zero)

end Papers.arxiv_2603_13915
