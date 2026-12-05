module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Dense ascending waves: A
   resolution of the Alon-Spencer conjecture", arXiv:2608.21675,
   https://arxiv.org/abs/2608.21675. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21675.Waves

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Alon–Spencer Upper Bound for Dense Ascending Waves

This module formalizes the Alon–Spencer (1989) upper bound $g(n) \le C (\log n)^2$ cited in
Section 1 and used in Corollary 4.4 of
Yaping Mao's paper *Dense ascending waves: A resolution of the Alon–Spencer conjecture*
(`arXiv:2608.21675`).

## Main declarations

* `Papers.arxiv_2608_21675.alon_spencer_upper_bound`: unconditional proof that there exists an
  absolute constant $C > 0$ such that $g(n) \le C (\log n)^2$ for all $n \ge 2$.

## Source correspondence

* Section 1 and Section 4: matching
  upper bound $g(n) \le C (\log n)^2$ of Alon and Spencer (1989).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

private def dyadicDeletedBlock (n r B : ℕ) : Finset ℤ :=
  (IccOne n).filter fun x ↦ x.natAbs % (B * 2 ^ r) < 2 ^ r

private lemma card_mod_le_Icc (n r B : ℕ) (hB : 1 ≤ B) :
    ((Finset.Icc 1 n).filter fun m ↦ m % (B * 2 ^ r) < 2 ^ r).card ≤
      (n / (B * 2 ^ r) + 1) * 2 ^ r := by
  have hmod_pos : 0 < B * 2 ^ r := Nat.mul_pos hB (Nat.two_pow_pos r)
  have hsub :
      ((Finset.Icc 1 n).filter fun m ↦ m % (B * 2 ^ r) < 2 ^ r) ⊆
        (Finset.range (n / (B * 2 ^ r) + 1)).biUnion fun q ↦
          (Finset.range (2 ^ r)).image fun rem ↦ q * (B * 2 ^ r) + rem := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨m / (B * 2 ^ r), ?_, m % (B * 2 ^ r), hm.2, Nat.div_add_mod' m (B * 2 ^ r)⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
  calc
    ((Finset.Icc 1 n).filter fun m ↦ m % (B * 2 ^ r) < 2 ^ r).card ≤
        ((Finset.range (n / (B * 2 ^ r) + 1)).biUnion fun q ↦
          (Finset.range (2 ^ r)).image fun rem ↦ q * (B * 2 ^ r) + rem).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (n / (B * 2 ^ r) + 1),
          ((Finset.range (2 ^ r)).image fun rem ↦ q * (B * 2 ^ r) + rem).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (n / (B * 2 ^ r) + 1), 2 ^ r := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      calc
        ((Finset.range (2 ^ r)).image fun rem ↦ q * (B * 2 ^ r) + rem).card ≤
            (Finset.range (2 ^ r)).card := Finset.card_image_le
        _ = 2 ^ r := Finset.card_range _
    _ = (n / (B * 2 ^ r) + 1) * 2 ^ r := by
      simp [Finset.sum_const, Finset.card_range]

private lemma card_dyadicDeletedBlock_le (n r B : ℕ) (hB : 1 ≤ B) :
    (dyadicDeletedBlock n r B).card ≤ n / B + 2 ^ r := by
  have hsub :
      (dyadicDeletedBlock n r B).image Int.natAbs ⊆
        (Finset.Icc 1 n).filter fun m ↦ m % (B * 2 ^ r) < 2 ^ r := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    simp only [dyadicDeletedBlock, Finset.mem_filter, mem_iccOne] at hx
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, hx.2⟩
  have hinj : Set.InjOn Int.natAbs (dyadicDeletedBlock n r B : Set ℤ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, dyadicDeletedBlock, Finset.mem_filter, mem_iccOne] at hx hy
    omega
  calc
    (dyadicDeletedBlock n r B).card =
        ((dyadicDeletedBlock n r B).image Int.natAbs).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 n).filter fun m ↦ m % (B * 2 ^ r) < 2 ^ r).card :=
      Finset.card_le_card hsub
    _ ≤ (n / (B * 2 ^ r) + 1) * 2 ^ r := card_mod_le_Icc n r B hB
    _ = (n / (B * 2 ^ r)) * 2 ^ r + 2 ^ r := by ring
    _ ≤ n / B + 2 ^ r := by
      gcongr
      rw [Nat.le_div_iff_mul_le hB]
      calc
        n / (B * 2 ^ r) * 2 ^ r * B = n / (B * 2 ^ r) * (B * 2 ^ r) := by ring
        _ ≤ n := Nat.div_mul_le_self n (B * 2 ^ r)

private lemma exists_multiple_in_block (a M : ℕ) (hM : 1 ≤ M) :
    ∃ y : ℕ, a ≤ y ∧ y < a + M ∧ y % M = 0 := by
  by_cases ha : a % M = 0
  · exact ⟨a, le_rfl, by omega, ha⟩
  · refine ⟨a + (M - a % M), by omega, by omega, ?_⟩
    have hlt : a % M < M := Nat.mod_lt a hM
    have hdiv := Nat.div_add_mod a M
    have heq : a + (M - a % M) = M * (a / M + 1) := by
      rw [mul_add, mul_one]
      omega
    rw [heq, Nat.mul_mod_right]

private lemma steps_in_dyadic_band_le
    {n r B : ℕ} (hB : 1 ≤ B)
    {A : Finset ℤ}
    (hA_avoid : ∀ x ∈ A, x ∉ dyadicDeletedBlock n (r + 1) B)
    (hA_sub : A ⊆ IccOne n)
    {xs : List ℤ} (hxs_A : ∀ x ∈ xs, x ∈ A) (hxs_wave : IsAscendingWave xs) :
    ((Finset.range (xs.length - 1)).filter fun t ↦
      (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧ xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ)).card ≤
      2 * B := by
  set S := (Finset.range (xs.length - 1)).filter fun t ↦
    (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧ xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ)
  by_contra hgt
  push Not at hgt
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set t₀ := S.min' hS_ne
  set t₁ := S.max' hS_ne
  have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hS_ne
  have ht₁_mem : t₁ ∈ S := Finset.max'_mem S hS_ne
  have ht₀_lt : t₀ + 1 < xs.length := by
    have := (Finset.mem_filter.mp ht₀_mem).1
    simp only [Finset.mem_range] at this
    omega
  have ht₁_lt : t₁ + 1 < xs.length := by
    have := (Finset.mem_filter.mp ht₁_mem).1
    simp only [Finset.mem_range] at this
    omega
  have hS_sub : S ⊆ Finset.Icc t₀ t₁ := fun t ht ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le S t ht, Finset.le_max' S t ht⟩
  have hcard_le : S.card ≤ t₁ - t₀ + 1 := by
    have := Nat.card_Icc t₀ t₁
    have hle := Finset.card_le_card hS_sub
    omega
  have hspan_idx : t₀ + 2 * B ≤ t₁ := by omega
  have hdiff_ge : ∀ t : ℕ, t₀ ≤ t → t ≤ t₁ → (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! := by
    intro t hlo hhi
    have ht_lt : t + 1 < xs.length := by omega
    have h0 := (Finset.mem_filter.mp ht₀_mem).2.1
    rw [getElem!_pos xs t₀ (by omega), getElem!_pos xs (t₀ + 1) ht₀_lt] at h0
    rw [getElem!_pos xs t (by omega), getElem!_pos xs (t + 1) ht_lt]
    exact le_trans h0 (hxs_wave.diff_mono hlo ht_lt)
  have htel : ∀ k : ℕ, (hk : t₀ + k < xs.length) →
      xs[t₀] + (k : ℤ) * (2 ^ r : ℤ) ≤ xs[t₀ + k] := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk1 : t₀ + k < xs.length := by omega
      have hstep : (2 ^ r : ℤ) ≤ xs[t₀ + k + 1] - xs[t₀ + k] := by
        by_cases hle : t₀ + k ≤ t₁
        · have h := hdiff_ge (t₀ + k) (by omega) hle
          rw [getElem!_pos xs (t₀ + k) hk1, getElem!_pos xs (t₀ + k + 1) hk] at h
          exact h
        · have h := hdiff_ge t₁ (by omega) le_rfl
          rw [getElem!_pos xs t₁ (by omega), getElem!_pos xs (t₁ + 1) ht₁_lt] at h
          have ht1_le : t₁ ≤ t₀ + k := by omega
          exact le_trans h (hxs_wave.diff_mono ht1_le hk)
      have ih' := ih hk1
      have hidx_eq : xs[t₀ + (k + 1)] = xs[t₀ + k + 1] := by congr 1
      rw [hidx_eq]
      push_cast
      linarith
  have hspan_val : xs[t₀] + (B : ℤ) * (2 ^ (r + 1) : ℤ) ≤ xs[t₁] := by
    have h1 := htel (2 * B) (by omega)
    have h2 : xs[t₀ + 2 * B] ≤ xs[t₁] := hxs_wave.getElem_le hspan_idx (by omega)
    have hpow : ((2 * B : ℕ) : ℤ) * (2 ^ r : ℤ) = (B : ℤ) * (2 ^ (r + 1) : ℤ) := by
      push_cast
      rw [pow_succ']
      ring
    linarith
  have hx₀_A : xs[t₀] ∈ A := hxs_A _ (List.getElem_mem _)
  have hx₁_A : xs[t₁] ∈ A := hxs_A _ (List.getElem_mem _)
  have hx₀_bounds := mem_iccOne.mp (hA_sub hx₀_A)
  have hx₁_bounds := mem_iccOne.mp (hA_sub hx₁_A)
  set a := xs[t₀].natAbs
  have ha_eq : (a : ℤ) = xs[t₀] := Int.natAbs_of_nonneg (by omega)
  set M := B * 2 ^ (r + 1)
  have hM_pos : 1 ≤ M := Nat.mul_pos hB (Nat.two_pow_pos (r + 1))
  have hM_eq : (M : ℤ) = (B : ℤ) * (2 ^ (r + 1) : ℤ) := by
    dsimp only [M]
    push_cast
    rfl
  obtain ⟨y, hay, hy_lt, hy_mod⟩ := exists_multiple_in_block a M hM_pos
  have hy_lo_z : xs[t₀] ≤ (y : ℤ) := by
    have : (a : ℤ) ≤ (y : ℤ) := Nat.cast_le.mpr hay
    omega
  have hy_hi_z : (y : ℤ) < xs[t₀] + (M : ℤ) := by
    have : (y : ℤ) < ((a + M : ℕ) : ℤ) := Nat.cast_lt.mpr hy_lt
    push_cast at this
    omega
  have hy_in_del : ∀ d : ℕ, d < 2 ^ (r + 1) → ((y + d : ℕ) : ℤ) ∈ IccOne n →
      ((y + d : ℕ) : ℤ) ∈ dyadicDeletedBlock n (r + 1) B := by
    intro d hd hmem_icc
    simp only [dyadicDeletedBlock, Finset.mem_filter, Int.natAbs_natCast]
    refine ⟨hmem_icc, ?_⟩
    have hltM : d < M := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ hB)
    rw [Nat.add_mod, hy_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hltM]
    exact hd
  have hy_not_A : ∀ d : ℕ, d < 2 ^ (r + 1) → ((y + d : ℕ) : ℤ) ∉ A :=
    fun d hd hmem ↦ hA_avoid _ hmem (hy_in_del d hd (hA_sub hmem))
  have h_exists_cross :
      ∃ u : ℕ, t₀ ≤ u ∧ u < t₁ ∧ xs[u]! < (y : ℤ) ∧ (y + 2 ^ (r + 1) : ℤ) ≤ xs[u + 1]! := by
    have h_not_all : ¬ ∀ u : ℕ, t₀ ≤ u → u ≤ t₁ → xs[u]! < (y : ℤ) := by
      intro hall
      have h := hall t₁ (by omega) le_rfl
      rw [getElem!_pos xs t₁ (by omega)] at h
      have h2B : ((2 ^ (r + 1) : ℕ) : ℤ) ≤ (M : ℤ) := by
        have : 2 ^ (r + 1) ≤ B * 2 ^ (r + 1) := Nat.le_mul_of_pos_left _ hB
        exact_mod_cast this
      omega
    push Not at h_not_all
    rcases h_not_all with ⟨v, hv_lo, hv_hi, hv_ge⟩
    suffices hstep_find : ∀ k : ℕ, t₀ + k ≤ t₁ → (y : ℤ) ≤ xs[t₀ + k]! →
        ∃ u : ℕ, t₀ ≤ u ∧ u < t₁ ∧ xs[u]! < (y : ℤ) ∧ (y + 2 ^ (r + 1) : ℤ) ≤ xs[u + 1]! by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv_lo
      exact hstep_find k hv_hi hv_ge
    intro k
    induction k with
    | zero =>
      intro _ hk0
      simp only [Nat.add_zero] at hk0
      rw [getElem!_pos xs t₀ (by omega)] at hk0
      have h0_not := hy_not_A 0 (Nat.two_pow_pos (r + 1))
      simp only [Nat.add_zero] at h0_not
      have hy_eq : (y : ℤ) = xs[t₀] := by omega
      exact absurd (hy_eq ▸ hx₀_A) h0_not
    | succ k ih =>
      intro hk_hi hk_ge
      by_cases hprev : (y : ℤ) ≤ xs[t₀ + k]!
      · exact ih (by omega) hprev
      · push Not at hprev
        have heq_idx : t₀ + (k + 1) = t₀ + k + 1 := by omega
        rw [heq_idx] at hk_ge
        refine ⟨t₀ + k, by omega, by omega, hprev, ?_⟩
        rw [getElem!_pos xs (t₀ + k + 1) (by omega)] at hk_ge ⊢
        by_contra hlt_top
        push Not at hlt_top
        have hpow_cast : ((2 ^ (r + 1) : ℕ) : ℤ) = (2 ^ (r + 1) : ℤ) := by push_cast; rfl
        set d := (xs[t₀ + k + 1] - (y : ℤ)).toNat
        have hd_lt : d < 2 ^ (r + 1) := by omega
        have hyd_eq : ((y + d : ℕ) : ℤ) = xs[t₀ + k + 1] := by omega
        exact hy_not_A d hd_lt (hyd_eq ▸ hxs_A _ (List.getElem_mem _))
  rcases h_exists_cross with ⟨u, hu_lo, hu_hi, hu_lt, hu1_ge⟩
  have h_upper := (Finset.mem_filter.mp ht₁_mem).2.2
  rw [getElem!_pos xs t₁ (by omega), getElem!_pos xs (t₁ + 1) ht₁_lt] at h_upper
  have hu_lt_len : u + 1 < xs.length := by omega
  have hmono := hxs_wave.diff_mono (le_of_lt hu_hi) ht₁_lt
  rw [getElem!_pos xs u (by omega)] at hu_lt
  rw [getElem!_pos xs (u + 1) hu_lt_len] at hu1_ge
  omega

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sum_two_pow_range (m : ℕ) : ∑ r ∈ Finset.range m, 2 ^ r = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Unconditional proof of the Alon–Spencer (1989) upper bound $g(n) \le C (\log n)^2$. -/
theorem alon_spencer_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (denseWaveNumber n : ℝ) ≤ C * (Real.log n) ^ 2 := by
  refine ⟨160, by norm_num, fun n hn ↦ ?_⟩
  by_cases hn_small : n < 32
  · have hlog : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog2 := half_le_log_two
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hle_n : (denseWaveNumber n : ℝ) ≤ 32 := by
      have h1 : denseWaveNumber n ≤ n :=
        csSup_le ⟨1, one_mem_denseWaveNumber_set (by omega)⟩ fun k hk ↦ by
          have hfull : HasHalfDensity n (IccOne n) := by
            refine ⟨Finset.Subset.refl _, ?_⟩
            simp only [card_iccOne]
            linarith
          rcases hk (IccOne n) hfull with ⟨xs, hsub, hwave, rfl⟩
          exact le_trans (wave_length_le_card hsub hwave) (le_of_eq (card_iccOne n))
      have h2 : (denseWaveNumber n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
      have h3 : (n : ℝ) ≤ 32 := by exact_mod_cast le_of_lt hn_small
      linarith
    nlinarith
  · push Not at hn_small
    set L := Nat.log 2 n
    have hL5 : 5 ≤ L := by
      have : Nat.log 2 32 ≤ Nat.log 2 n := Nat.log_mono_right hn_small
      have h32 : Nat.log 2 32 = 5 := by decide
      omega
    set B := 8 * (L + 1)
    have hB_pos : 1 ≤ B := by omega
    set del := (Finset.range (L - 2)).biUnion fun r ↦ dyadicDeletedBlock n r B
    set A := IccOne n \ del
    have hdel_card : del.card ≤ ∑ r ∈ Finset.range (L - 2), (n / B + 2 ^ r) :=
      le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun r _ ↦ card_dyadicDeletedBlock_le n r B hB_pos)
    have hsum_bound : ∑ r ∈ Finset.range (L - 2), (n / B + 2 ^ r) ≤ n / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        sum_two_pow_range]
      have h1 : (L - 2) * (n / B) ≤ n / 8 := by
        calc
          (L - 2) * (n / B) ≤ (L + 1) * (n / (8 * (L + 1))) := by gcongr; omega
          _ = (L + 1) * (n / (L + 1) / 8) := by rw [Nat.mul_comm 8 (L + 1), Nat.div_div_eq_div_mul]
          _ ≤ ((L + 1) * (n / (L + 1))) / 8 := Nat.mul_div_le_mul_div_assoc (L + 1) (n / (L + 1)) 8
          _ ≤ n / 8 := Nat.div_le_div_right (Nat.mul_div_le n (L + 1))
      have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ (L - 2) - 1 ≤ n / 4 := by
        have hmul : 4 * 2 ^ (L - 2) = 2 ^ L := by
          have : 2 ^ 2 * 2 ^ (L - 2) = 2 ^ (2 + (L - 2)) := (pow_add 2 2 (L - 2)).symm
          have hadd : 2 + (L - 2) = L := by omega
          rw [hadd] at this
          linarith
        omega
      omega
    have hdel_sub : del ⊆ IccOne n := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
      exact (Finset.mem_filter.mp hxr).1
    have hA_dense : HasHalfDensity n A := by
      rw [hasHalfDensity_iff_two_mul]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hdel_sub, card_iccOne]
      omega
    set K := 16 * (L + 1) ^ 2 + 16
    have hno : ¬ ContainsWaveOfLength A (K + 1) := by
      rintro ⟨xs, hxs_A, hxs_wave, hxs_len⟩
      have havoid : ∀ r < L - 2, ∀ x ∈ A, x ∉ dyadicDeletedBlock n r B := by
        intro r hr x hx hxdel
        have hx_in_del : x ∈ del :=
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, hxdel⟩
        exact (Finset.mem_sdiff.mp hx).2 hx_in_del
      set steps := Finset.range K
      have hstep_pos : ∀ t ∈ steps, 1 ≤ xs[t + 1]! - xs[t]! := by
        intro t ht
        simp only [steps, Finset.mem_range] at ht
        rw [getElem!_pos xs t (by omega), getElem!_pos xs (t + 1) (by omega)]
        have := hxs_wave.getElem_lt (i := t) (j := t + 1) (by omega) (by omega)
        omega
      set largeSteps := steps.filter fun t ↦ (2 ^ (L - 3) : ℤ) ≤ xs[t + 1]! - xs[t]!
      have h_cover : steps ⊆ (Finset.range (L - 3)).biUnion (fun r ↦
          (Finset.range (xs.length - 1)).filter fun t ↦
            (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧ xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ)) ∪
          largeSteps := by
        intro t ht
        simp only [steps, Finset.mem_range] at ht
        simp only [largeSteps, steps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_range]
        have hpow_L3 : ((2 ^ (L - 3) : ℕ) : ℤ) = (2 ^ (L - 3) : ℤ) := by push_cast; rfl
        by_cases hbig : (2 ^ (L - 3) : ℤ) ≤ xs[t + 1]! - xs[t]!
        · exact Or.inr ⟨ht, hbig⟩
        · push Not at hbig
          have hpos := hstep_pos t (Finset.mem_range.mpr ht)
          set d := (xs[t + 1]! - xs[t]!).toNat
          have hd_eq : (d : ℤ) = xs[t + 1]! - xs[t]! := Int.toNat_of_nonneg (by omega)
          have hd_pos : 0 < d := by omega
          have hd_lt : d < 2 ^ (L - 3) := by omega
          set r := Nat.log 2 d
          have hr_lt : r < L - 3 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hd_lt
          refine Or.inl ⟨r, hr_lt, by omega, ?_, ?_⟩
          · have hlo := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
            have : ((2 ^ r : ℕ) : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr hlo
            push_cast at this
            omega
          · have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
            have : (d : ℤ) < ((2 ^ (r + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr hhi
            push_cast at this
            omega
      have h_small_card :
          ((Finset.range (L - 3)).biUnion (fun r ↦
            (Finset.range (xs.length - 1)).filter fun t ↦
              (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧ xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ))).card ≤
            (L - 3) * (2 * B) := by
        calc
          _ ≤ ∑ r ∈ Finset.range (L - 3),
                ((Finset.range (xs.length - 1)).filter fun t ↦
                  (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧
                    xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ Finset.range (L - 3), 2 * B := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr' := Finset.mem_range.mp hr
            exact steps_in_dyadic_band_le hB_pos (havoid (r + 1) (by omega))
              Finset.sdiff_subset hxs_A hxs_wave
          _ = (L - 3) * (2 * B) := by simp [Finset.sum_const, Finset.card_range]
      have h_large_card : largeSteps.card ≤ 15 := by
        by_contra h16
        push Not at h16
        have hsum_diffs : ∑ t ∈ largeSteps, (xs[t + 1]! - xs[t]!) ≤
            ∑ t ∈ Finset.range K, (xs[t + 1]! - xs[t]!) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦ ?_
          have := hstep_pos t ht
          omega
        have htel_sum : ∀ m : ℕ, m ≤ K →
            ∑ t ∈ Finset.range m, (xs[t + 1]! - xs[t]!) = xs[m]! - xs[0]! := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [Finset.sum_range_succ, ihm (by omega)]
            ring
        have hlow : (largeSteps.card : ℤ) * (2 ^ (L - 3) : ℤ) ≤
            ∑ t ∈ largeSteps, (xs[t + 1]! - xs[t]!) := by
          calc
            (largeSteps.card : ℤ) * (2 ^ (L - 3) : ℤ) =
                ∑ _t ∈ largeSteps, (2 ^ (L - 3) : ℤ) := by
              simp [Finset.sum_const]
            _ ≤ ∑ t ∈ largeSteps, (xs[t + 1]! - xs[t]!) :=
              Finset.sum_le_sum fun t ht ↦ (Finset.mem_filter.mp ht).2
        have htelK := htel_sum K le_rfl
        rw [getElem!_pos xs K (by omega), getElem!_pos xs 0 (by omega)] at htelK
        have hx0_mem := mem_iccOne.mp (Finset.sdiff_subset (hxs_A xs[0] (List.getElem_mem _)))
        have hxK_mem := mem_iccOne.mp (Finset.sdiff_subset (hxs_A xs[K] (List.getElem_mem _)))
        have hpow_hi : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        have hpow_16 : 2 ^ 4 * 2 ^ (L - 3) = 2 ^ (L + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hcard16 : (16 : ℤ) ≤ (largeSteps.card : ℤ) := by exact_mod_cast h16
        have hpow_pos : (0 : ℤ) ≤ (2 ^ (L - 3) : ℤ) := by positivity
        have hmul16 : (16 : ℤ) * (2 ^ (L - 3) : ℤ) ≤ (largeSteps.card : ℤ) * (2 ^ (L - 3) : ℤ) :=
          mul_le_mul_of_nonneg_right hcard16 hpow_pos
        have hpow_16_z : (16 : ℤ) * (2 ^ (L - 3) : ℤ) = ((2 ^ (L + 1) : ℕ) : ℤ) := by
          push_cast; linarith
        omega
      have hK_le : K ≤ (L - 3) * (2 * B) + 15 := by
        calc
          K = steps.card := (Finset.card_range K).symm
          _ ≤ ((Finset.range (L - 3)).biUnion (fun r ↦
                (Finset.range (xs.length - 1)).filter fun t ↦
                  (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧
                    xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ)) ∪ largeSteps).card :=
            Finset.card_le_card h_cover
          _ ≤ ((Finset.range (L - 3)).biUnion (fun r ↦
                (Finset.range (xs.length - 1)).filter fun t ↦
                  (2 ^ r : ℤ) ≤ xs[t + 1]! - xs[t]! ∧
                    xs[t + 1]! - xs[t]! < (2 ^ (r + 1) : ℤ))).card + largeSteps.card :=
            Finset.card_union_le _ _
          _ ≤ (L - 3) * (2 * B) + 15 := Nat.add_le_add h_small_card h_large_card
      have hL3 : L - 3 ≤ L + 1 := by omega
      have hmul_le : (L - 3) * (2 * B) ≤ (L + 1) * (2 * B) := Nat.mul_le_mul_right _ hL3
      have hB_exp : (L + 1) * (2 * B) = 16 * (L + 1) ^ 2 := by
        dsimp only [B]
        ring
      omega
    have hg_le : denseWaveNumber n ≤ K := denseWaveNumber_le (by omega) ⟨A, hA_dense, hno⟩
    have hpowL : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpowL
      rwa [Real.log_pow] at this
    have hlog2 := half_le_log_two
    have hL_le : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
    have hL1_le : (L : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have hL5r : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
        linarith
      linarith
    have hK_real : (K : ℝ) ≤ 160 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have h1' : (1 : ℝ) ≤ Real.log (n : ℝ) := by
          have hL5r : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL5
          linarith
        nlinarith
      have hsq : ((L : ℝ) + 1) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 := by
        have hnonneg : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
        nlinarith
      have hK_cast : (K : ℝ) = 16 * ((L : ℝ) + 1) ^ 2 + 16 := by
        dsimp only [K]; push_cast; ring
      linarith
    exact le_trans (Nat.cast_le.mpr hg_le) hK_real

end Papers.arxiv_2608_21675
