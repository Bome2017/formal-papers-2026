module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2605_26051.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2605_26051.Estimates
import Papers.arxiv_2605_26051.SpreadApprox
import Papers.arxiv_2605_26051.Peeling
import Papers.arxiv_2605_26051.GoodSets
import Papers.arxiv_2605_26051.LayerBounds

/-!
# Large-`t` Extremal and Stability Bound for `n^{0.99} < t < n - n^{5/7 + ε}`

Formalizes the Section 6 large-`t` regime (`\label{sec:conclusion}`, lines 2305–2508) of
`permutations_paper_57.tex` (`arXiv:2605.26051v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2605_26051.large_t_not_too_close`: for every `0 < ε < 1 / 2`, there exists an
  explicit vanishing rate `o : ℕ → ℝ` (`o n → 0`) such that for all sufficiently large `n`, all
  `t` with `n ^ (99 / 100) < t < n - n ^ (5 / 7 + ε)`, and every `t`-intersecting permutation
  family `ℱ ⊆ S_n`, we have `#ℱ ≤ maxAkCard n t`, and if `ℱ` is not contained in any two-sided
  translate `σ * akPermFamily n t k * τ` with `k ≤ (n - t) / 2`, then
  `(#ℱ : ℝ) ≤ (1 - Real.exp (-1) + o n) * maxAkCard n t`.

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- Section 6 (`\label{sec:conclusion}`, lines 2305–2508): `large_t_not_too_close`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26051

open Finset Filter

/-! ### 1. Elementary Combinatorial and Analytic Helpers -/

section Helpers

private lemma card_starUnion_peelW_le {n t m j : ℕ}
    {ℱ : Finset (Finset (Fin n × Fin n))} {𝒮 : Finset (Finset (Fin n × Fin n))}
    (hℱ : ℱ ⊆ BooleanFunction.perfectMatchingGraphs n) :
    #(ℱ.starUnion (peelW t m 𝒮 j)) ≤ #(peelW t m 𝒮 j) * (n - (t + j)).factorial := by
  calc #(ℱ.starUnion (peelW t m 𝒮 j))
      ≤ ∑ G ∈ peelW t m 𝒮 j, #(ℱ.starAt G) := card_starUnion_le_sum ℱ (peelW t m 𝒮 j)
    _ ≤ ∑ _G ∈ peelW t m 𝒮 j, (n - (t + j)).factorial :=
        sum_le_sum fun G hG ↦ by
          rw [← card_mem_peelW hG]; exact card_starAt_le_factorial_sub hℱ G
    _ = #(peelW t m 𝒮 j) * (n - (t + j)).factorial := by rw [sum_const, smul_eq_mul]

private lemma ak_term_le_two_mul_maxAkCard {n t j : ℕ} (htjn : t + 2 * j ≤ n) (hj_lt : t + j < n)
    (h4j : 4 * j ≤ n - t) :
    (t.choose j : ℝ) * ((n - t - j).factorial : ℝ) ≤ 2 * (Equiv.Perm.maxAkCard n t : ℝ) := by
  have h1 : (1 / 2 : ℝ) ≤ 1 - (j : ℝ) / ((n - t - j : ℕ) : ℝ) := by
    by_cases hj0 : j = 0
    · subst hj0; rw [Nat.cast_zero, zero_div, sub_zero]; norm_num
    · have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hden_ge : 2 * (j : ℝ) ≤ ((n - t - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * j ≤ n - t - j)
      have hdiv_le : (j : ℝ) / ((n - t - j : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_left hj_pos.le (by positivity) hden_ge).trans_eq (by field_simp)
      linarith
  have h2 := card_akPermFamily_ge htjn hj_lt
  have h3 : ((Equiv.Perm.akPermFamily n t j).card : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := by
    exact_mod_cast Equiv.Perm.card_akPermFamily_le_maxAkCard (by omega : j ≤ (n - t) / 2)
  have hch_le : (t.choose j : ℝ) ≤ ((t + 2 * j).choose j : ℝ) := by
    exact_mod_cast Nat.choose_le_choose j (Nat.le_add_right t (2 * j))
  calc (t.choose j : ℝ) * ((n - t - j).factorial : ℝ)
      = 2 * ((1 / 2 : ℝ) * ((t.choose j : ℝ) * ((n - t - j).factorial : ℝ))) := by ring
    _ ≤ 2 * ((1 - (j : ℝ) / ((n - t - j : ℕ) : ℝ)) *
          (((t + 2 * j).choose j * (n - t - j).factorial : ℕ) : ℝ)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1
          (mul_le_mul_of_nonneg_right hch_le (Nat.cast_nonneg _)) (by positivity) (by linarith))
          (by norm_num)
    _ ≤ 2 * (Equiv.Perm.maxAkCard n t : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num)

private lemma pow_sub_mul_factorial_le (u j : ℕ) (hj : j ≤ u) :
    ((u - j : ℕ) : ℝ) ^ j * ((u - j).factorial : ℝ) ≤ (u.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hju : j ≤ u := by omega
    have hj_pos : 0 < u - j := by omega
    have hsub_le : ((u - (j + 1) : ℕ) : ℝ) ≤ ((u - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : u - (j + 1) ≤ u - j)
    have hfac : ((u - j).factorial : ℝ) = ((u - j : ℕ) : ℝ) * ((u - (j + 1)).factorial : ℝ) := by
      have heq : u - j = (u - (j + 1)) + 1 := by omega
      have hnat : (u - j).factorial = (u - j) * (u - (j + 1)).factorial := by
        conv_lhs => rw [heq, Nat.factorial_succ]
        rw [← heq]
      exact_mod_cast hnat
    calc ((u - (j + 1) : ℕ) : ℝ) ^ (j + 1) * ((u - (j + 1)).factorial : ℝ)
        = ((u - (j + 1) : ℕ) : ℝ) ^ j *
            (((u - (j + 1) : ℕ) : ℝ) * ((u - (j + 1)).factorial : ℝ)) := by
          rw [pow_succ]; ring
      _ ≤ ((u - j : ℕ) : ℝ) ^ j * (((u - j : ℕ) : ℝ) * ((u - (j + 1)).factorial : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le j)
            (mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = ((u - j : ℕ) : ℝ) ^ j * ((u - j).factorial : ℝ) := by rw [← hfac]
      _ ≤ (u.factorial : ℝ) := ih hju

private lemma sum_Ioc_half_pow_eq {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      have hsplit : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hsplit, sum_insert hnot, ih hab', pow_succ]; ring

private lemma sum_Ioc_half_pow_le (a b : ℕ) :
    ∑ j ∈ Finset.Ioc a b, (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · rw [sum_Ioc_half_pow_eq hab]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b by positivity]
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, sum_empty]; positivity

private lemma log_le_rpow_div_self {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  rw [le_div_iff₀ hc, mul_comm, ← Real.log_rpow hx]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)]

private lemma eventually_nat_le_two_pow_floor {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ) →
      (n : ℝ) ≤ (2 : ℝ) ^ Nat.floor ((t : ℝ) ^ (2 / 7 - ε / 2)) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_lt_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_three] : Real.exp 1 < (2 : ℝ) ^ 2)
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h; linarith
  have h120 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 120 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 120)).comp tendsto_natCast_atTop_atTop
  have h30 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 30 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    h120.eventually_ge_atTop (160 : ℝ),
    h30.eventually_ge_atTop (4 : ℝ)] with n hn1 hn120 hn30
  intro t ht
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ht_pos : (0 : ℝ) < t := (Real.rpow_pos_of_pos hn_pos _).trans ht
  have ht1 : (1 : ℝ) ≤ t :=
    (Real.one_le_rpow hn1_r (by norm_num : (0 : ℝ) ≤ 99 / 100)).trans ht.le
  set K₀ : ℕ := Nat.floor ((t : ℝ) ^ (2 / 7 - ε / 2))
  have hpow30 : (n : ℝ) ^ (1 / 30 : ℝ) < (K₀ : ℝ) + 1 := by
    have hle1 : (n : ℝ) ^ (1 / 30 : ℝ) ≤ (n : ℝ) ^ ((99 / 100 : ℝ) * (1 / 28 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    have hle2 : (n : ℝ) ^ ((99 / 100 : ℝ) * (1 / 28 : ℝ)) ≤ (t : ℝ) ^ (1 / 28 : ℝ) := by
      rw [Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow (by positivity) ht.le (by norm_num)
    have hle3 : (t : ℝ) ^ (1 / 28 : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    exact (hle1.trans (hle2.trans hle3)).trans_lt (Nat.lt_floor_add_one _)
  have hlog_le : Real.log (n : ℝ) ≤ (K₀ : ℝ) * Real.log 2 := by
    have hlog_n : Real.log (n : ℝ) ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := by
      have h := log_le_rpow_div_self hn_pos (by norm_num : (0 : ℝ) < 1 / 40)
      linarith
    have h40_mul : 160 * (n : ℝ) ^ (1 / 40 : ℝ) ≤ (n : ℝ) ^ (1 / 30 : ℝ) := by
      calc 160 * (n : ℝ) ^ (1 / 40 : ℝ)
          ≤ (n : ℝ) ^ (1 / 120 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) :=
            mul_le_mul_of_nonneg_right hn120 (by positivity)
        _ = (n : ℝ) ^ ((1 / 120 : ℝ) + 1 / 40) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (1 / 30 : ℝ) := by congr 1; norm_num
    have hK_ge : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) ≤ (1 / 2 : ℝ) * (K₀ : ℝ) := by linarith
    have hK_nonneg : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
    calc Real.log (n : ℝ) ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := hlog_n
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 30 : ℝ) := by linarith
      _ ≤ (1 / 2 : ℝ) * (K₀ : ℝ) := hK_ge
      _ ≤ (K₀ : ℝ) * Real.log 2 := by nlinarith
  rw [← Real.log_pow] at hlog_le
  exact (Real.log_le_log_iff hn_pos (by positivity)).mp hlog_le

private lemma card_peelW_inter_powerset_le_of_not_isPartialPerm {n t m k : ℕ}
    {𝒮 : Finset (Finset (Fin n × Fin n))} {T : Finset (Fin n × Fin n)}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hT_card : #T = t + 2 * k) (hT_not : ¬ T.IsPartialPerm n)
    (h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm n) :
    (#(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) : ℝ) ≤
      (2 * (k : ℝ) / (t : ℝ)) * ((t + 2 * k).choose k : ℝ) := by
  classical
  have hnot_inj := mt Finset.isPartialPerm_iff_inj.mpr hT_not
  push Not at hnot_inj
  obtain ⟨x, hxT, y, hyT, hxy⟩ := hnot_inj
  have hne : x ≠ y := by
    intro he
    subst he
    have h1 : x.1 = x.1 → x = x := fun _ ↦ rfl
    exact (hxy h1).2 rfl
  have hcoord : x.1 = y.1 ∨ x.2 = y.2 := by
    by_cases h1 : x.1 = y.1
    · exact Or.inl h1
    · exact Or.inr (hxy (fun h ↦ absurd h h1)).1
  let good : Finset (Finset (Fin n × Fin n)) :=
    (T.powersetCard (t + k)).filter fun G ↦ ¬ (x ∈ G ∧ y ∈ G)
  let bad : Finset (Finset (Fin n × Fin n)) :=
    (T.powersetCard (t + k)).filter fun G ↦ x ∈ G ∧ y ∈ G
  have hsub : peelW t m 𝒮 k ∩ T.powersetCard (t + k) ⊆ good := fun G hG ↦ by
    obtain ⟨hGW, hGT⟩ := mem_inter.mp hG
    refine mem_filter.mpr ⟨hGT, fun ⟨hxG, hyG⟩ ↦ ?_⟩
    have hG_inj :=
      Finset.isPartialPerm_iff_inj.mp (forall_isPartialPerm_peelW h𝒮_perm k G hGW) x hxG y hyG
    rcases hcoord with h1 | h2
    · exact hne (hG_inj.1 h1)
    · exact hne (hG_inj.2 h2)
  let f : Finset (Fin n × Fin n) → Finset (Fin n × Fin n) := fun H ↦ insert x (insert y H)
  have hf_sub : ((T \ {x, y}).powersetCard (t + k - 2)).image f ⊆ bad := fun G hG ↦ by
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hG
    obtain ⟨hHT, hHcard⟩ := mem_powersetCard.mp hH
    have hxH : x ∉ H := fun h ↦ (mem_sdiff.mp (hHT h)).2 (mem_insert_self x {y})
    have hyH : y ∉ H := fun h ↦ (mem_sdiff.mp (hHT h)).2 (mem_insert_of_mem (mem_singleton_self y))
    have hx_ins : x ∉ insert y H := fun h ↦
      (mem_insert.mp h).elim hne hxH
    have hf_subT : f H ⊆ T :=
      insert_subset_iff.mpr ⟨hxT, insert_subset_iff.mpr ⟨hyT, hHT.trans sdiff_subset⟩⟩
    have hf_card : #(f H) = t + k := by
      dsimp [f]
      rw [card_insert_of_notMem hx_ins, card_insert_of_notMem hyH, hHcard]
      omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hf_subT, hf_card⟩,
      mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hf_inj : Set.InjOn f
      (((T \ {x, y}).powersetCard (t + k - 2) : Finset (Finset (Fin n × Fin n))) :
        Set (Finset (Fin n × Fin n))) := fun H₁ hH₁ H₂ hH₂ hEq ↦ by
    have h₁ := (mem_powersetCard.mp (Finset.mem_coe.mp hH₁)).1
    have h₂ := (mem_powersetCard.mp (Finset.mem_coe.mp hH₂)).1
    have heq_sdiff : f H₁ \ {x, y} = f H₂ \ {x, y} := congrArg (· \ {x, y}) hEq
    have hs1 : f H₁ \ {x, y} = H₁ := by
      ext z
      rw [Finset.mem_sdiff]
      simp only [f, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hz, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact hz
      · intro hz
        have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp (h₁ hz)).2 (by simp [h])
        have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp (h₁ hz)).2 (by simp [h])
        exact ⟨Or.inr (Or.inr hz), fun h ↦ h.elim hzx hzy⟩
    have hs2 : f H₂ \ {x, y} = H₂ := by
      ext z
      rw [Finset.mem_sdiff]
      simp only [f, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hz, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact hz
      · intro hz
        have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp (h₂ hz)).2 (by simp [h])
        have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp (h₂ hz)).2 (by simp [h])
        exact ⟨Or.inr (Or.inr hz), fun h ↦ h.elim hzx hzy⟩
    rw [hs1, hs2] at heq_sdiff; exact heq_sdiff
  have hT_sdiff : #(T \ {x, y}) = t + 2 * k - 2 := by
    have hpair_sub : ({x, y} : Finset (Fin n × Fin n)) ⊆ T :=
      insert_subset_iff.mpr ⟨hxT, singleton_subset_iff.mpr hyT⟩
    rw [card_sdiff_of_subset hpair_sub, card_pair hne, hT_card]
  have hbad_ge : (t + 2 * k - 2).choose k ≤ #bad := by
    calc (t + 2 * k - 2).choose k
        = (t + 2 * k - 2).choose (t + k - 2) := by
          rw [← Nat.choose_symm (by omega : t + k - 2 ≤ t + 2 * k - 2)]
          congr 1; omega
      _ = #((T \ {x, y}).powersetCard (t + k - 2)) := by rw [card_powersetCard, hT_sdiff]
      _ = (((T \ {x, y}).powersetCard (t + k - 2)).image f).card :=
          (card_image_of_injOn hf_inj).symm
      _ ≤ #bad := card_le_card hf_sub
  have hsum_eq : #good + #bad = (t + 2 * k).choose k := by
    have := card_filter_add_card_filter_not (s := T.powersetCard (t + k)) (fun G ↦ x ∈ G ∧ y ∈ G)
    rw [card_powersetCard, hT_card, ← Nat.choose_symm (by omega : t + k ≤ t + 2 * k),
      show t + 2 * k - (t + k) = k by omega] at this
    change #bad + #good = (t + 2 * k).choose k at this; omega
  have hgood_le : #good ≤ (t + 2 * k).choose k - (t + 2 * k - 2).choose k := by omega
  set M : ℕ := t + 2 * k
  have hM2 : 2 ≤ M := by omega
  have hpas1 : M.choose k = (M - 1).choose k + (M - 1).choose (k - 1) := by
    have h1 := Nat.choose_succ_succ (M - 1) (k - 1)
    rw [show (M - 1).succ = M by omega, show (k - 1).succ = k by omega, add_comm] at h1
    exact h1
  have hpas2 : (M - 1).choose k = (M - 2).choose k + (M - 2).choose (k - 1) := by
    have h2 := Nat.choose_succ_succ (M - 2) (k - 1)
    rw [show (M - 2).succ = M - 1 by omega, show (k - 1).succ = k by omega, add_comm] at h2
    exact h2
  have hmono : (M - 2).choose (k - 1) ≤ (M - 1).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hnat_le : #(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) ≤ 2 * (M - 1).choose (k - 1) :=
    (card_le_card hsub).trans (hgood_le.trans (by omega))
  have hmul_eq : M * (M - 1).choose (k - 1) = k * M.choose k := by
    have h := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
    rw [show (M - 1) + 1 = M by omega, show (k - 1) + 1 = k by omega] at h
    linarith [h]
  have hmul_real : (M : ℝ) * ((M - 1).choose (k - 1) : ℝ) = (k : ℝ) * (M.choose k : ℝ) := by
    exact_mod_cast hmul_eq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_le_M : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : t ≤ M)
  calc (#(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) : ℝ)
      ≤ 2 * ((M - 1).choose (k - 1) : ℝ) := by exact_mod_cast hnat_le
    _ = 2 * ((k : ℝ) / (M : ℝ)) * (M.choose k : ℝ) := by
        have hkm : ((M - 1).choose (k - 1) : ℝ) = (k : ℝ) / (M : ℝ) * (M.choose k : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hM_pos.ne']
          linarith [hmul_real]
        rw [hkm]; ring
    _ ≤ (2 * (k : ℝ) / (t : ℝ)) * (M.choose k : ℝ) := by
        have hdiv : (k : ℝ) / (M : ℝ) ≤ (k : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht_pos ht_le_M
        have h2 : 2 * ((k : ℝ) / (M : ℝ)) ≤ 2 * (k : ℝ) / (t : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)

end Helpers

/-! ### 2. Layer Sums and Stability Helpers -/

section LayerSums

private lemma nonheavy_layers_sum_le {ε : ℝ} (hε0 : 0 < ε)
    {n t m K₀ : ℕ} {ℱ_G 𝒮 : Finset (Finset (Fin n × Fin n))} {J : Finset ℕ}
    (hn1 : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t < n) (hu20 : 20 ≤ n - t)
    (htu_sq : 100 * t ≤ (n - t) ^ 2) (hnt_pow : (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ))
    (hnu_pow : (n : ℝ) ^ (5 / 7 + ε) < ((n - t : ℕ) : ℝ)) (hK₀_le : K₀ ≤ (n - t) / 10)
    (hℱ : ℱ_G ⊆ BooleanFunction.perfectMatchingGraphs n) (hJ_sub : J ⊆ Finset.range (K₀ + 1))
    (hJ_le : ∀ j ∈ J, (#(peelW t m 𝒮 j) : ℝ) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose j : ℝ)) :
    ∑ j ∈ J, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
      40 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) *
        (Equiv.Perm.maxAkCard n t : ℝ) := by
  set u : ℕ := n - t
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hJ_rng : J ⊆ Finset.range (u / 10 + 1) :=
    hJ_sub.trans (Finset.range_mono (by omega))
  have hsup_le : (Finset.range (u / 10 + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ akTerm t u j) ≤ 2 * (Equiv.Perm.maxAkCard n t : ℝ) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ u / 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [akTerm_apply]
    exact ak_term_le_two_mul_maxAkCard (by omega) (by omega) (by omega)
  have hsum_ak := sum_akTerm_le_sup_div_ten ht1 hu20 htu_sq
  have hterm_le : ∀ j ∈ J, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
      (t : ℝ) ^ (-(1 / 7 : ℝ)) * akTerm t u j := fun j hj ↦ by
    have h1 : (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
        (#(peelW t m 𝒮 j) : ℝ) * ((u - j).factorial : ℝ) := by
      have := card_starUnion_peelW_le (t := t) (m := m) (j := j) (𝒮 := 𝒮) hℱ
      rw [Nat.sub_add_eq] at this
      exact_mod_cast this
    calc (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ)
        ≤ (#(peelW t m 𝒮 j) : ℝ) * ((u - j).factorial : ℝ) := h1
      _ ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose j : ℝ) * ((u - j).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (hJ_le j hj) (Nat.cast_nonneg _)
      _ = (t : ℝ) ^ (-(1 / 7 : ℝ)) * akTerm t u j := by rw [akTerm_apply]; ring
  have hsum_step : ∑ j ∈ J, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
      40 * ((t : ℝ) ^ (-(1 / 7 : ℝ)) * Real.sqrt ((t : ℝ) / u) + (t : ℝ) ^ (-(1 / 7 : ℝ))) *
        (Equiv.Perm.maxAkCard n t : ℝ) := by
    calc ∑ j ∈ J, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ)
        ≤ ∑ j ∈ J, (t : ℝ) ^ (-(1 / 7 : ℝ)) * akTerm t u j := sum_le_sum hterm_le
      _ ≤ ∑ j ∈ Finset.range (u / 10 + 1), (t : ℝ) ^ (-(1 / 7 : ℝ)) * akTerm t u j :=
          sum_le_sum_of_subset_of_nonneg hJ_rng
            (fun j _ _ ↦ mul_nonneg (by positivity) (akTerm_nonneg t u j))
      _ = (t : ℝ) ^ (-(1 / 7 : ℝ)) * ∑ j ∈ Finset.range (u / 10 + 1), akTerm t u j :=
          (mul_sum _ _ _).symm
      _ ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) *
            (20 * (Real.sqrt ((t : ℝ) / u) + 1) * (2 * (Equiv.Perm.maxAkCard n t : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hsum_ak.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))) (by positivity)
      _ = 40 * ((t : ℝ) ^ (-(1 / 7 : ℝ)) * Real.sqrt ((t : ℝ) / u) + (t : ℝ) ^ (-(1 / 7 : ℝ))) *
            (Equiv.Perm.maxAkCard n t : ℝ) := by ring
  have htu_rpow : (t : ℝ) ^ (5 / 7 + ε) ≤ (u : ℝ) := by
    have htn_r : (t : ℝ) ≤ n := by exact_mod_cast htn.le
    exact (Real.rpow_le_rpow ht_pos.le htn_r (by linarith)).trans hnu_pow.le
  have hsqrt_le : (t : ℝ) ^ (-(1 / 7 : ℝ)) * Real.sqrt ((t : ℝ) / u) ≤
      (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) := by
    have hdiv_le : (t : ℝ) / u ≤ (t : ℝ) / (t : ℝ) ^ (5 / 7 + ε) :=
      div_le_div_of_nonneg_left ht_pos.le (Real.rpow_pos_of_pos ht_pos _) htu_rpow
    have hdiv_eq : (t : ℝ) / (t : ℝ) ^ (5 / 7 + ε) = (t : ℝ) ^ (1 - (5 / 7 + ε)) := by
      nth_rw 1 [← Real.rpow_one (t : ℝ), ← Real.rpow_sub ht_pos]
    have h1 : Real.sqrt ((t : ℝ) / u) ≤ (t : ℝ) ^ ((1 - (5 / 7 + ε)) * (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      calc ((t : ℝ) / u) ^ (1 / 2 : ℝ)
          ≤ ((t : ℝ) / (t : ℝ) ^ (5 / 7 + ε)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
        _ = ((t : ℝ) ^ (1 - (5 / 7 + ε))) ^ (1 / 2 : ℝ) := by rw [hdiv_eq]
        _ = (t : ℝ) ^ ((1 - (5 / 7 + ε)) * (1 / 2 : ℝ)) := (Real.rpow_mul ht_pos.le _ _).symm
    have h2 : (t : ℝ) ^ (-(1 / 7 : ℝ)) * Real.sqrt ((t : ℝ) / u) ≤ (t : ℝ) ^ (-(ε / 2)) := by
      calc (t : ℝ) ^ (-(1 / 7 : ℝ)) * Real.sqrt ((t : ℝ) / u)
          ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t : ℝ) ^ ((1 - (5 / 7 + ε)) * (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (t : ℝ) ^ (-(1 / 7 : ℝ) + (1 - (5 / 7 + ε)) * (1 / 2 : ℝ)) :=
            (Real.rpow_add ht_pos _ _).symm
        _ = (t : ℝ) ^ (-(ε / 2)) := by congr 1; ring
    have h3 : (t : ℝ) ^ (-(ε / 2)) ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) := by
      rw [show -((99 / 100 : ℝ) * (ε / 2)) = (99 / 100 : ℝ) * (-(ε / 2)) by ring,
        Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnt_pow.le (by linarith)
    exact h2.trans h3
  have ht17_le : (t : ℝ) ^ (-(1 / 7 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have h1 : (t : ℝ) ^ (-(1 / 7 : ℝ)) ≤ ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(1 / 7 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnt_pow.le (by norm_num)
    have h2 : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(1 / 7 : ℝ)) =
        (n : ℝ) ^ ((99 / 100 : ℝ) * (-(1 / 7 : ℝ))) := (Real.rpow_mul hn_pos.le _ _).symm
    have h3 : (n : ℝ) ^ ((99 / 100 : ℝ) * (-(1 / 7 : ℝ))) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    exact h1.trans (h2 ▸ h3)
  refine hsum_step.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hsqrt_le ht17_le |>.trans_eq (add_comm _ _))
      (by norm_num)) (Nat.cast_nonneg _)

private lemma high_layers_sum_le {n t m K₀ : ℕ}
    {ℱ_G 𝒮 : Finset (Finset (Fin n × Fin n))}
    (hn1 : 1 ≤ n) (htn : t ≤ n) (hm_le : m ≤ (n - t) / 1000)
    (hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ K₀) (hℱ : ℱ_G ⊆ BooleanFunction.perfectMatchingGraphs n)
    (hpeelW : ∀ j ∈ Finset.Ioc K₀ m,
      (#(peelW t m 𝒮 j) : ℝ) ≤ (200 * max (j : ℝ) ((t : ℝ) / j)) ^ j)
    (h400 : ∀ j ∈ Finset.Ioc K₀ m, 400 * ((t : ℝ) / j) ≤ (999 / 1000 : ℝ) * ((n - t : ℕ) : ℝ)) :
    ∑ j ∈ Finset.Ioc K₀ m, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
      (n : ℝ) ^ (-(1 / 20 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by
  set u : ℕ := n - t
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hM_ge : ((u.factorial : ℕ) : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := by
    exact_mod_cast Equiv.Perm.factorial_sub_le_maxAkCard htn
  have hterm : ∀ j ∈ Finset.Ioc K₀ m,
      (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
        (1 / 2 : ℝ) ^ j * (Equiv.Perm.maxAkCard n t : ℝ) := fun j hj ↦ by
    have hj_gt : K₀ < j := (mem_Ioc.mp hj).1
    have hj_le_m : j ≤ m := (mem_Ioc.mp hj).2
    have h1000j : 1000 * j ≤ u := by omega
    have hju : j ≤ u := by omega
    have hmax_le : 200 * max (j : ℝ) ((t : ℝ) / j) ≤
        (1 / 2 : ℝ) * ((999 / 1000 : ℝ) * (u : ℝ)) := by
      have hj_ub : 200 * (j : ℝ) ≤ (1 / 2 : ℝ) * ((999 / 1000 : ℝ) * (u : ℝ)) := by
        have : 1000 * (j : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1000j
        linarith
      have htj_ub : 200 * ((t : ℝ) / j) ≤ (1 / 2 : ℝ) * ((999 / 1000 : ℝ) * (u : ℝ)) := by
        have := h400 j hj; linarith
      calc 200 * max (j : ℝ) ((t : ℝ) / j)
          = max (200 * (j : ℝ)) (200 * ((t : ℝ) / j)) := mul_max_of_nonneg _ _ (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((999 / 1000 : ℝ) * (u : ℝ)) := max_le hj_ub htj_ub
    have hu_sub_ge : (999 / 1000 : ℝ) * (u : ℝ) ≤ ((u - j : ℕ) : ℝ) := by
      have : 999 * u ≤ 1000 * (u - j) := by omega
      have : (999 : ℝ) * (u : ℝ) ≤ 1000 * ((u - j : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hfac_prod : ((999 / 1000 : ℝ) * (u : ℝ)) ^ j * ((u - j).factorial : ℝ) ≤
        (u.factorial : ℝ) :=
      calc ((999 / 1000 : ℝ) * (u : ℝ)) ^ j * ((u - j).factorial : ℝ)
          ≤ ((u - j : ℕ) : ℝ) ^ j * ((u - j).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hu_sub_ge j) (Nat.cast_nonneg _)
        _ ≤ (u.factorial : ℝ) := pow_sub_mul_factorial_le u j hju
    have hpow_le : (200 * max (j : ℝ) ((t : ℝ) / j)) ^ j ≤
        (1 / 2 : ℝ) ^ j * ((999 / 1000 : ℝ) * (u : ℝ)) ^ j := by
      have hnn : 0 ≤ 200 * max (j : ℝ) ((t : ℝ) / j) := by positivity
      calc (200 * max (j : ℝ) ((t : ℝ) / j)) ^ j
          ≤ ((1 / 2 : ℝ) * ((999 / 1000 : ℝ) * (u : ℝ))) ^ j :=
            pow_le_pow_left₀ hnn hmax_le j
        _ = (1 / 2 : ℝ) ^ j * ((999 / 1000 : ℝ) * (u : ℝ)) ^ j := mul_pow _ _ j
    have hcard_le : (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
        (#(peelW t m 𝒮 j) : ℝ) * ((u - j).factorial : ℝ) := by
      have := card_starUnion_peelW_le (t := t) (m := m) (j := j) (𝒮 := 𝒮) hℱ
      rw [Nat.sub_add_eq] at this
      exact_mod_cast this
    calc (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ)
        ≤ (#(peelW t m 𝒮 j) : ℝ) * ((u - j).factorial : ℝ) := hcard_le
      _ ≤ (200 * max (j : ℝ) ((t : ℝ) / j)) ^ j * ((u - j).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (hpeelW j hj) (Nat.cast_nonneg _)
      _ ≤ ((1 / 2 : ℝ) ^ j * ((999 / 1000 : ℝ) * (u : ℝ)) ^ j) * ((u - j).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ = (1 / 2 : ℝ) ^ j * (((999 / 1000 : ℝ) * (u : ℝ)) ^ j * ((u - j).factorial : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ j * (u.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_prod (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ j * (Equiv.Perm.maxAkCard n t : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge (by positivity)
  have hhalf_inv : (1 / 2 : ℝ) ^ K₀ ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ^ K₀ = ((2 : ℝ) ^ K₀)⁻¹ := by rw [one_div, inv_pow]
    have h2 : ((2 : ℝ) ^ K₀)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos hpow2
    have h3 : (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (n : ℝ)).symm
    have h4 : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    exact h1 ▸ (h2.trans (h3 ▸ h4))
  calc ∑ j ∈ Finset.Ioc K₀ m, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ)
      ≤ ∑ j ∈ Finset.Ioc K₀ m, (1 / 2 : ℝ) ^ j * (Equiv.Perm.maxAkCard n t : ℝ) :=
        sum_le_sum hterm
    _ = (∑ j ∈ Finset.Ioc K₀ m, (1 / 2 : ℝ) ^ j) * (Equiv.Perm.maxAkCard n t : ℝ) :=
        (sum_mul _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ K₀ * (Equiv.Perm.maxAkCard n t : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_Ioc_half_pow_le K₀ m) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf_inv (Nat.cast_nonneg _)

private lemma not_subset_akPermFamily_real_bound {n t k : ℕ}
    {σ τ : Equiv.Perm (Fin n)} {ℱ : Finset (Equiv.Perm (Fin n))}
    (hn1 : 1 ≤ n) (ht1 : 1 ≤ t) (htn : t < n) (hk2t : 2 * k ≤ t) (h4k : 4 * k ≤ n - t)
    (hk_rpow : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ))
    (hnu_pow : (n : ℝ) ^ (5 / 7 : ℝ) ≤ ((n - t : ℕ) : ℝ))
    (hnt_pow : (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ))
    (hn_small : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 40)
    (hℱ : Equiv.Perm.IsPermTIntersecting t ℱ)
    (hnot : ¬ ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)) :
    ((ℱ ∩ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)).card : ℝ) ≤
      (1 - Real.exp (-1) + 12 * (n : ℝ) ^ (-(1 / 20 : ℝ))) *
        (Equiv.Perm.maxAkCard n t : ℝ) := by
  set u : ℕ := n - t
  set 𝒜' : Finset (Equiv.Perm (Fin n)) :=
    Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)
  set ℱ' : Finset (Equiv.Perm (Fin n)) := Equiv.Perm.translateFamily σ⁻¹ τ⁻¹ ℱ
  have hℱ' : Equiv.Perm.IsPermTIntersecting t ℱ' :=
    (Equiv.Perm.isPermTIntersecting_translateFamily_iff σ⁻¹ τ⁻¹ ℱ).mpr hℱ
  have hnot' : ¬ ℱ' ⊆ Equiv.Perm.akPermFamily n t k := fun hsub ↦ hnot fun π hπ ↦ by
    have hπ' : σ⁻¹ * π * τ⁻¹ ∈ ℱ' := Equiv.Perm.mem_translateFamily_iff.mpr (by simpa [mul_assoc])
    exact Equiv.Perm.mem_translateFamily_iff.mpr (hsub hπ')
  have hcard_eq : (ℱ ∩ 𝒜').card = (ℱ' ∩ Equiv.Perm.akPermFamily n t k).card := by
    refine Finset.card_nbij' (fun π ↦ σ⁻¹ * π * τ⁻¹) (fun π₀ ↦ σ * π₀ * τ) ?_ ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπF, hπA⟩ := mem_inter.mp (Finset.mem_coe.mp hπ)
      rw [Equiv.Perm.mem_translateFamily_iff] at hπA
      exact Finset.mem_coe.mpr (mem_inter.mpr
        ⟨Equiv.Perm.mem_translateFamily_iff.mpr (by simpa [mul_assoc]), hπA⟩)
    · intro π₀ hπ₀
      obtain ⟨hπF, hπA⟩ := mem_inter.mp (Finset.mem_coe.mp hπ₀)
      rw [Equiv.Perm.mem_translateFamily_iff, inv_inv, inv_inv] at hπF
      refine Finset.mem_coe.mpr (mem_inter.mpr ⟨hπF, Equiv.Perm.mem_translateFamily_iff.mpr ?_⟩)
      simpa [mul_assoc] using hπA
    · intro π _; simp [mul_assoc]
    · intro π₀ _; simp [mul_assoc]
  have hkt : k ≤ t := by omega
  have htkn : t + 2 * k ≤ n := by omega
  have htk_lt : t + k < n := by omega
  have hmain := card_inter_akPermFamily_le_of_not_subset ht1 hkt htkn htk_lt hℱ' hnot'
  rw [← hcard_eq] at hmain
  set A : ℝ := ((t + 2 * k).choose k : ℝ) * ((u - k).factorial : ℝ)
  set p : ℝ := (k : ℝ) / ((u - k : ℕ) : ℝ)
  set q₁ : ℝ := 1 / ((u - k + 1 : ℕ) : ℝ)
  set r₁ : ℝ := 2 * (k : ℝ) ^ 2 / ((t : ℝ) - (k : ℝ) + 1)
  set c : ℝ := (t.choose k : ℝ) / ((t + 2 * k).choose k : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hk_le_n27 : (k : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) :=
    hk_rpow.trans (Real.rpow_le_rpow ht_pos.le (by exact_mod_cast htn.le) (by norm_num))
  have huk_ge : (3 / 4 : ℝ) * (u : ℝ) ≤ ((u - k : ℕ) : ℝ) := by
    have : 3 * u ≤ 4 * (u - k) := by omega
    have : (3 : ℝ) * (u : ℝ) ≤ 4 * ((u - k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have huk_pos : (0 : ℝ) < ((u - k : ℕ) : ℝ) := by linarith
  have hp_le : p ≤ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hden_ge : (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ) ≤ ((u - k : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hnu_pow (by norm_num)).trans huk_ge
    have h1 : (k : ℝ) / ((u - k : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 / 7 : ℝ) / ((3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ)) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden_ge).trans
        (div_le_div_of_nonneg_right hk_le_n27 (by positivity))
    have h2 : (n : ℝ) ^ (2 / 7 : ℝ) / ((3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ)) =
        (4 / 3 : ℝ) * (n : ℝ) ^ (-(3 / 7 : ℝ)) := by
      rw [show (-(3 / 7 : ℝ)) = (2 / 7 : ℝ) - (5 / 7 : ℝ) by norm_num, Real.rpow_sub hn_pos]
      ring
    have h3 : (n : ℝ) ^ (-(3 / 7 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by positivity
    linarith [h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by norm_num))]
  have hq_le : q₁ ≤ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have hden : (3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ) ≤ ((u - k + 1 : ℕ) : ℝ) := by
      have hcast : ((u - k : ℕ) : ℝ) ≤ ((u - k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact (mul_le_mul_of_nonneg_left hnu_pow (by norm_num)).trans (huk_ge.trans hcast)
    have h1 : q₁ ≤ ((3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ))⁻¹ :=
      (one_div_le_one_div_of_le (by positivity) hden).trans_eq (one_div _)
    have h2 : ((3 / 4 : ℝ) * (n : ℝ) ^ (5 / 7 : ℝ))⁻¹ = (4 / 3 : ℝ) * (n : ℝ) ^ (-(5 / 7 : ℝ)) := by
      rw [mul_inv, ← Real.rpow_neg hn_pos.le]; ring
    have h3 : (n : ℝ) ^ (-(5 / 7 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by positivity
    linarith [h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by norm_num))]
  have hr_le : r₁ ≤ 4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have htk1 : (1 / 2 : ℝ) * (t : ℝ) ≤ (t : ℝ) - (k : ℝ) + 1 := by
      have : (2 : ℝ) * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hk2t
      linarith
    have hk_sq : (k : ℝ) ^ 2 ≤ (t : ℝ) ^ (4 / 7 : ℝ) := by
      calc (k : ℝ) ^ 2 ≤ ((t : ℝ) ^ (2 / 7 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hk_rpow 2
        _ = (t : ℝ) ^ (4 / 7 : ℝ) := by
            rw [← Real.rpow_natCast ((t : ℝ) ^ (2 / 7 : ℝ)) 2, ← Real.rpow_mul ht_pos.le]
            congr 1; norm_num
    have h1 : r₁ ≤ 4 * (t : ℝ) ^ (-(3 / 7 : ℝ)) := by
      dsimp [r₁]
      calc 2 * (k : ℝ) ^ 2 / ((t : ℝ) - (k : ℝ) + 1)
          ≤ 2 * (k : ℝ) ^ 2 / ((1 / 2 : ℝ) * (t : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) htk1
        _ ≤ 2 * (t : ℝ) ^ (4 / 7 : ℝ) / ((1 / 2 : ℝ) * (t : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) (by positivity)
        _ = 4 * (t : ℝ) ^ (-(3 / 7 : ℝ)) := by
            rw [show (-(3 / 7 : ℝ)) = (4 / 7 : ℝ) - 1 by norm_num, Real.rpow_sub ht_pos,
              Real.rpow_one]
            ring
    have h2 : (t : ℝ) ^ (-(3 / 7 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have ha : (t : ℝ) ^ (-(3 / 7 : ℝ)) ≤ ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(3 / 7 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) hnt_pow.le (by norm_num)
      have hb : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(3 / 7 : ℝ)) =
          (n : ℝ) ^ ((99 / 100 : ℝ) * (-(3 / 7 : ℝ))) := (Real.rpow_mul hn_pos.le _ _).symm
      have hc : (n : ℝ) ^ ((99 / 100 : ℝ) * (-(3 / 7 : ℝ))) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
      exact ha.trans (hb ▸ hc)
    linarith
  have hp_nonneg : 0 ≤ p := by positivity
  have hq_nonneg : 0 ≤ q₁ := by positivity
  have hr_nonneg : 0 ≤ r₁ :=
    div_nonneg (by positivity) (by linarith [show (k : ℝ) ≤ t by exact_mod_cast hkt])
  have hp_half : p ≤ 1 / 2 := by linarith
  have hA_nonneg : 0 ≤ A := by positivity
  have hA_le : A ≤ (1 + 2 * p) * (Equiv.Perm.maxAkCard n t : ℝ) := by
    have h1 : (1 - p) * A ≤ ((Equiv.Perm.akPermFamily n t k).card : ℝ) := by
      have hge := card_akPermFamily_ge htkn htk_lt
      push_cast [mul_assoc] at hge
      exact hge
    have h2 : ((Equiv.Perm.akPermFamily n t k).card : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := by
      exact_mod_cast Equiv.Perm.card_akPermFamily_le_maxAkCard (by omega : k ≤ (n - t) / 2)
    have h3 : (1 - p) * A ≤ (Equiv.Perm.maxAkCard n t : ℝ) := h1.trans h2
    have hinv : (1 - p)⁻¹ ≤ 1 + 2 * p := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    calc A = (1 - p)⁻¹ * ((1 - p) * A) := by
          have : 1 - p ≠ 0 := by linarith
          field_simp
      _ ≤ (1 + 2 * p) * (Equiv.Perm.maxAkCard n t : ℝ) :=
          mul_le_mul hinv h3 (by nlinarith) (by positivity)
  have hc_ge : 1 - r₁ ≤ c := by
    have hch_pos : (0 : ℝ) < ((t + 2 * k).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ t + 2 * k)
    have hexp_le : ((t + 2 * k).choose k : ℝ) ≤ Real.exp r₁ * (t.choose k : ℝ) := by
      have h := choose_add_mul_le_exp_mul hkt 2
      simpa only [Nat.cast_ofNat] using h
    have hinv_le : Real.exp (-r₁) ≤ c := by
      rw [Real.exp_neg]
      calc (Real.exp r₁)⁻¹
          ≤ ((t + 2 * k).choose k : ℝ)⁻¹ * (t.choose k : ℝ) := by
            rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos r₁)]
            calc 1 = ((t + 2 * k).choose k : ℝ)⁻¹ * ((t + 2 * k).choose k : ℝ) :=
                  (inv_mul_cancel₀ hch_pos.ne').symm
              _ ≤ ((t + 2 * k).choose k : ℝ)⁻¹ * (Real.exp r₁ * (t.choose k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by positivity)
              _ = ((t + 2 * k).choose k : ℝ)⁻¹ * (t.choose k : ℝ) * Real.exp r₁ := by ring
        _ = c := by dsimp [c]; ring
    exact (by linarith [Real.add_one_le_exp (-r₁)] : 1 - r₁ ≤ Real.exp (-r₁)).trans hinv_le
  have he_gt : (0.36787944116 : ℝ) < Real.exp (-1) := Real.exp_neg_one_gt_d9
  have he_lt : Real.exp (-1) < 1 := (Real.exp_neg_one_lt_half).trans (by norm_num)
  have hsub_nonneg : 0 ≤ Real.exp (-1) - q₁ - p := by linarith
  have hcoef1 : 1 - (Real.exp (-1) - q₁ - p) * c ≤ 1 - Real.exp (-1) + q₁ + p + r₁ := by
    have h1 : (Real.exp (-1) - q₁ - p) * (1 - r₁) ≤ (Real.exp (-1) - q₁ - p) * c :=
      mul_le_mul_of_nonneg_left hc_ge hsub_nonneg
    nlinarith
  have hcoef_nonneg : 0 ≤ 1 - Real.exp (-1) + q₁ + p + r₁ := by linarith
  have hcoef_le1 : 1 - Real.exp (-1) + q₁ + p + r₁ ≤ 1 := by linarith
  have hprod : (1 - (Real.exp (-1) - q₁ - p) * c) * A ≤
      (1 - Real.exp (-1) + q₁ + 3 * p + r₁) * (Equiv.Perm.maxAkCard n t : ℝ) := by
    have h1 : (1 - (Real.exp (-1) - q₁ - p) * c) * A ≤
        (1 - Real.exp (-1) + q₁ + p + r₁) * A :=
      mul_le_mul_of_nonneg_right hcoef1 hA_nonneg
    have h2 : (1 - Real.exp (-1) + q₁ + p + r₁) * A ≤
        (1 - Real.exp (-1) + q₁ + p + r₁) * ((1 + 2 * p) * (Equiv.Perm.maxAkCard n t : ℝ)) :=
      mul_le_mul_of_nonneg_left hA_le hcoef_nonneg
    have h3 : (1 - Real.exp (-1) + q₁ + p + r₁) * (1 + 2 * p) ≤
        1 - Real.exp (-1) + q₁ + 3 * p + r₁ := by
      have hp_mul : 2 * p * (1 - Real.exp (-1) + q₁ + p + r₁) ≤ 2 * p * 1 :=
        mul_le_mul_of_nonneg_left hcoef_le1 (by positivity)
      linarith
    have hM_nn : (0 : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := Nat.cast_nonneg _
    exact (h1.trans h2).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hM_nn)
  have hfinal_coef : 1 - Real.exp (-1) + q₁ + 3 * p + r₁ ≤
      1 - Real.exp (-1) + 12 * (n : ℝ) ^ (-(1 / 20 : ℝ)) := by linarith
  have hmain' : ((ℱ ∩ 𝒜').card : ℝ) ≤ (1 - (Real.exp (-1) - q₁ - p) * c) * A := by
    have hu_eq : u = n - t := rfl
    calc ((ℱ ∩ 𝒜').card : ℝ)
        ≤ (1 - (Real.exp (-1) - 1 / ((n - t - k + 1 : ℕ) : ℝ) -
            (k : ℝ) / ((n - t - k : ℕ) : ℝ)) *
            ((t.choose k : ℝ) / ((t + 2 * k).choose k : ℝ))) *
            ((t + 2 * k).choose k : ℝ) * ((n - t - k).factorial : ℝ) := hmain
      _ = (1 - (Real.exp (-1) - q₁ - p) * c) * A := by
          dsimp only [A, p, q₁, c, u]; ring
  calc ((ℱ ∩ 𝒜').card : ℝ)
      ≤ (1 - (Real.exp (-1) - q₁ - p) * c) * A := hmain'
    _ ≤ (1 - Real.exp (-1) + q₁ + 3 * p + r₁) * (Equiv.Perm.maxAkCard n t : ℝ) := hprod
    _ ≤ (1 - Real.exp (-1) + 12 * (n : ℝ) ^ (-(1 / 20 : ℝ))) *
          (Equiv.Perm.maxAkCard n t : ℝ) :=
        mul_le_mul_of_nonneg_right hfinal_coef (Nat.cast_nonneg _)

end LayerSums

/-! ### 3. Main Theorem -/

section MainTheorem

private lemma starUnion_inter_powerset_le_of_not_isPartialPerm {n t m k : ℕ}
    {ℱ_G 𝒮 : Finset (Finset (Fin n × Fin n))} {T : Finset (Fin n × Fin n)}
    (hn1 : 1 ≤ n) (ht1 : 1 ≤ t) (hk1 : 1 ≤ k) (htk_lt : t + k < n) (h4k : 4 * k ≤ n - t)
    (hk_27 : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ)) (ht_lb : (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ))
    (hℱ_G_sub : ℱ_G ⊆ BooleanFunction.perfectMatchingGraphs n)
    (h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm n)
    (hT_card : #T = t + 2 * k) (hT_perm : ¬ T.IsPartialPerm n) :
    (#(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) : ℝ) ≤
      4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * (Equiv.Perm.maxAkCard n t : ℝ) := by
  set u : ℕ := n - t
  set M : ℝ := (Equiv.Perm.maxAkCard n t : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hbad_W : (#(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) : ℝ) ≤
      (2 * (k : ℝ) / (t : ℝ)) * ((t + 2 * k).choose k : ℝ) :=
    card_peelW_inter_powerset_le_of_not_isPartialPerm ht1 hk1 hT_card hT_perm h𝒮_perm
  have h1 : (#(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) : ℝ) ≤
      (#(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) : ℝ) * ((u - k).factorial : ℝ) := by
    have hnat : #(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) ≤
        #(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) * (n - (t + k)).factorial := by
      calc #(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k)))
          ≤ ∑ G ∈ peelW t m 𝒮 k ∩ T.powersetCard (t + k), #(ℱ_G.starAt G) :=
            card_starUnion_le_sum _ _
        _ ≤ ∑ _G ∈ peelW t m 𝒮 k ∩ T.powersetCard (t + k), (n - (t + k)).factorial :=
            sum_le_sum fun G hG ↦ by
              rw [← card_mem_peelW (mem_inter.mp hG).1]
              exact card_starAt_le_factorial_sub hℱ_G_sub G
        _ = #(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) * (n - (t + k)).factorial := by
            rw [sum_const, smul_eq_mul]
    rw [Nat.sub_add_eq] at hnat
    exact_mod_cast hnat
  have hA_M : ((t + 2 * k).choose k : ℝ) * ((u - k).factorial : ℝ) ≤ 2 * M := by
    have hge := card_akPermFamily_ge (n := n) (t := t) (k := k) (by omega) htk_lt
    have hle : ((Equiv.Perm.akPermFamily n t k).card : ℝ) ≤ M := by
      change ((Equiv.Perm.akPermFamily n t k).card : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ)
      exact_mod_cast Equiv.Perm.card_akPermFamily_le_maxAkCard (by omega : k ≤ (n - t) / 2)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / ((u - k : ℕ) : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hden : 2 * (k : ℝ) ≤ ((u - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ u - k)
      have hdiv : (k : ℝ) / ((u - k : ℕ) : ℝ) ≤ (k : ℝ) / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_left hk_pos.le (by positivity) hden
      have hdiv2 : (k : ℝ) / (2 * (k : ℝ)) = 1 / 2 := by
        rw [mul_comm (2 : ℝ), ← div_div, div_self hk_pos.ne', one_div]
      linarith only [hdiv, hdiv2]
    have hge1 : (1 - (k : ℝ) / ((u - k : ℕ) : ℝ)) *
        (((t + 2 * k).choose k : ℝ) * ((u - k).factorial : ℝ)) ≤ M := by
      have h0 : (1 - (k : ℝ) / ((u - k : ℕ) : ℝ)) *
          (((t + 2 * k).choose k * (u - k).factorial : ℕ) : ℝ) ≤ M := hge.trans hle
      rwa [Nat.cast_mul] at h0
    have h3 : (0 : ℝ) ≤ ((t + 2 * k).choose k : ℝ) * ((u - k).factorial : ℝ) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hhalf h3
    linarith only [h4, hge1]
  have hkt_le : (k : ℝ) / (t : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have h1' : (k : ℝ) / (t : ℝ) ≤ (t : ℝ) ^ (-(5 / 7 : ℝ)) := by
      calc (k : ℝ) / (t : ℝ)
          ≤ (t : ℝ) ^ (2 / 7 : ℝ) / (t : ℝ) := div_le_div_of_nonneg_right hk_27 ht_pos.le
        _ = (t : ℝ) ^ (-(5 / 7 : ℝ)) := by
            nth_rw 2 [← Real.rpow_one (t : ℝ)]
            rw [← Real.rpow_sub ht_pos]; congr 1; norm_num
    have h2 : (t : ℝ) ^ (-(5 / 7 : ℝ)) ≤ ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(5 / 7 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) ht_lb.le (by norm_num)
    have h3 : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(5 / 7 : ℝ)) =
        (n : ℝ) ^ ((99 / 100 : ℝ) * (-(5 / 7 : ℝ))) := (Real.rpow_mul hn_pos.le _ _).symm
    have h4 : (n : ℝ) ^ ((99 / 100 : ℝ) * (-(5 / 7 : ℝ))) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    exact h1'.trans (h2.trans (h3 ▸ h4))
  calc (#(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) : ℝ)
      ≤ (#(peelW t m 𝒮 k ∩ T.powersetCard (t + k)) : ℝ) * ((u - k).factorial : ℝ) := h1
    _ ≤ (2 * (k : ℝ) / (t : ℝ)) * (((t + 2 * k).choose k : ℝ) * ((u - k).factorial : ℝ)) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbad_W (Nat.cast_nonneg _)
    _ ≤ (2 * (k : ℝ) / (t : ℝ)) * (2 * M) := mul_le_mul_of_nonneg_left hA_M (by positivity)
    _ = 4 * ((k : ℝ) / (t : ℝ)) * M := by ring
    _ ≤ 4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkt_le (by norm_num)) hM_nonneg

/-- **Section 6 large-`t` stability and extremal theorem**: for every `0 < ε < 1 / 2`, there
exists `o : ℕ → ℝ` tending to `0` such that for all sufficiently large `n`, all `t` with
`n ^ (99 / 100) < t < n - n ^ (5 / 7 + ε)`, and every `t`-intersecting family
`ℱ ⊆ Equiv.Perm (Fin n)`:
1. `ℱ.card ≤ Equiv.Perm.maxAkCard n t`;
2. if `ℱ` is not contained in any two-sided translate `σ * akPermFamily n t k * τ` with
   `k ≤ (n - t) / 2`, then `(ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * maxAkCard n t`. -/
theorem large_t_not_too_close {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ,
        (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ) →
        (t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε) →
        ∀ ℱ : Finset (Equiv.Perm (Fin n)), Equiv.Perm.IsPermTIntersecting t ℱ →
          ℱ.card ≤ Equiv.Perm.maxAkCard n t ∧
          ((¬ ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
              ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)) →
            (ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (Equiv.Perm.maxAkCard n t : ℝ)) := by
  let o : ℕ → ℝ := fun n ↦
    100 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))))
  have ho_tend : Tendsto o atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 20 : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (99 / 100 : ℝ) * (ε / 2))).comp
        tendsto_natCast_atTop_atTop
    simpa [o] using (h1.add h2).const_mul 100
  refine ⟨o, ho_tend, ?_⟩
  obtain ⟨r, hr100, hr_lt⟩ := exists_r_ge_and_lt hε0 hε1
  obtain ⟨T_good, hT_good⟩ := exists_good_tuple_peelW hε0 hε1 hr100 hr_lt
  obtain ⟨T_bound, hT_bound⟩ := exists_bound_peelLayer hε0 hr100
  obtain ⟨T_Tk, hT_Tk⟩ := card_starUnion_peelT_sdiff_le hε0 hr100
  set T₀ : ℕ := max 2400 (max T_good (max T_bound T_Tk))
  have hpow99 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (99 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp tendsto_natCast_atTop_atTop
  have hpow130 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 30 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp tendsto_natCast_atTop_atTop
  have hpow37 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7)).comp tendsto_natCast_atTop_atTop
  have hpow_eps : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ho_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    ho_tend.eventually (eventually_lt_nhds (Real.exp_pos (-1))),
    hpow99.eventually_ge_atTop (T₀ : ℝ),
    hpow130.eventually_ge_atTop (2401 : ℝ),
    hpow37.eventually_ge_atTop (10 ^ 5 : ℝ),
    hpow_eps.eventually_ge_atTop (1000 : ℝ),
    eventually_nat_le_two_pow_floor hε0 hε1,
    exists_accurate_spread_approx hε0 hε1,
    eventually_card_peelW_le_two_hundred_pow]
    with n hn2 ho_le ho_exp hT_n hK_n h37_n heps_n hpow2_n hspread hpeel_hi
  intro t ht_lb ht_ub ℱ hℱ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ho_exp' : o n < Real.exp (-1) := ho_exp
  have ho_le' : o n ≤ 1 / 4 := ho_le
  have h_n20_small : (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 40 := by
    have hnn : 0 ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) := by positivity
    dsimp [o] at ho_le'
    linarith only [ho_le', hnn]
  have ht_pos : (0 : ℝ) < t := (Real.rpow_pos_of_pos hn_pos _).trans ht_lb
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) := Real.one_le_rpow hn1_r (by norm_num)
    exact_mod_cast (h1.trans ht_lb.le : (1 : ℝ) ≤ t)
  have htT₀ : T₀ ≤ t := by exact_mod_cast hT_n.trans ht_lb.le
  have htn : t < n := by
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (5 / 7 + ε) := Real.rpow_pos_of_pos hn_pos _
    exact_mod_cast (by linarith only [ht_ub, hpow_pos] : (t : ℝ) < (n : ℝ))
  set u : ℕ := n - t
  have hnu_pow : (n : ℝ) ^ (5 / 7 + ε) < (u : ℝ) := by
    have hu_cast : (u : ℝ) = (n : ℝ) - (t : ℝ) := by exact_mod_cast Nat.cast_sub htn.le
    linarith only [ht_ub, hu_cast]
  have hnu_57 : (n : ℝ) ^ (5 / 7 : ℝ) ≤ (u : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [hε0])).trans hnu_pow.le
  have hnu_half : (n : ℝ) ^ ((1 / 2 : ℝ) + ε) < (u : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)).trans_lt hnu_pow
  have hsqrt_t : Nat.floor (Real.sqrt n) ≤ t := by
    have h1 : Real.sqrt n ≤ (n : ℝ) ^ (99 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    exact Nat.le_of_lt_succ (by
      have hfloor_lt : (Nat.floor (Real.sqrt n) : ℝ) < (t : ℝ) + 1 :=
        (Nat.floor_le (Real.sqrt_nonneg n)).trans_lt (h1.trans_lt (by linarith only [ht_lb]))
      exact_mod_cast hfloor_lt)
  let ℱ_G : Finset (Finset (Fin n × Fin n)) := ℱ.image (BooleanFunction.permGraph n)
  have hℱ_G_sub : ℱ_G ⊆ BooleanFunction.perfectMatchingGraphs n := fun P hP ↦ by
    obtain ⟨σ, _, rfl⟩ := mem_image.mp hP
    exact BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩
  have hℱ_G_int : (ℱ_G : Set (Finset (Fin n × Fin n))).IsTIntersecting t :=
    Equiv.Perm.isPermTIntersecting_iff_isTIntersecting_permGraph.mp hℱ
  have hℱ_G_card : #ℱ_G = #ℱ :=
    card_image_of_injective _ (BooleanFunction.permGraph_injective n)
  obtain ⟨𝒮, h𝒮_sz, h𝒮_rem, h𝒮_int⟩ :=
    hspread t hsqrt_t hnu_half ℱ_G hℱ_G_sub hℱ_G_int
  set m : ℕ := Nat.floor ((1 / 1000 : ℝ) * (u : ℝ))
  have hm_ub : ∀ S ∈ 𝒮, #S ≤ t + m := fun S hS ↦ (h𝒮_sz S hS).2
  have h𝒮_perm : ∀ S ∈ 𝒮, S.IsPartialPerm n := fun S hS ↦ (h𝒮_sz S hS).1
  set K₀ : ℕ := Nat.floor ((t : ℝ) ^ (2 / 7 - ε / 2))
  have hK₀_rpow : (K₀ : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) := Nat.floor_le (by positivity)
  have hK₀_2400 : 2400 ≤ K₀ := by
    have ht1_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have h1 : (2401 : ℝ) ≤ (n : ℝ) ^ ((99 / 100 : ℝ) * (1 / 28 : ℝ)) :=
      hK_n.trans (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num))
    have h2 : (n : ℝ) ^ ((99 / 100 : ℝ) * (1 / 28 : ℝ)) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) := by
      rw [Real.rpow_mul hn_pos.le]
      exact (Real.rpow_le_rpow (by positivity) ht_lb.le (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le ht1_r (by linarith only [hε1]))
    have hlt : (2400 : ℝ) < (K₀ : ℝ) + 1 := by
      linarith only [h1, h2, Nat.lt_floor_add_one ((t : ℝ) ^ (2 / 7 - ε / 2))]
    have : 2400 < K₀ + 1 := by exact_mod_cast hlt
    omega
  have h105_K₀ : 10 ^ 5 * (K₀ : ℝ) < (u : ℝ) := by
    have hK_n27 : (K₀ : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) := by
      have ht1_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      exact hK₀_rpow.trans ((Real.rpow_le_rpow_of_exponent_le ht1_r (by linarith only [hε0])).trans
        (Real.rpow_le_rpow ht_pos.le (by exact_mod_cast htn.le) (by norm_num)))
    calc 10 ^ 5 * (K₀ : ℝ)
        ≤ (n : ℝ) ^ (3 / 7 : ℝ) * (n : ℝ) ^ (2 / 7 : ℝ) :=
          mul_le_mul h37_n hK_n27 (Nat.cast_nonneg _) (by positivity)
      _ = (n : ℝ) ^ (5 / 7 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      _ ≤ (n : ℝ) ^ (5 / 7 + ε) := Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [hε0])
      _ < (u : ℝ) := hnu_pow
  have h105_K₀_nat : 10 ^ 5 * K₀ ≤ u := by exact_mod_cast h105_K₀.le
  have hu20 : 20 ≤ u := by omega
  have hK₀_m : K₀ ≤ m := by
    apply Nat.le_floor
    have : (1000 : ℝ) * (K₀ : ℝ) ≤ (u : ℝ) := by linarith only [h105_K₀]
    linarith only [this]
  have hm_le : m ≤ u / 1000 := by
    have h1 : (m : ℝ) ≤ (1 / 1000 : ℝ) * (u : ℝ) := Nat.floor_le (by positivity)
    have h2 : 1000 * m ≤ u := by exact_mod_cast (by linarith only [h1] : 1000 * (m : ℝ) ≤ (u : ℝ))
    omega
  have hK₀_u10 : K₀ ≤ u / 10 := by omega
  have htu_sq : 100 * t ≤ u ^ 2 := by
    have hu_sq_gt : (10 ^ 5 : ℝ) * (n : ℝ) < (u : ℝ) ^ 2 := by
      calc (10 ^ 5 : ℝ) * (n : ℝ)
          ≤ (n : ℝ) ^ (3 / 7 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right h37_n hn_pos.le
        _ = (n : ℝ) ^ (10 / 7 : ℝ) := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        _ ≤ (n : ℝ) ^ (2 * (5 / 7 + ε)) :=
            Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith only [hε0])
        _ = ((n : ℝ) ^ (5 / 7 + ε)) ^ 2 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (5 / 7 + ε)) 2, ← Real.rpow_mul hn_pos.le]
            congr 1; ring
        _ < (u : ℝ) ^ 2 := pow_lt_pow_left₀ hnu_pow (by positivity) (by norm_num)
    have hnt_r : (t : ℝ) < (n : ℝ) := by exact_mod_cast htn
    exact_mod_cast (by nlinarith only [hu_sq_gt, hnt_r, hn_pos] :
      (100 : ℝ) * (t : ℝ) ≤ (u : ℝ) ^ 2)
  have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ K₀ := hpow2_n t ht_lb
  have hpeelW_hi : ∀ j ∈ Finset.Ioc K₀ m,
      (#(peelW t m 𝒮 j) : ℝ) ≤ (200 * max (j : ℝ) ((t : ℝ) / j)) ^ j := fun j hj ↦ by
    have hj_gt := (mem_Ioc.mp hj).1
    have hj_le := (mem_Ioc.mp hj).2
    exact hpeel_hi t ht_lb j (by omega) (by omega) h𝒮_int hm_ub (by omega)
  have h400_hi : ∀ j ∈ Finset.Ioc K₀ m,
      400 * ((t : ℝ) / j) ≤ (999 / 1000 : ℝ) * (u : ℝ) := fun j hj ↦ by
    have hj_gt : K₀ < j := (mem_Ioc.mp hj).1
    have hj_r : (t : ℝ) ^ (2 / 7 - ε / 2) < (j : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hj_gt)
    have hdiv1 : (t : ℝ) / (j : ℝ) ≤ (t : ℝ) ^ (5 / 7 + ε / 2) := by
      calc (t : ℝ) / (j : ℝ)
          ≤ (t : ℝ) / (t : ℝ) ^ (2 / 7 - ε / 2) :=
            div_le_div_of_nonneg_left ht_pos.le (Real.rpow_pos_of_pos ht_pos _) hj_r.le
        _ = (t : ℝ) ^ (5 / 7 + ε / 2) := by
            nth_rw 1 [← Real.rpow_one (t : ℝ)]
            rw [← Real.rpow_sub ht_pos]; congr 1; ring
    have hdiv2 : (t : ℝ) ^ (5 / 7 + ε / 2) ≤ (n : ℝ) ^ (5 / 7 + ε / 2) :=
      Real.rpow_le_rpow ht_pos.le (by exact_mod_cast htn.le) (by linarith only [hε0])
    have hmul : (1000 : ℝ) * (n : ℝ) ^ (5 / 7 + ε / 2) ≤ (u : ℝ) := by
      calc (1000 : ℝ) * (n : ℝ) ^ (5 / 7 + ε / 2)
          ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (5 / 7 + ε / 2) :=
            mul_le_mul_of_nonneg_right heps_n (by positivity)
        _ = (n : ℝ) ^ (5 / 7 + ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ (u : ℝ) := hnu_pow.le
    linarith only [hdiv1.trans hdiv2, hmul]
  set M : ℝ := (Equiv.Perm.maxAkCard n t : ℝ)
  have hM_ge : (u.factorial : ℝ) ≤ M := by
    change ((u.factorial : ℕ) : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ)
    exact_mod_cast Equiv.Perm.factorial_sub_le_maxAkCard htn.le
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hrem_bound : (#(ℱ_G \ ℱ_G.starUnion 𝒮) : ℝ) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := by
    have h1 : (#(ℱ_G \ ℱ_G.starUnion 𝒮) : ℝ) ≤ (n : ℝ)⁻¹ * M := by
      calc (#(ℱ_G \ ℱ_G.starUnion 𝒮) : ℝ)
          ≤ (1 : ℝ) / (n : ℝ) * ((u.factorial : ℕ) : ℝ) := h𝒮_rem.le
        _ ≤ (n : ℝ)⁻¹ * M := by
            rw [one_div]
            exact mul_le_mul_of_nonneg_left hM_ge (by positivity)
    have hinv : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right hinv hM_nonneg)
  have hhi_bound : ∑ j ∈ Finset.Ioc K₀ m, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
      (n : ℝ) ^ (-(1 / 20 : ℝ)) * M :=
    high_layers_sum_le hn1 htn.le hm_le hpow2 hℱ_G_sub hpeelW_hi h400_hi
  let goodIndices : Finset ℕ := (Finset.range (K₀ + 1)).filter fun k ↦
    (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#(peelW t m 𝒮 k) : ℝ)
  by_cases hne : goodIndices.Nonempty
  · set k : ℕ := goodIndices.max' hne
    have hk_mem : k ∈ goodIndices := Finset.max'_mem goodIndices hne
    have hk_rng : k ≤ K₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter.mp hk_mem).1)
    have hk_lb : (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#(peelW t m 𝒮 k) : ℝ) :=
      (mem_filter.mp hk_mem).2
    have hk_m : k ≤ m := hk_rng.trans hK₀_m
    have hk_rpow : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) :=
      (by exact_mod_cast hk_rng : (k : ℝ) ≤ K₀).trans hK₀_rpow
    have hk_27 : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 : ℝ) :=
      hk_rpow.trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht1) (by linarith only [hε0]))
    have h4k : 4 * k ≤ u := by omega
    have htk_lt : t + k < n := by omega
    have h2k_t : 2 * k ≤ t := by
      have ht_ge_105 : 10 ^ 5 ≤ t := by
        have : (10 ^ 5 : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) :=
          h37_n.trans (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num))
        exact_mod_cast (this.trans_lt ht_lb).le
      have hk7 : (2 * (k : ℝ)) ^ 7 ≤ (t : ℝ) ^ 7 := by
        have hk_pow7 : (k : ℝ) ^ 7 ≤ (t : ℝ) ^ 2 := by
          calc (k : ℝ) ^ 7 ≤ ((t : ℝ) ^ (2 / 7 : ℝ)) ^ 7 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hk_27 7
            _ = (t : ℝ) ^ 2 := by
                rw [← Real.rpow_natCast ((t : ℝ) ^ (2 / 7 : ℝ)) 7, ← Real.rpow_mul ht_pos.le]
                norm_num
        have h27 : (2 : ℝ) ^ 7 ≤ (t : ℝ) ^ 5 := by
          have ht_r5 : (10 ^ 5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_105
          have h27_num : (2 : ℝ) ^ 7 ≤ (10 ^ 5 : ℝ) ^ 5 := by norm_num
          exact h27_num.trans (pow_le_pow_left₀ (by norm_num) ht_r5 5)
        calc (2 * (k : ℝ)) ^ 7 = (2 : ℝ) ^ 7 * (k : ℝ) ^ 7 := mul_pow _ _ 7
          _ ≤ (t : ℝ) ^ 5 * (t : ℝ) ^ 2 := mul_le_mul h27 hk_pow7 (by positivity) (by positivity)
          _ = (t : ℝ) ^ 7 := by ring
      exact_mod_cast (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) ht_pos.le hk7)
    obtain ⟨A, hA_mem, hA_inf⟩ :=
      hT_good (by omega : T_good ≤ t) hk_m hk_rpow h𝒮_int hm_ub hk_lb
    obtain ⟨hrk_le, _, _, _⟩ :=
      hT_bound (by omega : T_bound ≤ t) hk_m hk_rpow h𝒮_int hm_ub hA_mem hA_inf
    set T : Finset (Fin n × Fin n) := Finset.univ.sup A
    have hT_card : #T = t + 2 * k :=
      (good_tuple_structure (by omega : 2 ≤ r) hrk_le (fun i ↦ card_mem_peelW (hA_mem i))
        (fun i j ↦ isTIntersecting_peelW h𝒮_int k (hA_mem i) (hA_mem j)) hA_inf).2.2.2.2.2
    have hTk_sdiff := hT_Tk (by omega : T_Tk ≤ t) htk_lt h4k hk_rpow hk_m
      hℱ_G_sub h𝒮_int hm_ub hA_mem hA_inf
    have hTk_bound : (#(ℱ_G.starUnion (peelT t m 𝒮 k \ T.powersetCard (t + k))) : ℝ) ≤
        4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := by
      have ht10 : (t : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        have h1 : (t : ℝ) ^ (-(1 / 10 : ℝ)) ≤ ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(1 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn_pos _) ht_lb.le (by norm_num)
        have h2 : ((n : ℝ) ^ (99 / 100 : ℝ)) ^ (-(1 / 10 : ℝ)) =
            (n : ℝ) ^ ((99 / 100 : ℝ) * (-(1 / 10 : ℝ))) := (Real.rpow_mul hn_pos.le _ _).symm
        have h3 : (n : ℝ) ^ ((99 / 100 : ℝ) * (-(1 / 10 : ℝ))) ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)
        exact h1.trans (h2 ▸ h3)
      exact hTk_sdiff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht10 (by norm_num)) hM_nonneg)
    have hmid_le : ∀ j ∈ Finset.Ioc k K₀,
        (#(peelW t m 𝒮 j) : ℝ) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose j : ℝ) := fun j hj ↦ by
      by_contra hlt; push Not at hlt
      have hj_good : j ∈ goodIndices := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hj).2), hlt⟩
      have := Finset.le_max' goodIndices j hj_good
      have := (mem_Ioc.mp hj).1; omega
    have hmid_bound : ∑ j ∈ Finset.Ioc k K₀, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
        40 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M :=
      nonheavy_layers_sum_le hε0 hn1 ht1 htn hu20 htu_sq ht_lb hnu_pow hK₀_u10 hℱ_G_sub
        (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)) hmid_le
    let tail : Finset (Finset (Fin n × Fin n)) :=
      (ℱ_G \ ℱ_G.starUnion 𝒮) ∪
      ℱ_G.starUnion (peelT t m 𝒮 k \ T.powersetCard (t + k)) ∪
      (Finset.Ioc k K₀).biUnion (fun j ↦ ℱ_G.starUnion (peelW t m 𝒮 j)) ∪
      (Finset.Ioc K₀ m).biUnion (fun j ↦ ℱ_G.starUnion (peelW t m 𝒮 j))
    have htail_bound : (#tail : ℝ) ≤
        46 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M := by
      have hcard_nat : #tail ≤ #(ℱ_G \ ℱ_G.starUnion 𝒮) +
          #(ℱ_G.starUnion (peelT t m 𝒮 k \ T.powersetCard (t + k))) +
          ∑ j ∈ Finset.Ioc k K₀, #(ℱ_G.starUnion (peelW t m 𝒮 j)) +
          ∑ j ∈ Finset.Ioc K₀ m, #(ℱ_G.starUnion (peelW t m 𝒮 j)) :=
        (card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
          card_biUnion_le)
      have hcard_real : (#tail : ℝ) ≤ (#(ℱ_G \ ℱ_G.starUnion 𝒮) : ℝ) +
          (#(ℱ_G.starUnion (peelT t m 𝒮 k \ T.powersetCard (t + k))) : ℝ) +
          ∑ j ∈ Finset.Ioc k K₀, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) +
          ∑ j ∈ Finset.Ioc K₀ m, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) := by
        exact_mod_cast hcard_nat
      have hnn1 : 0 ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := mul_nonneg (by positivity) hM_nonneg
      have hnn2 : 0 ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) * M :=
        mul_nonneg (by positivity) hM_nonneg
      linarith only [hcard_real, hrem_bound, hTk_bound, hmid_bound, hhi_bound, hnn1, hnn2]
    have hpeel_inter : peelT t m 𝒮 k ∩ T.powersetCard (t + k) =
        peelW t m 𝒮 k ∩ T.powersetCard (t + k) := by
      ext G; simp only [mem_inter, mem_peelW_iff, mem_powersetCard]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.2⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩
    have hcov : ℱ_G ⊆ tail ∪ ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k)) := by
      intro P hP
      by_cases hPS : P ∈ ℱ_G.starUnion 𝒮
      · have hdec := starUnion_subset_starUnion_peelT_union_biUnion (t := t) hk_m ℱ_G 𝒮 hPS
        rcases mem_union.mp hdec with hPT | hPW
        · obtain ⟨_, G, hGT, hGP⟩ := mem_starUnion.mp hPT
          by_cases hGpow : G ∈ T.powersetCard (t + k)
          · have hG_inter : G ∈ peelW t m 𝒮 k ∩ T.powersetCard (t + k) :=
              hpeel_inter ▸ mem_inter.mpr ⟨hGT, hGpow⟩
            exact mem_union_right _ (mem_starUnion.mpr ⟨hP, G, hG_inter, hGP⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_starUnion.mpr ⟨hP, G, mem_sdiff.mpr ⟨hGT, hGpow⟩, hGP⟩))))
        · obtain ⟨j, hj_Ioc, hPj⟩ := mem_biUnion.mp hPW
          obtain ⟨hjk, hjm⟩ := mem_Ioc.mp hj_Ioc
          by_cases hjK : j ≤ K₀
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨hjk, hjK⟩, hPj⟩)))
          · exact mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨by omega, hjm⟩, hPj⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_sdiff.mpr ⟨hP, hPS⟩))))
    by_cases hT_perm : T.IsPartialPerm n
    · obtain ⟨σ, τ, hrelab⟩ := exists_translateFamily_of_isPartialPerm hT_perm hT_card
      set 𝒜' : Finset (Equiv.Perm (Fin n)) :=
        Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)
      have hsdiff_sub : (ℱ \ 𝒜').image (BooleanFunction.permGraph n) ⊆ tail := by
        intro P hP
        obtain ⟨π, hπ, rfl⟩ := mem_image.mp hP
        obtain ⟨hπF, hπnot⟩ := mem_sdiff.mp hπ
        have hPG : BooleanFunction.permGraph n π ∈ ℱ_G := mem_image_of_mem _ hπF
        rcases mem_union.mp (hcov hPG) with htail | hstar
        · exact htail
        · obtain ⟨_, G, hG, hGP⟩ := mem_starUnion.mp hstar
          obtain ⟨_, hGpow⟩ := mem_inter.mp hG
          obtain ⟨hGT, hGcard⟩ := mem_powersetCard.mp hGpow
          have hle : t + k ≤ (BooleanFunction.permGraph n π ∩ T).card := by
            rw [← hGcard]; exact card_le_card (subset_inter hGP hGT)
          exact absurd ((hrelab π).mp hle) hπnot
      have hsdiff_real : (#(ℱ \ 𝒜') : ℝ) ≤ (#tail : ℝ) := by
        have h1 : #(ℱ \ 𝒜') = #((ℱ \ 𝒜').image (BooleanFunction.permGraph n)) :=
          (card_image_of_injective _ (BooleanFunction.permGraph_injective n)).symm
        exact_mod_cast h1.symm ▸ card_le_card hsdiff_sub
      by_cases hsub : ℱ ⊆ 𝒜'
      · refine ⟨?_, fun hnone ↦ absurd ⟨k, σ, τ, by omega, hsub⟩ hnone⟩
        calc ℱ.card ≤ 𝒜'.card := card_le_card hsub
          _ = (Equiv.Perm.akPermFamily n t k).card := Equiv.Perm.card_translateFamily σ τ _
          _ ≤ Equiv.Perm.maxAkCard n t := Equiv.Perm.card_akPermFamily_le_maxAkCard (by omega)
      · have hinter_bound := not_subset_akPermFamily_real_bound hn1 ht1 htn h2k_t h4k hk_27
          hnu_57 ht_lb h_n20_small hℱ hsub
        have htot : (#ℱ : ℝ) ≤ (1 - Real.exp (-1) + o n) * M := by
          have hsplit : (#ℱ : ℝ) = ((ℱ ∩ 𝒜').card : ℝ) + (#(ℱ \ 𝒜') : ℝ) := by
            exact_mod_cast (card_inter_add_card_sdiff ℱ 𝒜').symm
          have htail_o : (#tail : ℝ) + 12 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M ≤ o n * M := by
            have hnn1 : 0 ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := mul_nonneg (by positivity) hM_nonneg
            have hnn2 : 0 ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) * M :=
              mul_nonneg (by positivity) hM_nonneg
            have h58 : (46 : ℝ) * ((n : ℝ) ^ (-(1 / 20 : ℝ)) +
                  (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M +
                  12 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M ≤ o n * M := by
              dsimp [o]; linarith only [hnn1, hnn2]
            linarith only [htail_bound, h58]
          linarith only [hsplit, hinter_bound, hsdiff_real, htail_o]
        have hle_M : ℱ.card ≤ Equiv.Perm.maxAkCard n t := by
          have h1 : (#ℱ : ℝ) ≤ 1 * M :=
            htot.trans (mul_le_mul_of_nonneg_right (by linarith only [ho_exp']) hM_nonneg)
          rw [one_mul] at h1
          change (#ℱ : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) at h1
          exact_mod_cast h1
        exact ⟨hle_M, fun _ ↦ htot⟩
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hA0_mem : A ⟨0, by omega⟩ ∈ peelW t m 𝒮 0 := by
          have h0 := hA_mem ⟨0, by omega⟩
          rw [hk_eq] at h0
          exact h0
        have hA0_eq : A ⟨0, by omega⟩ = T := eq_of_subset_of_card_le
          (Finset.le_sup (Finset.mem_univ _))
          (by rw [card_mem_peelW hA0_mem, hT_card, hk_eq])
        exact hT_perm (hA0_eq ▸ forall_isPartialPerm_peelW h𝒮_perm 0 _ hA0_mem)
      have hstar_le :
          (#(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) : ℝ) ≤
            4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M :=
        starUnion_inter_powerset_le_of_not_isPartialPerm
          hn1 ht1 hk1 htk_lt h4k hk_27 ht_lb hℱ_G_sub h𝒮_perm hT_card hT_perm
      have htot : (#ℱ : ℝ) ≤ (1 - Real.exp (-1) + o n) * M := by
        have hF_nat : #ℱ ≤ #tail + #(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) := by
          rw [← hℱ_G_card]; exact (card_le_card hcov).trans (card_union_le _ _)
        have hF_real : (#ℱ : ℝ) ≤ (#tail : ℝ) +
            (#(ℱ_G.starUnion (peelW t m 𝒮 k ∩ T.powersetCard (t + k))) : ℝ) := by
          exact_mod_cast hF_nat
        have hsum_o : (#ℱ : ℝ) ≤ o n * M := by
          have hnn1 : 0 ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := mul_nonneg (by positivity) hM_nonneg
          have hnn2 : 0 ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) * M :=
            mul_nonneg (by positivity) hM_nonneg
          have h50 : (46 : ℝ) * ((n : ℝ) ^ (-(1 / 20 : ℝ)) +
                (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M +
                4 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * M ≤ o n * M := by
            dsimp [o]; linarith only [hnn1, hnn2]
          linarith only [htail_bound, hstar_le, hF_real, h50]
        have h1e : 0 ≤ 1 - Real.exp (-1) := by linarith only [Real.exp_neg_one_lt_half]
        exact hsum_o.trans (mul_le_mul_of_nonneg_right (by linarith only [h1e]) hM_nonneg)
      have hle_M : ℱ.card ≤ Equiv.Perm.maxAkCard n t := by
        have h1 : (#ℱ : ℝ) ≤ 1 * M :=
          htot.trans (mul_le_mul_of_nonneg_right (by linarith only [ho_exp']) hM_nonneg)
        rw [one_mul] at h1
        change (#ℱ : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) at h1
        exact_mod_cast h1
      exact ⟨hle_M, fun _ ↦ htot⟩
  · have hlow_le : ∀ j ∈ Finset.range (K₀ + 1),
        (#(peelW t m 𝒮 j) : ℝ) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose j : ℝ) := fun j hj ↦ by
      by_contra hlt; push Not at hlt
      exact hne ⟨j, mem_filter.mpr ⟨hj, hlt⟩⟩
    have hlow_bound : ∑ j ∈ Finset.range (K₀ + 1), (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) ≤
        40 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M :=
      nonheavy_layers_sum_le hε0 hn1 ht1 htn hu20 htu_sq ht_lb hnu_pow hK₀_u10 hℱ_G_sub
        Subset.rfl hlow_le
    have hcov : ℱ_G ⊆ (ℱ_G \ ℱ_G.starUnion 𝒮) ∪
        (Finset.range (K₀ + 1)).biUnion (fun j ↦ ℱ_G.starUnion (peelW t m 𝒮 j)) ∪
        (Finset.Ioc K₀ m).biUnion (fun j ↦ ℱ_G.starUnion (peelW t m 𝒮 j)) := by
      intro P hP
      by_cases hPS : P ∈ ℱ_G.starUnion 𝒮
      · obtain ⟨j, hj_rng, hPj⟩ :=
          mem_biUnion.mp (starUnion_subset_biUnion_peelW h𝒮_int hm_ub ℱ_G hPS)
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj_rng)
        by_cases hjK : j ≤ K₀
        · exact mem_union_left _ (mem_union_right _
            (mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hjK), hPj⟩))
        · exact mem_union_right _
            (mem_biUnion.mpr ⟨j, mem_Ioc.mpr ⟨by omega, hj_le⟩, hPj⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hP, hPS⟩))
    have hF_nat : #ℱ ≤ #(ℱ_G \ ℱ_G.starUnion 𝒮) +
        ∑ j ∈ Finset.range (K₀ + 1), #(ℱ_G.starUnion (peelW t m 𝒮 j)) +
        ∑ j ∈ Finset.Ioc K₀ m, #(ℱ_G.starUnion (peelW t m 𝒮 j)) := by
      rw [← hℱ_G_card]
      exact (card_le_card hcov).trans
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) card_biUnion_le))
    have hF_real : (#ℱ : ℝ) ≤ (#(ℱ_G \ ℱ_G.starUnion 𝒮) : ℝ) +
        ∑ j ∈ Finset.range (K₀ + 1), (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) +
        ∑ j ∈ Finset.Ioc K₀ m, (#(ℱ_G.starUnion (peelW t m 𝒮 j)) : ℝ) := by
      exact_mod_cast hF_nat
    have hsum_o : (#ℱ : ℝ) ≤ o n * M := by
      have hnn1 : 0 ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) * M := mul_nonneg (by positivity) hM_nonneg
      have hnn2 : 0 ≤ (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2))) * M :=
        mul_nonneg (by positivity) hM_nonneg
      have h42 : (n : ℝ) ^ (-(1 / 20 : ℝ)) * M +
            40 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) + (n : ℝ) ^ (-((99 / 100 : ℝ) * (ε / 2)))) * M +
            (n : ℝ) ^ (-(1 / 20 : ℝ)) * M ≤ o n * M := by
        dsimp [o]; linarith only [hnn1, hnn2]
      linarith only [hrem_bound, hlow_bound, hhi_bound, hF_real, h42]
    have htot : (#ℱ : ℝ) ≤ (1 - Real.exp (-1) + o n) * M := by
      have h1e : 0 ≤ 1 - Real.exp (-1) := by linarith only [Real.exp_neg_one_lt_half]
      exact hsum_o.trans (mul_le_mul_of_nonneg_right (by linarith only [h1e]) hM_nonneg)
    have hle_M : ℱ.card ≤ Equiv.Perm.maxAkCard n t := by
      have h1 : (#ℱ : ℝ) ≤ 1 * M :=
        htot.trans (mul_le_mul_of_nonneg_right (by linarith only [ho_exp']) hM_nonneg)
      rw [one_mul] at h1
      change (#ℱ : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) at h1
      exact_mod_cast h1
    exact ⟨hle_M, fun _ ↦ htot⟩

end MainTheorem

end Papers.arxiv_2605_26051
