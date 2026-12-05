module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting and Pigeonhole Bounds for the Literal Lemma 1 Counterexample

Establishes the logarithmic upper bound `prefixCount B n ≤ Nat.log 2 n + 1` for `4`-lacunary
sequences `B = Set.range b` (`1 ≤ b 0`, `4 * b i < b (i + 1)`), the exponential-vs-polynomial
comparison `(L + 1) ^ 4 ≤ 2 ^ L` (`20 ≤ L`), and the arithmetic-progression pigeonhole lemma
`exists_good_c_pair_in_progression` used in both cases of the refutation of literal
Lemma 1 (`\label{lem1}`, `arXiv:2609.08706`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.prefixCount_le_of_four_mul_lt`,
  `Papers.arxiv_2609_08706.log_add_one_pow_four_le_two_pow`,
  `Papers.arxiv_2609_08706.exists_good_c_pair_in_progression`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`, `arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_08706

section CountingBounds

private lemma four_pow_le_of_four_mul_lt {b : ℕ → ℕ} (hb0 : 1 ≤ b 0)
    (hlac : ∀ i, 4 * b i < b (i + 1)) (i : ℕ) : 4 ^ i ≤ b i := by
  induction i with
  | zero => simpa using hb0
  | succ i ih =>
    have h1 := hlac i
    have h2 : 4 ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ, mul_comm]
    omega

/-- Any `4`-lacunary set `B = Set.range b` (`1 ≤ b 0`) satisfies
`prefixCount B n ≤ Nat.log 2 n + 1`. -/
theorem prefixCount_le_of_four_mul_lt {b : ℕ → ℕ} {B : Set ℕ} (hb0 : 1 ≤ b 0)
    (hlac : ∀ i, 4 * b i < b (i + 1)) (hB : Set.range b = B) (n : ℕ) :
    prefixCount B (n : ℝ) ≤ Nat.log 2 n + 1 := by
  rw [prefixCount_natCast, Dynamics.prefixCardIcc_def]
  let k := Nat.log 2 n + 1
  have hsub : B ∩ Set.Icc 1 n ⊆ (((Finset.range k).image b : Finset ℕ) : Set ℕ) := by
    intro x hx
    rw [← hB] at hx
    rcases hx with ⟨⟨i, rfl⟩, _, hxn⟩
    have hpow4 : 4 ^ i ≤ n := (four_pow_le_of_four_mul_lt hb0 hlac i).trans hxn
    have hpow2 : 2 ^ i ≤ n := by
      have h1 : 2 ^ i ≤ (2 ^ 2) ^ i := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans (by simpa [show (2 : ℕ) ^ 2 = 4 by decide] using hpow4)
    have hlt : 2 ^ i < 2 ^ k := hpow2.trans_lt (Nat.lt_pow_succ_log_self (by decide) n)
    have hi : i < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hncard := Set.ncard_le_ncard hsub (Finset.finite_toSet ((Finset.range k).image b))
  rw [Set.ncard_coe_finset] at hncard
  exact hncard.trans (Finset.card_image_le.trans_eq (Finset.card_range k))

/-- Exponential domination `(L + 1) ^ 4 ≤ 2 ^ L` for all `20 ≤ L`. -/
theorem log_add_one_pow_four_le_two_pow {L : ℕ} (hL : 20 ≤ L) :
    (L + 1) ^ 4 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
      have hk2 : 400 ≤ k ^ 2 := by nlinarith
      have h12 : 12 * k ^ 2 + 24 * k + 14 ≤ k ^ 4 := by
        have : 25 * k ^ 2 ≤ k ^ 4 := by nlinarith [show k ^ 4 = k ^ 2 * k ^ 2 by ring]
        nlinarith [show k ≤ k ^ 2 by nlinarith]
      have hexp1 : (k + 2) ^ 4 = k ^ 4 + 8 * k ^ 3 + 24 * k ^ 2 + 32 * k + 16 := by ring
      have hexp2 : 2 * (k + 1) ^ 4 = 2 * k ^ 4 + 8 * k ^ 3 + 12 * k ^ 2 + 8 * k + 2 := by ring
      linarith
    rw [pow_succ 2 k, mul_comm (2 ^ k) 2]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma ncard_filter_image_le (S : Finset ℕ) (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ)
    (hsub : ∀ x ∈ S, x ∈ A → 1 ≤ x ∧ x ≤ n) :
    (S.filter (· ∈ A)).card ≤ prefixCount A (n : ℝ) := by
  rw [prefixCount_natCast, Dynamics.prefixCardIcc_def]
  have hcoe : ((S.filter (· ∈ A) : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Icc 1 n := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨hx.2, hsub x hx.1 hx.2⟩
  have hnc := Set.ncard_le_ncard hcoe ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  rwa [Set.ncard_coe_finset] at hnc

private lemma ncard_filter_sub_image_le (S : Finset ℕ) (A : Set ℕ) (m n : ℕ)
    [DecidablePred (fun x ↦ m - x ∈ A)]
    (hle : ∀ x ∈ S, x ≤ m) (hsub : ∀ x ∈ S, m - x ∈ A → 1 ≤ m - x ∧ m - x ≤ n) :
    (S.filter (fun x ↦ m - x ∈ A)).card ≤ prefixCount A (n : ℝ) := by
  rw [prefixCount_natCast, Dynamics.prefixCardIcc_def]
  let F := S.filter (fun x ↦ m - x ∈ A)
  have hinj : Set.InjOn (fun x ↦ m - x) (F : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hxle := hle x hx.1
    have hyle := hle y hy.1
    dsimp only at hxy
    omega
  have himg : ((F.image (fun x ↦ m - x) : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Icc 1 n := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Finset.mem_filter] at hx
    exact ⟨hx.2, hsub x hx.1 hx.2⟩
  have hnc := Set.ncard_le_ncard himg ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hnc
  exact hnc

private lemma shift_base_mod (lo Q tgt : ℕ) (hQ : 0 < Q) (htgt : tgt < Q) :
    (lo + (Q + tgt - lo % Q) % Q) % Q = tgt := by
  have h1 : lo % Q < Q := Nat.mod_lt _ hQ
  by_cases hle : lo % Q ≤ tgt
  · have hmod : (Q + tgt - lo % Q) % Q = tgt - lo % Q := by
      rw [show Q + tgt - lo % Q = (tgt - lo % Q) + Q by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : tgt - lo % Q < Q),
      show lo % Q + (tgt - lo % Q) = tgt by omega, Nat.mod_eq_of_lt htgt]
  · have hmod : (Q + tgt - lo % Q) % Q = Q + tgt - lo % Q := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : Q + tgt - lo % Q < Q),
      show lo % Q + (Q + tgt - lo % Q) = tgt + Q by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt htgt]

/-- Arithmetic-progression pigeonhole lemma: in any interval `[lo, hi] ⊆ [1, n - g]` of length
`hi - lo ≥ n / 25` (`n ≥ 2 ^ 20`, `(1000 * Q) ^ 2 ≤ n`), some `c₁ ≡ tgt [MOD Q]` avoids `B`,
keeps `n - g - c₁ ∉ B`, and puts both `c₁` and `n - g - c₁` outside `C \ C'`. -/
theorem exists_good_c_pair_in_progression
    {B C C' : Set ℕ} {n g lo hi Q tgt : ℕ}
    (hn : 2 ^ 20 ≤ n) (hQ : 0 < Q) (htgt : tgt < Q) (hQsq : (1000 * Q) ^ 2 ≤ n)
    (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi_g : hi + g ≤ n) (hlen : n ≤ 25 * (hi - lo))
    (hB_pos : ∀ x ∈ B, 1 ≤ x) (hC_pos : ∀ x ∈ C, 1 ≤ x)
    (hB_cnt : prefixCount B (n : ℝ) ≤ Nat.log 2 n + 1)
    (hC_diff : (prefixCount (C \ C') (n : ℝ) : ℝ) ≤ 2 * (prefixCount B (n : ℝ) : ℝ) ^ 2) :
    ∃ c₁ : ℕ, lo ≤ c₁ ∧ c₁ ≤ hi ∧ c₁ % Q = tgt ∧
      c₁ ∉ B ∧ (n - g - c₁) ∉ B ∧ (c₁ ∈ C → c₁ ∈ C') ∧
      (n - g - c₁ ∈ C → n - g - c₁ ∈ C') := by
  classical
  let L := Nat.log 2 n
  let K := 2 * (L + 1) + 4 * (L + 1) ^ 2 + 1
  have hL20 : 20 ≤ L :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have hpow4 : (L + 1) ^ 4 ≤ 2 ^ L := log_add_one_pow_four_le_two_pow hL20
  have h2L_le_n : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hK_le : K ≤ 5 * (L + 1) ^ 2 := by
    dsimp [K]
    nlinarith [hL20]
  have hK_sq : K ^ 2 ≤ 25 * n := by
    calc K ^ 2 ≤ (5 * (L + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hK_le 2
      _ = 25 * (L + 1) ^ 4 := by ring
      _ ≤ 25 * 2 ^ L := Nat.mul_le_mul_left 25 hpow4
      _ ≤ 25 * n := Nat.mul_le_mul_left 25 h2L_le_n
  have h25KQ_sq : (25 * K * Q) ^ 2 ≤ n ^ 2 := by
    calc (25 * K * Q) ^ 2 = 625 * K ^ 2 * Q ^ 2 := by ring
      _ ≤ 625 * (25 * n) * Q ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_sq)
      _ = n * (15625 * Q ^ 2) := by ring
      _ ≤ n * (1000 * Q) ^ 2 := by
          refine Nat.mul_le_mul_left n ?_
          nlinarith [sq_nonneg Q]
      _ ≤ n * n := Nat.mul_le_mul_left n hQsq
      _ = n ^ 2 := by ring
  have h25KQ : 25 * (K * Q) ≤ n := by
    by_contra hlt
    push Not at hlt
    have hmul : 25 * (K * Q) = 25 * K * Q := by ring
    have h' : n < 25 * K * Q := by linarith
    have hpow : n ^ 2 < (25 * K * Q) ^ 2 := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
    linarith [h25KQ_sq]
  have hKQ : K * Q ≤ hi - lo := by
    have : 25 * (K * Q) ≤ 25 * (hi - lo) := h25KQ.trans hlen
    omega
  let base := lo + (Q + tgt - lo % Q) % Q
  have hbase_ge : lo ≤ base := Nat.le_add_right lo _
  have hbase_lt : base < lo + Q := by
    dsimp [base]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hQ) lo
  have hbase_mod : base % Q = tgt := shift_base_mod lo Q tgt hQ htgt
  let f : ℕ → ℕ := fun i ↦ base + i * Q
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp [f] at hij
    have : i * Q = j * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ this
  let S : Finset ℕ := (Finset.range K).image f
  have hS_card : S.card = K := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hS_prop : ∀ c ∈ S, lo ≤ c ∧ c ≤ hi ∧ c % Q = tgt := by
    intro c hc
    obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hc
    have hiK : i < K := Finset.mem_range.mp hi_rng
    have hi_le : i * Q + Q ≤ K * Q := by
      have : i + 1 ≤ K := hiK
      calc i * Q + Q = (i + 1) * Q := by ring
        _ ≤ K * Q := Nat.mul_le_mul_right Q this
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    dsimp [f]
    rw [Nat.add_mul_mod_self_right, hbase_mod]
  have hC_diff_nat : prefixCount (C \ C') (n : ℝ) ≤ 2 * (L + 1) ^ 2 := by
    have hreal : (prefixCount (C \ C') (n : ℝ) : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) ^ 2 := by
      have hB_r : (prefixCount B (n : ℝ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hB_cnt
      calc (prefixCount (C \ C') (n : ℝ) : ℝ)
          ≤ 2 * (prefixCount B (n : ℝ) : ℝ) ^ 2 := hC_diff
        _ ≤ 2 * ((L + 1 : ℕ) : ℝ) ^ 2 := by gcongr
    exact_mod_cast hreal
  let S₁ := S.filter (· ∈ B)
  let S₂ := S.filter (fun c ↦ n - g - c ∈ B)
  let S₃ := S.filter (· ∈ C \ C')
  let S₄ := S.filter (fun c ↦ n - g - c ∈ C \ C')
  have hS₁ : S₁.card ≤ L + 1 :=
    (ncard_filter_image_le S B n fun x hx hxB ↦
      ⟨hB_pos x hxB, (hS_prop x hx).2.1.trans (by omega)⟩).trans hB_cnt
  have hS₂ : S₂.card ≤ L + 1 :=
    (ncard_filter_sub_image_le S B (n - g) n
      (fun x hx ↦ by have := (hS_prop x hx).2.1; omega)
      (fun x _ hxB ↦ ⟨hB_pos _ hxB, (Nat.sub_le _ _).trans (Nat.sub_le _ _)⟩)).trans hB_cnt
  have hS₃ : S₃.card ≤ 2 * (L + 1) ^ 2 :=
    (ncard_filter_image_le S (C \ C') n fun x hx (hxC : x ∈ C \ C') ↦
      ⟨hC_pos x hxC.1, (hS_prop x hx).2.1.trans (by omega)⟩).trans hC_diff_nat
  have hS₄ : S₄.card ≤ 2 * (L + 1) ^ 2 :=
    (ncard_filter_sub_image_le S (C \ C') (n - g) n
      (fun x hx ↦ by have := (hS_prop x hx).2.1; omega)
      (fun x _ (hxC : n - g - x ∈ C \ C') ↦
        ⟨hC_pos _ hxC.1, (Nat.sub_le _ _).trans (Nat.sub_le _ _)⟩)).trans hC_diff_nat
  let Bad := S₁ ∪ S₂ ∪ S₃ ∪ S₄
  have hBad_le : Bad.card ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
    have h1 := Finset.card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have h2 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have h3 := Finset.card_union_le S₁ S₂
    dsimp only [Bad]
    omega
  have hBad_lt : Bad.card < S.card := by
    rw [hS_card]
    dsimp [K]
    omega
  have hrem_ne : (S \ Bad).Nonempty := Finset.card_pos.mp (by
    have hsub : Bad ⊆ S := by
      intro x hx
      simp only [Bad, S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx
    rw [Finset.card_sdiff_of_subset hsub]
    omega)
  obtain ⟨c₁, hc₁⟩ := hrem_ne
  rw [Finset.mem_sdiff] at hc₁
  obtain ⟨hc₁S, hc₁Bad⟩ := hc₁
  obtain ⟨hc₁_lo, hc₁_hi, hc₁_mod⟩ := hS_prop c₁ hc₁S
  refine ⟨c₁, hc₁_lo, hc₁_hi, hc₁_mod, ?_, ?_, ?_, ?_⟩
  · intro hB; exact hc₁Bad (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hc₁S, hB⟩)))))))
  · intro hB; exact hc₁Bad (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc₁S, hB⟩)))))))
  · intro hC; by_contra hC'
    exact hc₁Bad (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨hc₁S, ⟨hC, hC'⟩⟩)))))
  · intro hC; by_contra hC'
    exact hc₁Bad (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc₁S, ⟨hC, hC'⟩⟩)))

end CountingBounds

end Papers.arxiv_2609_08706

end
