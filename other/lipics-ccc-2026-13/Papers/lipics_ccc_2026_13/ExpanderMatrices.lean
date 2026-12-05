module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson, Vladimir Podolskii, and
   Alexander Shekhovtsov, "Resolution Width Lifts to Near-Quadratic-Depth Res( ( ) Size",
   lipics-ccc-2026-13, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.13. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.lipics_ccc_2026_13.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Expander Supports and Linear Weight-Expanding Matrices

Counting Lemmas 1 and 2 for the self-contained construction of the Buss–Thapen supercritical
resolution width–depth tradeoff formula (`Theorem 6.3`):

- Elementary logarithmic and binomial tail bounds (`three_fifths_lt_log_two`, `log_two_le_one`).
- `exists_expander_supports`: boundary-expanding supports `S : Fin M → Fin d → Fin n`.
- `exists_linear_expander_matrices`: sparse `𝔽₂` matrices with linear weight expansion
  `formWeight (matCombForm S Mat A c) ≥ 6 * |A|` for all block-supported `c` on `1 ≤ |A| ≤ W`.
-/

public section

namespace Papers.lipics_ccc_2026_13

local instance instFactPrimeTwoEM : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Elementary analytic & binomial bounds -/

/-- `3 / 5 < Real.log 2` from `1 + (-1/5) ≤ exp(-1/5)`. -/
theorem three_fifths_lt_log_two : (3 : ℝ) / 5 < Real.log 2 := by
  have h1 : (4 : ℝ) / 5 ≤ Real.exp (-(1 / 5 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 5 : ℝ))
    linarith
  have h2 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : Real.exp (3 / 5 : ℝ) < 2 := by
    have heq : Real.exp (3 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    have hpow : (Real.exp (1 / 5 : ℝ)) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 3
    linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at hlog

/-- `Real.log 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog := Real.log_le_log (by norm_num) h
  rwa [Real.log_exp] at hlog

/-- `Real.exp 1 ≤ 4`. -/
private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have heq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [heq]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Binomial tail bound `∑_{k ≤ m} N.choose k ≤ (4 * N / m) ^ m` for `1 ≤ m ≤ N`. -/
private theorem sum_choose_le_pow {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (∑ k ∈ Finset.range (m + 1), (N.choose k : ℝ)) ≤ (4 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hm1 hmN)
  set x : ℝ := (m : ℝ) / (N : ℝ)
  have hxpos : 0 < x := div_pos hmpos hNpos
  have hxle1 : x ≤ 1 := (div_le_one hNpos).2 (Nat.cast_le.2 hmN)
  have hterm : x ^ m * ∑ k ∈ Finset.range (m + 1), (N.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * x ^ k := by
    rw [Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range (m + 1), x ^ m * (N.choose k : ℝ)
          ≤ ∑ k ∈ Finset.range (m + 1), (N.choose k : ℝ) * x ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_comm]
        have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hxpos.le hxle1 hkm)
          (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * x ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmN))
          (fun _ _ _ => by positivity)
  have hbin : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * x ^ k = (1 + x) ^ N := by
    rw [add_comm (1 : ℝ) x, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hexp : (1 + x) ^ N ≤ (4 : ℝ) ^ m := by
    calc
      (1 + x) ^ N ≤ (Real.exp x) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp (m : ℝ) := by
        congr 1; exact mul_div_cancel₀ (m : ℝ) hNpos.ne'
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four m
  have hprod : x ^ m * ∑ k ∈ Finset.range (m + 1), (N.choose k : ℝ) ≤ (4 : ℝ) ^ m :=
    hterm.trans (hbin ▸ hexp)
  have hxpow : 0 < x ^ m := pow_pos hxpos m
  have hdiv := (le_div_iff₀' hxpow).2 hprod
  refine hdiv.trans_eq ?_
  rw [← div_pow]
  congr 1
  simp only [x]
  field_simp [hmpos.ne', hNpos.ne']

/-- Single binomial coefficient bound `N.choose m ≤ (4 * N / m) ^ m` for `1 ≤ m ≤ N`. -/
private theorem choose_le_pow {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (N.choose m : ℝ) ≤ (4 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hle : (N.choose m : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), (N.choose k : ℝ) :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self m))
  exact hle.trans (sum_choose_le_pow hm1 hmN)

/-- `b ^ 6 < 2 ^ b` for all `b ≥ 30`. -/
private theorem pow_six_lt_two_pow {b : ℕ} (hb : 30 ≤ b) : b ^ 6 < 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
      have hk1 : 30 ≤ k := hk
      have h5 : 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1 ≤ k ^ 6 := by
        have h1 : 1 ≤ k := by omega
        have h2 : k ≤ k ^ 2 := by nlinarith
        have h3 : k ^ 2 ≤ k ^ 3 := by nlinarith
        have h4 : k ^ 3 ≤ k ^ 4 := by nlinarith
        have h5' : k ^ 4 ≤ k ^ 5 := by nlinarith
        have h6 : 30 * k ^ 5 ≤ k ^ 6 := by
          calc 30 * k ^ 5 ≤ k * k ^ 5 := Nat.mul_le_mul_right _ hk1
          _ = k ^ 6 := by ring
        have : 6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1 ≤
            6 * k ^ 5 + 15 * k ^ 5 + 20 * k ^ 4 + 15 * k ^ 3 + 6 * k ^ 2 + k := by omega
        have : 20 * k ^ 4 ≤ k ^ 5 := by
          calc 20 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 5 := by ring
        have : 15 * k ^ 3 ≤ k ^ 4 := by
          calc 15 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 4 := by ring
        have : 6 * k ^ 2 ≤ k ^ 3 := by
          calc 6 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 3 := by ring
        omega
      have hexp : (k + 1) ^ 6 =
        k ^ 6 + (6 * k ^ 5 + 15 * k ^ 4 + 20 * k ^ 3 + 15 * k ^ 2 + 6 * k + 1) := by
        ring
      omega
    calc
      (k + 1) ^ 6 ≤ 2 * k ^ 6 := hstep
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-! ### Counting Lemma 1: Sparse Boundary Expander Supports -/

/-- Neighborhood of a vertex subset `A ⊆ Fin M` under `S : Fin M → Fin d → Fin n`. -/
def supportNbhd {M d n : ℕ} (S : Fin M → Fin d → Fin n) (A : Finset (Fin M)) : Finset (Fin n) :=
  A.biUnion fun u => Finset.univ.image (S u)

/-- **Counting Lemma 1**: whenever `b ≥ 34`, `d = 24 * b`, `M = 2 ^ (3 * b + 5)`, and
`18 * b * W ≤ n`, there exists `S : Fin M → Fin d → Fin n` such that every subset `A ⊆ Fin M`
with `1 ≤ A.card ≤ W` has neighborhood `|supportNbhd S A| ≥ 6 * b * A.card`. -/
theorem exists_expander_supports {n b W : ℕ} (hb : 34 ≤ b) (hW : 1 ≤ W)
    (hn : 18 * b * W ≤ n) :
    let M := 2 ^ (3 * b + 5)
    let d := 24 * b
    ∃ S : Fin M → Fin d → Fin n,
      ∀ A : Finset (Fin M), 1 ≤ A.card → A.card ≤ W → 6 * b * A.card ≤ (supportNbhd S A).card := by
  classical
  intro M d
  have hn_pos : 0 < n := by
    have : 18 * 34 * 1 ≤ n := (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hb) hW).trans hn
    omega
  -- Count bad `S` directly via union bound over `a = 1..W`, `A` of size `a`, `T` of size `6*b*a`.
  let Bad : Finset (Fin M → Fin d → Fin n) :=
    Finset.univ.filter fun S =>
      ∃ A : Finset (Fin M), 1 ≤ A.card ∧ A.card ≤ W ∧ (supportNbhd S A).card < 6 * b * A.card
  suffices hlt : (Bad.card : ℝ) < (Fintype.card (Fin M → Fin d → Fin n) : ℝ) by
    have hlt_nat : Bad.card < (Finset.univ : Finset (Fin M → Fin d → Fin n)).card := by
      rw [Finset.card_univ]
      exact_mod_cast hlt
    obtain ⟨S, _, hSnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
    refine ⟨S, fun A hA1 hAW => ?_⟩
    by_contra hbad
    push Not at hbad
    exact hSnot (Finset.mem_filter.2 ⟨Finset.mem_univ S, A, hA1, hAW, hbad⟩)
  -- For fixed `A` (card `a`) and `T` (card `t`), the count of `S` with `supportNbhd S A ⊆ T`
  -- is `t ^ (a * d) * n ^ ((M - a) * d)`.
  have hcount_AT : ∀ (A : Finset (Fin M)) (T : Finset (Fin n)),
      ((Finset.univ : Finset (Fin M → Fin d → Fin n)).filter
        fun S => supportNbhd S A ⊆ T).card =
        T.card ^ (A.card * d) * n ^ ((M - A.card) * d) := by
    intro A T
    let e : { S : Fin M → Fin d → Fin n // supportNbhd S A ⊆ T } ≃
        ((u : A) → Fin d → T) × ((u : { u : Fin M // u ∉ A }) → Fin d → Fin n) :=
      { toFun := fun ⟨S, hS⟩ =>
          (fun u k => ⟨S u.1 k, hS (Finset.mem_biUnion.2 ⟨u.1, u.2,
            Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)⟩,
           fun u k => S u.1 k)
        invFun := fun ⟨f₁, f₂⟩ =>
          ⟨fun u k => if hu : u ∈ A then (f₁ ⟨u, hu⟩ k).1 else f₂ ⟨u, hu⟩ k, by
            intro v hv
            obtain ⟨u, huA, hv'⟩ := Finset.mem_biUnion.1 hv
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hv'
            simp [huA]⟩
        left_inv := fun ⟨S, _⟩ => by
          ext u k; by_cases hu : u ∈ A <;> simp [hu]
        right_inv := fun ⟨f₁, f₂⟩ => by
          ext u k
          · simp [u.2]
          · simp [u.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_subtype_compl,
      ← pow_mul]
    congr 1 <;> ring_nf
  -- Cover `Bad` by `⋃ a ∈ Icc 1 W, ⋃ A ∈ powersetCard a univ, ⋃ T ∈ powersetCard (6*b*a) univ,
  -- ...`.
  have hcov : Bad ⊆ (Finset.Icc 1 W).biUnion fun a =>
      (Finset.univ.powersetCard a).biUnion fun A =>
        (Finset.univ.powersetCard (6 * b * a)).biUnion fun T =>
          Finset.univ.filter fun S => supportNbhd S A ⊆ T := by
    intro S hS
    obtain ⟨A, hA1, hAW, hltA⟩ := (Finset.mem_filter.1 hS).2
    have h6le : 6 * b * A.card ≤ n := by
      have : 6 * b * A.card ≤ 18 * b * W := by
        calc 6 * b * A.card ≤ 6 * b * W := Nat.mul_le_mul_left _ hAW
        _ ≤ 18 * b * W := Nat.mul_le_mul_right _ (by omega)
      exact this.trans hn
    obtain ⟨T, hsubT, hcardT⟩ :=
      Finset.exists_superset_card_eq (s := supportNbhd S A) (n := 6 * b * A.card)
        (Nat.le_of_lt hltA) (by simpa using h6le)
    refine Finset.mem_biUnion.2 ⟨A.card, Finset.mem_Icc.2 ⟨hA1, hAW⟩, ?_⟩
    refine Finset.mem_biUnion.2 ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcardT⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ S, hsubT⟩
  have htot : (Fintype.card (Fin M → Fin d → Fin n) : ℝ) = (n : ℝ) ^ (M * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [← pow_mul, mul_comm d M]
  have htot_pos : (0 : ℝ) < (n : ℝ) ^ (M * d) := pow_pos (Nat.cast_pos.2 hn_pos) _
  -- Bound `Bad.card / total` term by term.
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 W,
        (M.choose a : ℝ) * (n.choose (6 * b * a) : ℝ) *
          ((6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d)) := by
    have h1 : Bad.card ≤ ∑ a ∈ Finset.Icc 1 W,
        ∑ A ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * b * a),
            ((Finset.univ : Finset (Fin M → Fin d → Fin n)).filter
              fun S => supportNbhd S A ⊆ T).card := by
      refine (Finset.card_le_card hcov).trans ?_
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun A _ => ?_)
      exact Finset.card_biUnion_le
    refine (Nat.cast_le.2 h1).trans_eq ?_
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ A ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * b * a),
          (((Finset.univ : Finset (Fin M → Fin d → Fin n)).filter
            fun S => supportNbhd S A ⊆ T).card : ℝ) =
        (n.choose (6 * b * a) : ℝ) * ((6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d)) := by
      intro A hA
      have hAc : A.card = a := (Finset.mem_powersetCard.1 hA).2
      have hconst : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (6 * b * a),
          (((Finset.univ : Finset (Fin M → Fin d → Fin n)).filter
            fun S => supportNbhd S A ⊆ T).card : ℝ) =
          (6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d) := by
        intro T hT
        have hTc : T.card = 6 * b * a := (Finset.mem_powersetCard.1 hT).2
        rw [hcount_AT A T, hAc, hTc]
        push_cast; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  -- Show each term divided by `n^(M*d)` is at most `(1/4)^a`.
  have hterm : ∀ a ∈ Finset.Icc 1 W,
      ((M.choose a : ℝ) * (n.choose (6 * b * a) : ℝ) *
        ((6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d))) / (n : ℝ) ^ (M * d) ≤
        ((1 : ℝ) / 4) ^ a := by
    intro a ha
    obtain ⟨ha1, haW⟩ := Finset.mem_Icc.1 ha
    by_cases haM : M < a
    · simp [Nat.choose_eq_zero_of_lt haM]
    push Not at haM
    set t := 6 * b * a
    have ht1 : 1 ≤ t := by
      have : 6 * 34 * 1 ≤ t := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hb) ha1
      omega
    have ht_le_third : 3 * t ≤ n := by
      calc 3 * t = 18 * b * a := by ring
      _ ≤ 18 * b * W := Nat.mul_le_mul_left _ haW
      _ ≤ n := hn
    have htn : t ≤ n := by omega
    have hMch : (M.choose a : ℝ) ≤ (M : ℝ) ^ a := by
      have h1 : (M.choose a : ℝ) ≤ (M : ℝ) ^ a / (a.factorial : ℝ) := Nat.choose_le_pow_div a M
      exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a))
    have hnch : (n.choose t : ℝ) ≤ (4 * (n : ℝ) / (t : ℝ)) ^ t := choose_le_pow ht1 htn
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
    have hpow_split : (n : ℝ) ^ ((M - a) * d) / (n : ℝ) ^ (M * d) = ((n : ℝ) ^ (a * d))⁻¹ := by
      have hadd : (M - a) * d + a * d = M * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel haM]
      rw [← hadd, pow_add]
      field_simp [(pow_pos hn_rpos _).ne']
    have hratio : (t : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hn_rpos (by norm_num)]
      have : (3 * t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_le_third
      linarith
    have hbase : (M : ℝ) * (4 : ℝ) ^ (6 * b) * ((1 : ℝ) / 3) ^ (18 * b) ≤ 1 / 4 := by
      have hM_eq : (M : ℝ) = 32 * ((2 : ℝ) ^ 3) ^ b := by
        simp only [M]
        push_cast
        rw [pow_add, pow_mul]
        norm_num
        ring
      have h4_eq : (4 : ℝ) ^ (6 * b) = ((2 : ℝ) ^ 12) ^ b := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (6 * b) = 12 * b by ring,
          pow_mul]
      have h3_eq : ((1 : ℝ) / 3) ^ (18 * b) = (((1 : ℝ) / 3) ^ 18) ^ b := by rw [pow_mul]
      rw [hM_eq, h4_eq, h3_eq]
      have hcomb : 32 * ((2 : ℝ) ^ 3) ^ b * ((2 : ℝ) ^ 12) ^ b * (((1 : ℝ) / 3) ^ 18) ^ b =
          32 * ((2 : ℝ) ^ 15 * ((1 : ℝ) / 3) ^ 18) ^ b := by
        rw [mul_assoc 32, mul_assoc 32, ← mul_pow, ← mul_pow]
        congr 2; ring
      rw [hcomb]
      have hstep : (2 : ℝ) ^ 15 * ((1 : ℝ) / 3) ^ 18 ≤ 1 / 4 := by norm_num
      have hpow : ((2 : ℝ) ^ 15 * ((1 : ℝ) / 3) ^ 18) ^ b ≤ ((1 : ℝ) / 4) ^ 34 :=
        (pow_le_pow_left₀ (by positivity) hstep b).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)
      calc
        32 * ((2 : ℝ) ^ 15 * ((1 : ℝ) / 3) ^ 18) ^ b ≤ 32 * ((1 : ℝ) / 4) ^ 34 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have h_alg :
        (M : ℝ) ^ a * (4 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ (a * d) * ((n : ℝ) ^ (a * d))⁻¹) =
        ((M : ℝ) * (4 : ℝ) ^ (6 * b) * ((t : ℝ) / (n : ℝ)) ^ (18 * b)) ^ a := by
      have hd_eq : a * d = t + 18 * b * a := by simp only [d, t]; ring
      rw [hd_eq, ← inv_pow, ← mul_pow, ← div_eq_mul_inv, pow_add]
      have h4split : (4 * (n : ℝ) / (t : ℝ)) ^ t = (4 : ℝ) ^ t * ((t : ℝ) / (n : ℝ)) ^ t |> fun _ =>
          (4 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t = (4 : ℝ) ^ t := by
        rw [← mul_pow]
        congr 1
        field_simp [ht_pos.ne', hn_rpos.ne']
      calc
        (M : ℝ) ^ a * (4 * (n : ℝ) / (t : ℝ)) ^ t *
            (((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (18 * b * a))
            = (M : ℝ) ^ a * ((4 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
                ((t : ℝ) / (n : ℝ)) ^ (18 * b * a) := by ring
        _ = (M : ℝ) ^ a * (4 : ℝ) ^ (6 * b * a) * ((t : ℝ) / (n : ℝ)) ^ (18 * b * a) := by
          rw [h4split]
        _ = ((M : ℝ) * (4 : ℝ) ^ (6 * b) * ((t : ℝ) / (n : ℝ)) ^ (18 * b)) ^ a := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have ht_cast : (t : ℝ) = 6 * (b : ℝ) * (a : ℝ) := by simp [t]
    rw [← ht_cast]
    calc
      ((M.choose a : ℝ) * (n.choose t : ℝ) * ((t : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d))) /
          (n : ℝ) ^ (M * d)
          = (M.choose a : ℝ) * (n.choose t : ℝ) *
              ((t : ℝ) ^ (a * d) * ((n : ℝ) ^ ((M - a) * d) / (n : ℝ) ^ (M * d))) := by ring
      _ = (M.choose a : ℝ) * (n.choose t : ℝ) * ((t : ℝ) ^ (a * d) * ((n : ℝ) ^ (a * d))⁻¹) := by
        rw [hpow_split]
      _ ≤ (M : ℝ) ^ a * (4 * (n : ℝ) / (t : ℝ)) ^ t *
            ((t : ℝ) ^ (a * d) * ((n : ℝ) ^ (a * d))⁻¹) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hMch hnch (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = ((M : ℝ) * (4 : ℝ) ^ (6 * b) * ((t : ℝ) / (n : ℝ)) ^ (18 * b)) ^ a := h_alg
      _ ≤ ((M : ℝ) * (4 : ℝ) ^ (6 * b) * ((1 : ℝ) / 3) ^ (18 * b)) ^ a :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)) a
      _ ≤ ((1 : ℝ) / 4) ^ a := pow_le_pow_left₀ (by positivity) hbase a
  -- Sum the geometric series `∑_{a=1}^W (1/4)^a < 1`.
  have hgeom : ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a < 1 := by
    have hsum_eq : ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a =
        ((1 : ℝ) / 4) * ∑ k ∈ Finset.range W, ((1 : ℝ) / 4) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha
        exact Finset.mem_range.2 (by omega)
      · intro a₁ ha₁ a₂ ha₂ heq
        obtain ⟨h1, _⟩ := Finset.mem_Icc.1 ha₁
        obtain ⟨h2, _⟩ := Finset.mem_Icc.1 ha₂
        omega
      · intro k hk
        exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.1 hk)⟩,
          Nat.add_sub_cancel k 1⟩
      · intro a ha
        obtain ⟨h1, _⟩ := Finset.mem_Icc.1 ha
        rw [← pow_succ', Nat.sub_add_cancel h1]
    rw [hsum_eq, geom_sum_eq (by norm_num)]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ W := by positivity
    have halg : (1 / 4 : ℝ) * (((1 / 4) ^ W - 1) / (1 / 4 - 1)) = (1 - (1 / 4) ^ W) / 3 := by ring
    linarith
  have hdiv_lt : (Bad.card : ℝ) / (n : ℝ) ^ (M * d) < 1 := by
    calc
      (Bad.card : ℝ) / (n : ℝ) ^ (M * d)
          ≤ (∑ a ∈ Finset.Icc 1 W, (M.choose a : ℝ) * (n.choose (6 * b * a) : ℝ) *
              ((6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d))) / (n : ℝ) ^ (M * d) :=
        div_le_div_of_nonneg_right hcard_le htot_pos.le
      _ = ∑ a ∈ Finset.Icc 1 W,
            ((M.choose a : ℝ) * (n.choose (6 * b * a) : ℝ) *
              ((6 * b * a : ℝ) ^ (a * d) * (n : ℝ) ^ ((M - a) * d))) / (n : ℝ) ^ (M * d) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp only [div_eq_mul_inv]
      _ ≤ ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a := Finset.sum_le_sum hterm
      _ < 1 := hgeom
  rw [htot]
  exact (div_lt_one htot_pos).1 hdiv_lt

/-! ### Counting Lemma 2: Linear Weight-Expanding Sparse Matrices -/

/-- The `r`-th linear form of block `u` determined by supports `S` and coefficients `Mat`. -/
def matRowForm {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (r : Fin b) : LinForm (Fin n) :=
  fun v => ∑ k : Fin d, if S u k = v then Mat u r k else 0

theorem matRowForm_apply {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (u : Fin M) (r : Fin b) (v : Fin n) :
    matRowForm S Mat u r v = ∑ k : Fin d, if S u k = v then Mat u r k else 0 := by
  unfold matRowForm; rfl

/-- Linear combination `F(Mat, c) = ∑_{u ∈ A, r} c u r • matRowForm S Mat u r`. -/
def matCombForm {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (A : Finset (Fin M))
    (c : A → Fin b → ZMod 2) : LinForm (Fin n) :=
  fun v => ∑ u : A, ∑ r : Fin b, c u r * matRowForm S Mat u.1 r v

theorem matCombForm_apply {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (Mat : Fin M → Fin b → Fin d → ZMod 2) (A : Finset (Fin M))
    (c : A → Fin b → ZMod 2) (v : Fin n) :
    matCombForm S Mat A c v = ∑ u : A, ∑ r : Fin b, c u r * matRowForm S Mat u.1 r v := by
  unfold matCombForm; rfl

/-- Hamming weight of a linear form over `Fin n`. -/
def formWeight {n : ℕ} (f : LinForm (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => f v ≠ 0).card

theorem formWeight_eq_card {n : ℕ} (f : LinForm (Fin n)) :
    formWeight f = (Finset.univ.filter fun v : Fin n => f v ≠ 0).card := by
  unfold formWeight; rfl

/-- Exact uniformity of `matCombForm` on `supportNbhd S A` whenever `c` is nonzero on every
block of `A`: for every target `y : supportNbhd S A → ZMod 2`, the number of matrices `Mat`
achieving `matCombForm S Mat A c v = y v` on `supportNbhd S A` is exactly
`2 ^ (M * b * d - (supportNbhd S A).card)`. -/
private theorem card_matCombForm_eq {M b d n : ℕ} (S : Fin M → Fin d → Fin n)
    (A : Finset (Fin M)) (c : A → Fin b → ZMod 2)
    (hsupp : ∀ u : A, ∃ r : Fin b, c u r ≠ 0)
    (y : supportNbhd S A → ZMod 2) :
    ((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter
      fun Mat => ∀ v : supportNbhd S A, matCombForm S Mat A c v.1 = y v).card =
      2 ^ (M * b * d - (supportNbhd S A).card) := by
  classical
  -- For each `v ∈ supportNbhd S A`, choose a pivot `(u_v, r_v, k_v)` with `u_v ∈ A`,
  -- `S u_v k_v = v`, and `c u_v r_v = 1`.
  have hpiv_ex : ∀ v : supportNbhd S A,
      ∃ p : Fin M × Fin b × Fin d,
        ∃ hu : p.1 ∈ A, S p.1 p.2.2 = v.1 ∧ c ⟨p.1, hu⟩ p.2.1 = 1 := fun v => by
    obtain ⟨u, huA, hv'⟩ := Finset.mem_biUnion.1 v.2
    obtain ⟨k, _, hSk⟩ := Finset.mem_image.1 hv'
    obtain ⟨r, hr⟩ := hsupp ⟨u, huA⟩
    have hr1 : c ⟨u, huA⟩ r = 1 := by
      rcases zmod2_eq_zero_or_one (c ⟨u, huA⟩ r) with h0 | h1
      · exact absurd h0 hr
      · exact h1
    exact ⟨(u, r, k), huA, hSk, hr1⟩
  choose piv hpivA hpivS hpivC using hpiv_ex
  have hpiv_inj : Function.Injective piv := fun v₁ v₂ heq => by
    apply Subtype.ext
    rw [← hpivS v₁, ← hpivS v₂, heq]
  let P : Finset (Fin M × Fin b × Fin d) := Finset.univ.image piv
  have hP_card : P.card = (supportNbhd S A).card := by
    rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_coe]
  have hP_le : P.card ≤ M * b * d := by
    have := Finset.card_le_univ P
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using this
  -- Every `Mat` agreeing with `y` on `supportNbhd S A` is uniquely determined by its restriction
  -- to `Pᶜ`! Construct an explicit bijection with `{p // p ∉ P} → ZMod 2`.
  let restOf (Mat : Fin M → Fin b → Fin d → ZMod 2) (q : {p : Fin M × Fin b × Fin d // p ∉ P}) :
      ZMod 2 := Mat q.1.1 q.1.2.1 q.1.2.2
  -- Given `f : {p // p ∉ P} → ZMod 2`, build the zero-at-pivots matrix `Mat₀ f`.
  let matZero (f : {p : Fin M × Fin b × Fin d // p ∉ P} → ZMod 2) :
      Fin M → Fin b → Fin d → ZMod 2 :=
    fun u r k => if h : (u, r, k) ∈ P then 0 else f ⟨(u, r, k), h⟩
  -- For any matrix `Mat` and `v : supportNbhd S A`, isolate the `piv v` entry from `matCombForm`.
  have hisolate : ∀ (Mat : Fin M → Fin b → Fin d → ZMod 2) (v : supportNbhd S A),
      matCombForm S Mat A c v.1 =
        Mat (piv v).1 (piv v).2.1 (piv v).2.2 +
        matCombForm S (fun u r k => if (u, r, k) ∈ P then 0 else Mat u r k) A c v.1 := by
    intro Mat v
    simp only [matCombForm, matRowForm]
    -- Show that for every `(u, r, k)` with `S u k = v.1`, `(u, r, k) ∈ P ↔ (u, r, k) = piv v`.
    have hP_iff : ∀ (u : Fin M) (r : Fin b) (k : Fin d), S u k = v.1 →
        ((u, r, k) ∈ P ↔ (u, r, k) = piv v) := by
      intro u r k hSk
      constructor
      · intro hmem
        obtain ⟨v', _, hv'⟩ := Finset.mem_image.1 hmem
        have hv_eq : v' = v := by
          apply Subtype.ext
          rw [← hpivS v', hv', hSk]
        exact hv_eq ▸ hv'.symm
      · intro heq
        exact heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)
    let g (u : A) (r : Fin b) (k : Fin d) : ZMod 2 :=
      if S u.1 k = v.1 then c u r * Mat u.1 r k else 0
    have hLHS : ∑ u : A, ∑ r : Fin b, c u r * ∑ k : Fin d, (if S u.1 k =
      v.1 then Mat u.1 r k else 0) =
        ∑ p : A × Fin b × Fin d, g p.1 p.2.1 p.2.2 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hSk : S u.1 k = v.1 <;> simp [g, hSk]
    have hRHS : ∑ u : A, ∑ r : Fin b, c u r *
        ∑ k : Fin d, (if S u.1 k = v.1 then (if (u.1, r, k) ∈ P then 0 else Mat u.1 r k) else 0) =
        ∑ p : A × Fin b × Fin d, if (p.1.1, p.2.1, p.2.2) =
          piv v then 0 else g p.1 p.2.1 p.2.2 := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hSk : S u.1 k = v.1
      · simp only [hSk, ↓reduceIte, hP_iff u.1 r k hSk]
        split_ifs <;> simp [g, hSk]
      · simp [g, hSk]
    rw [hLHS, hRHS]
    let p₀ : A × Fin b × Fin d := (⟨(piv v).1, hpivA v⟩, (piv v).2.1, (piv v).2.2)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    have hp₀_val : g p₀.1 p₀.2.1 p₀.2.2 = Mat (piv v).1 (piv v).2.1 (piv v).2.2 := by
      simp [g, p₀, hpivS v, hpivC v]
    have hp₀_zero : (if (p₀.1.1, p₀.2.1, p₀.2.2) =
      piv v then (0 : ZMod 2) else g p₀.1 p₀.2.1 p₀.2.2) = 0 := by
      simp [p₀]
    rw [hp₀_zero, hp₀_val, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : (p.1.1, p.2.1, p.2.2) ≠ piv v := fun heq => by
      have hp_eq : p = p₀ := by
        rcases p with ⟨⟨u, hu⟩, r, k⟩
        refine Prod.ext (Subtype.ext (congrArg Prod.fst heq))
          (Prod.ext (congrArg (fun q => q.2.1) heq) (congrArg (fun q => q.2.2) heq))
      exact (Finset.mem_erase.1 hp).1 hp_eq
    simp [hne]
  -- Build the bijection between valid `Mat`s and `{p // p ∉ P} → ZMod 2`.
  let buildMat (f : {p : Fin M × Fin b × Fin d // p ∉ P} → ZMod 2) :
      Fin M → Fin b → Fin d → ZMod 2 :=
    fun u r k =>
      if h : (u, r, k) ∈ P then
        let v := (Finset.mem_image.1 h).choose
        y v + matCombForm S (matZero f) A c v.1
      else f ⟨(u, r, k), h⟩
  have hbuild_piv : ∀ f (v : supportNbhd S A),
      buildMat f (piv v).1 (piv v).2.1 (piv v).2.2 =
        y v + matCombForm S (matZero f) A c v.1 := fun f v => by
    have hmem : piv v ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ v)
    dsimp only [buildMat]
    simp only [hmem, ↓reduceDIte]
    have hv_eq : (Finset.mem_image.1 hmem).choose = v :=
      hpiv_inj (Finset.mem_image.1 hmem).choose_spec.2
    rw [hv_eq]
  have hbuild_rest : ∀ f (u : Fin M) (r : Fin b) (k : Fin d),
      (if (u, r, k) ∈ P then (0 : ZMod 2) else buildMat f u r k) = matZero f u r k := by
    intro f u r k
    by_cases h : (u, r, k) ∈ P <;> simp [h, buildMat, matZero]
  let equiv : { Mat : Fin M → Fin b → Fin d → ZMod 2 //
      ∀ v : supportNbhd S A, matCombForm S Mat A c v.1 = y v } ≃
      ({p : Fin M × Fin b × Fin d // p ∉ P} → ZMod 2) :=
    { toFun := fun ⟨Mat, _⟩ => restOf Mat
      invFun := fun f => ⟨buildMat f, fun v => by
        rw [hisolate (buildMat f) v, hbuild_piv f v]
        have hzero : (fun u r k => if (u, r, k) ∈ P then (0 : ZMod 2) else buildMat f u r k) =
            matZero f := by
          ext u r k; exact hbuild_rest f u r k
        rw [hzero, add_assoc, zmod2_add_self, add_zero]⟩
      left_inv := fun ⟨Mat, hMat⟩ => by
        apply Subtype.ext
        ext u r k
        by_cases h : (u, r, k) ∈ P
        · obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h
          have hzero : matZero (restOf Mat) =
              fun u r k => if (u, r, k) ∈ P then 0 else Mat u r k := by
            ext u' r' k'
            by_cases h' : (u', r', k') ∈ P <;> simp [matZero, restOf, h']
          have h1 := hisolate Mat v
          rw [hMat v] at h1
          have h2 : Mat (piv v).1 (piv v).2.1 (piv v).2.2 =
              y v + matCombForm S (matZero (restOf Mat)) A c v.1 := by
            rw [hzero, h1, add_assoc, zmod2_add_self, add_zero]
          have h3 := hbuild_piv (restOf Mat) v
          have hp_eq : (u, r, k) = piv v := hv.symm
          have hu : u = (piv v).1 := congrArg Prod.fst hp_eq
          have hr : r = (piv v).2.1 := congrArg (fun q => q.2.1) hp_eq
          have hk : k = (piv v).2.2 := congrArg (fun q => q.2.2) hp_eq
          subst hu; subst hr; subst hk
          exact h3.trans h2.symm
        · simp [buildMat, restOf, h]
      right_inv := fun f => by
        ext ⟨⟨u, r, k⟩, h⟩
        simp [restOf, buildMat, h] }
  rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_fun, ZMod.card 2,
    Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hP_card,
    ← Nat.mul_assoc]

/-- Parameterized helper for `exists_linear_expander_matrices` keeping `M` and `d` abstract. -/
private theorem exists_linear_expander_matrices_aux {n b W M d : ℕ} (hb : 34 ≤ b)
    (hM : M = 2 ^ (3 * b + 5)) (hd : d = 24 * b)
    (S : Fin M → Fin d → Fin n)
    (hS : ∀ A : Finset (Fin M), 1 ≤ A.card → A.card ≤ W →
      6 * b * A.card ≤ (supportNbhd S A).card) :
    ∃ Mat : Fin M → Fin b → Fin d → ZMod 2,
      ∀ (A : Finset (Fin M)), 1 ≤ A.card → A.card ≤ W →
        ∀ (c : A → Fin b → ZMod 2), (∀ u : A, ∃ r : Fin b, c u r ≠ 0) →
          6 * A.card ≤ formWeight (matCombForm S Mat A c) := by
  classical
  let Bad : Finset (Fin M → Fin b → Fin d → ZMod 2) :=
    Finset.univ.filter fun Mat =>
      ∃ A : Finset (Fin M), 1 ≤ A.card ∧ A.card ≤ W ∧
        ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
          formWeight (matCombForm S Mat A c) < 6 * A.card
  suffices hlt : (Bad.card : ℝ) < (Fintype.card (Fin M → Fin b → Fin d → ZMod 2) : ℝ) by
    have hlt_nat : Bad.card < (Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).card := by
      rw [Finset.card_univ]; exact_mod_cast hlt
    obtain ⟨Mat, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
    refine ⟨Mat, fun A hA1 hAW c hc => ?_⟩
    by_contra hbad
    push Not at hbad
    exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ Mat, A, hA1, hAW, c, hc, hbad⟩)
  -- For fixed `(A, c)` with `c` nonzero on all of `A`, count `Mat` with `formWeight < 6 * A.card`.
  have hcount_Ac : ∀ (A : Finset (Fin M)) (hA1 : 1 ≤ A.card) (hAW : A.card ≤ W)
      (c : A → Fin b → ZMod 2) (hc : ∀ u : A, ∃ r : Fin b, c u r ≠ 0),
      (((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter
        fun Mat => formWeight (matCombForm S Mat A c) < 6 * A.card).card : ℝ) ≤
        (16 * (b : ℝ)) ^ (6 * A.card) * (2 : ℝ) ^ (M * b * d - 6 * b * A.card) := by
    intro A hA1 hAW c hc
    set N := (supportNbhd S A).card
    have hN_ge : 6 * b * A.card ≤ N := hS A hA1 hAW
    have hN_le : N ≤ d * A.card := by
      calc
        N ≤ ∑ u ∈ A, (Finset.univ.image (S u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ A, d := Finset.sum_le_sum fun u _ =>
          Finset.card_image_le.trans (by simp)
        _ = d * A.card := by simp [mul_comm]
    -- Every `Mat` with `formWeight < 6 * A.card` has restriction `y : supportNbhd S A → ZMod 2`
    -- of weight `< 6 * A.card` (since `matCombForm` vanishes outside `supportNbhd S A`).
    let LowY : Finset (supportNbhd S A → ZMod 2) :=
      Finset.univ.filter fun y => (Finset.univ.filter fun v : supportNbhd S A => y v ≠
        0).card < 6 * A.card
    have hsub : (Finset.univ.filter fun Mat => formWeight (matCombForm S Mat A c) < 6 * A.card) ⊆
        LowY.biUnion fun y => Finset.univ.filter fun Mat =>
          ∀ v : supportNbhd S A, matCombForm S Mat A c v.1 = y v := by
      intro Mat hMat
      have hwt := (Finset.mem_filter.1 hMat).2
      let y : supportNbhd S A → ZMod 2 := fun v => matCombForm S Mat A c v.1
      refine Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ Mat, fun _ => rfl⟩⟩
      have hinj_le : (Finset.univ.filter fun v : supportNbhd S A => y v ≠ 0).card ≤
          formWeight (matCombForm S Mat A c) := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ v.1, (Finset.mem_filter.1 hv).2⟩
      exact lt_of_le_of_lt hinj_le hwt
    have hcard_LowY : LowY.card ≤ ∑ k ∈ Finset.range (6 * A.card + 1), N.choose k := by
      -- Map each `y ∈ LowY` to its support subset of `supportNbhd S A` (injective since `ZMod 2`).
      let supp (y : supportNbhd S A → ZMod 2) : Finset (supportNbhd S A) :=
        Finset.univ.filter fun v => y v ≠ 0
      have hsupp_inj : Set.InjOn supp LowY := fun y₁ _ y₂ _ heq => by
        ext v
        have hiff : y₁ v ≠ 0 ↔ y₂ v ≠ 0 := by
          have := Finset.ext_iff.1 heq v
          simpa [supp] using this
        rcases zmod2_eq_zero_or_one (y₁ v) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (y₂ v) with h2 | h2 <;> simp_all
      have himg : LowY.image supp ⊆ (Finset.range (6 * A.card + 1)).biUnion
          fun k => (Finset.univ : Finset (supportNbhd S A)).powersetCard k := by
        intro s hs
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
        have hlt := (Finset.mem_filter.1 hy).2
        change (supp y).card < 6 * A.card at hlt
        refine Finset.mem_biUnion.2 ⟨(supp y).card, Finset.mem_range.2 (by omega),
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
      calc
        LowY.card = (LowY.image supp).card := (Finset.card_image_of_injOn hsupp_inj).symm
        _ ≤ ((Finset.range (6 * A.card + 1)).biUnion
              fun k => (Finset.univ : Finset (supportNbhd S A)).powersetCard k).card :=
          Finset.card_le_card himg
        _ ≤ ∑ k ∈ Finset.range (6 * A.card + 1),
              ((Finset.univ : Finset (supportNbhd S A)).powersetCard k).card :=
          Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.range (6 * A.card + 1), N.choose k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    have hcard_union : ((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter
        fun Mat => formWeight (matCombForm S Mat A c) < 6 * A.card).card ≤
        LowY.card * 2 ^ (M * b * d - N) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      have hconst : ∀ y ∈ LowY,
          ((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter
            fun Mat => ∀ v : supportNbhd S A, matCombForm S Mat A c v.1 = y v).card =
          2 ^ (M * b * d - N) := fun y _ => card_matCombForm_eq S A c hc y
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have h6a_le_N : 6 * A.card ≤ N :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans (by
        rw [Nat.mul_right_comm]; exact hN_ge)
    have hLowY_real : (LowY.card : ℝ) ≤ (16 * (b : ℝ)) ^ (6 * A.card) := by
      have h1 : (LowY.card : ℝ) ≤ ∑ k ∈ Finset.range (6 * A.card + 1), (N.choose k : ℝ) := by
        exact_mod_cast hcard_LowY
      refine h1.trans ((sum_choose_le_pow (by omega) h6a_le_N).trans ?_)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ (by positivity)]
      have hN_rle : (N : ℝ) ≤ 24 * (b : ℝ) * (A.card : ℝ) := by
        have : N ≤ 24 * b * A.card := by rw [← hd]; exact hN_le
        exact_mod_cast this
      push_cast
      nlinarith
    have hpow_le : (2 : ℝ) ^ (M * b * d - N) ≤ (2 : ℝ) ^ (M * b * d - 6 * b * A.card) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left hN_ge _)
    calc
      (((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter
          fun Mat => formWeight (matCombForm S Mat A c) < 6 * A.card).card : ℝ)
          ≤ (LowY.card : ℝ) * (2 : ℝ) ^ (M * b * d - N) := by exact_mod_cast hcard_union
      _ ≤ (16 * (b : ℝ)) ^ (6 * A.card) * (2 : ℝ) ^ (M * b * d - 6 * b * A.card) :=
        mul_le_mul hLowY_real hpow_le (by positivity) (by positivity)
  -- Union bound over `a = 1..W`, `A` of size `a`, and `c : A → Fin b → ZMod 2`.
  have htot : (Fintype.card (Fin M → Fin b → Fin d → ZMod 2) : ℝ) = (2 : ℝ) ^ (M * b * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card 2, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  have htot_pos : (0 : ℝ) < (2 : ℝ) ^ (M * b * d) := by positivity
  have hbad_le : (Bad.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 W,
      (M.choose a : ℝ) * (2 : ℝ) ^ (b * a) *
        ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a)) := by
    have hcov : Bad ⊆ (Finset.Icc 1 W).biUnion fun a =>
        (Finset.univ.powersetCard a).biUnion fun A =>
          Finset.univ.filter fun Mat =>
            ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
              formWeight (matCombForm S Mat A c) < 6 * a := by
      intro Mat hMat
      obtain ⟨A, hA1, hAW, c, hc, hltA⟩ := (Finset.mem_filter.1 hMat).2
      refine Finset.mem_biUnion.2 ⟨A.card, Finset.mem_Icc.2 ⟨hA1, hAW⟩, ?_⟩
      refine Finset.mem_biUnion.2 ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ Mat, c, hc, hltA⟩
    have h1 : Bad.card ≤ ∑ a ∈ Finset.Icc 1 W,
        ∑ A ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
          ((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter fun Mat =>
            ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
              formWeight (matCombForm S Mat A c) < 6 * a).card :=
      (Finset.card_le_card hcov).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨ha1, haW⟩ := Finset.mem_Icc.1 ha
    have hA_bound : ∀ A ∈ (Finset.univ : Finset (Fin M)).powersetCard a,
        (((Finset.univ : Finset (Fin M → Fin b → Fin d → ZMod 2)).filter fun Mat =>
          ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
            formWeight (matCombForm S Mat A c) < 6 * a).card : ℝ) ≤
        (2 : ℝ) ^ (b * a) * ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a)) := by
      intro A hA
      have hAc : A.card = a := (Finset.mem_powersetCard.1 hA).2
      let GoodC : Finset (A → Fin b → ZMod 2) :=
        Finset.univ.filter fun c => ∀ u : A, ∃ r : Fin b, c u r ≠ 0
      have hsubC : (Finset.univ.filter fun Mat =>
          ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
            formWeight (matCombForm S Mat A c) < 6 * a) ⊆
          GoodC.biUnion fun c => Finset.univ.filter fun Mat =>
            formWeight (matCombForm S Mat A c) < 6 * A.card := by
        intro Mat hMat
        obtain ⟨c, hc, hltA⟩ := (Finset.mem_filter.1 hMat).2
        refine Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ Mat, hAc ▸ hltA⟩⟩
      have hleC : (((Finset.univ.filter fun Mat =>
          ∃ c : A → Fin b → ZMod 2, (∀ u : A, ∃ r : Fin b, c u r ≠ 0) ∧
            formWeight (matCombForm S Mat A c) < 6 * a).card : ℕ) : ℝ) ≤
          ∑ c ∈ GoodC, (((Finset.univ.filter fun Mat =>
            formWeight (matCombForm S Mat A c) < 6 * A.card).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsubC).trans Finset.card_biUnion_le
      refine hleC.trans ?_
      have hsum_le : ∑ c ∈ GoodC, (((Finset.univ.filter fun Mat =>
            formWeight (matCombForm S Mat A c) < 6 * A.card).card : ℕ) : ℝ) ≤
          ∑ _c ∈ GoodC, ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a)) :=
        Finset.sum_le_sum fun c hc => by
          simpa [hAc] using hcount_Ac A (hAc ▸ ha1) (hAc ▸ haW) c (Finset.mem_filter.1 hc).2
      refine hsum_le.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hcardC : GoodC.card ≤ 2 ^ (b * a) := by
        have hle := Finset.card_le_univ GoodC
        simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card 2, ← pow_mul,
          hAc] using hle
      exact_mod_cast hcardC
    refine (Finset.sum_le_sum hA_bound).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
  -- Bound each summand divided by `2^(M*b*d)` by `(1/4)^a`.
  have hterm : ∀ a ∈ Finset.Icc 1 W,
      ((M.choose a : ℝ) * (2 : ℝ) ^ (b * a) *
        ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a))) / (2 : ℝ) ^ (M * b * d) ≤
        ((1 : ℝ) / 4) ^ a := by
    intro a ha
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.1 ha
    by_cases haM : M < a
    · simp [Nat.choose_eq_zero_of_lt haM]
    push Not at haM
    have h6ba_le : 6 * b * a ≤ M * b * d := by
      calc
        6 * b * a ≤ 24 * b * a := Nat.mul_le_mul_right _ (by omega)
        _ = a * d := by rw [hd]; ring
        _ ≤ M * d := Nat.mul_le_mul_right d haM
        _ ≤ M * d * b := Nat.le_mul_of_pos_right _ (by omega)
        _ = M * b * d := by ring
    have hpow_div : (2 : ℝ) ^ (M * b * d - 6 * b * a) / (2 : ℝ) ^ (M * b * d) =
        ((2 : ℝ) ^ (6 * b * a))⁻¹ := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel h6ba_le, pow_add]
      field_simp [(by positivity : (2 : ℝ) ^ (M * b * d - 6 * b * a) ≠ 0)]
    have hMch : (M.choose a : ℝ) ≤ (M : ℝ) ^ a := by
      have h1 : (M.choose a : ℝ) ≤ (M : ℝ) ^ a / (a.factorial : ℝ) := Nat.choose_le_pow_div a M
      exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a))
    have hbase : (M : ℝ) * (2 : ℝ) ^ b * (16 * (b : ℝ)) ^ 6 / (2 : ℝ) ^ (6 * b) ≤ 1 / 4 := by
      have hbp : (b : ℝ) ^ 6 < (2 : ℝ) ^ b := by exact_mod_cast pow_six_lt_two_pow (by omega)
      have hM_eq : (M : ℝ) = (2 : ℝ) ^ (3 * b + 5) := by rw [hM]; push_cast; rfl
      rw [hM_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hlhs : (2 : ℝ) ^ (3 * b + 5) * (2 : ℝ) ^ b * (16 * (b : ℝ)) ^ 6 * 4 =
          (2 : ℝ) ^ (4 * b + 31) * (b : ℝ) ^ 6 := by
        have h16 : (16 : ℝ) ^ 6 = (2 : ℝ) ^ 24 := by norm_num
        rw [mul_pow, h16]
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4]
        calc
          (2 : ℝ) ^ (3 * b + 5) * (2 : ℝ) ^ b * ((2 : ℝ) ^ 24 * (b : ℝ) ^ 6) * (2 : ℝ) ^ 2
              = ((2 : ℝ) ^ (3 * b +
                5) * (2 : ℝ) ^ b * (2 : ℝ) ^ 24 * (2 : ℝ) ^ 2) * (b : ℝ) ^ 6 := by ring
          _ = (2 : ℝ) ^ (4 * b + 31) * (b : ℝ) ^ 6 := by
            congr 1; repeat rw [← pow_add]
            congr 1; omega
      rw [hlhs, one_mul]
      calc
        (2 : ℝ) ^ (4 * b + 31) * (b : ℝ) ^ 6 ≤ (2 : ℝ) ^ (4 * b + 31) * (2 : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hbp.le (by positivity)
        _ = (2 : ℝ) ^ (5 * b + 31) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (6 * b) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      ((M.choose a : ℝ) * (2 : ℝ) ^ (b * a) *
        ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a))) / (2 : ℝ) ^ (M * b * d)
          = (M.choose a : ℝ) * (2 : ℝ) ^ (b * a) * (16 * (b : ℝ)) ^ (6 * a) *
              ((2 : ℝ) ^ (M * b * d - 6 * b * a) / (2 : ℝ) ^ (M * b * d)) := by ring
      _ = (M.choose a : ℝ) * (2 : ℝ) ^ (b * a) * (16 * (b : ℝ)) ^ (6 * a) *
            ((2 : ℝ) ^ (6 * b * a))⁻¹ := by rw [hpow_div]
      _ ≤ (M : ℝ) ^ a * (2 : ℝ) ^ (b * a) * (16 * (b : ℝ)) ^ (6 * a) *
            ((2 : ℝ) ^ (6 * b * a))⁻¹ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMch (by positivity)) (by positivity)) (by positivity)
      _ = ((M : ℝ) * (2 : ℝ) ^ b * (16 * (b : ℝ)) ^ 6 / (2 : ℝ) ^ (6 * b)) ^ a := by
        symm
        rw [div_pow, mul_pow, mul_pow, ← pow_mul (2 : ℝ) b a,
          ← pow_mul (16 * (b : ℝ)) 6 a, ← pow_mul (2 : ℝ) (6 * b) a, div_eq_mul_inv]
      _ ≤ ((1 : ℝ) / 4) ^ a := pow_le_pow_left₀ (by positivity) hbase a
  have hgeom : ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a < 1 := by
    have hsum_eq : ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a =
        ((1 : ℝ) / 4) * ∑ k ∈ Finset.range W, ((1 : ℝ) / 4) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun a _ => a - 1)
        (fun a ha => Finset.mem_range.2 (by have := Finset.mem_Icc.1 ha; omega))
        (fun a₁ ha₁ a₂ ha₂ heq => by
          have := Finset.mem_Icc.1 ha₁; have := Finset.mem_Icc.1 ha₂; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.1 hk)⟩,
          Nat.add_sub_cancel k 1⟩)
        (fun a ha => by
          have := Finset.mem_Icc.1 ha; rw [← pow_succ', Nat.sub_add_cancel this.1])
    rw [hsum_eq, geom_sum_eq (by norm_num)]
    have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ W := by positivity
    have halg : (1 / 4 : ℝ) * (((1 / 4) ^ W - 1) / (1 / 4 - 1)) = (1 - (1 / 4) ^ W) / 3 := by ring
    linarith
  have hdiv_lt : (Bad.card : ℝ) / (2 : ℝ) ^ (M * b * d) < 1 := by
    calc
      (Bad.card : ℝ) / (2 : ℝ) ^ (M * b * d)
          ≤ (∑ a ∈ Finset.Icc 1 W, (M.choose a : ℝ) * (2 : ℝ) ^ (b * a) *
              ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a))) /
              (2 : ℝ) ^ (M * b * d) :=
        div_le_div_of_nonneg_right hbad_le htot_pos.le
      _ = ∑ a ∈ Finset.Icc 1 W, ((M.choose a : ℝ) * (2 : ℝ) ^ (b * a) *
            ((16 * (b : ℝ)) ^ (6 * a) * (2 : ℝ) ^ (M * b * d - 6 * b * a))) /
            (2 : ℝ) ^ (M * b * d) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp only [div_eq_mul_inv]
      _ ≤ ∑ a ∈ Finset.Icc 1 W, ((1 : ℝ) / 4) ^ a := Finset.sum_le_sum hterm
      _ < 1 := hgeom
  rw [htot]
  exact (div_lt_one htot_pos).1 hdiv_lt

/-- **Counting Lemma 2**: given supports `S` with boundary expansion `|supportNbhd S A| ≥ 6*b*|A|`
for all `1 ≤ |A| ≤ W`, with `b ≥ 34`, `d = 24 * b`, `M = 2 ^ (3 * b + 5)`, there exist sparse
matrices `Mat : Fin M → Fin b → Fin d → ZMod 2` such that every nonempty `A ⊆ Fin M` of size
`≤ W` and every `c : A → Fin b → ZMod 2` nonzero on every block of `A` satisfies
`formWeight (matCombForm S Mat A c) ≥ 6 * A.card`. -/
theorem exists_linear_expander_matrices {n b W : ℕ} (hb : 34 ≤ b)
    (S : Fin (2 ^ (3 * b + 5)) → Fin (24 * b) → Fin n)
    (hS : ∀ A : Finset (Fin (2 ^ (3 * b + 5))), 1 ≤ A.card → A.card ≤ W →
      6 * b * A.card ≤ (supportNbhd S A).card) :
    ∃ Mat : Fin (2 ^ (3 * b + 5)) → Fin b → Fin (24 * b) → ZMod 2,
      ∀ (A : Finset (Fin (2 ^ (3 * b + 5)))), 1 ≤ A.card → A.card ≤ W →
        ∀ (c : A → Fin b → ZMod 2), (∀ u : A, ∃ r : Fin b, c u r ≠ 0) →
          6 * A.card ≤ formWeight (matCombForm S Mat A c) :=
  exists_linear_expander_matrices_aux hb rfl rfl S hS


end Papers.lipics_ccc_2026_13

end
