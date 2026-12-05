module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Prelims
public import Papers.arxiv_2605_22813.FlatTesting
public import Papers.arxiv_2605_22813.HyperplaneAgreementMain
public import Papers.arxiv_2605_22813.SemiSampleSmallDist
public import Papers.arxiv_2605_22813.SemiSampleGeneral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Sample-Based Testers for Reed–Muller Codes (Section 5.1)

This module formalizes Section 5.1 (`main.tex:914-930, 974-1221`) of `arXiv:2605.22813`:

## Main definitions

* `rmDelta`, `rmQueryCount`: the distance lower bound $\delta_0 = q^{-d/(q-1)}$ and query count
  $s_k = \lceil 100 \ln |\mathrm{RM}[k, q, d]| / \delta_0 \rceil + 1$ for Reed–Muller codes.

## Main results

* `rmQueryCount_le_choose` and `rmQueryCount_asymptotic_bound`: Equations `eq: s bound` and
  `eq:asymptotic_bound_for query_complexity_SSB`.
* `rmQueryCount_small`: **Claim 5.4** (`fact: sk small`) — $s_k / q^k \le q^{-c}$ for
  $k \ge 8d + 3c + 24$.
* `hyperplane_agreement_rm`: **Claim 5.5** (`lm: hyperplane deg d`) — hyperplane agreement
  specialized to Reed–Muller codes.
* `semiSample_small_distance_rm`, `semiSample_large_distance_rm`, and `semiSample_soundness_rm`:
  **Lemma 5.6**, **Lemma 5.7**, and **Theorem 5.1** (`th: semi-sample rm`).
* `semiSample_soundness_rm_binary_deg_one`: unconditional non-vacuity instantiation of Theorem 5.1
  on $\mathrm{RM}[n, 2, 1]$ ($n \ge 167$) with zero extra hypotheses.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset MvPolynomial

section RMParametersAndBounds

/-- Minimum-distance bound $\delta_0 := q^{-d/(q-1)}$ for $\mathrm{RM}[n, q, d]$
(`main.tex:917`). -/
@[expose] noncomputable def rmDelta (F : Type*) [Fintype F] (d : ℕ) : ℝ :=
  (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1))

theorem rmDelta_eq (F : Type*) [Fintype F] (d : ℕ) :
    rmDelta F d = (Fintype.card F : ℝ) ^ (-(d : ℝ) / ((Fintype.card F : ℝ) - 1)) := rfl

/-- Query complexity $s_k := \lceil 100 \ln |\mathrm{RM}[k, q, d]| / \delta_0 \rceil + 1$ of the
semi-sample-based tester for Reed–Muller codes (`main.tex:919`). -/
@[expose] noncomputable def rmQueryCount (F : Type*) [Field F] [Fintype F] (k d : ℕ) : ℕ :=
  Nat.ceil (100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d) + 1

theorem rmQueryCount_eq (F : Type*) [Field F] [Fintype F] (k d : ℕ) :
    rmQueryCount F k d = Nat.ceil (100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d) + 1 :=
  rfl

/-- Elementary characteristic bounds for a finite field `F`: `p = ringChar F` satisfies `2 ≤ p`
and `1 ≤ q / p ≤ q / 2`. -/
private theorem finiteField_char_bounds (F : Type*) [Field F] [Fintype F] :
    2 ≤ ringChar F ∧
      (1 : ℝ) ≤ (Fintype.card F : ℝ) / (ringChar F : ℝ) ∧
      (Fintype.card F : ℝ) / (ringChar F : ℝ) ≤ (Fintype.card F : ℝ) / 2 := by
  obtain ⟨m, hp_prime, hcard⟩ := FiniteField.card F (ringChar F)
  have hp2 : 2 ≤ ringChar F := hp_prime.two_le
  have hp_le_q : ringChar F ≤ Fintype.card F := by
    rw [hcard]
    calc ringChar F = ringChar F ^ 1 := (pow_one _).symm
      _ ≤ ringChar F ^ (m : ℕ) := Nat.pow_le_pow_right hp_prime.pos m.2
  have hp_pos : (0 : ℝ) < (ringChar F : ℝ) := by exact_mod_cast hp_prime.pos
  have hp2R : (2 : ℝ) ≤ (ringChar F : ℝ) := by exact_mod_cast hp2
  refine ⟨hp2, ?_, ?_⟩
  · rw [le_div_iff₀ hp_pos, one_mul]; exact_mod_cast hp_le_q
  · exact div_le_div_of_nonneg_left (card_field_pos F).le (by norm_num) hp2R

theorem testingDim_ge_two (F : Type*) [Field F] [Fintype F] (d : ℕ) : 2 ≤ testingDim F d := by
  rw [testingDim_eq]
  obtain ⟨_, _, hqp_le⟩ := finiteField_char_bounds F
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ) := by
    linarith
  have hpos : 0 < ((d : ℝ) + 1) /
      ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ)) := by positivity
  have h1 : 1 ≤ Nat.ceil (((d : ℝ) + 1) /
      ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ))) :=
    Nat.ceil_pos.mpr hpos
  omega

theorem testingDim_le_add_two (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    testingDim F d ≤ d + 2 := by
  rw [testingDim_eq]
  obtain ⟨_, _, hqp_le⟩ := finiteField_char_bounds F
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
  have hden1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ) := by
    linarith
  have hle : ((d : ℝ) + 1) / ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ)) ≤
      ((d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have hceil : Nat.ceil (((d : ℝ) + 1) /
      ((Fintype.card F : ℝ) - (Fintype.card F : ℝ) / (ringChar F : ℝ))) ≤ d + 1 :=
    Nat.ceil_le.mpr hle
  omega

theorem testingDim_zero (F : Type*) [Field F] [Fintype F] : testingDim F 0 = 2 :=
  le_antisymm (testingDim_le_add_two F 0) (testingDim_ge_two F 0)

theorem inv_rmDelta_le_pow_testingDim (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (rmDelta F d)⁻¹ ≤ (Fintype.card F : ℝ) ^ (testingDim F d - 1) := by
  unfold rmDelta
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  obtain ⟨_, hqp1, hqp2⟩ := finiteField_char_bounds F
  have hden_pos : 0 < q - q / (ringChar F : ℝ) := by linarith
  have hden_le : q - q / (ringChar F : ℝ) ≤ q - 1 := by linarith
  rw [← Real.rpow_neg hqpos.le, neg_div, neg_neg, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h1 : (d : ℝ) / (q - 1) ≤ ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) := by
    calc
      (d : ℝ) / (q - 1) ≤ (d : ℝ) / (q - q / (ringChar F : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg d) hden_pos hden_le
      _ ≤ ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have h2 : ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) ≤ ((testingDim F d - 1 : ℕ) : ℝ) := by
    rw [testingDim_eq, Nat.add_sub_cancel]
    exact Nat.le_ceil _
  exact h1.trans h2

variable {F : Type*} [Field F] [Fintype F]

theorem rmDelta_pos (d : ℕ) : 0 < rmDelta F d :=
  Real.rpow_pos_of_pos (card_field_pos F) _

theorem rmDelta_le_one (d : ℕ) : rmDelta F d ≤ 1 := by
  unfold rmDelta
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    have := card_field_ge_two F; exact_mod_cast (by omega : 1 ≤ Fintype.card F)
  have hqsub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg d)) hqsub.le)

theorem rmQueryCount_eq_generalQueryCount {n k : ℕ} (hkn : k ≤ n) (d : ℕ) :
    rmQueryCount F k d = generalQueryCount (rmCode F d n) k (rmDelta F d) := by
  rw [rmQueryCount_eq, generalQueryCount_eq, restrictedFamily_rmCode hkn d]

theorem rmQueryCount_ge_log (k d : ℕ) :
    100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤ (rmQueryCount F k d : ℝ) := by
  unfold rmQueryCount
  have h1 := Nat.le_ceil (100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d)
  push_cast; linarith

private theorem rmQueryCount_ge_fifty_div_delta (k d : ℕ) :
    50 / rmDelta F d ≤ (rmQueryCount F k d : ℝ) := by
  have hcard_ge2 : 2 ≤ (rmCode F d k).ncard := by
    have hnt : (rmCode F d k).Nontrivial :=
      nontrivial_of_codeMinDist_pos (lt_of_lt_of_le (rmDelta_pos (F :=
        F) d) (rmCode_minDist_ge k d))
    exact (Set.one_lt_ncard (Set.toFinite _)).mpr hnt
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((rmCode F d k).ncard : ℝ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h1
    exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hcard_ge2))
  exact (div_le_div_of_nonneg_right (by linarith) (rmDelta_pos (F := F) d).le).trans
    (rmQueryCount_ge_log k d)

/-- **Equation `eq: s bound`** (`main.tex:978`):
$s_k \le 100 \, q^{t_{q,d}} \binom{d + k}{k}$ for all finite fields $F$ and all $k, d \in
\mathbb{N}$.
-/
theorem rmQueryCount_le_choose (k d : ℕ) :
    (rmQueryCount F k d : ℝ) ≤
      100 * (Fintype.card F : ℝ) ^ testingDim F d * (Nat.choose (d + k) k : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hncard_pos : (0 : ℝ) < ((rmCode F d k).ncard : ℝ) := by
    have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hlog_le : Real.log ((rmCode F d k).ncard : ℝ) ≤
      (Nat.choose (d + k) k : ℝ) * Real.log q := by
    have hnc := ncard_rmCode_le (F := F) k d
    have hch : Nat.choose (k + d) d = Nat.choose (d + k) k := by
      rw [Nat.add_comm k d, Nat.choose_symm_add]
    rw [hch] at hnc
    calc
      Real.log ((rmCode F d k).ncard : ℝ)
        ≤ Real.log (q ^ Nat.choose (d + k) k) :=
          Real.log_le_log hncard_pos (by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hnc)
      _ = (Nat.choose (d + k) k : ℝ) * Real.log q := Real.log_pow q _
  have hinv := inv_rmDelta_le_pow_testingDim F d
  have hlog_q : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hqpos
  have ht2 : 2 ≤ testingDim F d := testingDim_ge_two F d
  have hqt1_ge2 : (2 : ℝ) ≤ q ^ (testingDim F d - 1) := by
    calc (2 : ℝ) ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (testingDim F d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hqt_eq : q ^ testingDim F d = q ^ (testingDim F d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ testingDim F d)]
  have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (d + k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ d + k)
  have hceil_lt : (rmQueryCount F k d : ℝ) <
      100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d + 2 := by
    unfold rmQueryCount
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) /
        rmDelta F d by
      refine div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (rmDelta_pos d).le
      have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne')
    push_cast; linarith
  have hmain : 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤
      100 * q ^ (testingDim F d - 1) * Real.log q * (Nat.choose (d + k) k : ℝ) := by
    rw [div_eq_mul_inv]
    have h1 : 100 * Real.log ((rmCode F d k).ncard : ℝ) * (rmDelta F d)⁻¹ ≤
        100 * ((Nat.choose (d + k) k : ℝ) * Real.log q) * q ^ (testingDim F d - 1) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) hinv
        (inv_nonneg.mpr (rmDelta_pos d).le)
        (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))))
    linarith
  have hstep : 100 * q ^ (testingDim F d - 1) * Real.log q * (Nat.choose (d + k) k : ℝ) + 2 ≤
      100 * q ^ testingDim F d * (Nat.choose (d + k) k : ℝ) := by
    rw [hqt_eq]
    have h1 : 100 * q ^ (testingDim F d - 1) * Real.log q ≤
        100 * q ^ (testingDim F d - 1) * (q - 1) :=
      mul_le_mul_of_nonneg_left hlog_q (by positivity)
    have h2 : 100 * q ^ (testingDim F d - 1) * Real.log q * (Nat.choose (d + k) k : ℝ) ≤
        100 * q ^ (testingDim F d - 1) * (q - 1) * (Nat.choose (d + k) k : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    nlinarith
  linarith

/-- Elementary Stirling-type binomial upper bound:
for all $a \in \mathbb{N}$ and $b \ge 1$, $\binom{a + b}{b} \le \left(\frac{e(a+b)}{b}\right)^b$. -/
theorem choose_le_exp_div_pow (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (Nat.choose (a + b) b : ℝ) ≤ (Real.exp 1 * ((a : ℝ) + (b : ℝ)) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfact_pos : (0 : ℝ) < (Nat.factorial b : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  -- Step 1: `choose (a + b) b * b! ≤ (a + b) ^ b`
  have hdesc : Nat.choose (a + b) b * Nat.factorial b ≤ (a + b) ^ b := by
    have h1 : Nat.choose (a + b) b * Nat.factorial b = Nat.descFactorial (a + b) b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    rw [h1]
    exact Nat.descFactorial_le_pow (a + b) b
  -- Step 2: `b ^ b / b! ≤ exp b = (exp 1) ^ b`
  have htaylor : (b : ℝ) ^ b / (Nat.factorial b : ℝ) ≤ (Real.exp 1) ^ b := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (b : ℝ)) (Nat.cast_nonneg b) (b + 1)
    have hterm : (b : ℝ) ^ b / (Nat.factorial b : ℝ) ≤
        ∑ i ∈ Finset.range (b + 1), (b : ℝ) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (b : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
    have hexp : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have hchoose_le : (Nat.choose (a + b) b : ℝ) ≤
      (((a : ℝ) + (b : ℝ)) ^ b) / (Nat.factorial b : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hcast : ((Nat.choose (a + b) b * Nat.factorial b : ℕ) : ℝ) ≤
        (((a + b) ^ b : ℕ) : ℝ) := by exact_mod_cast hdesc
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using hcast
  have hmul : (((a : ℝ) + (b : ℝ)) ^ b) / (Nat.factorial b : ℝ) ≤
      (Real.exp 1 * ((a : ℝ) + (b : ℝ)) / (b : ℝ)) ^ b := by
    have hrew : (Real.exp 1 * ((a : ℝ) + (b : ℝ)) / (b : ℝ)) ^ b =
        ((Real.exp 1) ^ b / (b : ℝ) ^ b) * ((a : ℝ) + (b : ℝ)) ^ b := by
      rw [div_pow, mul_pow]; ring
    rw [hrew, div_eq_mul_inv, mul_comm (((a : ℝ) + (b : ℝ)) ^ b)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (pow_pos hb_pos b), inv_mul_eq_div]
    exact htaylor
  exact hchoose_le.trans hmul

/-- **Equation `eq:asymptotic_bound_for query_complexity_SSB`** (`main.tex:928`):
For $k \ge 1$, $s_k \le 100 \, q^{t_{q,d}} \cdot (e (d + k) / k)^k$. -/
theorem rmQueryCount_asymptotic_bound {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (rmQueryCount F k d : ℝ) ≤
      100 * (Fintype.card F : ℝ) ^ testingDim F d *
        (Real.exp 1 * ((d : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by
  exact (rmQueryCount_le_choose k d).trans
    (mul_le_mul_of_nonneg_left (choose_le_exp_div_pow d hk) (by positivity))

/-- **Claim 5.4** (`fact: sk small`, `main.tex:994-1060`):
For any constant `0 < c` and any `k` with `8 * d + 3 * c + 24 ≤ k`,
`rmQueryCount F k d / q^k ≤ q ^ (-c)`. -/
theorem rmQueryCount_small {c : ℝ} (hc : 0 < c) {k d : ℕ}
    (hk : 8 * (d : ℝ) + 3 * c + 24 ≤ (k : ℝ)) :
    (rmQueryCount F k d : ℝ) / (Fintype.card F : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ (-c) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  -- Elementary bound: `choose m r ≤ 2^m`
  have hchoose_le_two_pow : ∀ m r : ℕ, Nat.choose m r ≤ 2 ^ m := fun m r ↦ by
    by_cases hr : r ≤ m
    · calc Nat.choose m r ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ m := Nat.sum_range_choose m
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  -- Step ratio of `choose (d + m) d / q ^ m`
  have hstep_choose : ∀ m : ℕ,
      ((Nat.choose (d + (m + 1)) d : ℝ) / q ^ (m + 1)) =
        ((Nat.choose (d + m) d : ℝ) / q ^ m) * ((1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1))) := by
    intro m
    have hnat : (m + 1) * Nat.choose (d + m + 1) d = (d + m + 1) * Nat.choose (d + m) d := by
      have h := Nat.add_one_mul_choose_eq (d + m) m
      have hc1 : Nat.choose (d + m + 1) (m + 1) = Nat.choose (d + m + 1) d := by
        have := Nat.choose_symm_add (a := d) (b := m + 1)
        simpa [Nat.add_assoc] using this.symm
      have hc2 : Nat.choose (d + m) m = Nat.choose (d + m) d :=
        (Nat.choose_symm_add (a := d) (b := m)).symm
      rw [hc1, hc2] at h
      rw [Nat.mul_comm (m + 1)]
      exact h.symm
    have hcast : ((m : ℝ) + 1) * (Nat.choose (d + (m + 1)) d : ℝ) =
        ((d : ℝ) + (m : ℝ) + 1) * (Nat.choose (d + m) d : ℝ) := by
      have h' : ((m + 1) * Nat.choose (d + (m + 1)) d : ℕ) =
          ((d + m + 1) * Nat.choose (d + m) d : ℕ) := by
        simpa [Nat.add_assoc] using hnat
      exact_mod_cast h'
    have hqm : q ^ m ≠ 0 := ne_of_gt (pow_pos hqpos m)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hqne : q ≠ 0 := ne_of_gt hqpos
    rw [pow_succ]
    field_simp
    nlinarith
  -- General iterative decay lemma for `choose (d + k₀ + z) d / q ^ (k₀ + z)`
  have hiter : ∀ (k₀ : ℕ) (r : ℝ), 0 ≤ r →
      (∀ m ≥ k₀, (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ≤ r) →
      ∀ z : ℕ, (Nat.choose (d + (k₀ + z)) d : ℝ) / q ^ (k₀ + z) ≤
        ((Nat.choose (d + k₀) d : ℝ) / q ^ k₀) * r ^ z := by
    intro k₀ r hr hstep z
    induction z with
    | zero => simp
    | succ z ih =>
      have hk1 : k₀ + (z + 1) = (k₀ + z) + 1 := by omega
      rw [hk1, hstep_choose (k₀ + z), pow_succ]
      calc
        ((Nat.choose (d + (k₀ + z)) d : ℝ) / q ^ (k₀ + z)) *
            ((1 / q) * (1 + (d : ℝ) / (((k₀ + z : ℕ) : ℝ) + 1)))
          ≤ (((Nat.choose (d + k₀) d : ℝ) / q ^ k₀) * r ^ z) * r :=
            mul_le_mul ih (hstep (k₀ + z) (by omega)) (by positivity) (by positivity)
        _ = ((Nat.choose (d + k₀) d : ℝ) / q ^ k₀) * (r ^ z * r) := by ring
  have hncard_pos : (0 : ℝ) < ((rmCode F d k).ncard : ℝ) := by
    have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hlog_le : Real.log ((rmCode F d k).ncard : ℝ) ≤
      (Nat.choose (d + k) d : ℝ) * Real.log q := by
    have hnc := ncard_rmCode_le (F := F) k d
    rw [Nat.add_comm k d] at hnc
    calc
      Real.log ((rmCode F d k).ncard : ℝ)
        ≤ Real.log (q ^ Nat.choose (d + k) d) :=
          Real.log_le_log hncard_pos (by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hnc)
      _ = (Nat.choose (d + k) d : ℝ) * Real.log q := Real.log_pow q _
  have hch_ge1 : (1 : ℝ) ≤ (Nat.choose (d + k) d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ d + k)
  have hceil_lt : (rmQueryCount F k d : ℝ) <
      100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d + 2 := by
    unfold rmQueryCount
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) /
        rmDelta F d by
      refine div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ?_)) (rmDelta_pos d).le
      have hne : (rmCode F d k).Nonempty := ⟨0, Submodule.zero_mem _⟩
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne')
    push_cast; linarith
  by_cases hq_eq2 : Fintype.card F = 2
  · -- Case `q = 2`: `rmQueryCount F k d ≤ 100 * 2^d * choose (d + k) d`
    have hqval : q = 2 := by simp [q, hq_eq2]
    have hδ_eq : rmDelta F d = (2 : ℝ) ^ (-(d : ℝ)) := by
      unfold rmDelta; rw [hq_eq2]; norm_num
    have hinv_δ : (rmDelta F d)⁻¹ = (2 : ℝ) ^ d := by
      rw [hδ_eq, ← Real.rpow_neg (by norm_num), neg_neg, Real.rpow_natCast]
    have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hs_le_B : (rmQueryCount F k d : ℝ) ≤ 100 * (2 : ℝ) ^ d * (Nat.choose (d + k) d : ℝ) := by
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h1 : 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤
          100 * (0.7 : ℝ) * (2 : ℝ) ^ d * (Nat.choose (d + k) d : ℝ) := by
        rw [div_eq_mul_inv, hinv_δ]
        have hle : Real.log ((rmCode F d k).ncard : ℝ) ≤ (Nat.choose (d + k) d : ℝ) * 0.7 := by
          rw [hqval] at hlog_le
          exact hlog_le.trans (mul_le_mul_of_nonneg_left hlog2_lt.le (Nat.cast_nonneg _))
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤
          100))
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
        linarith
      nlinarith
    have hk_ge2d : 2 * d ≤ k := by
      have h1 : (2 * d : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h1
    let z : ℕ := k - 2 * d
    have hkz : k = 2 * d + z := by omega
    have hr_step : ∀ m ≥ 2 * d,
        (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      intro m hm
      rw [hqval]
      have hdm : (d : ℝ) / ((m : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hmR : (2 : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h34 : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have hpow3 : ((3 / 4 : ℝ)) ^ (3 : ℝ) ≤ ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show -(1 / 3 : ℝ) * 3 = (-1 : ℝ) by ring,
            Real.rpow_neg_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        have h := Real.rpow_le_rpow (by positivity) hpow3 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show (3 : ℝ) * (1 / 3) = 1 by ring, Real.rpow_one, Real.rpow_one] at h
      linarith
    have hit := hiter (2 * d) ((2 : ℝ) ^ (-(1 / 3 : ℝ))) (by positivity) hr_step z
    rw [← hkz] at hit
    rw [hqval] at hit ⊢
    have hbase : 100 * (2 : ℝ) ^ d * ((Nat.choose (d + 2 * d) d : ℝ) / (2 : ℝ) ^ (2 * d)) ≤
        (2 : ℝ) ^ ((2 * d + 7 : ℕ) : ℝ) := by
      have hch3 : (Nat.choose (d + 2 * d) d : ℝ) ≤ (2 : ℝ) ^ (3 * d) := by
        have := hchoose_le_two_pow (3 * d) d
        have h3 : d + 2 * d = 3 * d := by omega
        rw [h3]; exact_mod_cast this
      have h1 : 100 * (2 : ℝ) ^ d * ((Nat.choose (d + 2 * d) d : ℝ) / (2 : ℝ) ^ (2 * d)) ≤
          128 * (2 : ℝ) ^ d * ((2 : ℝ) ^ (3 * d) / (2 : ℝ) ^ (2 * d)) := by
        have hsub1 : (Nat.choose (d + 2 * d) d : ℝ) / (2 : ℝ) ^ (2 * d) ≤
            (2 : ℝ) ^ (3 * d) / (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right hch3 (by positivity)
        have hsub2 : 100 * (2 : ℝ) ^ d ≤ 128 * (2 : ℝ) ^ d := by
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
        exact mul_le_mul hsub2 hsub1 (by positivity) (by positivity)
      have h2 : 128 * (2 : ℝ) ^ d * ((2 : ℝ) ^ (3 * d) / (2 : ℝ) ^ (2 * d)) =
          (2 : ℝ) ^ (2 * d + 7) := by
        have h3d : (2 : ℝ) ^ (3 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ (2 * d) := by
          rw [← pow_add]; congr 1; omega
        rw [h3d, mul_div_cancel_right₀ _ (by positivity), show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num]
        rw [show (2 : ℝ) ^ 7 * (2 : ℝ) ^ d * (2 : ℝ) ^ d = (2 : ℝ) ^ (7 + d + d) by
          rw [pow_add, pow_add]]
        congr 1; omega
      rw [Real.rpow_natCast]
      linarith
    have hpow_z : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ z = (2 : ℝ) ^ (-(z : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    calc
      (rmQueryCount F k d : ℝ) / (2 : ℝ) ^ k
        ≤ 100 * (2 : ℝ) ^ d * ((Nat.choose (d + k) d : ℝ) / (2 : ℝ) ^ k) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs_le_B (by positivity)
      _ ≤ 100 * (2 : ℝ) ^ d * (((Nat.choose (d + 2 * d) d : ℝ) / (2 : ℝ) ^ (2 * d)) *
            ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ z) :=
          mul_le_mul_of_nonneg_left hit (by positivity)
      _ = (100 * (2 : ℝ) ^ d * ((Nat.choose (d + 2 * d) d : ℝ) / (2 : ℝ) ^ (2 * d))) *
            (2 : ℝ) ^ (-(z : ℝ) / 3) := by rw [hpow_z]; ring
      _ ≤ (2 : ℝ) ^ ((2 * d + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (-(z : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (2 : ℝ) ^ (((2 * d + 7 : ℕ) : ℝ) + -(z : ℝ) / 3) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-c) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hzR : (k : ℝ) = 2 * (d : ℝ) + (z : ℝ) := by exact_mod_cast hkz
          push_cast; linarith
  · -- Case `q ≥ 3`: `rmQueryCount F k d ≤ 100 * q^(d + 1) * choose (d + k) d`
    have hq3_nat : 3 ≤ Fintype.card F := by
      have := card_field_ge_two F; omega
    have hq3 : (3 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq3_nat
    have hinv_δ : (rmDelta F d)⁻¹ ≤ q ^ d := by
      unfold rmDelta
      rw [← Real.rpow_neg hqpos.le, neg_div, neg_neg, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hlog_q : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hqpos
    have hs_le_B : (rmQueryCount F k d : ℝ) ≤ 100 * q ^ (d + 1) * (Nat.choose (d + k) d : ℝ) := by
      have hqd1 : (1 : ℝ) ≤ q ^ d := one_le_pow₀ (by linarith)
      have h1 : 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d ≤
          100 * (q - 1) * q ^ d * (Nat.choose (d + k) d : ℝ) := by
        rw [div_eq_mul_inv]
        have hle : Real.log ((rmCode F d k).ncard : ℝ) ≤ (Nat.choose (d + k) d : ℝ) * (q - 1) :=
          hlog_le.trans (mul_le_mul_of_nonneg_left hlog_q (Nat.cast_nonneg _))
        have := mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 100)) hinv_δ
          (inv_nonneg.mpr (rmDelta_pos d).le)
          (by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (d + k) d)])
        linarith
      rw [pow_succ]
      nlinarith
    have hk_ged : d ≤ k := by
      have h1 : (d : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h1
    let z : ℕ := k - d
    have hkz : k = d + z := by omega
    have hr_step : ∀ m ≥ d,
        (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ≤ q ^ (-(1 / 3 : ℝ)) := by
      intro m hm
      have hdm : (d : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hmR : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h2q : 2 / q ≤ q ^ (-(1 / 3 : ℝ)) := by
        have hpow3 : (2 / q) ^ (3 : ℝ) ≤ (q ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul hqpos.le, show -(1 / 3 : ℝ) * 3 = (-1 : ℝ) by ring,
            Real.rpow_neg_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
          rw [div_le_iff₀ (pow_pos hqpos 3), show q⁻¹ * q ^ 3 = q ^ 2 by field_simp]
          nlinarith
        have h := Real.rpow_le_rpow (by positivity) hpow3 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show (3 : ℝ) * (1 / 3) = 1 by ring, Real.rpow_one, Real.rpow_one] at h
      have hstep1 : (1 / q) * (1 + (d : ℝ) / ((m : ℝ) + 1)) ≤ 2 / q := by
        have hmul := mul_le_mul_of_nonneg_left (show 1 + (d : ℝ) / ((m : ℝ) + 1) ≤ 2 by linarith)
          (by positivity : (0 : ℝ) ≤ 1 / q)
        have h2eq : (1 / q) * 2 = 2 / q := by ring
        linarith
      exact hstep1.trans h2q
    have hit := hiter d (q ^ (-(1 / 3 : ℝ))) (by positivity) hr_step z
    rw [← hkz] at hit
    have hbase : 100 * q ^ (d + 1) * ((Nat.choose (d + d) d : ℝ) / q ^ d) ≤
        q ^ ((2 * d + 6 : ℕ) : ℝ) := by
      have hch2 : (Nat.choose (d + d) d : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by
        have := hchoose_le_two_pow (2 * d) d
        have h2d : d + d = 2 * d := by omega
        rw [h2d]; exact_mod_cast this
      have h2_le_q : (2 : ℝ) ^ (2 * d) ≤ q ^ (2 * d) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) (2 * d)
      have h100 : (100 : ℝ) ≤ q ^ 5 := by
        calc (100 : ℝ) ≤ 3 ^ 5 := by norm_num
          _ ≤ q ^ 5 := pow_le_pow_left₀ (by norm_num) hq3 5
      have hsimp : 100 * q ^ (d + 1) * ((Nat.choose (d + d) d : ℝ) / q ^ d) =
          100 * q * (Nat.choose (d + d) d : ℝ) := by
        rw [pow_succ]; field_simp
      rw [hsimp, Real.rpow_natCast]
      calc
        100 * q * (Nat.choose (d + d) d : ℝ)
          ≤ q ^ 5 * q * q ^ (2 * d) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h100 hqpos.le) (hch2.trans h2_le_q)
              (Nat.cast_nonneg _) (by positivity)
        _ = q ^ (2 * d + 6) := by
            rw [show 2 * d + 6 = 5 + 1 + 2 * d by omega, pow_add, pow_add, pow_one]
    have hpow_z : (q ^ (-(1 / 3 : ℝ))) ^ z = q ^ (-(z : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; congr 1; ring
    calc
      (rmQueryCount F k d : ℝ) / q ^ k
        ≤ 100 * q ^ (d + 1) * ((Nat.choose (d + k) d : ℝ) / q ^ k) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs_le_B (by positivity)
      _ ≤ 100 * q ^ (d + 1) * (((Nat.choose (d + d) d : ℝ) / q ^ d) * (q ^ (-(1 / 3 : ℝ))) ^ z) :=
          mul_le_mul_of_nonneg_left hit (by positivity)
      _ = (100 * q ^ (d + 1) * ((Nat.choose (d + d) d : ℝ) / q ^ d)) * q ^ (-(z : ℝ) / 3) := by
          rw [hpow_z]; ring
      _ ≤ q ^ ((2 * d + 6 : ℕ) : ℝ) * q ^ (-(z : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = q ^ (((2 * d + 6 : ℕ) : ℝ) + -(z : ℝ) / 3) := (Real.rpow_add hqpos _ _).symm
      _ ≤ q ^ (-c) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          have hzR : (k : ℝ) = (d : ℝ) + (z : ℝ) := by exact_mod_cast hkz
          push_cast; linarith

omit [Fintype F] in
/-- Multilinear monomial lower bound: `Nat.choose k d ≤ Module.finrank F (reedMuller F k d)`. -/
theorem choose_le_finrank_rmCode [Finite F] (k d : ℕ) :
    Nat.choose k d ≤ Module.finrank F (Cslib.Code.reedMuller F k d) := by
  classical
  let idx := (Finset.univ : Finset (Fin k)).powersetCard d
  let monFun (S : idx) : Cslib.Code.reedMuller F k d :=
    ⟨fun x : Fin k → F ↦ ∏ i ∈ S.1, x i, by
      refine Cslib.Code.mem_reedMuller.mpr ⟨∏ i ∈ S.1, MvPolynomial.X i, ?_, ?_⟩
      · have hprod_deg : ∀ T : Finset (Fin k),
            (∏ i ∈ T, MvPolynomial.X (R := F) i).totalDegree ≤ T.card := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            calc
              (MvPolynomial.X (R := F) a * ∏ i ∈ s, MvPolynomial.X (R := F) i).totalDegree
                ≤ (MvPolynomial.X (R := F) a).totalDegree +
                    (∏ i ∈ s, MvPolynomial.X (R := F) i).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
              _ ≤ 1 + s.card := Nat.add_le_add (by simp [MvPolynomial.totalDegree_X]) ih
              _ = s.card + 1 := Nat.add_comm _ _
        exact (hprod_deg S.1).trans (le_of_eq (Finset.mem_powersetCard.mp S.2).2)
      · ext x; simp⟩
  have hli : LinearIndependent F monFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc T
    let v : Fin k → F := fun i ↦ if i ∈ T.1 then 1 else 0
    have hev : (∑ S : idx, c S • (monFun S : (Fin k → F) → F)) v = 0 := by
      have h0 : ((∑ S : idx, c S • monFun S : Cslib.Code.reedMuller F k d) : (Fin k → F) → F) = 0 :=
        congrArg Subtype.val hc
      have h1 := congrFun h0 v
      simpa using h1
    rw [Finset.sum_apply] at hev
    have hterm : ∀ S : idx, (c S • (monFun S : (Fin k → F) → F)) v =
        if S = T then c T else 0 := fun S ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, monFun]
      by_cases hST : S = T
      · subst hST
        have hprod : ∏ i ∈ S.1, v i = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [v, hi]
        simp [hprod]
      · have hnot_sub : ¬ S.1 ⊆ T.1 := by
          intro hsub
          have heq : S.1 = T.1 := Finset.eq_of_subset_of_card_le hsub (by
            rw [(Finset.mem_powersetCard.mp S.2).2, (Finset.mem_powersetCard.mp T.2).2])
          exact hST (Subtype.ext heq)
        obtain ⟨i₀, hi₀S, hi₀T⟩ := Finset.not_subset.mp hnot_sub
        have hprod : ∏ i ∈ S.1, v i = 0 :=
          Finset.prod_eq_zero hi₀S (by simp [v, hi₀T])
        simp [hST, hprod]
    simp_rw [hterm] at hev
    simpa using hev
  have hcard : Fintype.card idx = Nat.choose k d := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact hli.fintype_card_le_finrank

/-- Universal testing-dimension vs query-count bound: for `8 * d ≤ k`,
`q ^ testingDim F d ≤ q ^ 2 * rmQueryCount F k d`. -/
theorem pow_testingDim_le_sq_mul_rmQueryCount {k d : ℕ} (hk : 8 * d ≤ k) :
    (Fintype.card F : ℝ) ^ testingDim F d ≤
      (Fintype.card F : ℝ) ^ 2 * (rmQueryCount F k d : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  by_cases hd0 : d = 0
  · subst hd0
    rw [testingDim_zero]
    have hs1 : (1 : ℝ) ≤ (rmQueryCount F k 0 : ℝ) := by
      unfold rmQueryCount; push_cast; linarith
    nlinarith [pow_pos hqpos 2]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  by_cases hq_eq2 : Fintype.card F = 2
  · have hqval : q = 2 := by simp [q, hq_eq2]
    have ht_le : testingDim F d ≤ d + 2 := testingDim_le_add_two F d
    have hδ_eq : rmDelta F d = (2 : ℝ) ^ (-(d : ℝ)) := by
      unfold rmDelta; rw [hq_eq2]; norm_num
    have hinv_δ : (rmDelta F d)⁻¹ = (2 : ℝ) ^ d := by
      rw [hδ_eq, ← Real.rpow_neg (by norm_num), neg_neg, Real.rpow_natCast]
    have hs_ge : (2 : ℝ) ^ d ≤ (rmQueryCount F k d : ℝ) := by
      have h1 := rmQueryCount_ge_fifty_div_delta (F := F) k d
      rw [div_eq_mul_inv, hinv_δ] at h1
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
    rw [hqval]
    calc
      (2 : ℝ) ^ testingDim F d ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) ht_le
      _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ d := by rw [pow_add, mul_comm]
      _ ≤ (2 : ℝ) ^ 2 * (rmQueryCount F k d : ℝ) := mul_le_mul_of_nonneg_left hs_ge (by norm_num)
  · have hq3_nat : 3 ≤ Fintype.card F := by have := card_field_ge_two F; omega
    have hq3 : (3 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq3_nat
    obtain ⟨_, _, hqp_le⟩ := finiteField_char_bounds F
    have hden_ge : q / 2 ≤ q - q / (ringChar F : ℝ) := by linarith
    have ht2 : 2 ≤ testingDim F d := testingDim_ge_two F d
    -- Step 1: `testingDim F d - 2 ≤ 2 * (d + 1) / q`
    have ht_sub2 : ((testingDim F d - 2 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) + 1) / q := by
      have h1 : (testingDim F d - 2 : ℕ) =
          Nat.ceil (((d : ℝ) + 1) / (q - q / (ringChar F : ℝ))) - 1 := by
        rw [testingDim_eq]; dsimp only [q]; omega
      rw [h1]
      have hx_pos : 0 < ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) :=
        div_pos (by positivity) (by linarith)
      have hceil_pos : 1 ≤ Nat.ceil (((d : ℝ) + 1) / (q - q / (ringChar F : ℝ))) :=
        Nat.ceil_pos.mpr hx_pos
      have hlt := Nat.ceil_lt_add_one hx_pos.le
      have hsub : ((Nat.ceil (((d : ℝ) + 1) / (q - q / (ringChar F : ℝ))) - 1 : ℕ) : ℝ) ≤
          ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith
      have hdiv : ((d : ℝ) + 1) / (q - q / (ringChar F : ℝ)) ≤ 2 * ((d : ℝ) + 1) / q := by
        have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
          (by positivity : 0 < q / 2) hden_ge
        linarith [show ((d : ℝ) + 1) / (q / 2) = 2 * ((d : ℝ) + 1) / q by field_simp]
      exact hsub.trans hdiv
    -- Step 2: `q ^ (testingDim F d - 2) ≤ 3 ^ (d + 1)` via `q ^ 2 ≤ 3 ^ q`
    have hq2_le_3q : q ^ 2 ≤ (3 : ℝ) ^ Fintype.card F := by
      have hnat : ∀ m : ℕ, 3 ≤ m → m ^ 2 ≤ 3 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm3 : m < 3
          · have : m = 2 := by omega
            subst this; norm_num
          · have hih := ih (by omega)
            have hm3' : 3 ≤ m := by omega
            have hstep : (m + 1) ^ 2 ≤ 3 * m ^ 2 := by nlinarith
            calc (m + 1) ^ 2 ≤ 3 * m ^ 2 := hstep
              _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 hih
              _ = 3 ^ (m + 1) := by rw [pow_succ']
      simpa [q] using (Nat.cast_le (α := ℝ)).mpr (hnat (Fintype.card F) hq3_nat)
    have hq_2q_le3 : q ^ (2 / q) ≤ 3 := by
      have h1 : (q ^ (2 : ℝ)) ^ (1 / q) ≤ ((3 : ℝ) ^ q) ^ (1 / q) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [show (3 : ℝ) ^ q = (3 : ℝ) ^ Fintype.card F from Real.rpow_natCast 3 (Fintype.card F),
          show q ^ (2 : ℝ) = q ^ 2 from Real.rpow_natCast q 2]
        exact hq2_le_3q
      rw [← Real.rpow_mul hqpos.le, ← Real.rpow_mul (by norm_num)] at h1
      have hqne : q ≠ 0 := ne_of_gt hqpos
      rw [show (2 : ℝ) * (1 / q) = 2 / q by ring, show q * (1 / q) = 1 by field_simp,
        Real.rpow_one] at h1
      exact h1
    have hqt_le_3d1 : q ^ (testingDim F d - 2) ≤ (3 : ℝ) ^ (d + 1) := by
      calc
        q ^ (testingDim F d - 2) = q ^ ((testingDim F d - 2 : ℕ) : ℝ) :=
          (Real.rpow_natCast q _).symm
        _ ≤ q ^ (2 * ((d : ℝ) + 1) / q) := Real.rpow_le_rpow_of_exponent_le (by linarith) ht_sub2
        _ = (q ^ (2 / q)) ^ (((d + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_mul hqpos.le]; congr 1; push_cast; ring
        _ ≤ (3 : ℝ) ^ (((d + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hq_2q_le3 (by positivity)
        _ = (3 : ℝ) ^ (d + 1) := Real.rpow_natCast 3 (d + 1)
    -- Step 3: `7 ^ d ≤ choose k d ≤ finrank RM[k, q, d]`, so `3 ^ (d + 1) ≤ rmQueryCount F k d`
    have h7d : ∀ j ≤ d, 7 ^ j ≤ Nat.choose k j := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hih := ih (by omega)
        have hstep : (j + 1) * Nat.choose k (j + 1) = (k - j) * Nat.choose k j := by
          rw [Nat.mul_comm, Nat.choose_succ_right_eq, Nat.mul_comm]
        have hkj : 7 * (j + 1) ≤ k - j := by omega
        have hmul : (j + 1) * 7 ^ (j + 1) ≤ (j + 1) * Nat.choose k (j + 1) := by
          rw [hstep, pow_succ']
          calc
            (j + 1) * (7 * 7 ^ j) = (7 * (j + 1)) * 7 ^ j := by ring
            _ ≤ (k - j) * Nat.choose k j := Nat.mul_le_mul hkj hih
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos j)
    have hcard_ge : Fintype.card F ^ (7 ^ d) ≤ (rmCode F d k).ncard := by
      let _ : Fintype (Cslib.Code.reedMuller F k d) := Fintype.ofFinite _
      have hcard_eq : (rmCode F d k).ncard = Fintype.card (Cslib.Code.reedMuller F k d) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]; rfl
      rw [hcard_eq, Module.card_eq_pow_finrank (K := F) (V := Cslib.Code.reedMuller F k d)]
      exact Nat.pow_le_pow_right Fintype.card_pos
        ((h7d d le_rfl).trans (choose_le_finrank_rmCode k d))
    have hlog_ge : ((7 : ℝ) ^ d) * (1 / 2) ≤ Real.log ((rmCode F d k).ncard : ℝ) := by
      have hlogq : (1 / 2 : ℝ) ≤ Real.log q := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        have h2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
        norm_num at h1; linarith
      have hcast : q ^ (7 ^ d) ≤ ((rmCode F d k).ncard : ℝ) := by
        change ((Fintype.card F : ℝ) ^ (7 ^ d)) ≤ ((rmCode F d k).ncard : ℝ)
        exact_mod_cast hcard_ge
      calc
        ((7 : ℝ) ^ d) * (1 / 2) ≤ ((7 ^ d : ℕ) : ℝ) * Real.log q := by
            push_cast; exact mul_le_mul_of_nonneg_left hlogq (by positivity)
        _ = Real.log (q ^ (7 ^ d)) := (Real.log_pow q (7 ^ d)).symm
        _ ≤ Real.log ((rmCode F d k).ncard : ℝ) := Real.log_le_log (pow_pos hqpos _) hcast
    have hs_ge : (3 : ℝ) ^ (d + 1) ≤ (rmQueryCount F k d : ℝ) := by
      have h1 := rmQueryCount_ge_log (F := F) k d
      have h2 : 100 * Real.log ((rmCode F d k).ncard : ℝ) ≤
          100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d :=
        le_div_self (by positivity) (rmDelta_pos d) (rmDelta_le_one d)
      have h37 : (3 : ℝ) ^ d ≤ (7 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      rw [pow_succ]
      linarith
    have hqt_split : q ^ testingDim F d = q ^ 2 * q ^ (testingDim F d - 2) := by
      rw [← pow_add, Nat.add_sub_of_le ht2]
    rw [hqt_split]
    exact mul_le_mul_of_nonneg_left (hqt_le_3d1.trans hs_ge) (by positivity)

end RMParametersAndBounds

section SemiSampleRM

variable {F : Type*} [Field F] [Fintype F]

/-- **Claim 5.5** (`lm: hyperplane deg d`, `main.tex:1065-1086`):
Hyperplane agreement specialized to Reed–Muller codes $\mathrm{RM}[n, q, d]$ given Kaufman–Minzer
local testability (`Theorem 2.4`) with soundness constant `cKM ≥ 0`. Note that using
`max 4 (cKM + 2)` covers both `8 * s_k ≥ q^{t_{q,d}}` and large-`q` regimes uniformly while
remaining within the exact `k ≥ 8d + 3 cKM + 150` hypothesis of Theorem 5.1. -/
theorem hyperplane_agreement_rm {n k d : ℕ} {cKM : ℝ}
    (hk8 : 8 * d ≤ k) (htn : testingDim F d + 2 ≤ n)
    (hLT : IsLocallyTestableViaSubspaceTest (rmCode F d n) (testingDim F d)
      (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) *
        min 1 ((Fintype.card F : ℝ) ^ testingDim F d * ε)))
    (W : Finset (LinearSubspaceK F n (n - 1)))
    (hM : 10 ^ 6 * (Fintype.card F : ℝ) ^ (max (4 : ℝ) (cKM + 2)) * (rmQueryCount F k d : ℝ) ≤
      (W.card : ℝ))
    (f : (Fin n → F) → F)
    (hclose : ∀ H ∈ W, IsClose (restrictLinear f H) (rmCode F d (n - 1))
      (1 / (8 * (rmQueryCount F k d : ℝ)))) :
    IsClose f (rmCode F d n) (1 / (2 * (rmQueryCount F k d : ℝ))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set s : ℕ := rmQueryCount F k d
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s rmQueryCount; positivity
  have hδ₀_ge : ∀ j, testingDim F d ≤ j → j ≤ n →
      rmDelta F d ≤ codeMinDist (restrictedFamily (rmCode F d n) j) := fun j _ hjn ↦ by
    rw [restrictedFamily_rmCode hjn d]; exact rmCode_minDist_ge j d
  -- `1 / (8 * s) < rmDelta F d / 6` follows from `s ≥ 50 / rmDelta F d`
  have h18s_lt : 1 / (8 * (s : ℝ)) < rmDelta F d / 6 := by
    have hs_50 : 50 / rmDelta F d ≤ (s : ℝ) := rmQueryCount_ge_fifty_div_delta (F := F) k d
    have hmul : 50 ≤ (s : ℝ) * rmDelta F d := (div_le_iff₀ (rmDelta_pos (F := F) d)).mp hs_50
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hM_eps : 10 ^ 5 * q ^ 4 / (1 / (8 * (s : ℝ))) ≤ (W.card : ℝ) := by
    have hq4 : q ^ (4 : ℝ) ≤ q ^ max (4 : ℝ) (cKM + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    have hrew : 10 ^ 5 * q ^ 4 / (1 / (8 * (s : ℝ))) = 8 * 10 ^ 5 * q ^ (4 : ℝ) * (s : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp
    rw [hrew]
    have h1 : 8 * 10 ^ 5 * q ^ (4 : ℝ) * (s : ℝ) ≤
        10 ^ 6 * q ^ max (4 : ℝ) (cKM + 2) * (s : ℝ) := by nlinarith [Real.rpow_pos_of_pos hqpos 4]
    exact h1.trans hM
  have hM_c : 20 * q ^ testingDim F d / (W.card : ℝ) ≤
      q ^ (-cKM) * min 1 (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) := by
    have hW_pos : (0 : ℝ) < (W.card : ℝ) :=
      lt_of_lt_of_le (by positivity) hM
    rw [div_le_iff₀ hW_pos]
    have hq_cKM : q ^ (cKM + 2) ≤ q ^ max (4 : ℝ) (cKM + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
    have hqt_le : q ^ testingDim F d ≤ q ^ 2 * (s : ℝ) :=
      pow_testingDim_le_sq_mul_rmQueryCount hk8
    have hbound : 20 * q ^ testingDim F d ≤
        q ^ (-cKM) * min 1 (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
          (10 ^ 6 * q ^ max (4 : ℝ) (cKM + 2) * (s : ℝ)) := by
      have hcancel : q ^ (-cKM) * q ^ (cKM + 2) = q ^ 2 := by
        rw [← Real.rpow_add hqpos, show -cKM + (cKM + 2) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
      have hq2_ge1 : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ (by linarith)
      by_cases hmin : q ^ testingDim F d * (1 / (8 * (s : ℝ))) ≤ 1
      · rw [min_eq_right hmin]
        have h1 : q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
              (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ)) =
            (10 ^ 6 / 8) * q ^ 2 * q ^ testingDim F d := by
          have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
          calc
            q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
                (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ))
              = (q ^ (-cKM) * q ^ (cKM + 2)) * (10 ^ 6 * (s : ℝ) / (8 * (s : ℝ))) *
                  q ^ testingDim F d := by ring
            _ = q ^ 2 * (10 ^ 6 / 8) * q ^ testingDim F d := by rw [hcancel]; field_simp
            _ = (10 ^ 6 / 8) * q ^ 2 * q ^ testingDim F d := by ring
        have h2 : q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
              (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ)) ≤
            q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
              (10 ^ 6 * q ^ max (4 : ℝ) (cKM + 2) * (s : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_cKM (by norm_num)) hs_pos.le
        nlinarith [pow_pos hqpos (testingDim F d)]
      · push Not at hmin
        rw [min_eq_left hmin.le, mul_one]
        have h1 : q ^ (-cKM) * (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ)) =
            10 ^ 6 * (q ^ 2 * (s : ℝ)) := by
          calc
            q ^ (-cKM) * (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ))
              = 10 ^ 6 * ((q ^ (-cKM) * q ^ (cKM + 2)) * (s : ℝ)) := by ring
            _ = 10 ^ 6 * (q ^ 2 * (s : ℝ)) := by rw [hcancel]
        have h2 : q ^ (-cKM) * (10 ^ 6 * q ^ (cKM + 2) * (s : ℝ)) ≤
            q ^ (-cKM) * (10 ^ 6 * q ^ max (4 : ℝ) (cKM + 2) * (s : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_cKM (by norm_num)) hs_pos.le
        nlinarith
    exact hbound.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have hagree := hyperplane_agreement_lemma (rmCode_isAffineInvariant n d) htn hLT hδ₀_ge
    (by positivity) h18s_lt W hM_eps hM_c f (fun H hH ↦ by
      rw [restrictedFamily_rmCode (by omega) d]; exact hclose H hH)
  have h4 : 4 * (1 / (8 * (s : ℝ))) = 1 / (2 * (s : ℝ)) := by field_simp; ring
  rwa [h4] at hagree

/-- **Lemma 5.6** (`lm: small distance general`, `main.tex:1091-1147`):
Small-distance soundness for Reed–Muller codes: under `k ≥ 8d + 3 cKM + 150` (`cKM ≥ 0`), if
`distToFamily f (rmCode F d n) ≤ 1 / (2 * s_k)` then
`s_k * distToFamily f (rmCode F d n) / 8 ≤ semiSampleRejectProb (rmCode F d n) k s_k f`. -/
theorem semiSample_small_distance_rm {n k d : ℕ} {cKM : ℝ} (hcKM : 0 ≤ cKM)
    (hk : 8 * (d : ℝ) + 3 * cKM + 150 ≤ (k : ℝ)) (hkn : k ≤ n)
    (f : (Fin n → F) → F)
    (hdist : distToFamily f (rmCode F d n) ≤ 1 / (2 * (rmQueryCount F k d : ℝ))) :
    (rmQueryCount F k d : ℝ) * distToFamily f (rmCode F d n) / 8 ≤
      semiSampleRejectProb (rmCode F d n) k (rmQueryCount F k d) f := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hsmall := rmQueryCount_small (F := F) (c := 11) (by norm_num) (k := k) (d := d) (by linarith)
  have hsq : q * (rmQueryCount F k d : ℝ) / q ^ k ≤ 1 / 1000 := by
    have hq10 : q * q ^ (-(11 : ℝ)) = q ^ (-(10 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hqpos]; norm_num
    have h1 : q * ((rmQueryCount F k d : ℝ) / q ^ k) ≤ q * q ^ (-(11 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsmall hqpos.le
    have h2 : q ^ (-(10 : ℝ)) ≤ (2 : ℝ) ^ (-(10 : ℝ)) := by
      rw [Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq2 (by norm_num))
    have h3 : (2 : ℝ) ^ (-(10 : ℝ)) ≤ 1 / 1000 := by
      rw [Real.rpow_neg (by norm_num), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; norm_num
    rw [mul_div_assoc]
    exact h1.trans (hq10.le.trans (h2.trans h3))
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  refine semiSample_small_distance (rmCode_isAffineInvariant n d) hk1 hkn (rmDelta_pos d)
    (by rw [restrictedFamily_rmCode hkn d]; exact rmCode_minDist_ge k d)
    (by rw [restrictedFamily_rmCode hkn d]; exact rmQueryCount_ge_log k d)
    hsq f hdist

/-- **Lemma 5.7** (`lm: large distance rm`, `main.tex:1152-1221`):
Large-distance soundness for Reed–Muller codes by induction on ambient dimension `n ≥ k`. -/
theorem semiSample_large_distance_rm {n k d : ℕ} {cKM : ℝ} (hcKM : 0 ≤ cKM)
    (hk : 8 * (d : ℝ) + 3 * cKM + 150 ≤ (k : ℝ)) (hkn : k ≤ n)
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (rmCode F d m) (testingDim F d)
        (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) *
          min 1 ((Fintype.card F : ℝ) ^ testingDim F d * ε)))
    (f : (Fin n → F) → F)
    (hfar : 1 / (8 * (rmQueryCount F k d : ℝ)) ≤ distToFamily f (rmCode F d n)) :
    (1 / 128 : ℝ) +
      (10 ^ 7 * (Fintype.card F : ℝ) ^ (max (4 : ℝ) (cKM + 2)) * (rmQueryCount F k d : ℝ)) /
        (Fintype.card F : ℝ) ^ n ≤
      semiSampleRejectProb (rmCode F d n) k (rmQueryCount F k d) f := by
  set q : ℝ := (Fintype.card F : ℝ)
  set s : ℕ := rmQueryCount F k d
  set γ : ℝ := 10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * (s : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s rmQueryCount; positivity
  have hk8 : 8 * d ≤ k := by
    have : ((8 * d : ℕ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have ht_k : testingDim F d + 2 ≤ k + 1 := by
    have h1 := testingDim_le_add_two F d
    have h150 : 150 ≤ k := by
      have : (150 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- `γ / q^k < 1 / 128` via Claim 5.4 with `c = max 4 (cKM + 2) + 31`
  have hγ_qk : γ / q ^ k ≤ 1 / 128 := by
    set c : ℝ := max (4 : ℝ) (cKM + 2) + 31
    have hc_le : 8 * (d : ℝ) + 3 * c + 24 ≤ (k : ℝ) := by
      have hmax : max (4 : ℝ) (cKM + 2) ≤ cKM + 4 := max_le (by linarith) (by linarith)
      linarith
    have hsm := rmQueryCount_small (F := F) (c := c) (by positivity) (k := k) (d := d) hc_le
    have h1 : γ / q ^ k = 10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * ((s : ℝ) / q ^ k) := by
      simp only [γ]; ring
    rw [h1]
    have h2 : 10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * ((s : ℝ) / q ^ k) ≤
        10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * q ^ (-c) :=
      mul_le_mul_of_nonneg_left hsm (by positivity)
    have h3 : q ^ (max (4 : ℝ) (cKM + 2)) * q ^ (-c) = q ^ (-(31 : ℝ)) := by
      rw [← Real.rpow_add hqpos]; congr 1; simp only [c]; ring
    have h4 : q ^ (-(31 : ℝ)) ≤ (2 : ℝ) ^ (-(31 : ℝ)) := by
      rw [Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq2 (by norm_num))
    have h5 : 10 ^ 7 * (2 : ℝ) ^ (-(31 : ℝ)) ≤ 1 / 128 := by
      rw [Real.rpow_neg (by norm_num), show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    calc
      10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * ((s : ℝ) / q ^ k)
        ≤ 10 ^ 7 * q ^ (max (4 : ℝ) (cKM + 2)) * q ^ (-c) := h2
      _ = 10 ^ 7 * q ^ (-(31 : ℝ)) := by rw [mul_assoc, h3]
      _ ≤ 10 ^ 7 * (2 : ℝ) ^ (-(31 : ℝ)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 1 / 128 := h5
  have h18s_lt : 1 / (8 * (s : ℝ)) < rmDelta F d / 6 := by
    have hs_50 : 50 / rmDelta F d ≤ (s : ℝ) := rmQueryCount_ge_fifty_div_delta (F := F) k d
    have hmul : 50 ≤ (s : ℝ) * rmDelta F d := (div_le_iff₀ (rmDelta_pos (F := F) d)).mp hs_50
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [← restrictedFamily_rmCode le_rfl d]
  refine semiSample_large_distance_induction (rmCode_isAffineInvariant n d) le_rfl hkn ht_k
    (fun m hkm hmn ↦ by rw [restrictedFamily_rmCode hmn d]; exact hLT m hkm hmn)
    (fun j _ hjn ↦ by rw [restrictedFamily_rmCode hjn d]; exact rmCode_minDist_ge j d)
    (η := 1 / 128) (γ := γ) (thr := 1 / (8 * (s : ℝ)))
    (by positivity) (by positivity) h18s_lt (by linarith) ?_ ?_ ?_ ?_
    n hkn le_rfl f (by rw [restrictedFamily_rmCode le_rfl d]; exact hfar)
  · -- `10^5 q^4 / (1/(8s)) ≤ γ / 2`
    have hq4 : q ^ (4 : ℝ) ≤ q ^ max (4 : ℝ) (cKM + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    have hrew : 10 ^ 5 * q ^ 4 / (1 / (8 * (s : ℝ))) = 8 * 10 ^ 5 * q ^ (4 : ℝ) * (s : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp
    rw [hrew]; simp only [γ]; nlinarith [Real.rpow_pos_of_pos hqpos 4]
  · -- `20 q^t / (γ / 2) ≤ c(1 / (8 s))`
    have hγ2_pos : 0 < γ / 2 := by positivity
    rw [div_le_iff₀ hγ2_pos]
    have hq_cKM : q ^ (cKM + 2) ≤ q ^ max (4 : ℝ) (cKM + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
    have hqt_le : q ^ testingDim F d ≤ q ^ 2 * (s : ℝ) :=
      pow_testingDim_le_sq_mul_rmQueryCount hk8
    have hcancel : q ^ (-cKM) * q ^ (cKM + 2) = q ^ 2 := by
      rw [← Real.rpow_add hqpos, show -cKM + (cKM + 2) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    have hq2_ge1 : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ (by linarith)
    by_cases hmin : q ^ testingDim F d * (1 / (8 * (s : ℝ))) ≤ 1
    · rw [min_eq_right hmin]
      have h1 : q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
            (10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2) =
          (10 ^ 7 / 16) * q ^ 2 * q ^ testingDim F d := by
        have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
        calc
          q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))) *
              (10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2)
            = (q ^ (-cKM) * q ^ (cKM + 2)) * (10 ^ 7 * (s : ℝ) / (16 * (s : ℝ))) *
                q ^ testingDim F d := by ring
          _ = q ^ 2 * (10 ^ 7 / 16) * q ^ testingDim F d := by rw [hcancel]; field_simp
          _ = (10 ^ 7 / 16) * q ^ 2 * q ^ testingDim F d := by ring
      have h2 : 10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2 ≤ γ / 2 := by
        simp only [γ]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_cKM (by norm_num)) hs_pos.le)
          (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ q ^ (-cKM) * (q ^ testingDim F d * (1 / (8 * (s : ℝ)))))
      nlinarith [pow_pos hqpos (testingDim F d)]
    · push Not at hmin
      rw [min_eq_left hmin.le, mul_one]
      have h1 : q ^ (-cKM) * (10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2) =
          (10 ^ 7 / 2) * (q ^ 2 * (s : ℝ)) := by
        calc
          q ^ (-cKM) * (10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2)
            = (10 ^ 7 / 2) * ((q ^ (-cKM) * q ^ (cKM + 2)) * (s : ℝ)) := by ring
          _ = (10 ^ 7 / 2) * (q ^ 2 * (s : ℝ)) := by rw [hcancel]
      have h2 : 10 ^ 7 * q ^ (cKM + 2) * (s : ℝ) / 2 ≤ γ / 2 := by
        simp only [γ]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_cKM (by norm_num)) hs_pos.le)
          (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q ^ (-cKM))
      nlinarith
  · -- Base case `m = k` via Lemma 4.2
    intro g hg
    rw [restrictedFamily_rmCode hkn d] at hg ⊢
    rw [semiSampleRejectProb_self (rmCode_isAffineInvariant k d)]
    have hCk_nt : (rmCode F d k).Nontrivial :=
      nontrivial_of_codeMinDist_pos (lt_of_lt_of_le (rmDelta_pos d) (rmCode_minDist_ge k d))
    have hlog_nn : 0 ≤ Real.log ((rmCode F d k).ncard : ℝ) := by
      have h1 : 1 ≤ (rmCode F d k).ncard :=
        Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hCk_nt.nonempty).ne'
      exact Real.log_nonneg (by exact_mod_cast h1)
    have hs_10 : 10 * Real.log ((rmCode F d k).ncard : ℝ) / codeMinDist (rmCode F d k) ≤
      (s : ℝ) := by
      calc
        10 * Real.log ((rmCode F d k).ncard : ℝ) / codeMinDist (rmCode F d k)
          ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) / codeMinDist (rmCode F d k) :=
            div_le_div_of_nonneg_right (by linarith) (codeMinDist_pos hCk_nt).le
        _ ≤ 100 * Real.log ((rmCode F d k).ncard : ℝ) / rmDelta F d :=
            div_le_div_of_nonneg_left (by linarith) (rmDelta_pos d) (rmCode_minDist_ge k d)
        _ ≤ (s : ℝ) := rmQueryCount_ge_log k d
    have hlem := sampleBased_oblivious_soundness hCk_nt.nonempty (ε := 1 / (8 * (s : ℝ)))
      (by positivity) ((isFar_iff _ _ _).mpr hg) (fun _ ↦ hs_10)
    have h164 : (1 / 64 : ℝ) ≤ min (1 / 4) ((s : ℝ) * (1 / (8 * (s : ℝ))) / 8) := by
      have : (s : ℝ) * (1 / (8 * (s : ℝ))) / 8 = 1 / 64 := by field_simp; norm_num
      rw [this]; norm_num
    linarith
  · -- Small-distance branch in inductive step via Lemma 5.6
    intro m hkm hmn g hge hle4
    rw [restrictedFamily_rmCode hmn d] at hge hle4 ⊢
    have hdist_half : distToFamily g (rmCode F d m) ≤ 1 / (2 * (s : ℝ)) := by
      have h4 : 4 * (1 / (8 * (s : ℝ))) = 1 / (2 * (s : ℝ)) := by field_simp; ring
      linarith
    have hsm := semiSample_small_distance_rm hcKM hk (by omega : k ≤ m) g hdist_half
    have h164 : (1 / 64 : ℝ) ≤ (s : ℝ) * distToFamily g (rmCode F d m) / 8 := by
      have h1 : (s : ℝ) * (1 / (8 * (s : ℝ))) / 8 = 1 / 64 := by field_simp; norm_num
      have h2 := mul_le_mul_of_nonneg_left hge hs_pos.le
      linarith
    have hpow : q ^ k ≤ q ^ m := pow_le_pow_right₀ (by linarith) (by omega)
    have hγm : γ / q ^ m ≤ γ / q ^ k :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hqpos k) hpow
    linarith

/-- **Theorem 5.1** (`th: semi-sample rm`, `main.tex:914-930`):
For `k ≥ 8d + 3 cKM + 150` (`cKM ≥ 0`) and `k ≤ n`, given Kaufman–Minzer local testability
(`Theorem 2.4`), the semi-sample-based tester $\mathcal{T}_k(s_k, \mathrm{RM}[n, q, d])$ has
perfect completeness, soundness $\min\{s_k \varepsilon / 8, 1/128\}$, and query complexity
$s_k \le 100 \, q^{t_{q,d}} (e (d + k) / k)^k$. -/
theorem semiSample_soundness_rm {n k d : ℕ} {cKM : ℝ} (hcKM : 0 ≤ cKM)
    (hk : 8 * (d : ℝ) + 3 * cKM + 150 ≤ (k : ℝ)) (hkn : k ≤ n)
    (hLT : ∀ m, k < m → m ≤ n →
      IsLocallyTestableViaSubspaceTest (rmCode F d m) (testingDim F d)
        (fun ε ↦ (Fintype.card F : ℝ) ^ (-cKM) *
          min 1 ((Fintype.card F : ℝ) ^ testingDim F d * ε))) :
    let s := rmQueryCount F k d
    (∀ f ∈ rmCode F d n, semiSampleRejectProb (rmCode F d n) k s f = 0) ∧
    (∀ (f : (Fin n → F) → F) (ε : ℝ), IsFar f (rmCode F d n) ε →
      min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤ semiSampleRejectProb (rmCode F d n) k s f) ∧
    (s : ℝ) ≤ 100 * (Fintype.card F : ℝ) ^ testingDim F d *
      (Real.exp 1 * ((d : ℝ) + (k : ℝ)) / (k : ℝ)) ^ k := by
  intro s
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨fun f hf ↦ semiSampleRejectProb_eq_zero_of_mem k s hf, fun f ε hfar ↦ ?_,
    rmQueryCount_asymptotic_bound hk1 d⟩
  rw [isFar_iff] at hfar
  have hs_pos : (0 : ℝ) < (s : ℝ) := by unfold s rmQueryCount; positivity
  by_cases hdist : distToFamily f (rmCode F d n) ≤ 1 / (2 * (s : ℝ))
  · have hsm := semiSample_small_distance_rm hcKM hk hkn f hdist
    have hmono : (s : ℝ) * ε / 8 ≤ (s : ℝ) * distToFamily f (rmCode F d n) / 8 := by nlinarith
    exact (min_le_left _ _).trans (hmono.trans hsm)
  · push Not at hdist
    have h82 : 1 / (8 * (s : ℝ)) ≤ 1 / (2 * (s : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hlarge := semiSample_large_distance_rm hcKM hk hkn hLT f (h82.trans hdist.le)
    have hγ_nn : (0 : ℝ) ≤ (10 ^ 7 * (Fintype.card F : ℝ) ^ (max (4 : ℝ) (cKM + 2)) * (s : ℝ)) /
        (Fintype.card F : ℝ) ^ n := by positivity
    exact (min_le_right _ _).trans (by linarith)

/-- **Unconditional Non-Vacuity Witness for Theorem 5.1**:
For every `n ≥ 167`, setting `k = 167` (`≥ 8·1 + 3·3 + 150 = 167`) yields an unconditional
semi-sample-based tester for binary Reed–Muller code $\mathrm{RM}[n, 2, 1]$ with zero external
hypotheses, reusing `rm_binary_deg_one_subspace_test`. -/
theorem semiSample_soundness_rm_binary_deg_one {n : ℕ} (hn : 167 ≤ n) :
    let s := rmQueryCount (ZMod 2) 167 1
    (∀ f ∈ rmCode (ZMod 2) 1 n, semiSampleRejectProb (rmCode (ZMod 2) 1 n) 167 s f = 0) ∧
    (∀ (f : (Fin n → ZMod 2) → ZMod 2) (ε : ℝ), IsFar f (rmCode (ZMod 2) 1 n) ε →
      min ((s : ℝ) * ε / 8) (1 / 128 : ℝ) ≤
        semiSampleRejectProb (rmCode (ZMod 2) 1 n) 167 s f) := by
  have h := semiSample_soundness_rm (F := ZMod 2) (n := n) (k := 167) (d := 1) (cKM := 3)
    (by norm_num) (by norm_num) hn (fun m hm _ ↦ rm_binary_deg_one_subspace_test (by omega))
  exact ⟨h.1, h.2.1⟩

/-- Compiling witness showing that the intermediate inequality $8 s_k \ge q^{t_{q,d}}$ invoked in
the proof of **Claim 5.5** (`main.tex:1080`) fails for every finite field of size $q \ge 1000$ at
degree $d = 0$ (for every $k \in \mathbb{N}$), motivating the uniform exponent
$\max(4, c_{\mathrm{KM}} + 2)$ used in `hyperplane_agreement_rm`. -/
theorem counterexample_rmQueryCount_lt_pow_testingDim {k : ℕ} (hq : 1000 ≤ Fintype.card F) :
    8 * rmQueryCount F k 0 < Fintype.card F ^ testingDim F 0 := by
  set q := Fintype.card F
  have htd : testingDim F 0 = 2 := testingDim_zero F
  have hδ : rmDelta F 0 = 1 := by simp [rmDelta]
  have hncard : (rmCode F 0 k).ncard ≤ q := by
    have h1 := ncard_rmCode_le (F := F) k 0
    simpa [q] using h1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlog : Real.log ((rmCode F 0 k).ncard : ℝ) ≤ (q : ℝ) - 1 := by
    have hpos : (0 : ℝ) < ((rmCode F 0 k).ncard : ℝ) := by
      have hne : (rmCode F 0 k).Nonempty := ⟨0, Submodule.zero_mem _⟩
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne
    have h1 : Real.log ((rmCode F 0 k).ncard : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hncard)
    exact h1.trans (Real.log_le_sub_one_of_pos hqpos)
  have hs_le : rmQueryCount F k 0 ≤ 100 * q := by
    unfold rmQueryCount
    rw [hδ, div_one]
    have hceil : Nat.ceil (100 * Real.log ((rmCode F 0 k).ncard : ℝ)) ≤ 100 * q - 1 := by
      rw [Nat.ceil_le]
      have hcast : ((100 * q - 1 : ℕ) : ℝ) = 100 * (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      linarith
    omega
  rw [htd]
  nlinarith

end SemiSampleRM

end Papers.arxiv_2605_22813
