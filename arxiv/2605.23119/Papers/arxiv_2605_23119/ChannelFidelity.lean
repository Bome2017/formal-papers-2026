module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Channel Fidelity of Stabilizer Codes and Noisy-Ebit EAQECCs

Formalization of Section 5 of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect
ebits* (`arXiv:2605.23119v1`).

For a quantum stabilizer code `C = [[N, k, d]]_q` with error-correction radius
`t = ⌊(d - 1) / 2⌋` over a depolarizing channel with error probability `p ∈ [0, 1]`, the
approximate channel fidelity is the binomial tail probability
`P(C) = ∑_{i=0}^t (1 - p)^{N - i} p^i choose(N, i)`.
For a combined noisy-ebit EAQECC `D = [[n, k, d; c]]_q + [[m, c, d^b]]_q` with radii
`t = ⌊(d - 1) / 2⌋` and `t^b = ⌊(d^b - 1) / 2⌋` and channel depolarizing rates `p_a, p_b`, the
combined approximate channel fidelity is `P(D) = P(D^{ea}) · P(D^b)`.

## Main declarations

- `Papers.arxiv_2605_23119.correctableRadius`: error-correction radius `⌊(d - 1) / 2⌋`.
- `Papers.arxiv_2605_23119.binomTailProb`: binomial tail probability
  `∑_{i=0}^t (1 - p)^{N - i} p^i choose(N, i)`.
- `Papers.arxiv_2605_23119.stabilizerChannelFidelity`: approximate channel fidelity `P(C)`.
- `Papers.arxiv_2605_23119.eaqeccNeChannelFidelity`: product fidelity `P(D) = P(D^{ea}) · P(D^b)`.
- `Papers.arxiv_2605_23119.binomTailProb_succ_length`,
  `Papers.arxiv_2605_23119.binomTailProb_strictAnti_length`: Pascal telescoping identity and
  strict monotonicity of `P(C)` in block length `N`.
- `Papers.arxiv_2605_23119.eaqeccNeChannelFidelity_gt_of_small_ratio`,
  `Papers.arxiv_2605_23119.exists_ratio_threshold_eaqeccNeChannelFidelity_gt`,
  `Papers.arxiv_2605_23119.exists_uniform_ratio_threshold_eaqeccNeChannelFidelity_gt`: dominance
  `P(D) > P(C)` whenever `n < N` and the ebit degradation ratio `λ = p_b / p_a` is sufficiently
  small.
- `Papers.arxiv_2605_23119.exists_small_pa_eaqeccNeChannelFidelity_lt`: small-`p_a` crossover
  `P(D) < P(C)` when `t^b < t` and `λ > 0` is fixed.
- `Papers.arxiv_2605_23119.example_5_1_case_a`, `Papers.arxiv_2605_23119.example_5_1_case_b`,
  `Papers.arxiv_2605_23119.example_5_1_case_c`,
  `Papers.arxiv_2605_23119.example_5_1_case_d_small_pa`,
  `Papers.arxiv_2605_23119.example_5_1_case_d_large_pa`: exact rational evaluations for
  `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3` versus `[[17, 1, 7]]_3`.

## Source correspondence

`arXiv:2605.23119v1`, Section 5:
- Equations for `t`, `P(C)`, `P(D^{ea})`, `P(D^b)`, and `P(D) = P(D^{ea}) · P(D^b)`:
  `correctableRadius`, `binomTailProb`, `stabilizerChannelFidelity`, `eaqeccNeChannelFidelity`.
- Dominance of `P(D)` over `P(C)` for small `λ = p_b / p_a`:
  `eaqeccNeChannelFidelity_gt_of_small_ratio`,
  `exists_ratio_threshold_eaqeccNeChannelFidelity_gt`,
  `exists_uniform_ratio_threshold_eaqeccNeChannelFidelity_gt`.
- Example 5.1 and Figure 1(a)–(d) (`[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3` vs `[[17, 1, 7]]_3`):
  `exists_small_pa_eaqeccNeChannelFidelity_lt` and `example_5_1_case_*`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2605_23119

/-- Error-correction radius `t = ⌊(d - 1) / 2⌋` of a distance-`d` quantum code. -/
def correctableRadius (d : ℕ) : ℕ :=
  (d - 1) / 2

/-- Definitional expansion of `Papers.arxiv_2605_23119.correctableRadius`. -/
theorem correctableRadius_def (d : ℕ) : correctableRadius d = (d - 1) / 2 := by rfl

@[simp, grind =]
theorem correctableRadius_zero : correctableRadius 0 = 0 := by rfl

@[simp, grind =]
theorem correctableRadius_one : correctableRadius 1 = 0 := by rfl

@[simp, grind =]
theorem correctableRadius_three : correctableRadius 3 = 1 := by rfl

@[simp, grind =]
theorem correctableRadius_seven : correctableRadius 7 = 3 := by rfl

/-- Binomial tail probability `∑_{i=0}^t (1 - p)^{N - i} p^i choose(N, i)`. -/
def binomTailProb (N t : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ)

/-- Definitional expansion of `Papers.arxiv_2605_23119.binomTailProb`. -/
theorem binomTailProb_def (N t : ℕ) (p : ℝ) :
    binomTailProb N t p =
      ∑ i ∈ Finset.range (t + 1), (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ) := by rfl

/-- Approximate channel fidelity `P(C)` of an `[[N, k, d]]_q` stabilizer code under depolarizing
rate `p`. -/
def stabilizerChannelFidelity (N d : ℕ) (p : ℝ) : ℝ :=
  binomTailProb N (correctableRadius d) p

/-- Definitional expansion of `Papers.arxiv_2605_23119.stabilizerChannelFidelity`. -/
theorem stabilizerChannelFidelity_def (N d : ℕ) (p : ℝ) :
    stabilizerChannelFidelity N d p = binomTailProb N (correctableRadius d) p := by rfl

/-- Approximate channel fidelity `P(D) = P(D^{ea}) · P(D^b)` of a combined noisy-ebit EAQECC
`[[n, k, d; c]]_q + [[m, c, d^b]]_q` under depolarizing rates `p_a` and `p_b`. -/
def eaqeccNeChannelFidelity (n d m db : ℕ) (pa pb : ℝ) : ℝ :=
  stabilizerChannelFidelity n d pa * stabilizerChannelFidelity m db pb

/-- Definitional expansion of `Papers.arxiv_2605_23119.eaqeccNeChannelFidelity`. -/
theorem eaqeccNeChannelFidelity_def (n d m db : ℕ) (pa pb : ℝ) :
    eaqeccNeChannelFidelity n d m db pa pb =
      stabilizerChannelFidelity n d pa * stabilizerChannelFidelity m db pb := by rfl

@[simp, grind =]
theorem binomTailProb_zero (N t : ℕ) : binomTailProb N t 0 = 1 := by
  rw [binomTailProb_def, Finset.sum_range_succ']
  simp

/-- When `N ≤ t`, the binomial tail sum covers all `0 ≤ i ≤ N` and equals `1`. -/
theorem binomTailProb_eq_one_of_le {N t : ℕ} (hNt : N ≤ t) (p : ℝ) :
    binomTailProb N t p = 1 := by
  have hsub : Finset.range (N + 1) ⊆ Finset.range (t + 1) :=
    Finset.range_mono (Nat.succ_le_succ hNt)
  rw [binomTailProb_def, ← Finset.sum_subset hsub]
  · have hbin :
        ∑ i ∈ Finset.range (N + 1), (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ) =
          (p + (1 - p)) ^ N := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hbin]
    simp
  · intro i _ hi
    have hlt : N < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- For `p ∈ [0, 1]`, `binomTailProb N t p` is nonnegative. -/
theorem binomTailProb_nonneg {N t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTailProb N t p := by
  rw [binomTailProb_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- For `p ∈ [0, 1]`, `binomTailProb N t p` is at most `1`. -/
theorem binomTailProb_le_one {N t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTailProb N t p ≤ 1 := by
  rcases le_or_gt N t with hNt | htN
  · exact (binomTailProb_eq_one_of_le hNt p).le
  · have hsub : Finset.range (t + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ htN.le)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    calc
      binomTailProb N t p ≤ binomTailProb N N p := by
        rw [binomTailProb_def, binomTailProb_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
      _ = 1 := binomTailProb_eq_one_of_le le_rfl p

/-- For `p ∈ [0, 1]`, the zero-error term `(1 - p)^N` lower-bounds `binomTailProb N t p`. -/
theorem pow_one_sub_le_binomTailProb {N t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ N ≤ binomTailProb N t p := by
  rw [binomTailProb_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h0 : 0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.succ_pos t)
  simpa using Finset.single_le_sum (f := fun i ↦ (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ))
    (fun i _ ↦ by positivity) h0

/-- For `p ∈ [0, 1]`, Bernoulli's inequality yields `1 - N * p ≤ binomTailProb N t p`. -/
theorem one_sub_mul_le_binomTailProb {N t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (N : ℝ) * p ≤ binomTailProb N t p := by
  have hneg : (-2 : ℝ) ≤ -p := by linarith
  have hbern : 1 + (N : ℝ) * (-p) ≤ (1 + (-p)) ^ N := one_add_mul_le_pow hneg N
  calc
    1 - (N : ℝ) * p = 1 + (N : ℝ) * (-p) := by ring
    _ ≤ (1 + (-p)) ^ N := hbern
    _ = (1 - p) ^ N := by rw [← sub_eq_add_neg]
    _ ≤ binomTailProb N t p := pow_one_sub_le_binomTailProb hp0 hp1

/-- Pascal telescoping identity for increasing block length `M ↦ M + 1` at fixed radius `t`. -/
theorem binomTailProb_succ_length (M t : ℕ) (p : ℝ) :
    binomTailProb (M + 1) t p =
      binomTailProb M t p - (Nat.choose M t : ℝ) * (1 - p) ^ (M - t) * p ^ (t + 1) := by
  induction t with
  | zero =>
    simp only [binomTailProb_def, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one]
    rw [pow_succ]
    ring
  | succ t ih =>
    conv_lhs => rw [binomTailProb_def, Finset.sum_range_succ, ← binomTailProb_def, ih]
    conv_rhs => rw [binomTailProb_def, Finset.sum_range_succ, ← binomTailProb_def]
    simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
    rcases le_or_gt (t + 1) M with htM | hMt
    · have hsub : M - t = (M - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt hMt]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
      ring

/-- Increasing the block length at fixed error-correction radius never increases fidelity. -/
theorem binomTailProb_anti_length {n N t : ℕ} (hnN : n ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTailProb N t p ≤ binomTailProb n t p := by
  induction hnN with
  | refl => exact le_rfl
  | @step M _ ih =>
    rw [binomTailProb_succ_length]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hterm : 0 ≤ (Nat.choose M t : ℝ) * (1 - p) ^ (M - t) * p ^ (t + 1) := by positivity
    linarith

/-- One-step lower bound on the fidelity drop when `n < N`. -/
theorem binomTailProb_sub_ge_of_lt {n N t : ℕ} (hnN : n < N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Nat.choose n t : ℝ) * (1 - p) ^ (n - t) * p ^ (t + 1) ≤
      binomTailProb n t p - binomTailProb N t p := by
  have hstep : binomTailProb (n + 1) t p ≤ binomTailProb n t p -
      (Nat.choose n t : ℝ) * (1 - p) ^ (n - t) * p ^ (t + 1) := by
    rw [binomTailProb_succ_length]
  have hanti : binomTailProb N t p ≤ binomTailProb (n + 1) t p :=
    binomTailProb_anti_length (Nat.succ_le_of_lt hnN) hp0 hp1
  linarith

/-- Strict monotonicity in block length: for `t ≤ n < N` and `0 < p < 1`, a shorter code has
strictly higher approximate channel fidelity than a longer code of the same distance. -/
theorem binomTailProb_strictAnti_length {n N t : ℕ} (htn : t ≤ n) (hnN : n < N) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    binomTailProb N t p < binomTailProb n t p := by
  have hsub := binomTailProb_sub_ge_of_lt (t := t) hnN hp0.le hp1.le
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hchoose : (0 : ℝ) < Nat.choose n t := Nat.cast_pos.mpr (Nat.choose_pos htn)
  have hpos : 0 < (Nat.choose n t : ℝ) * (1 - p) ^ (n - t) * p ^ (t + 1) := by positivity
  linarith

/-- Explicit ratio bound guaranteeing `P(D) > P(C)`: if `n < N`, `0 < p_a < 1`, and
`0 ≤ λ` satisfies `λ p_a ≤ 1` and `m λ < choose(n, t) (1 - p_a)^{n - t} p_a^t`, then the
noisy-ebit EAQECC `[[n, k, d; c]]_q + [[m, c, d^b]]_q` strictly outperforms `[[N, k, d]]_q`. -/
theorem eaqeccNeChannelFidelity_gt_of_small_ratio {n N d m db : ℕ}
    (hnN : n < N) {pa lam : ℝ}
    (hpa0 : 0 < pa) (hpa1 : pa < 1) (hlam0 : 0 ≤ lam) (hpb1 : lam * pa ≤ 1)
    (hratio : (m : ℝ) * lam <
      (Nat.choose n (correctableRadius d) : ℝ) * (1 - pa) ^ (n - correctableRadius d) *
        pa ^ correctableRadius d) :
    stabilizerChannelFidelity N d pa <
      eaqeccNeChannelFidelity n d m db pa (lam * pa) := by
  rw [stabilizerChannelFidelity_def, eaqeccNeChannelFidelity_def,
    stabilizerChannelFidelity_def, stabilizerChannelFidelity_def]
  set t := correctableRadius d
  have hpb0 : 0 ≤ lam * pa := mul_nonneg hlam0 hpa0.le
  have hEa0 : 0 ≤ binomTailProb n t pa := binomTailProb_nonneg hpa0.le hpa1.le
  have hEa1 : binomTailProb n t pa ≤ 1 := binomTailProb_le_one hpa0.le hpa1.le
  have hBob : 1 - (m : ℝ) * (lam * pa) ≤ binomTailProb m (correctableRadius db) (lam * pa) :=
    one_sub_mul_le_binomTailProb hpb0 hpb1
  have hdrop := binomTailProb_sub_ge_of_lt (t := t) hnN hpa0.le hpa1.le
  have hmul : (m : ℝ) * (lam * pa) * binomTailProb n t pa ≤ (m : ℝ) * (lam * pa) * 1 := by
    refine mul_le_mul_of_nonneg_left hEa1 ?_
    positivity
  have hstrict :
      (m : ℝ) * (lam * pa) <
        (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ (t + 1) := by
    calc
      (m : ℝ) * (lam * pa) = ((m : ℝ) * lam) * pa := by ring
      _ < ((Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ t) * pa :=
          mul_lt_mul_of_pos_right hratio hpa0
      _ = (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ (t + 1) := by
          rw [pow_succ]; ring
  calc
    binomTailProb N t pa
        ≤ binomTailProb n t pa -
            (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ (t + 1) := by linarith
    _ < binomTailProb n t pa - (m : ℝ) * (lam * pa) := by linarith
    _ ≤ binomTailProb n t pa * (1 - (m : ℝ) * (lam * pa)) := by nlinarith
    _ ≤ binomTailProb n t pa * binomTailProb m (correctableRadius db) (lam * pa) :=
        mul_le_mul_of_nonneg_left hBob hEa0

/-- Pointwise existence of a degradation threshold `λ_0 > 0`: for any fixed `p_a ∈ (0, 1)` and
`t ≤ n < N`, there exists `λ_0 > 0` such that `P(D) > P(C)` for all `0 ≤ λ < λ_0` with
`p_b = λ p_a`. -/
theorem exists_ratio_threshold_eaqeccNeChannelFidelity_gt {n N d m db : ℕ}
    (htn : correctableRadius d ≤ n) (hnN : n < N) {pa : ℝ} (hpa0 : 0 < pa) (hpa1 : pa < 1) :
    ∃ lam₀ > 0, ∀ lam : ℝ, 0 ≤ lam → lam < lam₀ →
      stabilizerChannelFidelity N d pa <
        eaqeccNeChannelFidelity n d m db pa (lam * pa) := by
  set t := correctableRadius d
  have h1p : 0 < 1 - pa := sub_pos.mpr hpa1
  have hchoose : (0 : ℝ) < Nat.choose n t := Nat.cast_pos.mpr (Nat.choose_pos htn)
  set num : ℝ := (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ t
  have hnum : 0 < num := by positivity
  set denom : ℝ := (m : ℝ) + 1
  have hdenom : 0 < denom := by positivity
  refine ⟨min (num / denom) (1 / pa), lt_min (div_pos hnum hdenom) (div_pos one_pos hpa0), ?_⟩
  intro lam hlam0 hlam_lt
  have hlt1 : lam < num / denom := lt_of_lt_of_le hlam_lt (min_le_left _ _)
  have hlt2 : lam < 1 / pa := lt_of_lt_of_le hlam_lt (min_le_right _ _)
  have hpb1 : lam * pa ≤ 1 := by
    have := (lt_div_iff₀ hpa0).mp hlt2
    linarith
  have hratio : (m : ℝ) * lam < num := by
    have h1 : lam * denom < num := (lt_div_iff₀ hdenom).mp hlt1
    have hm : (m : ℝ) * lam ≤ lam * denom := by
      dsimp [denom]
      nlinarith
    linarith
  exact eaqeccNeChannelFidelity_gt_of_small_ratio hnN hpa0 hpa1 hlam0 hpb1 hratio

/-- Uniform degradation threshold over any compact interval `[p₀, p₁] ⊆ (0, 1)`. -/
theorem exists_uniform_ratio_threshold_eaqeccNeChannelFidelity_gt {n N d m db : ℕ}
    (htn : correctableRadius d ≤ n) (hnN : n < N) {p₀ p₁ : ℝ}
    (hp₀ : 0 < p₀) (hp₀₁ : p₀ ≤ p₁) (hp₁ : p₁ < 1) :
    ∃ lam₀ > 0, ∀ pa lam : ℝ, p₀ ≤ pa → pa ≤ p₁ → 0 ≤ lam → lam < lam₀ →
      stabilizerChannelFidelity N d pa <
        eaqeccNeChannelFidelity n d m db pa (lam * pa) := by
  set t := correctableRadius d
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁
  have hchoose : (0 : ℝ) < Nat.choose n t := Nat.cast_pos.mpr (Nat.choose_pos htn)
  set num : ℝ := (Nat.choose n t : ℝ) * (1 - p₁) ^ (n - t) * p₀ ^ t
  have hnum : 0 < num := by positivity
  set denom : ℝ := (m : ℝ) + 1
  have hdenom : 0 < denom := by positivity
  refine ⟨min (num / denom) (1 / p₁),
    lt_min (div_pos hnum hdenom) (div_pos one_pos (hp₀.trans_le hp₀₁)), ?_⟩
  intro pa lam hpa_lo hpa_hi hlam0 hlam_lt
  have hpa0 : 0 < pa := hp₀.trans_le hpa_lo
  have hpa1 : pa < 1 := hpa_hi.trans_lt hp₁
  have hlt1 : lam < num / denom := lt_of_lt_of_le hlam_lt (min_le_left _ _)
  have hlt2 : lam < 1 / p₁ := lt_of_lt_of_le hlam_lt (min_le_right _ _)
  have hpb1 : lam * pa ≤ 1 := by
    have h1 : lam * p₁ < 1 := (lt_div_iff₀ (hp₀.trans_le hp₀₁)).mp hlt2
    have h2 : lam * pa ≤ lam * p₁ := mul_le_mul_of_nonneg_left hpa_hi hlam0
    linarith
  have hnum_le : num ≤ (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ t := by
    dsimp [num]
    have hpow1 : (1 - p₁) ^ (n - t) ≤ (1 - pa) ^ (n - t) :=
      pow_le_pow_left₀ h1p₁.le (by linarith) _
    have hpow2 : p₀ ^ t ≤ pa ^ t := pow_le_pow_left₀ hp₀.le hpa_lo _
    have h1pa : 0 ≤ (1 - pa) ^ (n - t) := by positivity
    calc
      (Nat.choose n t : ℝ) * (1 - p₁) ^ (n - t) * p₀ ^ t
          ≤ (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * p₀ ^ t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hchoose.le) (by positivity)
      _ ≤ (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ t :=
            mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hchoose.le h1pa)
  have hratio : (m : ℝ) * lam < (Nat.choose n t : ℝ) * (1 - pa) ^ (n - t) * pa ^ t := by
    have h1 : lam * denom < num := (lt_div_iff₀ hdenom).mp hlt1
    have hm : (m : ℝ) * lam ≤ lam * denom := by
      dsimp [denom]
      nlinarith
    linarith
  exact eaqeccNeChannelFidelity_gt_of_small_ratio hnN hpa0 hpa1 hlam0 hpb1 hratio

private lemma one_sub_binomTailProb_le_two_pow_mul_pow {N t : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - binomTailProb N t p ≤ (2 : ℝ) ^ N * p ^ (t + 1) := by
  rcases le_or_gt N t with hNt | htN
  · rw [binomTailProb_eq_one_of_le hNt p, sub_self]
    positivity
  · have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hfull : binomTailProb N N p = 1 := binomTailProb_eq_one_of_le le_rfl p
    have hsub : Finset.range (t + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (Nat.succ_le_succ htN.le)
    have hdiff : 1 - binomTailProb N t p =
        ∑ i ∈ Finset.range (N + 1) \ Finset.range (t + 1),
          (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ) := by
      calc
        1 - binomTailProb N t p = binomTailProb N N p - binomTailProb N t p := by rw [hfull]
        _ = ∑ i ∈ Finset.range (N + 1) \ Finset.range (t + 1),
              (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ) := by
            rw [binomTailProb_def, binomTailProb_def, Finset.sum_sdiff_eq_sub hsub]
    rw [hdiff]
    have hterm_le : ∀ i ∈ Finset.range (N + 1) \ Finset.range (t + 1),
        (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ) ≤
          (Nat.choose N i : ℝ) * p ^ (t + 1) := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
      have h1p_pow : (1 - p) ^ (N - i) ≤ 1 := pow_le_one₀ h1p (by linarith)
      have hp_pow : p ^ i ≤ p ^ (t + 1) := pow_le_pow_of_le_one hp0 hp1 hi.2
      have hprod : (1 - p) ^ (N - i) * p ^ i ≤ 1 * p ^ (t + 1) :=
        mul_le_mul h1p_pow hp_pow (by positivity) zero_le_one
      rw [one_mul] at hprod
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    calc
      ∑ i ∈ Finset.range (N + 1) \ Finset.range (t + 1),
          (1 - p) ^ (N - i) * p ^ i * (Nat.choose N i : ℝ)
          ≤ ∑ i ∈ Finset.range (N + 1) \ Finset.range (t + 1),
              (Nat.choose N i : ℝ) * p ^ (t + 1) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ) * p ^ (t + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ by positivity
      _ = (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ)) * p ^ (t + 1) :=
            (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ N * p ^ (t + 1) := by
            have hsum2 : (∑ i ∈ Finset.range (N + 1), Nat.choose N i) = 2 ^ N :=
              Nat.sum_range_choose N
            have hsumR : (∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℝ)) = (2 : ℝ) ^ N := by
              exact_mod_cast hsum2
            rw [hsumR]

private lemma binomTailProb_le_one_sub_single {m tb : ℕ} (htb : tb < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTailProb m tb p ≤
      1 - (Nat.choose m (tb + 1) : ℝ) * (1 - p) ^ (m - (tb + 1)) * p ^ (tb + 1) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hfull : binomTailProb m m p = 1 := binomTailProb_eq_one_of_le le_rfl p
  have hsub : Finset.range (tb + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ htb.le)
  have hmem : tb + 1 ∈ Finset.range (m + 1) \ Finset.range (tb + 1) := by
    simp [htb]
  have hsingle :
      (1 - p) ^ (m - (tb + 1)) * p ^ (tb + 1) * (Nat.choose m (tb + 1) : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1) \ Finset.range (tb + 1),
          (1 - p) ^ (m - i) * p ^ i * (Nat.choose m i : ℝ) :=
    Finset.single_le_sum
      (f := fun i ↦ (1 - p) ^ (m - i) * p ^ i * (Nat.choose m i : ℝ))
      (fun i _ ↦ by positivity) hmem
  have hdiff : 1 - binomTailProb m tb p =
      ∑ i ∈ Finset.range (m + 1) \ Finset.range (tb + 1),
        (1 - p) ^ (m - i) * p ^ i * (Nat.choose m i : ℝ) := by
    calc
      1 - binomTailProb m tb p = binomTailProb m m p - binomTailProb m tb p := by rw [hfull]
      _ = ∑ i ∈ Finset.range (m + 1) \ Finset.range (tb + 1),
            (1 - p) ^ (m - i) * p ^ i * (Nat.choose m i : ℝ) := by
          rw [binomTailProb_def, binomTailProb_def, Finset.sum_sdiff_eq_sub hsub]
  linarith

/-- Small-`p_a` crossover theorem (explaining Figure 1(d)): when Bob's code has strictly smaller
error-correction radius `t^b < t` (with `t^b < m`) and `λ = p_b / p_a > 0` is fixed, the standard
stabilizer code `[[N, k, d]]_q` outperforms the noisy-ebit EAQECC for all sufficiently small
`p_a > 0` because `1 - P(D) = Θ(p_a^{t^b + 1})` whereas `1 - P(C) = O(p_a^{t + 1})`. -/
theorem exists_small_pa_eaqeccNeChannelFidelity_lt {n N d m db : ℕ}
    (htb : correctableRadius db < correctableRadius d) (htbm : correctableRadius db < m)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ p₀ > 0, ∀ pa : ℝ, 0 < pa → pa < p₀ →
      eaqeccNeChannelFidelity n d m db pa (lam * pa) <
        stabilizerChannelFidelity N d pa := by
  set t := correctableRadius d
  set tb := correctableRadius db
  have hchoose : (0 : ℝ) < Nat.choose m (tb + 1) := Nat.cast_pos.mpr (Nat.choose_pos htbm)
  set c_bob : ℝ := (Nat.choose m (tb + 1) : ℝ) * (1 / 2) ^ (m - (tb + 1)) * lam ^ (tb + 1)
  have hc_bob : 0 < c_bob := by positivity
  set c_alg : ℝ := (2 : ℝ) ^ N + 1
  have hc_alg : 0 < c_alg := by positivity
  refine ⟨min (1 / 2) (min (1 / (2 * lam)) (c_bob / c_alg)),
    lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith)) (div_pos hc_bob hc_alg)), ?_⟩
  intro pa hpa0 hpa_lt
  have hpa_half : pa < 1 / 2 := lt_of_lt_of_le hpa_lt (min_le_left _ _)
  have hpa_lam : pa < 1 / (2 * lam) :=
    lt_of_lt_of_le hpa_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hpa_rat : pa < c_bob / c_alg :=
    lt_of_lt_of_le hpa_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hpb0 : 0 ≤ lam * pa := mul_nonneg hlam.le hpa0.le
  have hpb_half : lam * pa ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by linarith : 0 < 2 * lam)).mp hpa_lam
    linarith
  have hpb1 : lam * pa ≤ 1 := by linarith
  have hpa1 : pa ≤ 1 := by linarith
  rw [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def,
    stabilizerChannelFidelity_def, stabilizerChannelFidelity_def]
  have hEa1 : binomTailProb n t pa ≤ 1 := binomTailProb_le_one hpa0.le hpa1
  have hBob_nonneg : 0 ≤ binomTailProb m tb (lam * pa) := binomTailProb_nonneg hpb0 hpb1
  have hBob_ub := binomTailProb_le_one_sub_single htbm hpb0 hpb1
  have h1pb_pow : (1 / 2 : ℝ) ^ (m - (tb + 1)) ≤ (1 - lam * pa) ^ (m - (tb + 1)) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hBob_term : c_bob * pa ^ (tb + 1) ≤
      (Nat.choose m (tb + 1) : ℝ) * (1 - lam * pa) ^ (m - (tb + 1)) * (lam * pa) ^ (tb + 1) := by
    dsimp [c_bob]
    rw [mul_pow]
    calc
      (Nat.choose m (tb + 1) : ℝ) * (1 / 2) ^ (m - (tb + 1)) * lam ^ (tb + 1) * pa ^ (tb + 1)
          = ((Nat.choose m (tb + 1) : ℝ) * (1 / 2) ^ (m - (tb + 1))) *
              (lam ^ (tb + 1) * pa ^ (tb + 1)) := by ring
      _ ≤ ((Nat.choose m (tb + 1) : ℝ) * (1 - lam * pa) ^ (m - (tb + 1))) *
            (lam ^ (tb + 1) * pa ^ (tb + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pb_pow hchoose.le) (by positivity)
      _ = (Nat.choose m (tb + 1) : ℝ) * (1 - lam * pa) ^ (m - (tb + 1)) *
            (lam ^ (tb + 1) * pa ^ (tb + 1)) := by ring
  have hC_lb := one_sub_binomTailProb_le_two_pow_mul_pow (N := N) (t := t) hpa0.le hpa1
  have hpow_deg : pa ^ (t + 1) ≤ pa ^ (tb + 2) :=
    pow_le_pow_of_le_one hpa0.le hpa1 (by omega)
  have hstrict_pow : (2 : ℝ) ^ N * pa ^ (t + 1) < c_bob * pa ^ (tb + 1) := by
    have h1 : pa * c_alg < c_bob := (lt_div_iff₀ hc_alg).mp hpa_rat
    have h2 : (2 : ℝ) ^ N * pa < c_bob := by
      dsimp [c_alg] at h1
      nlinarith
    calc
      (2 : ℝ) ^ N * pa ^ (t + 1) ≤ (2 : ℝ) ^ N * pa ^ (tb + 2) :=
        mul_le_mul_of_nonneg_left hpow_deg (by positivity)
      _ = ((2 : ℝ) ^ N * pa) * pa ^ (tb + 1) := by
        rw [show tb + 2 = (tb + 1) + 1 by omega, pow_succ]; ring
      _ < c_bob * pa ^ (tb + 1) := mul_lt_mul_of_pos_right h2 (pow_pos hpa0 _)
  calc
    binomTailProb n t pa * binomTailProb m tb (lam * pa)
        ≤ 1 * binomTailProb m tb (lam * pa) := mul_le_mul_of_nonneg_right hEa1 hBob_nonneg
    _ = binomTailProb m tb (lam * pa) := one_mul _
    _ ≤ 1 - c_bob * pa ^ (tb + 1) := by linarith
    _ < 1 - (2 : ℝ) ^ N * pa ^ (t + 1) := by linarith
    _ ≤ binomTailProb N t pa := by linarith

/-! ### Exact Rational Evaluations for Example 5.1 and Figure 1 -/

private lemma choose_17_2 : Nat.choose 17 2 = 136 := by decide
private lemma choose_17_3 : Nat.choose 17 3 = 680 := by decide
private lemma choose_11_2 : Nat.choose 11 2 = 55 := by decide
private lemma choose_11_3 : Nat.choose 11 3 = 165 := by decide

/-- Example 5.1 / Figure 1(a) (`p_b = 0.01 p_a`, `p_a = 0.2`): `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3`
achieves higher approximate channel fidelity than `[[17, 1, 7]]_3`. -/
theorem example_5_1_case_a :
    stabilizerChannelFidelity 17 7 (1 / 5) <
      eaqeccNeChannelFidelity 11 7 6 3 (1 / 5) ((1 / 100) * (1 / 5)) := by
  simp only [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def, binomTailProb_def,
    correctableRadius_seven, correctableRadius_three, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, choose_17_2, choose_17_3, choose_11_2, choose_11_3]
  norm_num

/-- Example 5.1 / Figure 1(b) (`p_b = 0.1 p_a`, `p_a = 0.2`): `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3`
achieves higher approximate channel fidelity than `[[17, 1, 7]]_3`. -/
theorem example_5_1_case_b :
    stabilizerChannelFidelity 17 7 (1 / 5) <
      eaqeccNeChannelFidelity 11 7 6 3 (1 / 5) ((1 / 10) * (1 / 5)) := by
  simp only [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def, binomTailProb_def,
    correctableRadius_seven, correctableRadius_three, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, choose_17_2, choose_17_3, choose_11_2, choose_11_3]
  norm_num

/-- Example 5.1 / Figure 1(c) (`p_b = 0.5 p_a`, `p_a = 0.2`): `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3`
achieves higher approximate channel fidelity than `[[17, 1, 7]]_3`. -/
theorem example_5_1_case_c :
    stabilizerChannelFidelity 17 7 (1 / 5) <
      eaqeccNeChannelFidelity 11 7 6 3 (1 / 5) ((1 / 2) * (1 / 5)) := by
  simp only [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def, binomTailProb_def,
    correctableRadius_seven, correctableRadius_three, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, choose_17_2, choose_17_3, choose_11_2, choose_11_3]
  norm_num

/-- Example 5.1 / Figure 1(d) (`p_b = 0.99 p_a`, small `p_a = 0.1`): before the crossover,
`[[17, 1, 7]]_3` outperforms `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3`. -/
theorem example_5_1_case_d_small_pa :
    eaqeccNeChannelFidelity 11 7 6 3 (1 / 10) ((99 / 100) * (1 / 10)) <
      stabilizerChannelFidelity 17 7 (1 / 10) := by
  simp only [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def, binomTailProb_def,
    correctableRadius_seven, correctableRadius_three, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, choose_17_2, choose_17_3, choose_11_2, choose_11_3]
  norm_num

/-- Example 5.1 / Figure 1(d) (`p_b = 0.99 p_a`, larger `p_a = 0.3`): after the crossover,
`[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3` outperforms `[[17, 1, 7]]_3`. -/
theorem example_5_1_case_d_large_pa :
    stabilizerChannelFidelity 17 7 (3 / 10) <
      eaqeccNeChannelFidelity 11 7 6 3 (3 / 10) ((99 / 100) * (3 / 10)) := by
  simp only [eaqeccNeChannelFidelity_def, stabilizerChannelFidelity_def, binomTailProb_def,
    correctableRadius_seven, correctableRadius_three, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, choose_17_2, choose_17_3, choose_11_2, choose_11_3]
  norm_num

end Papers.arxiv_2605_23119
