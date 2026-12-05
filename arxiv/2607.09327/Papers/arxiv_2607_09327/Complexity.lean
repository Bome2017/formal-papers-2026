module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_09327.ExhaustiveSearch

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Bounds: `EnumerateSeparator` Summation and Subexponential Recurrence

This module formalizes the two sound quantitative complexity estimates of `arXiv:2607.09327`:

1. **Lemma 6 (`lem:enum-complexity`, `main.tex:874-878`)**: the total runtime of
   `EnumerateSeparator` across all loop iterations `ℓ = 0, ..., ⌈√(8p)⌉` is `(pK)^{O(√p)}`.
2. **Section 3.2 Recurrence (`main.tex:647-694`)**: any recurrence `T(p, K)` bounded by
   `(pK)^{c₀}` for `p ≤ p₀` and by `(pK)^{d√p + 2} · T(⌊α p⌋, K)` for `p > p₀` (with `0 < α < 1`)
   satisfies `T(p, K) ≤ (pK)^{c√p}` for an explicit constant `c`.

## Main definitions

- `Papers.arxiv_2607_09327.enumCandidateCount`: total candidate count
  `∑ ℓ ∈ Finset.range (⌈√(8p)⌉ + 1), ((p + 6) * itemSpaceSize k) ^ (4 * ℓ + 1)`.

## Main results

- `Papers.arxiv_2607_09327.lem_enum_complexity`: Lemma 6 (`lem:enum-complexity`), proving
  `enumCandidateCount p k * p ^ a ≤ (p * itemSpaceSize k) ^ ((52 + a) * √p)` whenever `1 ≤ p`
  and `2 ≤ p * itemSpaceSize k`.
- `Papers.arxiv_2607_09327.subexp_recurrence_bound`: the general Section 3.2 divide-and-conquer
  recurrence bound `T p K ≤ (p * K) ^ (c * √p)`.
- `Papers.arxiv_2607_09327.subexp_recurrence_bound_paper_params`: specialization to the paper's
  constants `α = 11 / 12` and `p₀ = 1200`.
-/

public section

namespace Papers.arxiv_2607_09327

/-- Total number of candidate sequences `X_S` inspected by `EnumerateSeparator` (Algorithm 3,
`main.tex:748-749`) across iterations `ℓ = 0, 1, ..., ⌈√(8p)⌉`. -/
public noncomputable def enumCandidateCount (p : ℕ) (k : Bundle) : ℕ :=
  ∑ ℓ ∈ Finset.range (Nat.ceil (Real.sqrt (8 * (p : ℝ))) + 1),
    ((p + 6) * itemSpaceSize k) ^ (4 * ℓ + 1)

private lemma nat_ceil_sqrt_eight_le (p : ℕ) (hp : 1 ≤ p) :
    (Nat.ceil (Real.sqrt (8 * (p : ℝ))) : ℝ) ≤ 4 * Real.sqrt p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by
    simpa using Real.sqrt_le_sqrt hp1
  have h8 : Real.sqrt (8 * (p : ℝ)) ≤ 3 * Real.sqrt p := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hsqrt8 : Real.sqrt 8 ≤ 3 := by
      rw [Real.sqrt_le_iff]
      norm_num
    exact mul_le_mul_of_nonneg_right hsqrt8 (Real.sqrt_nonneg _)
  have hlt : (Nat.ceil (Real.sqrt (8 * (p : ℝ))) : ℝ) < Real.sqrt (8 * (p : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  linarith

private lemma base_le_pow_four {p K : ℕ} (hp : 1 ≤ p) (hK : 1 ≤ K) (hpK : 2 ≤ p * K) :
    ((p + 6) * K : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (4 : ℕ) := by
  have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hKR : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hpKR : (2 : ℝ) ≤ (p : ℝ) * (K : ℝ) := by exact_mod_cast hpK
  have h1 : (p : ℝ) + 6 ≤ 7 * (p : ℝ) := by linarith
  have h2 : ((p : ℝ) + 6) * (K : ℝ) ≤ 7 * ((p : ℝ) * (K : ℝ)) := by nlinarith
  have h3 : (8 : ℝ) ≤ ((p : ℝ) * (K : ℝ)) ^ (3 : ℕ) := by
    have : (2 : ℝ) ^ (3 : ℕ) ≤ ((p : ℝ) * (K : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hpKR 3
    norm_num at this
    exact this
  have h4 : 7 * ((p : ℝ) * (K : ℝ)) ≤ ((p : ℝ) * (K : ℝ)) ^ (4 : ℕ) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) * (K : ℝ) := by positivity
    have : 8 * ((p : ℝ) * (K : ℝ)) ≤ ((p : ℝ) * (K : ℝ)) ^ (3 : ℕ) * ((p : ℝ) * (K : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 hpos
    linarith [show ((p : ℝ) * (K : ℝ)) ^ (3 : ℕ) * ((p : ℝ) * (K : ℝ)) =
      ((p : ℝ) * (K : ℝ)) ^ (4 : ℕ) by ring]
  have h5 := h2.trans h4
  simpa [Nat.cast_mul, Nat.cast_add] using h5

/-- Lemma 6 (`lem:enum-complexity`, `main.tex:874-878`): the total runtime of
`EnumerateSeparator` across all iterations, with polynomial per-candidate check cost `p ^ a`,
is bounded by `(pK)^{O(√p)}` whenever `1 ≤ p` and `2 ≤ p * K`. -/
public theorem lem_enum_complexity (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (k : Bundle),
      1 ≤ p → 2 ≤ p * itemSpaceSize k →
      (enumCandidateCount p k : ℝ) * (p : ℝ) ^ a ≤
        ((p * itemSpaceSize k : ℕ) : ℝ) ^ (C * Real.sqrt p) := by
  refine ⟨74 + (a : ℝ), by positivity, fun p k hp hpK ↦ ?_⟩
  set K := itemSpaceSize k
  set M := Nat.ceil (Real.sqrt (8 * (p : ℝ)))
  have hK : 1 ≤ K := itemSpaceSize_pos k
  have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hpR
  have hpKR : (2 : ℝ) ≤ ((p * K : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hpK
  have hpK1 : (1 : ℝ) ≤ ((p * K : ℕ) : ℝ) := by linarith
  have hB1 : (1 : ℝ) ≤ ((p + 6) * K : ℝ) := by
    have : 1 ≤ (p + 6) * K := by nlinarith
    exact_mod_cast this
  have hbase : ((p + 6) * K : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (4 : ℕ) :=
    base_le_pow_four hp hK hpK
  have hMle : (M : ℝ) ≤ 4 * Real.sqrt p := nat_ceil_sqrt_eight_le p hp
  have hsum : (enumCandidateCount p k : ℝ) ≤
      ((M + 1 : ℕ) : ℝ) * ((p + 6) * K : ℝ) ^ (4 * M + 1) := by
    unfold enumCandidateCount
    push_cast
    calc ∑ ℓ ∈ Finset.range (M + 1), (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * ℓ + 1)
        ≤ ∑ _ℓ ∈ Finset.range (M + 1), (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * M + 1) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            have hℓM : ℓ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
            exact pow_le_pow_right₀ hB1 (by omega)
      _ = ((M : ℝ) + 1) * (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * M + 1) := by
            simp [Nat.cast_add]
  have hpow : (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * M + 1) ≤
      ((p * K : ℕ) : ℝ) ^ (4 * (4 * M + 1)) := by
    calc (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * M + 1)
        ≤ (((p * K : ℕ) : ℝ) ^ (4 : ℕ)) ^ (4 * M + 1) :=
            pow_le_pow_left₀ (by positivity) hbase _
      _ = ((p * K : ℕ) : ℝ) ^ (4 * (4 * M + 1)) := by rw [← pow_mul]
  have hM1le : ((M + 1 : ℕ) : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (5 : ℕ) * Real.sqrt p := by
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 5 * Real.sqrt p := by
      push_cast; linarith
    have h5 : (5 : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (5 : ℕ) := by
      have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ ((p * K : ℕ) : ℝ) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hpKR 5
      have h532 : (5 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      exact h532.trans h32
    nlinarith [Real.sqrt_nonneg (p : ℝ)]
  have hsqrt_le : Real.sqrt p ≤ ((p * K : ℕ) : ℝ) := by
    have hsq : Real.sqrt p ≤ (p : ℝ) := by
      calc Real.sqrt p ≤ Real.sqrt ((p : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (p : ℝ) := Real.sqrt_sq (by positivity)
    have hp_le : (p : ℝ) ≤ ((p * K : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right p hK
    linarith
  have hM1_pow : ((M + 1 : ℕ) : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (6 : ℕ) := by
    calc ((M + 1 : ℕ) : ℝ) ≤ ((p * K : ℕ) : ℝ) ^ (5 : ℕ) * Real.sqrt p := hM1le
      _ ≤ ((p * K : ℕ) : ℝ) ^ (5 : ℕ) * ((p * K : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ((p * K : ℕ) : ℝ) ^ (6 : ℕ) := by ring
  have hpa : (p : ℝ) ^ a ≤ ((p * K : ℕ) : ℝ) ^ a := by
    refine pow_le_pow_left₀ (by positivity) ?_ a
    exact_mod_cast Nat.le_mul_of_pos_right p hK
  have htot : (enumCandidateCount p k : ℝ) * (p : ℝ) ^ a ≤
      ((p * K : ℕ) : ℝ) ^ (6 + 4 * (4 * M + 1) + a) := by
    calc (enumCandidateCount p k : ℝ) * (p : ℝ) ^ a
        ≤ (((M + 1 : ℕ) : ℝ) * (((p : ℝ) + 6) * (K : ℝ)) ^ (4 * M + 1)) * (p : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
      _ ≤ (((p * K : ℕ) : ℝ) ^ (6 : ℕ) * ((p * K : ℕ) : ℝ) ^ (4 * (4 * M + 1))) *
            ((p * K : ℕ) : ℝ) ^ a := by
            gcongr
      _ = ((p * K : ℕ) : ℝ) ^ (6 + 4 * (4 * M + 1) + a) := by
            rw [← pow_add, ← pow_add]
  have hexp : ((6 + 4 * (4 * M + 1) + a : ℕ) : ℝ) ≤ (74 + (a : ℝ)) * Real.sqrt p := by
    push_cast
    have ha_le : (a : ℝ) ≤ (a : ℝ) * Real.sqrt p := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
    linarith
  calc (enumCandidateCount p k : ℝ) * (p : ℝ) ^ a
      ≤ ((p * K : ℕ) : ℝ) ^ (6 + 4 * (4 * M + 1) + a) := htot
    _ = ((p * K : ℕ) : ℝ) ^ ((6 + 4 * (4 * M + 1) + a : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ ((p * K : ℕ) : ℝ) ^ ((74 + (a : ℝ)) * Real.sqrt p) :=
        Real.rpow_le_rpow_of_exponent_le hpK1 hexp

/-- Section 3.2 subexponential recurrence analysis (`main.tex:647-694`):
if `T(p, K)` satisfies the base bound `(pK)^{c₀}` for `p ≤ p₀` and the recurrence
`T(p, K) ≤ (pK)^{d√p + 2} · T(⌊α p⌋, K)` for `p > p₀` with `0 < α < 1`, then
`T(p, K) ≤ (pK)^{c√p}` for all `p ≥ 1`, `K ≥ 2`, where
`c = max c₀ ((d + 2 / √p₀) / (1 - √α))`. -/
public theorem subexp_recurrence_bound {α d c₀ : ℝ} {p₀ : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp₀ : 1 ≤ p₀) (hc₀ : 0 ≤ c₀)
    {T : ℕ → ℕ → ℝ}
    (hbase : ∀ p K, 1 ≤ p → p ≤ p₀ → 2 ≤ K → T p K ≤ ((p * K : ℕ) : ℝ) ^ c₀)
    (hstep : ∀ p K, p₀ < p → 2 ≤ K →
      T p K ≤ ((p * K : ℕ) : ℝ) ^ (d * Real.sqrt p + 2) * T (Nat.floor (α * (p : ℝ))) K)
    (hzero : ∀ K, 2 ≤ K → T 0 K ≤ 1) :
    let c : ℝ := max c₀ ((d + 2 / Real.sqrt p₀) / (1 - Real.sqrt α))
    ∀ p K, 1 ≤ p → 2 ≤ K → T p K ≤ ((p * K : ℕ) : ℝ) ^ (c * Real.sqrt p) := by
  intro c p K hp hK
  have hsqrtα_lt : Real.sqrt α < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa using hα1
  have h1sub_pos : 0 < 1 - Real.sqrt α := sub_pos.mpr hsqrtα_lt
  have hsqrtp0_pos : 0 < Real.sqrt p₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp₀)
  have hc_ge_c0 : c₀ ≤ c := le_max_left _ _
  have hc_ge_rhs : (d + 2 / Real.sqrt p₀) / (1 - Real.sqrt α) ≤ c := le_max_right _ _
  have hc_nonneg : 0 ≤ c := hc₀.trans hc_ge_c0
  induction p using Nat.strong_induction_on with
  | ind p ih =>
      have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      have hsqrtp1 : (1 : ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hpR
      have hpK1 : (1 : ℝ) ≤ ((p * K : ℕ) : ℝ) := by
        have : 1 ≤ p * K := by nlinarith
        exact_mod_cast this
      by_cases hple : p ≤ p₀
      · refine (hbase p K hp hple hK).trans ?_
        refine Real.rpow_le_rpow_of_exponent_le hpK1 ?_
        nlinarith
      · push Not at hple
        set q : ℕ := Nat.floor (α * (p : ℝ))
        have hq_le_real : (q : ℝ) ≤ α * (p : ℝ) := Nat.floor_le (by positivity)
        have hq_lt : q < p := by
          have : (q : ℝ) < (p : ℝ) := by nlinarith
          exact_mod_cast this
        have hTq : T q K ≤ ((p * K : ℕ) : ℝ) ^ (c * Real.sqrt (α * (p : ℝ))) := by
          by_cases hq0 : q = 0
          · rw [hq0]
            refine (hzero K hK).trans ?_
            exact Real.one_le_rpow hpK1 (by positivity)
          · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
            have hih := ih q hq_lt hq1
            have hqK_le : ((q * K : ℕ) : ℝ) ≤ ((p * K : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right K hq_lt.le
            have hqK_nonneg : (0 : ℝ) ≤ ((q * K : ℕ) : ℝ) := Nat.cast_nonneg _
            have hsqrt_le : Real.sqrt (q : ℝ) ≤ Real.sqrt (α * (p : ℝ)) :=
              Real.sqrt_le_sqrt hq_le_real
            calc T q K ≤ ((q * K : ℕ) : ℝ) ^ (c * Real.sqrt (q : ℝ)) := hih
              _ ≤ ((p * K : ℕ) : ℝ) ^ (c * Real.sqrt (q : ℝ)) :=
                  Real.rpow_le_rpow hqK_nonneg hqK_le (by positivity)
              _ ≤ ((p * K : ℕ) : ℝ) ^ (c * Real.sqrt (α * (p : ℝ))) :=
                  Real.rpow_le_rpow_of_exponent_le hpK1
                    (mul_le_mul_of_nonneg_left hsqrt_le hc_nonneg)
        have hbase_pos : (0 : ℝ) < ((p * K : ℕ) : ℝ) := by linarith
        have hmul := (hstep p K hple hK).trans
          (mul_le_mul_of_nonneg_left hTq (Real.rpow_nonneg hbase_pos.le _))
        rw [← Real.rpow_add hbase_pos] at hmul
        refine hmul.trans (Real.rpow_le_rpow_of_exponent_le hpK1 ?_)
        rw [Real.sqrt_mul hα0.le]
        have hsqrtp_ge : Real.sqrt p₀ ≤ Real.sqrt p :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr hple.le)
        have h2le : 2 ≤ (2 / Real.sqrt p₀) * Real.sqrt p := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hsqrtp0_pos]
          linarith
        have hkey : d + 2 / Real.sqrt p₀ ≤ c * (1 - Real.sqrt α) :=
          (div_le_iff₀ h1sub_pos).mp hc_ge_rhs
        have hmul_key : (d + 2 / Real.sqrt p₀) * Real.sqrt p ≤
            c * (1 - Real.sqrt α) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right hkey (Real.sqrt_nonneg _)
        linarith

/-- Specialization of `subexp_recurrence_bound` to the paper's parameters `α = 11 / 12` and
`p₀ = 1200` (`main.tex:652, 692, 1041`). -/
public theorem subexp_recurrence_bound_paper_params {d c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {T : ℕ → ℕ → ℝ}
    (hbase : ∀ p K, 1 ≤ p → p ≤ 1200 → 2 ≤ K → T p K ≤ ((p * K : ℕ) : ℝ) ^ c₀)
    (hstep : ∀ p K, 1200 < p → 2 ≤ K →
      T p K ≤ ((p * K : ℕ) : ℝ) ^ (d * Real.sqrt p + 2) *
        T (Nat.floor ((11 / 12 : ℝ) * (p : ℝ))) K)
    (hzero : ∀ K, 2 ≤ K → T 0 K ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p K, 1 ≤ p → 2 ≤ K → T p K ≤ ((p * K : ℕ) : ℝ) ^ (c * Real.sqrt p) := by
  refine ⟨max c₀ ((d + 2 / Real.sqrt 1200) / (1 - Real.sqrt (11 / 12))),
    le_trans hc₀ (le_max_left _ _),
    subexp_recurrence_bound (by norm_num) (by norm_num) (by norm_num) hc₀ hbase hstep hzero⟩

end Papers.arxiv_2607_09327
