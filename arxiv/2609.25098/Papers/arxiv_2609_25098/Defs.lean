module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Approximating Pi (and
   other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy",
   arXiv:2609.25098 (v1), https://arxiv.org/abs/2609.25098v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Certified Bounds, and Finite Optimality Certificates

Core definitions for Ibn Ezra radical approximations `(a / b) * √2` and RSJ Reddy radical
approximations `(a - b * C₁) / c`, together with certified 20-digit bounds on `√2` and `π / √2`
and finite integer-certificate reduction lemmas for optimality over bounded integer denominators.

## Main declarations

* `Papers.arxiv_2609_25098.ibnEzraApprox`: Ibn Ezra approximation `(a / b) * √2`.
* `Papers.arxiv_2609_25098.IsBestIbnEzraApprox`: best approximation among `1 ≤ a` and
  `1 ≤ b < B`.
* `Papers.arxiv_2609_25098.IsStrictBestIbnEzraApprox`: strict uniqueness up to equal rational
  coefficients `a' * b = a * b'` among `1 ≤ a` and `1 ≤ b < B`.
* `Papers.arxiv_2609_25098.reddyApprox`: Reddy-style approximation `(a - b * C₁) / c`.
* `Papers.arxiv_2609_25098.IsBestReddyApprox`: best Reddy approximation among `1 ≤ a` and
  `1 ≤ b, c ≤ K`.
* `Papers.arxiv_2609_25098.IsUniqueBestReddyApprox`: unique best Reddy approximation among
  `1 ≤ a` and `1 ≤ b, c ≤ K`.
* `Papers.arxiv_2609_25098.sqrt_two_gt_d21`, `Papers.arxiv_2609_25098.sqrt_two_lt_d21`:
  21-decimal-digit bounds on `√2`.
* `Papers.arxiv_2609_25098.pi_div_sqrt_two_gt_d19`,
  `Papers.arxiv_2609_25098.pi_div_sqrt_two_lt_d19`: 19-decimal-digit bounds on `π / √2`.
* `Papers.arxiv_2609_25098.isStrictBestIbnEzraApprox_of_cert`: finite certificate criterion for
  strict Ibn Ezra optimality.
* `Papers.arxiv_2609_25098.isUniqueBestReddyApprox_of_cert`: finite certificate criterion for
  unique Reddy optimality.

## Source correspondence

* `reddy.tex`, lines 82–94 (`ibnEzraApprox`,
  `IsBestIbnEzraApprox`).
* `reddy.tex`, lines 114–128 (`reddyApprox`,
  `IsBestReddyApprox`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25098

/-- Ibn Ezra's radical approximation format `(a / b) * √2` for natural numbers `a` and `b`. -/
noncomputable def ibnEzraApprox (a b : ℕ) : ℝ :=
  ((a : ℝ) / (b : ℝ)) * Real.sqrt 2

theorem ibnEzraApprox_def (a b : ℕ) :
    ibnEzraApprox a b = ((a : ℝ) / (b : ℝ)) * Real.sqrt 2 :=
  rfl

@[simp]
theorem ibnEzraApprox_apply (a b : ℕ) :
    ibnEzraApprox a b = ((a : ℝ) / (b : ℝ)) * Real.sqrt 2 :=
  rfl

/-- `ibnEzraApprox a b` is positive whenever `0 < a` and `0 < b`. -/
theorem ibnEzraApprox_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < ibnEzraApprox a b := by
  rw [ibnEzraApprox_def]
  positivity

/-- Two positive-denominator Ibn Ezra approximations agree iff `a₁ * b₂ = a₂ * b₁`. -/
theorem ibnEzraApprox_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ibnEzraApprox a₁ b₁ = ibnEzraApprox a₂ b₂ ↔ a₁ * b₂ = a₂ * b₁ := by
  rw [ibnEzraApprox_def, ibnEzraApprox_def]
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hb₁' : (b₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₁)
  have hb₂' : (b₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb₂)
  rw [mul_left_inj' hsqrt, div_eq_div_iff hb₁' hb₂']
  exact_mod_cast Iff.rfl

/-- Rescaling the Ibn Ezra approximation error by `√2`. -/
theorem abs_sub_ibnEzraApprox_eq_sqrt_two_mul (x : ℝ) (a b : ℕ) :
    |x - ibnEzraApprox a b| = Real.sqrt 2 * |x / Real.sqrt 2 - (a : ℝ) / (b : ℝ)| := by
  rw [ibnEzraApprox_def]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hrew : x - (a : ℝ) / (b : ℝ) * Real.sqrt 2 =
      Real.sqrt 2 * (x / Real.sqrt 2 - (a : ℝ) / (b : ℝ)) := by
    field_simp [hsqrt_ne]
  rw [hrew, abs_mul, abs_of_pos hsqrt_pos]

/-- `ibnEzraApprox a b` is a best approximation to `x` among positive integers `a', b'` with
`b' < B`. -/
def IsBestIbnEzraApprox (x : ℝ) (B a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
    ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B →
      |x - ibnEzraApprox a b| ≤ |x - ibnEzraApprox a' b'|

theorem isBestIbnEzraApprox_def (x : ℝ) (B a b : ℕ) :
    IsBestIbnEzraApprox x B a b =
      (1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
        ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B →
          |x - ibnEzraApprox a b| ≤ |x - ibnEzraApprox a' b'|) :=
  rfl

@[simp]
theorem isBestIbnEzraApprox_iff {x : ℝ} {B a b : ℕ} :
    IsBestIbnEzraApprox x B a b ↔
      1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
        ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B →
          |x - ibnEzraApprox a b| ≤ |x - ibnEzraApprox a' b'| :=
  Iff.rfl

/-- `ibnEzraApprox a b` is strictly closer to `x` than every distinct rational multiple
`(a' / b') * √2` with `1 ≤ a'` and `1 ≤ b' < B`. -/
def IsStrictBestIbnEzraApprox (x : ℝ) (B a b : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
    ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B → a' * b ≠ a * b' →
      |x - ibnEzraApprox a b| < |x - ibnEzraApprox a' b'|

theorem isStrictBestIbnEzraApprox_def (x : ℝ) (B a b : ℕ) :
    IsStrictBestIbnEzraApprox x B a b =
      (1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
        ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B → a' * b ≠ a * b' →
          |x - ibnEzraApprox a b| < |x - ibnEzraApprox a' b'|) :=
  rfl

@[simp]
theorem isStrictBestIbnEzraApprox_iff {x : ℝ} {B a b : ℕ} :
    IsStrictBestIbnEzraApprox x B a b ↔
      1 ≤ a ∧ 1 ≤ b ∧ b < B ∧
        ∀ a' b' : ℕ, 1 ≤ a' → 1 ≤ b' → b' < B → a' * b ≠ a * b' →
          |x - ibnEzraApprox a b| < |x - ibnEzraApprox a' b'| :=
  Iff.rfl

/-- Strict Ibn Ezra optimality implies weak Ibn Ezra optimality. -/
theorem IsStrictBestIbnEzraApprox.isBestIbnEzraApprox {x : ℝ} {B a b : ℕ}
    (h : IsStrictBestIbnEzraApprox x B a b) :
    IsBestIbnEzraApprox x B a b := by
  obtain ⟨ha, hb, hbB, hstrict⟩ := h
  refine ⟨ha, hb, hbB, fun a' b' ha' hb' hb'B ↦ ?_⟩
  by_cases heq : a' * b = a * b'
  · have hval : ibnEzraApprox a' b' = ibnEzraApprox a b :=
      (ibnEzraApprox_eq_iff (Nat.zero_lt_of_lt hb') (Nat.zero_lt_of_lt hb)).mpr heq
    rw [hval]
  · exact le_of_lt (hstrict a' b' ha' hb' hb'B heq)

/-- RSJ Reddy's radical approximation format `(a - b * C₁) / c` for natural numbers `a, b, c`. -/
noncomputable def reddyApprox (C1 : ℝ) (a b c : ℕ) : ℝ :=
  ((a : ℝ) - (b : ℝ) * C1) / (c : ℝ)

theorem reddyApprox_def (C1 : ℝ) (a b c : ℕ) :
    reddyApprox C1 a b c = ((a : ℝ) - (b : ℝ) * C1) / (c : ℝ) :=
  rfl

@[simp]
theorem reddyApprox_apply (C1 : ℝ) (a b c : ℕ) :
    reddyApprox C1 a b c = ((a : ℝ) - (b : ℝ) * C1) / (c : ℝ) :=
  rfl

/-- `reddyApprox C1 a b c` is a best approximation to `C` among positive integers `a', b', c'`
with `b', c' ≤ K`. -/
def IsBestReddyApprox (C C1 : ℝ) (K a b c : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
    ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
      |C - reddyApprox C1 a b c| ≤ |C - reddyApprox C1 a' b' c'|

theorem isBestReddyApprox_def (C C1 : ℝ) (K a b c : ℕ) :
    IsBestReddyApprox C C1 K a b c =
      (1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
        ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
          |C - reddyApprox C1 a b c| ≤ |C - reddyApprox C1 a' b' c'|) :=
  rfl

@[simp]
theorem isBestReddyApprox_iff {C C1 : ℝ} {K a b c : ℕ} :
    IsBestReddyApprox C C1 K a b c ↔
      1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
        ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
          |C - reddyApprox C1 a b c| ≤ |C - reddyApprox C1 a' b' c'| :=
  Iff.rfl

/-- `reddyApprox C1 a b c` is the unique best Reddy approximation to `C` among positive integers
`a', b', c'` with `b', c' ≤ K`. -/
def IsUniqueBestReddyApprox (C C1 : ℝ) (K a b c : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
    ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
      (a', b', c') ≠ (a, b, c) →
      |C - reddyApprox C1 a b c| < |C - reddyApprox C1 a' b' c'|

theorem isUniqueBestReddyApprox_def (C C1 : ℝ) (K a b c : ℕ) :
    IsUniqueBestReddyApprox C C1 K a b c =
      (1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
        ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
          (a', b', c') ≠ (a, b, c) →
          |C - reddyApprox C1 a b c| < |C - reddyApprox C1 a' b' c'|) :=
  rfl

@[simp]
theorem isUniqueBestReddyApprox_iff {C C1 : ℝ} {K a b c : ℕ} :
    IsUniqueBestReddyApprox C C1 K a b c ↔
      1 ≤ a ∧ 1 ≤ b ∧ b ≤ K ∧ 1 ≤ c ∧ c ≤ K ∧
        ∀ a' b' c' : ℕ, 1 ≤ a' → 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
          (a', b', c') ≠ (a, b, c) →
          |C - reddyApprox C1 a b c| < |C - reddyApprox C1 a' b' c'| :=
  Iff.rfl

/-- Unique Reddy optimality implies weak Reddy optimality. -/
theorem IsUniqueBestReddyApprox.isBestReddyApprox {C C1 : ℝ} {K a b c : ℕ}
    (h : IsUniqueBestReddyApprox C C1 K a b c) :
    IsBestReddyApprox C C1 K a b c := by
  obtain ⟨ha, hb, hbK, hc, hcK, huniq⟩ := h
  refine ⟨ha, hb, hbK, hc, hcK, fun a' b' c' ha' hb' hb'K hc' hc'K ↦ ?_⟩
  by_cases heq : (a', b', c') = (a, b, c)
  · cases heq
    exact le_rfl
  · exact le_of_lt (huniq a' b' c' ha' hb' hb'K hc' hc'K heq)

/-- Certified 21-decimal-digit lower bound on `√2`. -/
theorem sqrt_two_gt_d21 : (1414213562373095048801 : ℝ) / 10 ^ 21 < Real.sqrt 2 := by
  have hsq : ((1414213562373095048801 : ℝ) / 10 ^ 21) ^ 2 < (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Certified 21-decimal-digit upper bound on `√2`. -/
theorem sqrt_two_lt_d21 : Real.sqrt 2 < (1414213562373095048802 : ℝ) / 10 ^ 21 := by
  have hsq : (Real.sqrt 2) ^ 2 < ((1414213562373095048802 : ℝ) / 10 ^ 21) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- Certified 19-decimal-digit lower bound on `π / √2`. -/
theorem pi_div_sqrt_two_gt_d19 :
    (22214414690791831235 : ℝ) / 10 ^ 19 < Real.pi / Real.sqrt 2 := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hs := sqrt_two_lt_d21
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (22214414690791831235 : ℝ) / 10 ^ 19 * Real.sqrt 2 <
      (22214414690791831235 : ℝ) / 10 ^ 19 * ((1414213562373095048802 : ℝ) / 10 ^ 21) :=
    mul_lt_mul_of_pos_left hs (by norm_num)
  have hnum : (22214414690791831235 : ℝ) / 10 ^ 19 *
      ((1414213562373095048802 : ℝ) / 10 ^ 21) < (3.14159265358979323846 : ℝ) := by norm_num
  rw [lt_div_iff₀ hs_pos]
  linarith

/-- Certified 19-decimal-digit upper bound on `π / √2`. -/
theorem pi_div_sqrt_two_lt_d19 :
    Real.pi / Real.sqrt 2 < (22214414690791831236 : ℝ) / 10 ^ 19 := by
  have hpi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hs := sqrt_two_gt_d21
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : (22214414690791831236 : ℝ) / 10 ^ 19 * ((1414213562373095048801 : ℝ) / 10 ^ 21) <
      (22214414690791831236 : ℝ) / 10 ^ 19 * Real.sqrt 2 :=
    mul_lt_mul_of_pos_left hs (by norm_num)
  have hnum : (3.14159265358979323847 : ℝ) < (22214414690791831236 : ℝ) / 10 ^ 19 *
      ((1414213562373095048801 : ℝ) / 10 ^ 21) := by norm_num
  rw [div_lt_iff₀ hs_pos]
  linarith

/-- Boolean integer certificate checking that for a given denominator `b'`, every positive integer
`a'` with `a' * b₀ ≠ a₀ * b'` yields a larger error than `E_hi / D`. -/
def ibnEzraCertRow (P_lo P_hi S_lo S_hi E_hi a₀ b₀ b' : ℕ) : Bool :=
  if b' % b₀ == 0 then
    let a_eq := a₀ * (b' / b₀)
    decide (1 ≤ a_eq ∧ (a_eq - 1) * S_hi + b' * E_hi < b' * P_lo ∧
      b' * P_hi + b' * E_hi < (a_eq + 1) * S_lo)
  else
    let m := (b' * P_lo) / S_lo
    decide (m * S_hi + b' * E_hi < b' * P_lo ∧
      b' * P_hi + b' * E_hi < (m + 1) * S_lo)

/-- Soundness of `ibnEzraCertRow` for certifying strict Ibn Ezra optimality. -/
theorem isStrictBestIbnEzraApprox_of_cert {P_lo P_hi S_lo S_hi E_hi D B a₀ b₀ : ℕ}
    (hD : 0 < D) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hb₀B : b₀ < B)
    (hP_lo : (P_lo : ℝ) / (D : ℝ) < Real.pi) (hP_hi : Real.pi < (P_hi : ℝ) / (D : ℝ))
    (hS_lo : (S_lo : ℝ) / (D : ℝ) < Real.sqrt 2) (hS_hi : Real.sqrt 2 < (S_hi : ℝ) / (D : ℝ))
    (hE_hi : |Real.pi - ibnEzraApprox a₀ b₀| < (E_hi : ℝ) / (D : ℝ))
    (hcert : ∀ b' : ℕ, 1 ≤ b' → b' < B →
      ibnEzraCertRow P_lo P_hi S_lo S_hi E_hi a₀ b₀ b' = true) :
    IsStrictBestIbnEzraApprox Real.pi B a₀ b₀ := by
  refine ⟨ha₀, hb₀, hb₀B, fun a' b' ha' hb' hb'B hne ↦ ?_⟩
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb')
  have hrow := hcert b' hb' hb'B
  have hlo_pi : (b' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) < (b' : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_left hP_lo hb'_pos
  have hhi_pi : (b' : ℝ) * Real.pi < (b' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) :=
    mul_lt_mul_of_pos_left hP_hi hb'_pos
  have herr_b' : (b' : ℝ) * |Real.pi - ibnEzraApprox a₀ b₀| <
      (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) :=
    mul_lt_mul_of_pos_left hE_hi hb'_pos
  suffices hscaled : (b' : ℝ) * |Real.pi - ibnEzraApprox a₀ b₀| <
      |(b' : ℝ) * Real.pi - (a' : ℝ) * Real.sqrt 2| by
    rw [ibnEzraApprox_def] at hscaled ⊢
    have hmul : |(b' : ℝ) * Real.pi - (a' : ℝ) * Real.sqrt 2| =
        (b' : ℝ) * |Real.pi - (a' : ℝ) / (b' : ℝ) * Real.sqrt 2| := by
      have hrew : (b' : ℝ) * Real.pi - (a' : ℝ) * Real.sqrt 2 =
          (b' : ℝ) * (Real.pi - (a' : ℝ) / (b' : ℝ) * Real.sqrt 2) := by
        field_simp [ne_of_gt hb'_pos]
      rw [hrew, abs_mul, abs_of_pos hb'_pos]
    rw [hmul] at hscaled
    exact lt_of_mul_lt_mul_left hscaled (le_of_lt hb'_pos)
  unfold ibnEzraCertRow at hrow
  split at hrow
  · rename_i hdiv
    simp only [decide_eq_true_eq] at hrow
    obtain ⟨ha_eq_pos, h1, h2⟩ := hrow
    have hdvd : b₀ ∣ b' := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
    set a_eq := a₀ * (b' / b₀)
    have ha'_ne : a' ≠ a_eq := by
      intro h
      apply hne
      calc a' * b₀ = a_eq * b₀ := by rw [h]
        _ = a₀ * (b' / b₀ * b₀) := by dsimp [a_eq]; ring
        _ = a₀ * b' := by rw [Nat.div_mul_cancel hdvd]
    have h1' : ((a_eq - 1 : ℕ) : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
        (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < (b' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) := by
      have hcast : (((a_eq - 1) * S_hi + b' * E_hi : ℕ) : ℝ) < ((b' * P_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h1
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      linarith [show (((a_eq - 1 : ℕ) : ℝ) * (S_hi : ℝ) + (b' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
        ((a_eq - 1 : ℕ) : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
          (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) by ring,
        show (b' : ℝ) * (P_lo : ℝ) / (D : ℝ) =
          (b' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) by ring]
    have h2' : (b' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) +
        (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < ((a_eq + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
      have hcast : ((b' * P_hi + b' * E_hi : ℕ) : ℝ) < (((a_eq + 1) * S_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h2
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      linarith [show ((b' : ℝ) * (P_hi : ℝ) + (b' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
        (b' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) by ring,
        show ((a_eq : ℝ) + 1) * (S_lo : ℝ) / (D : ℝ) =
          ((a_eq + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) by push_cast; ring]
    rcases lt_or_gt_of_ne ha'_ne with hlt | hgt
    · have ha'_le' : (a' : ℝ) ≤ ((a_eq - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt)
      have ha'_mul : (a' : ℝ) * Real.sqrt 2 ≤ ((a_eq - 1 : ℕ) : ℝ) * ((S_hi : ℝ) / (D : ℝ)) := by
        calc (a' : ℝ) * Real.sqrt 2 ≤ ((a_eq - 1 : ℕ) : ℝ) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_right ha'_le' (Real.sqrt_nonneg 2)
          _ ≤ ((a_eq - 1 : ℕ) : ℝ) * ((S_hi : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hS_hi) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have ha'_ge' : ((a_eq + 1 : ℕ) : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      have hS_lo_nonneg : 0 ≤ (S_lo : ℝ) / (D : ℝ) := by positivity
      have ha'_mul : ((a_eq + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) ≤ (a' : ℝ) * Real.sqrt 2 := by
        calc ((a_eq + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ))
              ≤ (a' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right ha'_ge' hS_lo_nonneg
          _ ≤ (a' : ℝ) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left (le_of_lt hS_lo) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · simp only [decide_eq_true_eq] at hrow
    obtain ⟨h1, h2⟩ := hrow
    set m := (b' * P_lo) / S_lo
    have h1' : (m : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
        (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < (b' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) := by
      have hcast : ((m * S_hi + b' * E_hi : ℕ) : ℝ) < ((b' * P_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h1
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      linarith [show ((m : ℝ) * (S_hi : ℝ) + (b' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
        (m : ℝ) * ((S_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) by ring,
        show (b' : ℝ) * (P_lo : ℝ) / (D : ℝ) =
          (b' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) by ring]
    have h2' : (b' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) +
        (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < ((m + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
      have hcast : ((b' * P_hi + b' * E_hi : ℕ) : ℝ) < (((m + 1) * S_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h2
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      linarith [show ((b' : ℝ) * (P_hi : ℝ) + (b' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
        (b' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) by ring,
        show ((m : ℝ) + 1) * (S_lo : ℝ) / (D : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) by push_cast; ring]
    rcases le_or_gt a' m with hle | hgt
    · have ha'_le' : (a' : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      have ha'_mul : (a' : ℝ) * Real.sqrt 2 ≤ (m : ℝ) * ((S_hi : ℝ) / (D : ℝ)) := by
        calc (a' : ℝ) * Real.sqrt 2 ≤ (m : ℝ) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_right ha'_le' (Real.sqrt_nonneg 2)
          _ ≤ (m : ℝ) * ((S_hi : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hS_hi) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have ha'_ge' : ((m + 1 : ℕ) : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      have hS_lo_nonneg : 0 ≤ (S_lo : ℝ) / (D : ℝ) := by positivity
      have ha'_mul : ((m + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ)) ≤ (a' : ℝ) * Real.sqrt 2 := by
        calc ((m + 1 : ℕ) : ℝ) * ((S_lo : ℝ) / (D : ℝ))
              ≤ (a' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right ha'_ge' hS_lo_nonneg
          _ ≤ (a' : ℝ) * Real.sqrt 2 :=
              mul_le_mul_of_nonneg_left (le_of_lt hS_lo) (Nat.cast_nonneg _)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Boolean integer certificate checking that for a given pair `(b', c')`, every positive integer
`a'` with `(a', b', c') ≠ (a₀, b₀, c₀)` gives a larger Reddy error than `E_hi / D`. -/
def reddyCertRow (P_lo P_hi S_lo S_hi E_hi D a₀ b₀ c₀ b' c' : ℕ) : Bool :=
  if b' == b₀ && c' == c₀ then
    decide ((a₀ - 1) * D + c' * E_hi < c' * P_lo + b' * S_lo ∧
      c' * P_hi + b' * S_hi + c' * E_hi < (a₀ + 1) * D)
  else
    let m := (c' * P_lo + b' * S_lo) / D
    decide (m * D + c' * E_hi < c' * P_lo + b' * S_lo ∧
      c' * P_hi + b' * S_hi + c' * E_hi < (m + 1) * D)

/-- Soundness of `reddyCertRow` for certifying unique Reddy optimality. -/
theorem isUniqueBestReddyApprox_of_cert {P_lo P_hi S_lo S_hi E_hi D K a₀ b₀ c₀ : ℕ}
    (hD : 0 < D) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hb₀K : b₀ ≤ K) (hc₀ : 1 ≤ c₀) (hc₀K : c₀ ≤ K)
    (hP_lo : (P_lo : ℝ) / (D : ℝ) < Real.pi) (hP_hi : Real.pi < (P_hi : ℝ) / (D : ℝ))
    (hS_lo : (S_lo : ℝ) / (D : ℝ) < Real.sqrt 2) (hS_hi : Real.sqrt 2 < (S_hi : ℝ) / (D : ℝ))
    (hE_hi : |Real.pi - reddyApprox (Real.sqrt 2) a₀ b₀ c₀| < (E_hi : ℝ) / (D : ℝ))
    (hcert : ∀ b' c' : ℕ, 1 ≤ b' → b' ≤ K → 1 ≤ c' → c' ≤ K →
      reddyCertRow P_lo P_hi S_lo S_hi E_hi D a₀ b₀ c₀ b' c' = true) :
    IsUniqueBestReddyApprox Real.pi (Real.sqrt 2) K a₀ b₀ c₀ := by
  refine ⟨ha₀, hb₀, hb₀K, hc₀, hc₀K, fun a' b' c' ha' hb' hb'K hc' hc'K hne ↦ ?_⟩
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hd : (D : ℝ) ≠ 0 := ne_of_gt hD'
  have hb'_pos : (0 : ℝ) < (b' : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb')
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hc')
  have hrow := hcert b' c' hb' hb'K hc' hc'K
  have hlo_pi : (c' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) < (c' : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_left hP_lo hc'_pos
  have hhi_pi : (c' : ℝ) * Real.pi < (c' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) :=
    mul_lt_mul_of_pos_left hP_hi hc'_pos
  have hlo_s : (b' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) < (b' : ℝ) * Real.sqrt 2 :=
    mul_lt_mul_of_pos_left hS_lo hb'_pos
  have hhi_s : (b' : ℝ) * Real.sqrt 2 < (b' : ℝ) * ((S_hi : ℝ) / (D : ℝ)) :=
    mul_lt_mul_of_pos_left hS_hi hb'_pos
  have herr_c' : (c' : ℝ) * |Real.pi - reddyApprox (Real.sqrt 2) a₀ b₀ c₀| <
      (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) :=
    mul_lt_mul_of_pos_left hE_hi hc'_pos
  suffices hscaled : (c' : ℝ) * |Real.pi - reddyApprox (Real.sqrt 2) a₀ b₀ c₀| <
      |(c' : ℝ) * Real.pi + (b' : ℝ) * Real.sqrt 2 - (a' : ℝ)| by
    rw [reddyApprox_def] at hscaled ⊢
    have hrew : (c' : ℝ) * Real.pi + (b' : ℝ) * Real.sqrt 2 - (a' : ℝ) =
        (c' : ℝ) * (Real.pi - ((a' : ℝ) - (b' : ℝ) * Real.sqrt 2) / (c' : ℝ)) := by
      field_simp [ne_of_gt hc'_pos]
      ring
    rw [hrew, abs_mul, abs_of_pos hc'_pos] at hscaled
    exact lt_of_mul_lt_mul_left hscaled (le_of_lt hc'_pos)
  unfold reddyCertRow at hrow
  split at hrow
  · rename_i hbc
    simp only [Bool.and_eq_true, beq_iff_eq] at hbc
    simp only [decide_eq_true_eq] at hrow
    obtain ⟨h1, h2⟩ := hrow
    have ha'_ne : a' ≠ a₀ := fun h ↦ hne (by simp [h, hbc.1, hbc.2])
    have h1' : ((a₀ - 1 : ℕ) : ℝ) + (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) <
        (c' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
      have hcast : (((a₀ - 1) * D + c' * E_hi : ℕ) : ℝ) < ((c' * P_lo + b' * S_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h1
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      have hl : (((a₀ - 1 : ℕ) : ℝ) * (D : ℝ) + (c' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
          ((a₀ - 1 : ℕ) : ℝ) + (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) := by field_simp [hd]
      have hr : ((c' : ℝ) * (P_lo : ℝ) + (b' : ℝ) * (S_lo : ℝ)) / (D : ℝ) =
          (c' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
        field_simp [hd]
      linarith
    have h2' : (c' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
        (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < ((a₀ + 1 : ℕ) : ℝ) := by
      have hcast : ((c' * P_hi + b' * S_hi + c' * E_hi : ℕ) : ℝ) < (((a₀ + 1) * D : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h2
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      have hl : ((c' : ℝ) * (P_hi : ℝ) + (b' : ℝ) * (S_hi : ℝ) + (c' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
          (c' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
            (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) := by field_simp [hd]
      have hr : (((a₀ : ℝ) + 1) * (D : ℝ)) / (D : ℝ) = ((a₀ + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hd]
      linarith
    rcases lt_or_gt_of_ne ha'_ne with hlt | hgt
    · have ha'_le' : (a' : ℝ) ≤ ((a₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have ha'_ge' : ((a₀ + 1 : ℕ) : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · simp only [decide_eq_true_eq] at hrow
    obtain ⟨h1, h2⟩ := hrow
    set m := (c' * P_lo + b' * S_lo) / D
    have h1' : (m : ℝ) + (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) <
        (c' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
      have hcast : ((m * D + c' * E_hi : ℕ) : ℝ) < ((c' * P_lo + b' * S_lo : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h1
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      have hl : ((m : ℝ) * (D : ℝ) + (c' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
          (m : ℝ) + (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) := by field_simp [hd]
      have hr : ((c' : ℝ) * (P_lo : ℝ) + (b' : ℝ) * (S_lo : ℝ)) / (D : ℝ) =
          (c' : ℝ) * ((P_lo : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_lo : ℝ) / (D : ℝ)) := by
        field_simp [hd]
      linarith
    have h2' : (c' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
        (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) < ((m + 1 : ℕ) : ℝ) := by
      have hcast : ((c' * P_hi + b' * S_hi + c' * E_hi : ℕ) : ℝ) < (((m + 1) * D : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h2
      push_cast at hcast
      have hdiv' := div_lt_div_of_pos_right hcast hD'
      have hl : ((c' : ℝ) * (P_hi : ℝ) + (b' : ℝ) * (S_hi : ℝ) + (c' : ℝ) * (E_hi : ℝ)) / (D : ℝ) =
          (c' : ℝ) * ((P_hi : ℝ) / (D : ℝ)) + (b' : ℝ) * ((S_hi : ℝ) / (D : ℝ)) +
            (c' : ℝ) * ((E_hi : ℝ) / (D : ℝ)) := by field_simp [hd]
      have hr : (((m : ℝ) + 1) * (D : ℝ)) / (D : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hd]
      linarith
    rcases le_or_gt a' m with hle | hgt
    · have ha'_le' : (a' : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have ha'_ge' : ((m + 1 : ℕ) : ℝ) ≤ (a' : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end Papers.arxiv_2609_25098
