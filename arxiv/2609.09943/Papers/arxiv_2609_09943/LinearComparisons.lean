module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.QuantumFamilies

import Mathlib.FieldTheory.Finite.Basic

/-!
# Comparison with Linear-Transformation Constructions

This module formalizes Section 4.3 (Proposition 4.5 and Corollary 4.6) and families R21–R23 of
Appendix A of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of
finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms.

* **Li–Liu–Jiang families (Appendix A, R21–R23)**: parameter predicates `IsLLJFamily1Params` (R23),
  `IsLLJFamily2Params` (R22), `IsLLJFamily3Params` (R21), and their disjunction `IsLLJParams`, with
  equivalences to the `0 ≤ ℓ ≤ (q - 3) / 2 + r` parametrizations of Appendix A.
* **Exact attainable minimum distance (Proposition 4.5)**: for `(q^2 - 1) / 2 < n < q^2`, Family 3
  cannot attain length `n`, and `lljCandDist1`, `lljCandDist2` characterize the largest minimum
  distance `≥ 2` attainable at length `n` from R21–R23.
* **Band comparison and gain (Corollary 4.6)**: closed-form piecewise formulas `lljMaxDist` and
  `llj_comparison_gain` for `d_{\mathrm{LLJ}}` and `d_* - d_{\mathrm{LLJ}}` at `n = q^2 - S q + θ`,
  plus the unified `IsAdmissibleTable1Params.llj_comparison` corollary.

## Main declarations

* `Papers.arxiv_2609_09943.IsLLJFamily1Params`, `Papers.arxiv_2609_09943.IsLLJFamily2Params`,
  `Papers.arxiv_2609_09943.IsLLJFamily3Params`, `Papers.arxiv_2609_09943.IsLLJParams`,
  `Papers.arxiv_2609_09943.isLLJFamily1Params_iff_r23`,
  `Papers.arxiv_2609_09943.isLLJFamily2Params_iff_r22`,
  `Papers.arxiv_2609_09943.isLLJFamily3Params_iff_r21`,
  `Papers.arxiv_2609_09943.not_isLLJFamily3Params_of_gt_half`: families R21–R23.
* `Papers.arxiv_2609_09943.lljR1`, `Papers.arxiv_2609_09943.lljR2`,
  `Papers.arxiv_2609_09943.lljL1`, `Papers.arxiv_2609_09943.lljL2`,
  `Papers.arxiv_2609_09943.lljCandDist1`, `Papers.arxiv_2609_09943.lljCandDist2`,
  `Papers.arxiv_2609_09943.lljR1_eq_ceil`, `Papers.arxiv_2609_09943.lljR2_eq_ceil`,
  `Papers.arxiv_2609_09943.llj_family1_max_dist`,
  `Papers.arxiv_2609_09943.llj_family2_max_dist`,
  `Papers.arxiv_2609_09943.llj_max_dist_iff`: Proposition 4.5.
* `Papers.arxiv_2609_09943.betaParity`, `Papers.arxiv_2609_09943.lljMaxDist`,
  `Papers.arxiv_2609_09943.nat_add_one_div_two_eq_ceil`,
  `Papers.arxiv_2609_09943.nat_div_two_eq_floor`, `Papers.arxiv_2609_09943.lljMaxDist_eq_ceil`,
  `Papers.arxiv_2609_09943.llj_comparison_band`, `Papers.arxiv_2609_09943.llj_comparison_gain`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.llj_comparison`: Corollary 4.6.

## Source correspondence

* `hu-ji-2026.tex`, Section 4.3 (lines 856–935) and Appendix A
  families R21–R23 (lines 1281–1283): Proposition 4.5 (`\label{prop:llj}`, lines 860–884) ↔
  `llj_family1_max_dist`, `llj_family2_max_dist`, `llj_max_dist_iff`; Corollary 4.6
  (`\label{cor:llj-comparison}`, lines 888–935) ↔ `llj_comparison_band`, `llj_comparison_gain`,
  `IsAdmissibleTable1Params.llj_comparison`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09943

/-! ### 1. Li–Liu–Jiang Linear-Transformation Families R21–R23 -/

/-- Parameter predicate for quantum MDS codes of length `n` and minimum distance `d ≥ 2` from the
first Li–Liu–Jiang linear-transformation construction (original length `2qr`, original distance
`(q + 1) / 2 + r`). -/
def IsLLJFamily1Params (q n d : ℕ) : Prop :=
  ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧ 2 * q * r = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ
/-- Defining equation for `IsLLJFamily1Params`. -/
theorem isLLJFamily1Params_def (q n d : ℕ) :
    IsLLJFamily1Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧ 2 * q * r = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ :=
  Iff.rfl

/-- Parameter predicate for quantum MDS codes of length `n` and minimum distance `d ≥ 2` from the
second Li–Liu–Jiang linear-transformation construction (original length `(2r - 1)q + 1`, original
distance `(q + 1) / 2 + r`). -/
def IsLLJFamily2Params (q n d : ℕ) : Prop :=
  ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧ (2 * r - 1) * q + 1 = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ
/-- Defining equation for `IsLLJFamily2Params`. -/
theorem isLLJFamily2Params_def (q n d : ℕ) :
    IsLLJFamily2Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧
        (2 * r - 1) * q + 1 = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ := Iff.rfl

/-- Parameter predicate for quantum MDS codes of length `n` and minimum distance `d ≥ 2` from the
third Li–Liu–Jiang linear-transformation construction (original length `(q + 1)r`, original
distance `(q + 1) / 2 + r`). -/
def IsLLJFamily3Params (q n d : ℕ) : Prop :=
  ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧ (q + 1) * r = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ
/-- Defining equation for `IsLLJFamily3Params`. -/
theorem isLLJFamily3Params_def (q n d : ℕ) :
    IsLLJFamily3Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ 2 ≤ d ∧ (q + 1) * r = n + ℓ ∧ (q + 1) / 2 + r = d + ℓ :=
  Iff.rfl

/-- Combined parameter predicate for codes of length `n` and distance `d ≥ 2` obtained (directly or
via propagation) from any of the three Li–Liu–Jiang linear-transformation constructions. -/
def IsLLJParams (q n d : ℕ) : Prop :=
  IsLLJFamily1Params q n d ∨ IsLLJFamily2Params q n d ∨ IsLLJFamily3Params q n d
/-- Defining disjunction for `IsLLJParams`. -/
@[simp] theorem isLLJParams_def (q n d : ℕ) :
    IsLLJParams q n d ↔
      IsLLJFamily1Params q n d ∨ IsLLJFamily2Params q n d ∨ IsLLJFamily3Params q n d := Iff.rfl

/-- Equivalence between `IsLLJFamily1Params` and the explicit shortening parameterization
(`0 ≤ ℓ ≤ (q - 3) / 2 + r`, `n = 2qr - ℓ`, `d = (q + 1) / 2 + r - ℓ`) for odd `q ≥ 3`. -/
theorem isLLJFamily1Params_iff_r23 {q n d : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    IsLLJFamily1Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ ℓ ≤ (q - 3) / 2 + r ∧
        n = 2 * q * r - ℓ ∧ d = (q + 1) / 2 + r - ℓ := by
  obtain ⟨k, rfl⟩ := hq
  refine exists_congr fun r ↦ exists_congr fun ℓ ↦ ⟨?_, ?_⟩
  · rintro ⟨hr1, hr2, hd2, hn, hd⟩; exact ⟨hr1, hr2, by omega, by omega, by omega⟩
  · rintro ⟨hr1, hr2, hℓ, rfl, rfl⟩
    have hLr := Nat.le_mul_of_pos_right (2 * (2 * k + 1)) (by omega : 0 < r)
    exact ⟨hr1, hr2, by omega, by omega, by omega⟩

/-- Equivalence between `IsLLJFamily2Params` and the explicit shortening parameterization
(`0 ≤ ℓ ≤ (q - 3) / 2 + r`, `n = (2r - 1)q + 1 - ℓ`, `d = (q + 1) / 2 + r - ℓ`) for odd `q ≥ 3`.
-/
theorem isLLJFamily2Params_iff_r22 {q n d : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    IsLLJFamily2Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ ℓ ≤ (q - 3) / 2 + r ∧
        n = (2 * r - 1) * q + 1 - ℓ ∧ d = (q + 1) / 2 + r - ℓ := by
  obtain ⟨k, rfl⟩ := hq
  refine exists_congr fun r ↦ exists_congr fun ℓ ↦ ⟨?_, ?_⟩
  · rintro ⟨hr1, hr2, hd2, hn, hd⟩; exact ⟨hr1, hr2, by omega, by omega, by omega⟩
  · rintro ⟨hr1, hr2, hℓ, rfl, rfl⟩
    have hLr := Nat.le_mul_of_pos_left (2 * k + 1) (by omega : 0 < 2 * r - 1)
    exact ⟨hr1, hr2, by omega, by omega, by omega⟩

/-- Equivalence between `IsLLJFamily3Params` and the explicit shortening parameterization
(`0 ≤ ℓ ≤ (q - 3) / 2 + r`, `n = (q + 1)r - ℓ`, `d = (q + 1) / 2 + r - ℓ`) for odd `q ≥ 3`. -/
theorem isLLJFamily3Params_iff_r21 {q n d : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    IsLLJFamily3Params q n d ↔
      ∃ r ℓ : ℕ, 1 ≤ r ∧ r ≤ (q - 1) / 2 ∧ ℓ ≤ (q - 3) / 2 + r ∧
        n = (q + 1) * r - ℓ ∧ d = (q + 1) / 2 + r - ℓ := by
  obtain ⟨k, rfl⟩ := hq
  refine exists_congr fun r ↦ exists_congr fun ℓ ↦ ⟨?_, ?_⟩
  · rintro ⟨hr1, hr2, hd2, hn, hd⟩; exact ⟨hr1, hr2, by omega, by omega, by omega⟩
  · rintro ⟨hr1, hr2, hℓ, rfl, rfl⟩
    have hLr := Nat.le_mul_of_pos_right (2 * k + 1 + 1) (by omega : 0 < r)
    exact ⟨hr1, hr2, by omega, by omega, by omega⟩

/-- For target lengths `n > (q ^ 2 - 1) / 2`, neither the third Li–Liu–Jiang linear-transformation
construction nor any code derived from it via propagation can produce a code of length `n`. -/
theorem not_isLLJFamily3Params_of_gt_half {q n d : ℕ} (hn : (q ^ 2 - 1) / 2 < n) :
    ¬ IsLLJFamily3Params q n d := by
  rintro ⟨r, ℓ, hr1, hr2, -, hn_eq, -⟩
  have hmul : 2 * ((q + 1) * r) ≤ q ^ 2 - 1 := by
    calc 2 * ((q + 1) * r) = (q + 1) * (2 * r) := by ring
      _ ≤ (q + 1) * (q - 1) := Nat.mul_le_mul_left (q + 1) (by omega)
      _ = q ^ 2 - 1 := by rw [← Nat.sq_sub_sq, one_pow]
  omega

/-! ### 2. Exact Attainable Distance from Linear Transformations (Proposition 4.5) -/

/-- Candidate index `r₁ = ⌈n / (2q)⌉` for the first Li–Liu–Jiang family at target length `n`. -/
def lljR1 (q n : ℕ) : ℕ := (n + 2 * q - 1) / (2 * q)
/-- Defining equation for `lljR1`. -/
theorem lljR1_def (q n : ℕ) : lljR1 q n = (n + 2 * q - 1) / (2 * q) := (rfl)

/-- Ceiling formula `(lljR1 q n : ℤ) = ⌈(n : ℝ) / (2 * (q : ℝ))⌉` for `1 ≤ q`. -/
theorem lljR1_eq_ceil {q n : ℕ} (hq : 1 ≤ q) :
    (lljR1 q n : ℤ) = ⌈(n : ℝ) / (2 * (q : ℝ))⌉ := by
  have hdiv := Nat.div_add_mod (n + 2 * q - 1) (2 * q)
  have hmod := Nat.mod_lt (n + 2 * q - 1) (by omega : 0 < 2 * q)
  rw [← lljR1_def] at hdiv
  have h1r : ((2 * q * lljR1 q n : ℕ) : ℝ) < ((n + 2 * q : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have h2r : (n : ℝ) ≤ ((2 * q * lljR1 q n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  push_cast at h1r h2r
  rw [eq_comm, Int.ceil_eq_iff, Int.cast_natCast]
  exact ⟨(lt_div_iff₀' h2q).mpr (by linarith), (div_le_iff₀' h2q).mpr (by linarith)⟩

/-- Candidate index `r₂ = ⌈(n + q - 1) / (2q)⌉` for the second Li–Liu–Jiang family. -/
def lljR2 (q n : ℕ) : ℕ := (n + 3 * q - 2) / (2 * q)
/-- Defining equation for `lljR2`. -/
theorem lljR2_def (q n : ℕ) : lljR2 q n = (n + 3 * q - 2) / (2 * q) := (rfl)

/-- Ceiling formula `(lljR2 q n : ℤ) = ⌈((n : ℝ) + (q : ℝ) - 1) / (2 * (q : ℝ))⌉`. -/
theorem lljR2_eq_ceil {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (lljR2 q n : ℤ) = ⌈((n : ℝ) + (q : ℝ) - 1) / (2 * (q : ℝ))⌉ := by
  have heq : lljR2 q n = lljR1 q (n + q - 1) := by rw [lljR2_def, lljR1_def]; congr 1; omega
  rw [heq, lljR1_eq_ceil hq, Nat.cast_sub (by omega : 1 ≤ n + q), Nat.cast_add, Nat.cast_one]

/-- Candidate original length `L₁ = 2 q r₁` for the first Li–Liu–Jiang family. -/
def lljL1 (q n : ℕ) : ℕ := 2 * q * lljR1 q n
/-- Defining equation for `lljL1`. -/
theorem lljL1_def (q n : ℕ) : lljL1 q n = 2 * q * lljR1 q n := (rfl)

/-- Candidate original length `L₂ = (2 r₂ - 1) q + 1` for the second Li–Liu–Jiang family. -/
def lljL2 (q n : ℕ) : ℕ := (2 * lljR2 q n - 1) * q + 1
/-- Defining equation for `lljL2`. -/
theorem lljL2_def (q n : ℕ) : lljL2 q n = (2 * lljR2 q n - 1) * q + 1 := (rfl)

/-- Candidate minimum distance `d₁ = (q + 1) / 2 + r₁ - (L₁ - n)` for the first Li–Liu–Jiang
construction at length `n`. -/
def lljCandDist1 (q n : ℕ) : ℤ :=
  ((q + 1) / 2 : ℕ) + (lljR1 q n : ℤ) - ((lljL1 q n : ℤ) - (n : ℤ))
/-- Defining equation for `lljCandDist1`. -/
theorem lljCandDist1_def (q n : ℕ) :
    lljCandDist1 q n = ((q + 1) / 2 : ℕ) + (lljR1 q n : ℤ) - ((lljL1 q n : ℤ) - (n : ℤ)) := (rfl)

/-- Candidate minimum distance `d₂ = (q + 1) / 2 + r₂ - (L₂ - n)` for the second Li–Liu–Jiang
construction at length `n`. -/
def lljCandDist2 (q n : ℕ) : ℤ :=
  ((q + 1) / 2 : ℕ) + (lljR2 q n : ℤ) - ((lljL2 q n : ℤ) - (n : ℤ))
/-- Defining equation for `lljCandDist2`. -/
theorem lljCandDist2_def (q n : ℕ) :
    lljCandDist2 q n = ((q + 1) / 2 : ℕ) + (lljR2 q n : ℤ) - ((lljL2 q n : ℤ) - (n : ℤ)) := (rfl)

private lemma two_mul_sub_one_mul_add_one {r q : ℕ} (hr : 1 ≤ r) :
    (2 * r - 1) * q + 1 + q = 2 * q * r + 1 := by
  have h1 : (2 * r - 1) * q + 1 * q = 2 * r * q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  linarith

private lemma lljR1_spec {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ lljR1 q n ∧ n ≤ lljL1 q n ∧ lljL1 q n < n + 2 * q := by
  have hdiv := Nat.div_add_mod (n + 2 * q - 1) (2 * q)
  have hmod := Nat.mod_lt (n + 2 * q - 1) (by omega : 0 < 2 * q)
  rw [← lljR1_def, ← lljL1_def] at hdiv
  have hr1 : 1 ≤ lljR1 q n := by
    by_contra! h0; rw [lljL1_def, show lljR1 q n = 0 by omega, Nat.mul_zero] at hdiv; omega
  exact ⟨hr1, by omega, by omega⟩

private lemma lljR1_le_of_le {q n r : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hr : n ≤ 2 * q * r) :
    lljR1 q n ≤ r := by
  have ⟨_, _, hlt⟩ := lljR1_spec hq hn; rw [lljL1_def] at hlt
  have hlt_r := (Nat.mul_lt_mul_left (by omega : 0 < 2 * q)).mp
    (by linarith : 2 * q * lljR1 q n < 2 * q * (r + 1))
  omega

private lemma lljR1_eq_of_bounds {q n r : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n)
    (h1 : n ≤ 2 * q * r) (h2 : 2 * q * r < n + 2 * q) : lljR1 q n = r := by
  have hle := lljR1_le_of_le hq hn h1
  have ⟨_, hge, _⟩ := lljR1_spec hq hn; rw [lljL1_def] at hge
  have hlt_r := (Nat.mul_lt_mul_left (by omega : 0 < 2 * q)).mp
    (by linarith : 2 * q * r < 2 * q * (lljR1 q n + 1))
  omega

private lemma lljR2_spec {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    1 ≤ lljR2 q n ∧ n ≤ lljL2 q n ∧ lljL2 q n < n + 2 * q := by
  have hdiv := Nat.div_add_mod (n + 3 * q - 2) (2 * q)
  have hmod := Nat.mod_lt (n + 3 * q - 2) (by omega : 0 < 2 * q)
  rw [← lljR2_def] at hdiv
  have hr2 : 1 ≤ lljR2 q n := by
    by_contra! h0; rw [show lljR2 q n = 0 by omega, Nat.mul_zero] at hdiv; omega
  have hL2 : lljL2 q n + q = 2 * q * lljR2 q n + 1 := by
    rw [lljL2_def]; exact two_mul_sub_one_mul_add_one hr2
  exact ⟨hr2, by omega, by omega⟩

private lemma lljR2_le_of_le {q n r : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hr1 : 1 ≤ r)
    (hr : n ≤ (2 * r - 1) * q + 1) : lljR2 q n ≤ r := by
  have ⟨hr2, _, hlt⟩ := lljR2_spec hq hn
  have hL2 := lljL2_def q n ▸ two_mul_sub_one_mul_add_one (q := q) hr2
  have hLr := two_mul_sub_one_mul_add_one (q := q) hr1
  have hlt_r := (Nat.mul_lt_mul_left (by omega : 0 < 2 * q)).mp
    (by linarith : 2 * q * lljR2 q n < 2 * q * (r + 1))
  omega

private lemma lljR2_eq_of_bounds {q n r : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hr1 : 1 ≤ r)
    (h1 : n ≤ (2 * r - 1) * q + 1) (h2 : (2 * r - 1) * q + 1 < n + 2 * q) : lljR2 q n = r := by
  have hle := lljR2_le_of_le hq hn hr1 h1
  have ⟨hr2, hge, _⟩ := lljR2_spec hq hn
  have hL2 := lljL2_def q n ▸ two_mul_sub_one_mul_add_one (q := q) hr2
  have hLr := two_mul_sub_one_mul_add_one (q := q) hr1
  have hlt_r := (Nat.mul_lt_mul_left (by omega : 0 < 2 * q)).mp
    (by linarith : 2 * q * r < 2 * q * (lljR2 q n + 1))
  omega

/-- Maximum minimum distance characterization for the first Li–Liu–Jiang construction (`2qr`
original length) at target length `n`. -/
theorem llj_family1_max_dist {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∀ d : ℕ, IsLLJFamily1Params q n d →
      1 ≤ lljR1 q n ∧ lljR1 q n ≤ (q - 1) / 2 ∧ (d : ℤ) ≤ lljCandDist1 q n) ∧
    (lljR1 q n ≤ (q - 1) / 2 → 2 ≤ lljCandDist1 q n →
      ∃ d : ℕ, IsLLJFamily1Params q n d ∧ (d : ℤ) = lljCandDist1 q n) := by
  have ⟨hr1_pos, hn_le_L1, _⟩ := lljR1_spec hq hn
  refine ⟨?_, fun hr1_ub hd1_ge ↦ ?_⟩
  · rintro d ⟨r, ℓ, hr1, hr2, hd2, hn_eq, hd_eq⟩
    have hr1_le := lljR1_le_of_le (r := r) hq hn (by omega)
    have hL1_le : lljL1 q n ≤ 2 * q * r := lljL1_def q n ▸ Nat.mul_le_mul_left (2 * q) hr1_le
    have hdiff : r - lljR1 q n ≤ 2 * q * r - lljL1 q n := by
      rw [lljL1_def, ← Nat.mul_sub]; exact Nat.le_mul_of_pos_left (r - lljR1 q n) (by omega)
    exact ⟨hr1_pos, hr1_le.trans hr2, by rw [lljCandDist1_def]; omega⟩
  · have hd_cast : ((lljCandDist1 q n).toNat : ℤ) = lljCandDist1 q n :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(lljCandDist1 q n).toNat, ⟨lljR1 q n, lljL1 q n - n, hr1_pos, hr1_ub, by omega,
      by rw [← lljL1_def]; omega, ?_⟩, hd_cast⟩
    exact Nat.cast_injective (R := ℤ)
      (by rw [Nat.cast_add, Nat.cast_add, hd_cast, lljCandDist1_def, Nat.cast_sub hn_le_L1]; ring)

/-- Maximum minimum distance characterization for the second Li–Liu–Jiang construction
(`(2r - 1)q + 1` original length) at target length `n`. -/
theorem llj_family2_max_dist {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∀ d : ℕ, IsLLJFamily2Params q n d →
      1 ≤ lljR2 q n ∧ lljR2 q n ≤ (q - 1) / 2 ∧ (d : ℤ) ≤ lljCandDist2 q n) ∧
    (lljR2 q n ≤ (q - 1) / 2 → 2 ≤ lljCandDist2 q n →
      ∃ d : ℕ, IsLLJFamily2Params q n d ∧ (d : ℤ) = lljCandDist2 q n) := by
  have ⟨hr2_pos, hn_le_L2, _⟩ := lljR2_spec hq hn
  refine ⟨?_, fun hr2_ub hd2_ge ↦ ?_⟩
  · rintro d ⟨r, ℓ, hr1, hr2, hd2, hn_eq, hd_eq⟩
    have hr2_le := lljR2_le_of_le (r := r) hq hn hr1 (by omega)
    have hL2 := lljL2_def q n ▸ two_mul_sub_one_mul_add_one (q := q) hr2_pos
    have hLr := two_mul_sub_one_mul_add_one (q := q) hr1
    have h2q_le := Nat.mul_le_mul_left (2 * q) hr2_le
    have hdiff : r - lljR2 q n ≤ 2 * q * r - 2 * q * lljR2 q n := by
      rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_left (r - lljR2 q n) (by omega)
    exact ⟨hr2_pos, hr2_le.trans hr2, by rw [lljCandDist2_def]; omega⟩
  · have hd_cast : ((lljCandDist2 q n).toNat : ℤ) = lljCandDist2 q n :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(lljCandDist2 q n).toNat, ⟨lljR2 q n, lljL2 q n - n, hr2_pos, hr2_ub, by omega,
      by rw [← lljL2_def]; omega, ?_⟩, hd_cast⟩
    exact Nat.cast_injective (R := ℤ)
      (by rw [Nat.cast_add, Nat.cast_add, hd_cast, lljCandDist2_def, Nat.cast_sub hn_le_L2]; ring)

/-- Combined characterization of minimum distances attainable at length `(q ^ 2 - 1) / 2 < n`
from the Li–Liu–Jiang linear-transformation constructions: the third construction never attains
length `n`, every linear-transformation code at length `n` satisfies an admissible candidate bound
`lljCandDist1 q n` or `lljCandDist2 q n`, each admissible candidate `≥ 2` is attained, and if
neither is admissible with `d_j ≥ 2` then no such code of length `n` with `d ≥ 2` exists. -/
theorem llj_max_dist_iff {q n : ℕ} (hq : 1 ≤ q) (hn_low : (q ^ 2 - 1) / 2 < n) :
    (∀ d : ℕ, IsLLJParams q n d →
      (lljR1 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist1 q n ∧ (d : ℤ) ≤ lljCandDist1 q n) ∨
      (lljR2 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist2 q n ∧ (d : ℤ) ≤ lljCandDist2 q n)) ∧
    ((lljR1 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist1 q n) →
      ∃ d : ℕ, IsLLJFamily1Params q n d ∧ (d : ℤ) = lljCandDist1 q n) ∧
    ((lljR2 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist2 q n) →
      ∃ d : ℕ, IsLLJFamily2Params q n d ∧ (d : ℤ) = lljCandDist2 q n) ∧
    ((¬ (lljR1 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist1 q n) ∧
      ¬ (lljR2 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist2 q n)) →
      ∀ d : ℕ, ¬ IsLLJParams q n d) := by
  have h1 := llj_family1_max_dist (q := q) (n := n) hq (by omega)
  have h2 := llj_family2_max_dist (q := q) (n := n) hq (by omega)
  have hub : ∀ d : ℕ, IsLLJParams q n d →
      (lljR1 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist1 q n ∧ (d : ℤ) ≤ lljCandDist1 q n) ∨
      (lljR2 q n ≤ (q - 1) / 2 ∧ 2 ≤ lljCandDist2 q n ∧ (d : ℤ) ≤ lljCandDist2 q n) := by
    rintro d (hf1 | hf2 | hf3)
    · obtain ⟨_, hr, hd⟩ := h1.1 d hf1; obtain ⟨_, _, _, _, hd2, _, _⟩ := hf1
      exact Or.inl ⟨hr, by omega, hd⟩
    · obtain ⟨_, hr, hd⟩ := h2.1 d hf2; obtain ⟨_, _, _, _, hd2, _, _⟩ := hf2
      exact Or.inr ⟨hr, by omega, hd⟩
    · exact False.elim (not_isLLJFamily3Params_of_gt_half hn_low hf3)
  exact ⟨hub, fun ⟨hr, hd⟩ ↦ h1.2 hr hd, fun ⟨hr, hd⟩ ↦ h2.2 hr hd,
    fun ⟨hn1_a, hn2_a⟩ d hd ↦ (hub d hd).elim (fun ⟨r1, d1, _⟩ ↦ hn1_a ⟨r1, d1⟩)
      (fun ⟨r2, d2, _⟩ ↦ hn2_a ⟨r2, d2⟩)⟩

/-! ### 3. Closed-Form Comparison Band and Gain (Corollary 4.6) -/

/-- The parity indicator `β_S` (`0` if `S` is odd, `1` if `S` is even). -/
def betaParity (S : ℕ) : ℤ := if S % 2 = 1 then 0 else 1
/-- Defining equation for `betaParity`. -/
theorem betaParity_def (S : ℕ) : betaParity S = if S % 2 = 1 then 0 else 1 := (rfl)

/-- Closed-form expression `d_{\mathrm{LLJ}}` for the largest candidate minimum distance at length
`n = q^2 - S q + θ` from the Li–Liu–Jiang linear-transformation constructions. -/
def lljMaxDist (q S : ℕ) (θ : ℤ) : ℤ :=
  if θ ≤ betaParity S then (q : ℤ) + 1 - ((S + 1) / 2 : ℕ) - betaParity S + θ
  else θ + 1 - ((S + 1) / 2 : ℕ)
/-- Defining equation for `lljMaxDist`. -/
theorem lljMaxDist_def (q S : ℕ) (θ : ℤ) :
    lljMaxDist q S θ =
      if θ ≤ betaParity S then (q : ℤ) + 1 - ((S + 1) / 2 : ℕ) - betaParity S + θ
      else θ + 1 - ((S + 1) / 2 : ℕ) := (rfl)

/-- Ceiling identity `(((S + 1) / 2 : ℕ) : ℤ) = ⌈(S : ℝ) / 2⌉`. -/
theorem nat_add_one_div_two_eq_ceil (S : ℕ) : (((S + 1) / 2 : ℕ) : ℤ) = ⌈(S : ℝ) / 2⌉ := by
  have h := lljR1_eq_ceil (q := 1) (n := S) le_rfl
  rwa [show lljR1 1 S = (S + 1) / 2 by rw [lljR1_def]; omega, Nat.cast_one, mul_one] at h

/-- Floor identity `((S / 2 : ℕ) : ℤ) = ⌊(S : ℝ) / 2⌋`. -/
theorem nat_div_two_eq_floor (S : ℕ) : ((S / 2 : ℕ) : ℤ) = ⌊(S : ℝ) / 2⌋ := by
  rw [eq_comm, Int.floor_eq_iff, Int.cast_natCast]
  have h1 : ((2 * (S / 2) : ℕ) : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr (by omega)
  have h2 : (S : ℝ) < ((2 * (S / 2 + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  push_cast at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Ceiling formulation of `lljMaxDist` in terms of `⌈(S : ℝ) / 2⌉`. -/
theorem lljMaxDist_eq_ceil (q S : ℕ) (θ : ℤ) :
    lljMaxDist q S θ =
      if θ ≤ betaParity S then (q : ℤ) + 1 - ⌈(S : ℝ) / 2⌉ - betaParity S + θ
      else θ + 1 - ⌈(S : ℝ) / 2⌉ := by
  rw [lljMaxDist_def, nat_add_one_div_two_eq_ceil]

/-- **Linear-transformation band formula**: at length `n = q^2 - S q + θ > (q^2 - 1) / 2`
(`q` odd, `2 ≤ S ≤ q - 2`, `-q + 2 ≤ θ ≤ q`), `lljMaxDist q S θ` equals
`max (lljCandDist1 q n) (lljCandDist2 q n)`, upper-bounds every code of length `n` from the three
Li–Liu–Jiang constructions, and is attained when `2 ≤ lljMaxDist q S θ` (while no code with
`d ≥ 2` exists when `lljMaxDist q S θ < 2`). -/
theorem llj_comparison_band {q S n : ℕ} {θ : ℤ}
    (hq : Odd q) (hS1 : 2 ≤ S) (hS2 : S ≤ q - 2)
    (hθ1 : -(q : ℤ) + 2 ≤ θ) (hθ2 : θ ≤ (q : ℤ))
    (hn : (n : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ)
    (hn_half : (q ^ 2 - 1) / 2 < n) :
    max (lljCandDist1 q n) (lljCandDist2 q n) = lljMaxDist q S θ ∧
    (∀ d : ℕ, IsLLJParams q n d → (d : ℤ) ≤ lljMaxDist q S θ) ∧
    (2 ≤ lljMaxDist q S θ →
      ∃ d : ℕ, (IsLLJFamily1Params q n d ∨ IsLLJFamily2Params q n d) ∧
        (d : ℤ) = lljMaxDist q S θ) ∧
    (lljMaxDist q S θ < 2 → ∀ d : ℕ, ¬ IsLLJParams q n d) := by
  obtain ⟨k, hqk⟩ := hq
  have hq1 : 1 ≤ q := by omega
  have hn1 : 1 ≤ n := by omega
  have hcases : max (lljCandDist1 q n) (lljCandDist2 q n) = lljMaxDist q S θ ∧
      ((lljR1 q n ≤ (q - 1) / 2 ∧ lljCandDist1 q n = lljMaxDist q S θ) ∨
       (lljR2 q n ≤ (q - 1) / 2 ∧ lljCandDist2 q n = lljMaxDist q S θ)) := by
    by_cases hS_odd : S % 2 = 1
    · have hβ : betaParity S = 0 := by simp [betaParity, hS_odd]
      let r₀ : ℕ := (q - S) / 2
      have h2qr₀ : (2 * q * r₀ : ℕ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) := by
        have h1 : (2 * (r₀ : ℤ)) = (q : ℤ) - (S : ℤ) := by omega
        calc ((2 * q * r₀ : ℕ) : ℤ) = (q : ℤ) * (2 * (r₀ : ℤ)) := by push_cast; ring
          _ = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) := by rw [h1]; ring
      have hL2_r₀1 : (((2 * (r₀ + 1) - 1) * q + 1 : ℕ) : ℤ) = (2 * q * r₀ : ℕ) + (q : ℤ) + 1 := by
        have hadd := two_mul_sub_one_mul_add_one (q := q) (by omega : 1 ≤ r₀ + 1)
        have hs : ((2 * (r₀ + 1) - 1) * q + 1 + q : ℕ) = 2 * q * r₀ + 2 * q + 1 := by
          rw [hadd]; ring
        omega
      by_cases hθ : θ ≤ 0
      · have hr1 := lljR1_eq_of_bounds (r := r₀) hq1 hn1 (by omega) (by omega)
        have hr2 := lljR2_eq_of_bounds (r := r₀ + 1) hq1 hn1 (by omega) (by omega) (by omega)
        have hc1 : lljCandDist1 q n = lljMaxDist q S θ := by
          rw [lljCandDist1_def, lljL1_def, hr1, lljMaxDist_def, hβ]; split_ifs; omega
        have hc2 : lljCandDist2 q n ≤ lljCandDist1 q n := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljCandDist1_def, lljL1_def, hr1]; omega
        exact ⟨by rw [max_eq_left hc2, hc1], Or.inl ⟨by omega, hc1⟩⟩
      · have h2qr₀1 : ((2 * q * (r₀ + 1) : ℕ) : ℤ) = (2 * q * r₀ : ℕ) + 2 * (q : ℤ) := by
          push_cast; ring
        have hr1 := lljR1_eq_of_bounds (r := r₀ + 1) hq1 hn1 (by omega) (by omega)
        have hr2 := lljR2_eq_of_bounds (r := r₀ + 1) hq1 hn1 (by omega) (by omega) (by omega)
        have hc2 : lljCandDist2 q n = lljMaxDist q S θ := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljMaxDist_def, hβ]; split_ifs; omega
        have hc1 : lljCandDist1 q n ≤ lljCandDist2 q n := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljCandDist1_def, lljL1_def, hr1]; omega
        exact ⟨by rw [max_eq_right hc1, hc2], Or.inr ⟨by omega, hc2⟩⟩
    · have hβ : betaParity S = 1 := by simp [betaParity, hS_odd]
      let r₀ : ℕ := (q - S + 1) / 2
      have hr₀_pos : 1 ≤ r₀ := by omega
      have h2qr₀ : (2 * q * r₀ : ℕ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + (q : ℤ) := by
        have h1 : (2 * (r₀ : ℤ)) = (q : ℤ) - (S : ℤ) + 1 := by omega
        calc ((2 * q * r₀ : ℕ) : ℤ) = (q : ℤ) * (2 * (r₀ : ℤ)) := by push_cast; ring
          _ = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + (q : ℤ) := by rw [h1]; ring
      have hL2_r₀ : (((2 * r₀ - 1) * q + 1 : ℕ) : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + 1 := by
        have hadd := two_mul_sub_one_mul_add_one (q := q) hr₀_pos; omega
      by_cases hθ : θ ≤ 1
      · have hr1 := lljR1_eq_of_bounds (r := r₀) hq1 hn1 (by omega) (by omega)
        have hr2 := lljR2_eq_of_bounds (r := r₀) hq1 hn1 hr₀_pos (by omega) (by omega)
        have hc2 : lljCandDist2 q n = lljMaxDist q S θ := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljMaxDist_def, hβ]; split_ifs; omega
        have hc1 : lljCandDist1 q n ≤ lljCandDist2 q n := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljCandDist1_def, lljL1_def, hr1]; omega
        exact ⟨by rw [max_eq_right hc1, hc2], Or.inr ⟨by omega, hc2⟩⟩
      · have hL2_r₀1 : (((2 * (r₀ + 1) - 1) * q + 1 : ℕ) : ℤ) = (2 * q * r₀ : ℕ) + (q : ℤ) + 1 := by
          have hadd := two_mul_sub_one_mul_add_one (q := q) (by omega : 1 ≤ r₀ + 1)
          have hs : ((2 * (r₀ + 1) - 1) * q + 1 + q : ℕ) = 2 * q * r₀ + 2 * q + 1 := by
            rw [hadd]; ring
          omega
        have hr1 := lljR1_eq_of_bounds (r := r₀) hq1 hn1 (by omega) (by omega)
        have hr2 := lljR2_eq_of_bounds (r := r₀ + 1) hq1 hn1 (by omega) (by omega) (by omega)
        have hc1 : lljCandDist1 q n = lljMaxDist q S θ := by
          rw [lljCandDist1_def, lljL1_def, hr1, lljMaxDist_def, hβ]; split_ifs; omega
        have hc2 : lljCandDist2 q n ≤ lljCandDist1 q n := by
          rw [lljCandDist2_def, lljL2_def, hr2, lljCandDist1_def, lljL1_def, hr1]; omega
        exact ⟨by rw [max_eq_left hc2, hc1], Or.inl ⟨by omega, hc1⟩⟩
  obtain ⟨hmax_eq, hwin⟩ := hcases
  have hiff := llj_max_dist_iff hq1 hn_half
  have hub : ∀ d : ℕ, IsLLJParams q n d → (d : ℤ) ≤ lljMaxDist q S θ := fun d hd ↦ by
    rw [← hmax_eq]
    exact (hiff.1 d hd).elim (fun ⟨_, _, h1⟩ ↦ h1.trans (le_max_left _ _))
      (fun ⟨_, _, h2⟩ ↦ h2.trans (le_max_right _ _))
  refine ⟨hmax_eq, hub, fun hge2 ↦ ?_, fun hlt2 d hd ↦ ?_⟩
  · rcases hwin with ⟨hr1, heq1⟩ | ⟨hr2, heq2⟩
    · obtain ⟨d, hd, hdeq⟩ := hiff.2.1 ⟨hr1, by omega⟩; exact ⟨d, Or.inl hd, hdeq.trans heq1⟩
    · obtain ⟨d, hd, hdeq⟩ := hiff.2.2.1 ⟨hr2, by omega⟩; exact ⟨d, Or.inr hd, hdeq.trans heq2⟩
  · have hle := hub d hd
    rcases hd with ⟨_, _, _, _, hd2, _, _⟩ | ⟨_, _, _, _, hd2, _, _⟩ | ⟨_, _, _, _, hd2, _, _⟩ <;>
      omega

/-- Explicit formula for the minimum-distance gain `((q - S + 1 : ℕ) : ℤ) - lljMaxDist q S θ`. -/
theorem llj_comparison_gain {q S : ℕ} (hSq : S ≤ q) (θ : ℤ) :
    ((q - S + 1 : ℕ) : ℤ) - lljMaxDist q S θ =
      if θ ≤ betaParity S then betaParity S - (S / 2 : ℕ) - θ
      else (q : ℤ) - (S / 2 : ℕ) - θ := by
  rw [lljMaxDist_def]; split_ifs <;> omega

section FiniteFieldComparisons

/-- **Unified linear-transformation comparison**: for any admissible complement parameter choice
`hadm : IsAdmissibleTable1Params K q S θ n` (`|K| = q^2`, `q` odd) with `2 ≤ S ≤ q - 2`,
`-q + 2 ≤ θ ≤ q`, and `(q^2 - 1) / 2 < n`, pure `[[n, n + 2 - 2d, d]]_q` quantum MDS codes exist
for all `2 ≤ d ≤ q - S + 1`, `lljMaxDist q S θ` characterizes the best minimum distance attainable
from the Li–Liu–Jiang constructions at length `n`, and the distance gain is given explicitly. -/
theorem IsAdmissibleTable1Params.llj_comparison
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}
    (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {S n : ℕ} {θ : ℤ} (hadm : IsAdmissibleTable1Params K q S θ n)
    (hS1 : 2 ≤ S) (hS2 : S ≤ q - 2)
    (hθ1 : -(q : ℤ) + 2 ≤ θ) (hθ2 : θ ≤ (q : ℤ)) (hn_half : (q ^ 2 - 1) / 2 < n) :
    (∀ d : ℕ, 2 ≤ d → d ≤ q - S + 1 → ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d) ∧
    (∀ d : ℕ, IsLLJParams q n d → (d : ℤ) ≤ lljMaxDist q S θ) ∧
    (2 ≤ lljMaxDist q S θ →
      ∃ d : ℕ, (IsLLJFamily1Params q n d ∨ IsLLJFamily2Params q n d) ∧
        (d : ℤ) = lljMaxDist q S θ) ∧
    (lljMaxDist q S θ < 2 → ∀ d : ℕ, ¬ IsLLJParams q n d) ∧
    ((q - S + 1 : ℕ) : ℤ) - lljMaxDist q S θ =
      if θ ≤ betaParity S then betaParity S - (S / 2 : ℕ) - θ
      else (q : ℤ) - (S / 2 : ℕ) - θ := by
  obtain ⟨hlen, hex⟩ := hadm.existsPureQuantumMDS hq hK
  obtain ⟨-, hub, hatt, hnone⟩ := llj_comparison_band hq hS1 hS2 hθ1 hθ2 hlen hn_half
  exact ⟨hex, hub, hatt, hnone, llj_comparison_gain (hS2.trans (Nat.sub_le q 2)) θ⟩

end FiniteFieldComparisons

end Papers.arxiv_2609_09943
