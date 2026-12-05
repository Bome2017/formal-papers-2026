module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.GaussSumPositivity

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Large-$k$ Leading Coefficients $C(r, n), D(r, n)$ and Parity Identities

Formalization under standard Lean axioms of Eq. (2.31) (`CandD`), the Result-4 semiclassical
entropy expression (2.34), exact identification with `evenResidueTrigSum` / `oddResidueTrigSum`,
strict positivity $0 < C(r, n) + D(r, n)$ for $n \ge 3$, and the two parity identities
(`Arxiv.tex:363-379`) for Sain and Dwivedi (`arXiv:2601.00406v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open Complex Finset
open scoped Real

/-! ### 1. Leading Coefficients $C(r, n)$, $D(r, n)$ and Result-4 Entropy Formula -/

/-- Leading coefficient $C(r, n)$ in the $k \to \infty$ asymptotics of $M_0$ along $k \equiv r
\pmod n$ for $n \ge 3$ (Eq. (2.31)). -/
def su2LargeKC (r : ℤ) (n : ℕ) : ℝ :=
  (8 / (n : ℝ)) * ‖∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
    Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
      ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ)‖ ^ 2

/-- Definitional unfolding of `su2LargeKC`. -/
theorem su2LargeKC_def (r : ℤ) (n : ℕ) :
    su2LargeKC r n =
      (8 / (n : ℝ)) * ‖∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
        Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
          ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  rfl

/-- Leading coefficient $D(r, n)$ in the $k \to \infty$ asymptotics of $M_k$ along $k \equiv r
\pmod n$ for $n \ge 3$ (Eq. (2.31)). -/
def su2LargeKD (r : ℤ) (n : ℕ) : ℝ :=
  (8 / (n : ℝ)) * ‖∑ s ∈ Finset.Icc 1 (n / 2),
    Complex.exp
        (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
      ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)‖ ^ 2

/-- Definitional unfolding of `su2LargeKD`. -/
theorem su2LargeKD_def (r : ℤ) (n : ℕ) :
    su2LargeKD r n =
      (8 / (n : ℝ)) * ‖∑ s ∈ Finset.Icc 1 (n / 2),
        Complex.exp
            (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
              (2 * (n : ℂ))) *
          ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  rfl

/-- Nonnegativity of `su2LargeKC r n`. -/
theorem su2LargeKC_nonneg (r : ℤ) (n : ℕ) : 0 ≤ su2LargeKC r n := by
  rw [su2LargeKC_def]; positivity

/-- Nonnegativity of `su2LargeKD r n`. -/
theorem su2LargeKD_nonneg (r : ℤ) (n : ℕ) : 0 ≤ su2LargeKD r n := by
  rw [su2LargeKD_def]; positivity

/-- Asymptotic large-$k$ entanglement entropy formula from Result-4 (Eq. (2.34)),
$\ln(C + D) - (C \ln C + D \ln D) / (C + D)$ (with $0 \ln 0 = 0$). -/
def su2AsympEntropy (c d : ℝ) : ℝ :=
  Real.log (c + d) - (c * Real.log c + d * Real.log d) / (c + d)

/-- Definitional unfolding of `su2AsympEntropy`. -/
theorem su2AsympEntropy_def (c d : ℝ) :
    su2AsympEntropy c d = Real.log (c + d) - (c * Real.log c + d * Real.log d) / (c + d) := by
  rfl

/-- Equivalence between `su2AsympEntropy c d` and binary Shannon entropy
`-(p * log p + q * log q)` when $c, d \ge 0$ and $c + d > 0$. -/
theorem su2AsympEntropy_eq_neg_mul_log {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    su2AsympEntropy c d =
      -((c / (c + d)) * Real.log (c / (c + d)) + (d / (c + d)) * Real.log (d / (c + d))) := by
  have hxlog : ∀ x : ℝ, 0 ≤ x →
      (x / (c + d)) * Real.log (x / (c + d)) =
        (x * Real.log x - x * Real.log (c + d)) / (c + d) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · rw [Real.log_div hpos.ne' hcd.ne']; ring
  rw [su2AsympEntropy_def, hxlog c hc, hxlog d hd]
  field_simp [hcd.ne']; ring

/-- Symmetric case $C = D > 0$ gives `su2AsympEntropy c c = Real.log 2`. -/
theorem su2AsympEntropy_self {c : ℝ} (hc : 0 < c) : su2AsympEntropy c c = Real.log 2 := by
  rw [su2AsympEntropy_eq_neg_mul_log hc.le hc.le (by linarith)]
  have hhalf : c / (c + c) = 1 / 2 := by field_simp [hc.ne']; ring
  rw [hhalf, one_div, Real.log_inv]; ring

/-- Pure case $c = 0, d > 0$ gives `su2AsympEntropy 0 d = 0`. -/
theorem su2AsympEntropy_zero_left {d : ℝ} (hd : 0 < d) : su2AsympEntropy 0 d = 0 := by
  rw [su2AsympEntropy_def, zero_add, zero_mul, zero_add, mul_div_cancel_left₀ _ hd.ne', sub_self]

/-- Pure case $c > 0, d = 0$ gives `su2AsympEntropy c 0 = 0`. -/
theorem su2AsympEntropy_zero_right {c : ℝ} (hc : 0 < c) : su2AsympEntropy c 0 = 0 := by
  rw [su2AsympEntropy_def, add_zero, zero_mul, add_zero, mul_div_cancel_left₀ _ hc.ne', sub_self]

/-! ### 2. Connection to `evenResidueTrigSum` and `oddResidueTrigSum` & Nonvanishing -/

private noncomputable def cTerm (r : ℤ) (n s : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
    ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ)

private noncomputable def dTerm (r : ℤ) (n s : ℕ) : ℂ :=
  Complex.exp
      (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
    ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ)

private lemma cTerm_zero (r : ℤ) (n : ℕ) : cTerm r n 0 = 0 := by simp [cTerm]

private lemma cTerm_sub {r : ℤ} {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    cTerm r n (n - s) = cTerm r n s := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsin : Real.sin (2 * Real.pi * ((n - s : ℕ) : ℝ) / (n : ℝ)) ^ 2 =
      Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 := by
    rw [Nat.cast_sub hs, show 2 * Real.pi * ((n : ℝ) - (s : ℝ)) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (s : ℝ) / (n : ℝ) by field_simp [hnR],
      Real.sin_two_pi_sub, neg_sq]
  have hexp :
      Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((n - s : ℕ) : ℂ) ^ 2 / (n : ℂ)) =
        Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) := by
    have harg : -2 * (Real.pi : ℂ) * I * ((r + 2 : ℤ) : ℂ) * ((n - s : ℕ) : ℂ) ^ 2 / (n : ℂ) =
        -2 * (Real.pi : ℂ) * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ) +
          (((-(r + 2) * ((n : ℤ) - 2 * (s : ℤ)) : ℤ)) : ℂ) * (2 * Real.pi * I) := by
      rw [Nat.cast_sub hs]; push_cast; field_simp [hnC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [cTerm, hsin, hexp]

private lemma dTerm_sub {r : ℤ} {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    dTerm r n (n + 1 - s) = dTerm r n s := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsin : Real.sin ((Real.pi - 2 * Real.pi * ((n + 1 - s : ℕ) : ℝ)) / (n : ℝ)) ^ 2 =
      Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 := by
    rw [Nat.cast_sub (by omega : s ≤ n + 1), Nat.cast_add, Nat.cast_one,
      show (Real.pi - 2 * Real.pi * ((n : ℝ) + 1 - (s : ℝ))) / (n : ℝ) =
        -(Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ) - 2 * Real.pi by field_simp [hnR]; ring,
      Real.sin_sub_two_pi, show -(Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ) =
        -((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) by ring, Real.sin_neg, neg_sq]
  have hexp :
      Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) *
          (1 - 2 * ((n + 1 - s : ℕ) : ℂ)) ^ 2 / (2 * (n : ℂ))) =
        Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) := by
    have harg : -Real.pi * I * ((r + 2 : ℤ) : ℂ) *
          (1 - 2 * ((n + 1 - s : ℕ) : ℂ)) ^ 2 / (2 * (n : ℂ)) =
        -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ)) +
          ((-(r + 2) * ((n : ℤ) - 2 * (s : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [Nat.cast_sub (by omega : s ≤ n + 1), Nat.cast_add, Nat.cast_one]
      push_cast; field_simp [hnC]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [dTerm, hsin, hexp]

/-- Exact link between `evenResidueTrigSum (-(r + 2)) n` and the sum defining `su2LargeKC r n`. -/
theorem evenResidueTrigSum_eq_two_mul_su2C (r : ℤ) {n : ℕ} (hn : 0 < n) :
    evenResidueTrigSum (-(r + 2)) n = 2 * ∑ s ∈ Finset.Icc 1 ((n - 1) / 2),
      Complex.exp (-2 * Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / (n : ℂ)) *
        ((Real.sin (2 * Real.pi * (s : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
  change evenResidueTrigSum (-(r + 2)) n = 2 * ∑ s ∈ Finset.Icc 1 ((n - 1) / 2), cTerm r n s
  rw [evenResidueTrigSum_def]
  have hrew : ∀ j ∈ Finset.range n,
      Complex.exp (2 * Real.pi * I * ((-(r + 2) : ℤ) : ℂ) * (j : ℂ) ^ 2 / (n : ℂ)) *
        ((Real.sin (2 * Real.pi * (j : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) = cTerm r n j := fun j _ ↦ by
    simp only [cTerm, Int.cast_neg]; congr 2; push_cast; ring
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter_add_sum_filter_not (Finset.range n) (· = 0)]
  have h0 : ∑ j ∈ (Finset.range n).filter (· = 0), cTerm r n j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, cTerm_zero]
  rw [h0, zero_add, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.range n).filter (· ≠ 0)) (fun j ↦ j ≤ (n - 1) / 2)]
  have hlow : ∑ j ∈ ((Finset.range n).filter (· ≠ 0)).filter (fun j ↦ j ≤ (n - 1) / 2),
      cTerm r n j = ∑ s ∈ Finset.Icc 1 ((n - 1) / 2), cTerm r n s := by
    refine Finset.sum_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      exact ⟨s, by simp only [Finset.mem_filter, Finset.mem_range]; omega, rfl⟩
  have hhigh : ∑ j ∈ ((Finset.range n).filter (· ≠ 0)).filter (fun j ↦ ¬ j ≤ (n - 1) / 2),
      cTerm r n j = ∑ s ∈ Finset.Icc 1 ((n - 1) / 2), cTerm r n s := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (((Finset.range n).filter (· ≠ 0)).filter (fun j ↦ ¬ j ≤ (n - 1) / 2)) (fun j ↦ 2 * j = n)]
    have hmid : ∑ j ∈ ((((Finset.range n).filter (· ≠ 0)).filter (fun j ↦ ¬ j ≤ (n - 1) / 2)).filter
        (fun j ↦ 2 * j = n)), cTerm r n j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h2j : 2 * j = n := (Finset.mem_filter.mp hj).2
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h2jR : 2 * (j : ℝ) = (n : ℝ) := by exact_mod_cast h2j
      have hdiv : 2 * Real.pi * (j : ℝ) / (n : ℝ) = Real.pi := by
        calc 2 * Real.pi * (j : ℝ) / (n : ℝ)
            = Real.pi * (2 * (j : ℝ)) / (n : ℝ) := by ring
          _ = Real.pi * (n : ℝ) / (n : ℝ) := by rw [h2jR]
          _ = Real.pi := mul_div_cancel_right₀ _ hnR
      simp only [cTerm, hdiv, Real.sin_pi, zero_pow two_ne_zero]; simp
    rw [hmid, zero_add]
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ (fun a ha b hb hab ↦ ?_) ?_ (fun j hj ↦ ?_)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      refine ⟨n - s, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · have hjlt : j < n := by simp only [Finset.mem_filter, Finset.mem_range] at hj; omega
      exact (cTerm_sub hn hjlt.le).symm
  rw [hlow, hhigh, two_mul]

/-- Exact link between `oddResidueTrigSum (-(r + 2)) n` and the sum defining `su2LargeKD r n`. -/
theorem oddResidueTrigSum_eq_two_mul_su2D (r : ℤ) {n : ℕ} (hn : 0 < n) :
    oddResidueTrigSum (-(r + 2)) n = 2 * ∑ s ∈ Finset.Icc 1 (n / 2),
      Complex.exp
          (-Real.pi * Complex.I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * (n : ℂ))) *
        ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / (n : ℝ)) ^ 2 : ℝ) : ℂ) := by
  change oddResidueTrigSum (-(r + 2)) n = 2 * ∑ s ∈ Finset.Icc 1 (n / 2), dTerm r n s
  rw [oddResidueTrigSum_def]
  have hrew : ∀ j ∈ Finset.range n,
      Complex.exp (Real.pi * I * ((-(r + 2) : ℤ) : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (n : ℂ))) *
        ((Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ)) ^ 2 : ℝ) : ℂ) =
      dTerm r n (j + 1) := fun j _ ↦ by
    simp only [dTerm, Int.cast_neg]
    have hsin : Real.sin (Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ)) ^ 2 =
        Real.sin ((Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / (n : ℝ)) ^ 2 := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [show (Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / (n : ℝ) =
        -(Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ)) by push_cast; field_simp [hnR]; ring,
        Real.sin_neg, neg_sq]
    have hexp : Real.pi * I * -((r + 2 : ℤ) : ℂ) * (2 * (j : ℂ) + 1) ^ 2 / (2 * (n : ℂ)) =
        -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((j + 1 : ℕ) : ℂ)) ^ 2 / (2 * (n : ℂ)) := by
      push_cast; ring
    rw [hsin, hexp]
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter_add_sum_filter_not (Finset.range n)
    (fun j ↦ j + 1 ≤ n / 2)]
  have hlow : ∑ j ∈ (Finset.range n).filter (fun j ↦ j + 1 ≤ n / 2), dTerm r n (j + 1) =
      ∑ s ∈ Finset.Icc 1 (n / 2), dTerm r n s := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      exact ⟨s - 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
  have hhigh : ∑ j ∈ (Finset.range n).filter (fun j ↦ ¬ j + 1 ≤ n / 2), dTerm r n (j + 1) =
      ∑ s ∈ Finset.Icc 1 (n / 2), dTerm r n s := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range n).filter (fun j ↦ ¬ j + 1 ≤ n / 2)) (fun j ↦ 2 * j + 1 = n)]
    have hmid : ∑ j ∈ (((Finset.range n).filter (fun j ↦ ¬ j + 1 ≤ n / 2)).filter
        (fun j ↦ 2 * j + 1 = n)), dTerm r n (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h2j : 2 * j + 1 = n := (Finset.mem_filter.mp hj).2
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h2jR : 2 * (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2j
      have hdiv : (Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ)) / (n : ℝ) = -Real.pi := by
        have harg : Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ) = -(Real.pi * (n : ℝ)) := by
          calc Real.pi - 2 * Real.pi * ((j + 1 : ℕ) : ℝ)
              = Real.pi - Real.pi * (2 * (j : ℝ) + 1) - Real.pi := by push_cast; ring
            _ = Real.pi - Real.pi * (n : ℝ) - Real.pi := by rw [h2jR]
            _ = -(Real.pi * (n : ℝ)) := by ring
        rw [harg, neg_div, mul_div_cancel_right₀ _ hnR]
      simp only [dTerm, hdiv, Real.sin_neg, Real.sin_pi, neg_zero, zero_pow two_ne_zero]; simp
    rw [hmid, zero_add]
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ (fun a ha b hb hab ↦ ?_) ?_ (fun j hj ↦ ?_)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro s hs; simp only [Finset.mem_Icc] at hs
      refine ⟨n - s, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · have hjlt : j < n := by simp only [Finset.mem_filter, Finset.mem_range] at hj; omega
      have hsub : n - j = n + 1 - (j + 1) := by omega
      rw [hsub]
      exact (dTerm_sub hn hjlt).symm
  rw [hlow, hhigh, two_mul]

/-- Exact formula expressing `su2LargeKC r n` via `evenResidueTrigSum (-(r + 2)) n`. -/
theorem su2LargeKC_eq_evenResidueTrigSum (r : ℤ) {n : ℕ} (hn : 0 < n) :
    su2LargeKC r n = (2 / (n : ℝ)) * ‖evenResidueTrigSum (-(r + 2)) n‖ ^ 2 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [evenResidueTrigSum_eq_two_mul_su2C r hn, norm_mul, h2, mul_pow, su2LargeKC_def]
  ring

/-- Exact formula expressing `su2LargeKD r n` via `oddResidueTrigSum (-(r + 2)) n`. -/
theorem su2LargeKD_eq_oddResidueTrigSum (r : ℤ) {n : ℕ} (hn : 0 < n) :
    su2LargeKD r n = (2 / (n : ℝ)) * ‖oddResidueTrigSum (-(r + 2)) n‖ ^ 2 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [oddResidueTrigSum_eq_two_mul_su2D r hn, norm_mul, h2, mul_pow, su2LargeKD_def]
  ring

/-- Strict positivity $C(r, n) + D(r, n) > 0$ for every $n \ge 3$ and every $r \in \mathbb{Z}$. -/
theorem su2LargeKC_add_su2LargeKD_pos (r : ℤ) {n : ℕ} (hn : 3 ≤ n) :
    0 < su2LargeKC r n + su2LargeKD r n := by
  rw [su2LargeKC_eq_evenResidueTrigSum r (by omega), su2LargeKD_eq_oddResidueTrigSum r (by omega),
    ← mul_add]
  exact mul_pos (div_pos two_pos (by positivity))
    (evenResidueTrigSum_add_oddResidueTrigSum_pos hn (-(r + 2)))

/-! ### 3. Two Parity Identities for $C(r, n)$ and $D(r, n)$ (`Arxiv.tex:363-379`) -/

/-- **Parity Identity 1** (`Arxiv.tex:363-368`): for odd $n$, $C(r, n) = D(r, n)$ for every
integer $r \in \mathbb{Z}$. -/
theorem su2LargeKC_eq_su2LargeKD_of_odd (r : ℤ) {n : ℕ} (hn : Odd n) :
    su2LargeKC r n = su2LargeKD r n := by
  rcases hn with ⟨m, rfl⟩
  rw [su2LargeKC_def, su2LargeKD_def]
  have hnC : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (2 * m + 1 - 1) / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  let φ : ℂ := Complex.exp
    (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) / 2)
  have hφ_norm : ‖φ‖ = 1 := by
    dsimp [φ]
    rw [show -Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) / 2 =
        (((-Real.pi * ((r + 2 : ℤ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsum : ∑ s ∈ Finset.Icc (1 : ℕ) m,
        Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
          (2 * ((2 * m + 1 : ℕ) : ℂ))) *
        ((Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) =
      φ * ∑ s' ∈ Finset.Icc (1 : ℕ) m,
        Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s' : ℂ) ^ 2 /
          ((2 * m + 1 : ℕ) : ℂ)) *
        ((Real.sin (2 * Real.pi * (s' : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ m + 1 - s)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun s' hs' ↦ by
        rw [Finset.mem_Icc] at hs'; exact ⟨m + 1 - s', Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by omega⟩)
      (fun s hs ↦ ?_)
    rw [Finset.mem_Icc] at hs
    have hsubR : ((m + 1 - s : ℕ) : ℝ) = (m : ℝ) + 1 - (s : ℝ) := by
      rw [Nat.cast_sub (by omega : s ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hsubC : ((m + 1 - s : ℕ) : ℂ) = (m : ℂ) + 1 - (s : ℂ) := by
      rw [Nat.cast_sub (by omega : s ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hsubZ : ((m + 1 - s : ℕ) : ℤ) = (m : ℤ) + 1 - (s : ℤ) := by omega
    have hsin : Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 =
        Real.sin (2 * Real.pi * ((m + 1 - s : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [hsubR, show 2 * Real.pi * ((m : ℝ) + 1 - (s : ℝ)) / ((2 * m + 1 : ℕ) : ℝ) =
        (Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 * m + 1 : ℕ) : ℝ) + Real.pi by
          push_cast; field_simp [hnR]; ring,
        Real.sin_add_pi, neg_sq]
    have hexp : Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
          (2 * ((2 * m + 1 : ℕ) : ℂ))) =
        φ * Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((m + 1 - s : ℕ) : ℂ) ^ 2 /
          ((2 * m + 1 : ℕ) : ℂ)) := by
      dsimp [φ]; rw [← Complex.exp_add]
      have harg : -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
            (2 * ((2 * m + 1 : ℕ) : ℂ)) =
          (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) / 2 +
            -2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((m + 1 - s : ℕ) : ℂ) ^ 2 /
              ((2 * m + 1 : ℕ) : ℂ)) +
            (((r + 2) * ((m + 1 - s : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
        rw [hsubC, hsubZ]; push_cast at hnC ⊢; field_simp [hnC]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsin, hexp]; ring
  rw [hsum, norm_mul, hφ_norm, one_mul]

/-- **Parity Identity 2** (`Arxiv.tex:369-379`): for even $n = 2 u$ and odd $r \in \mathbb{Z}$,
$C(r, 2u) = 0$ when $u$ is odd and $D(r, 2u) = 0$ when $u$ is even. -/
theorem su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd {r : ℤ} (hr : Odd r) (u : ℕ) :
    (Odd u → su2LargeKC r (2 * u) = 0) ∧ (Even u → su2LargeKD r (2 * u) = 0) := by
  constructor
  · intro hu
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu_pos
    · exact absurd hu (by decide)
    have huC : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    let S : ℂ := ∑ s ∈ Finset.Icc 1 (u - 1), cTerm r (2 * u) s
    have hS : S = -S := by
      dsimp only [S]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun s _ ↦ u - s)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun s' hs' ↦ by
          rw [Finset.mem_Icc] at hs'; exact ⟨u - s', Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by omega⟩)
        (fun s hs ↦ ?_)
      rw [Finset.mem_Icc] at hs
      have hsubR : ((u - s : ℕ) : ℝ) = (u : ℝ) - (s : ℝ) := Nat.cast_sub (by omega : s ≤ u)
      have hsubC : ((u - s : ℕ) : ℂ) = (u : ℂ) - (s : ℂ) := Nat.cast_sub (by omega : s ≤ u)
      have hsin : Real.sin (2 * Real.pi * ((u - s : ℕ) : ℝ) / ((2 * u : ℕ) : ℝ)) ^ 2 =
          Real.sin (2 * Real.pi * (s : ℝ) / ((2 * u : ℕ) : ℝ)) ^ 2 := by
        rw [hsubR, show 2 * Real.pi * ((u : ℝ) - (s : ℝ)) / ((2 * u : ℕ) : ℝ) =
          Real.pi - 2 * Real.pi * (s : ℝ) / ((2 * u : ℕ) : ℝ) by push_cast; field_simp [huR],
          Real.sin_pi_sub]
      have hexp_odd : Complex.exp (-Real.pi * I * (r : ℂ) * (u : ℂ)) = -1 := by
        rw [show -Real.pi * I * (r : ℂ) * (u : ℂ) = (-(r * (u : ℤ)) : ℤ) * (Real.pi * I) by
            push_cast; ring, Complex.exp_int_mul]
        have hpi : Complex.exp (Real.pi * I) = -1 := by
          rw [show (Real.pi : ℂ) * I = ((Real.pi : ℝ) : ℂ) * I from rfl, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]; simp
        rw [hpi, (hr.mul (Int.odd_iff.mpr (by exact_mod_cast Nat.odd_iff.mp hu))).neg.neg_one_zpow]
      have hexp :
          Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((u - s : ℕ) : ℂ) ^ 2 /
              ((2 * u : ℕ) : ℂ)) =
            -Complex.exp (-2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 /
              ((2 * u : ℕ) : ℂ)) := by
        have harg :
            -2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * ((u - s : ℕ) : ℂ) ^ 2 / ((2 * u : ℕ) : ℂ) =
              -2 * Real.pi * I * ((r + 2 : ℤ) : ℂ) * (s : ℂ) ^ 2 / ((2 * u : ℕ) : ℂ) +
                (-Real.pi * I * (r : ℂ) * (u : ℂ)) +
                ((-(u : ℤ) + (r + 2) * (s : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
          rw [hsubC]; push_cast; field_simp [huC]; ring
        rw [harg, Complex.exp_add, Complex.exp_add, hexp_odd,
          Complex.exp_int_mul_two_pi_mul_I]; ring
      simp only [cTerm, hsin, hexp]; ring
    have hS0 : S = 0 := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hS)
    rw [su2LargeKC_def, show (2 * u - 1) / 2 = u - 1 by omega]
    change (8 / ((2 * u : ℕ) : ℝ)) * ‖S‖ ^ 2 = 0
    rw [hS0, norm_zero, sq, mul_zero, mul_zero]
  · intro hu
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu_pos
    · rw [su2LargeKD_def]; simp
    have huC : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
    let S : ℂ := ∑ s ∈ Finset.Icc 1 u, dTerm r (2 * u) s
    have hS : S = -S := by
      dsimp only [S]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun s _ ↦ u + 1 - s)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun s' hs' ↦ by
          rw [Finset.mem_Icc] at hs'; exact ⟨u + 1 - s', Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by omega⟩)
        (fun s hs ↦ ?_)
      rw [Finset.mem_Icc] at hs
      have hsubR : ((u + 1 - s : ℕ) : ℝ) = (u : ℝ) + 1 - (s : ℝ) := by
        rw [Nat.cast_sub (by omega : s ≤ u + 1), Nat.cast_add, Nat.cast_one]
      have hsubC : ((u + 1 - s : ℕ) : ℂ) = (u : ℂ) + 1 - (s : ℂ) := by
        rw [Nat.cast_sub (by omega : s ≤ u + 1), Nat.cast_add, Nat.cast_one]
      have hsin :
          Real.sin ((Real.pi - 2 * Real.pi * ((u + 1 - s : ℕ) : ℝ)) / ((2 * u : ℕ) : ℝ)) ^ 2 =
            Real.sin ((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 * u : ℕ) : ℝ)) ^ 2 := by
        rw [hsubR,
          show (Real.pi - 2 * Real.pi * ((u : ℝ) + 1 - (s : ℝ))) / ((2 * u : ℕ) : ℝ) =
            -((Real.pi - 2 * Real.pi * (s : ℝ)) / ((2 * u : ℕ) : ℝ)) - Real.pi by
              push_cast; field_simp [huR]; ring,
          Real.sin_sub_pi, Real.sin_neg, neg_neg]
      have hexp_odd : Complex.exp (-Real.pi * I * (r : ℂ) * ((u : ℂ) + 1)) = -1 := by
        rw [show -Real.pi * I * (r : ℂ) * ((u : ℂ) + 1) =
            (-(r * ((u : ℤ) + 1)) : ℤ) * (Real.pi * I) by push_cast; ring, Complex.exp_int_mul]
        have hpi : Complex.exp (Real.pi * I) = -1 := by
          rw [show (Real.pi : ℂ) * I = ((Real.pi : ℝ) : ℂ) * I from rfl, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]; simp
        have hu1_odd : Odd ((u : ℤ) + 1) := by
          rcases hu with ⟨t, rfl⟩; exact ⟨(t : ℤ), by push_cast; ring⟩
        rw [hpi, (hr.mul hu1_odd).neg.neg_one_zpow]
      have hexp :
          Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) *
              (1 - 2 * ((u + 1 - s : ℕ) : ℂ)) ^ 2 / (2 * ((2 * u : ℕ) : ℂ))) =
            -Complex.exp (-Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 /
              (2 * ((2 * u : ℕ) : ℂ))) := by
        have harg :
            -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * ((u + 1 - s : ℕ) : ℂ)) ^ 2 /
                (2 * ((2 * u : ℕ) : ℂ)) =
              -Real.pi * I * ((r + 2 : ℤ) : ℂ) * (1 - 2 * (s : ℂ)) ^ 2 / (2 * ((2 * u : ℕ) : ℂ)) +
                (-Real.pi * I * (r : ℂ) * ((u : ℂ) + 1)) +
                ((r * (s : ℤ) - (u : ℤ) + 2 * (s : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
          rw [hsubC]; push_cast; field_simp [huC]; ring
        rw [harg, Complex.exp_add, Complex.exp_add, hexp_odd,
          Complex.exp_int_mul_two_pi_mul_I]; ring
      simp only [dTerm, hsin, hexp]; ring
    have hS0 : S = 0 := mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hS)
    rw [su2LargeKD_def, show (2 * u) / 2 = u by omega]
    change (8 / ((2 * u : ℕ) : ℝ)) * ‖S‖ ^ 2 = 0
    rw [hS0, norm_zero, sq, mul_zero, mul_zero]

end Papers.arxiv_2601_00406

end
