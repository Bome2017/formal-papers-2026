module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody Baker, Moshe Cohen, Henry Dam, Rebecca
   Felber, Neal Madras, Ritvik Saha, Daisy Thackrah, "A central limit theorem for the signatures
   of 2-bridge knots", arXiv:2604.21107, https://arxiv.org/abs/2604.21107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21107.ClosedFormulas
public import Papers.arxiv_2604_21107.PalindromesAndChiral

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Signature Means, Variances, Asymptotic Limit `1 / 3`, and Errata Disproofs

This module formalizes Section 5 of Baker–Cohen–Dam–Felber–Madras–Saha–Thackrah
(`arXiv:2604.21107`), resolves the asymptotic variance conjecture in closed form, and provides
genuine-carrier disproofs of five compiled numerical and formula discrepancies, proved entirely
under standard Lean axioms:

1. Exact mean and variance definitions `sigMeanT`, `sigVarT` on `T(c)` and `sigMeanK`, `sigVarK`
   on `K(c)`, together with the equivalence between the Burnside-averaged variance and the
   quotient second moment via `absKnotSig` for even crossing numbers.
2. Closed-form binomial second moments, even-crossing moments and variances `sigVarT (2 * m)` and
   `sigVarK (2 * m)`.
3. Closed-form odd-crossing moments `sigMeanT (2 * m + 1)` and variances `sigVarT (2 * m + 1)`.
4. Asymptotic resolution of the Section 5 conjecture:
   `sigVarT c - (c - 5) → 1 / 3` as `c → ∞` (rather than `0.336`).
5. Exact rational variance values for Tables 3 and 4 (`c = 6, …, 20`), proof that
   `sigVarK (2 * m) < sigVarT (2 * m)` for all `m ≥ 3`, disproof of `455 ∣ |T(c)|` for
   `c = 16, 18, 20`, half-integrality `avgKnotSigCount 6 2 = 1 / 2`, and the odd binomial
   threshold sign counterexample at `m = 2, t = 0`.
-/

public section

namespace Papers.arxiv_2604_21107

open Filter
open scoped Topology

/-! ### 1. Exact Mean and Variance Definitions on `T(c)` and `K(c)` -/

/-- Exact mean of the knot signature over the finite set `T(c)`. -/
noncomputable def sigMeanT (c : ℕ) : ℝ :=
  (∑ b ∈ twoBridgeSet c, (knotSig b : ℝ)) / ((twoBridgeSet c).card : ℝ)

/-- Definitional equation for `sigMeanT`. -/
theorem sigMeanT_def (c : ℕ) :
    sigMeanT c = (∑ b ∈ twoBridgeSet c, (knotSig b : ℝ)) / ((twoBridgeSet c).card : ℝ) := by
  rfl

/-- Exact population variance of the knot signature over the finite set `T(c)`. -/
noncomputable def sigVarT (c : ℕ) : ℝ :=
  (∑ b ∈ twoBridgeSet c, ((knotSig b : ℝ) - sigMeanT c) ^ 2) / ((twoBridgeSet c).card : ℝ)

/-- Definitional equation for `sigVarT`. -/
theorem sigVarT_def (c : ℕ) :
    sigVarT c =
      (∑ b ∈ twoBridgeSet c, ((knotSig b : ℝ) - sigMeanT c) ^ 2) /
        ((twoBridgeSet c).card : ℝ) := by
  rfl

/-- Burnside-averaged mean of the knot signature over `K(c)`. -/
noncomputable def sigMeanK (c : ℕ) : ℝ :=
  (∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), (σ : ℝ) * avgKnotSigCount c σ) /
    ((twoBridgeK c).card : ℝ)

/-- Definitional equation for `sigMeanK`. -/
theorem sigMeanK_def (c : ℕ) :
    sigMeanK c =
      (∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), (σ : ℝ) * avgKnotSigCount c σ) /
        ((twoBridgeK c).card : ℝ) := by
  rfl

/-- Burnside-averaged variance of the knot signature over `K(c)`. -/
noncomputable def sigVarK (c : ℕ) : ℝ :=
  (∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
    ((σ : ℝ) - sigMeanK c) ^ 2 * avgKnotSigCount c σ) / ((twoBridgeK c).card : ℝ)

/-- Definitional equation for `sigVarK`. -/
theorem sigVarK_def (c : ℕ) :
    sigVarK c =
      (∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ),
        ((σ : ℝ) - sigMeanK c) ^ 2 * avgKnotSigCount c σ) / ((twoBridgeK c).card : ℝ) := by
  rfl

/-! ### Private Summation and Cardinality Helpers -/

private theorem sum_twoBridgeSet_eq_sum_sigCount (c : ℕ) (f : ℤ → ℝ) :
    ∑ b ∈ twoBridgeSet c, f (knotSig b) =
      ∑ σ ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), f σ * (sigCount c σ : ℝ) := by
  have hmaps : ∀ b ∈ twoBridgeSet c, knotSig b ∈ Finset.Icc (-(c : ℤ)) (c : ℤ) := by
    intro b hb
    have hle : (knotSig b).natAbs ≤ c := by
      simpa [mem_twoBridgeSet_iff.mp hb] using natAbs_knotSig_le_crossing b
    have hleZ : ((knotSig b).natAbs : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hle
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcongr :
      ∑ b ∈ (twoBridgeSet c).filter (fun b ↦ knotSig b = σ), f (knotSig b) =
        ∑ _ ∈ (twoBridgeSet c).filter (fun b ↦ knotSig b = σ), f σ :=
    Finset.sum_congr rfl fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm, sigCount_def]

private theorem sum_sq_sub_mean_div {α : Type*} (s : Finset α) (f : α → ℝ)
    (hcard : (s.card : ℝ) ≠ 0) :
    (∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) =
      (∑ x ∈ s, f x ^ 2) / (s.card : ℝ) - ((∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2 := by
  set μ : ℝ := (∑ y ∈ s, f y) / (s.card : ℝ)
  have hsum : ∑ y ∈ s, f y = (s.card : ℝ) * μ := by
    dsimp [μ]
    field_simp [hcard]
  have hexp :
      ∑ x ∈ s, (f x - μ) ^ 2 =
        (∑ x ∈ s, f x ^ 2) - 2 * μ * (∑ x ∈ s, f x) + (s.card : ℝ) * μ ^ 2 := by
    calc
      ∑ x ∈ s, (f x - μ) ^ 2
          = ∑ x ∈ s, (f x ^ 2 - 2 * μ * f x + μ ^ 2) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
      _ = (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, 2 * μ * f x) + (∑ _ ∈ s, μ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x ∈ s, f x ^ 2) - 2 * μ * (∑ x ∈ s, f x) + (s.card : ℝ) * μ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum]
  field_simp [hcard]
  ring

private theorem sum_sig_twoBridgeSet_of_even {c : ℕ} (hc : Even c) :
    ∑ b ∈ twoBridgeSet c, (knotSig b : ℝ) = 0 := by
  have hsym :
      ∑ b ∈ twoBridgeSet c, (knotSig b : ℝ) =
        ∑ b ∈ twoBridgeSet c, -(knotSig b : ℝ) := by
    refine Finset.sum_bij (fun b _ ↦ revInv b) ?_ ?_ ?_ ?_
    · intro b hb
      exact revInv_mem_twoBridgeSet_iff.mpr hb
    · intro b₁ _ b₂ _ h
      exact revInv_injective h
    · intro b hb
      exact ⟨revInv b, revInv_mem_twoBridgeSet_iff.mpr hb, revInv_revInv b⟩
    · intro b hb
      have hcross : Even (KnotTheory.TwoBridge.evenCFCrossing b.val) := by
        rwa [mem_twoBridgeSet_iff.mp hb]
      rw [knotSig_revInv_of_even hcross, Int.cast_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at hsym
  linarith

private theorem three_mul_card_twoBridgeSet_even {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℝ) * ((twoBridgeSet (2 * m)).card : ℝ) = (4 : ℝ) ^ (m - 1) - 1 := by
  have hZ := card_twoBridgeSet_closed_form (c := 2 * m) (by omega)
  have hR : (3 : ℝ) * ((twoBridgeSet (2 * m)).card : ℝ) =
      (2 : ℝ) ^ (2 * m - 2) - (-1 : ℝ) ^ (2 * m) := by
    exact_mod_cast hZ
  have hpow2 : (2 : ℝ) ^ (2 * m - 2) = (4 : ℝ) ^ (m - 1) := by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul]
    norm_num
  have hpow1 : (-1 : ℝ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  linarith

private theorem three_mul_card_twoBridgeSet_odd {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℝ) * ((twoBridgeSet (2 * m + 1)).card : ℝ) = (2 : ℝ) ^ (2 * m - 1) + 1 := by
  have hZ := card_twoBridgeSet_closed_form (c := 2 * m + 1) (by omega)
  have hR : (3 : ℝ) * ((twoBridgeSet (2 * m + 1)).card : ℝ) =
      (2 : ℝ) ^ (2 * m + 1 - 2) - (-1 : ℝ) ^ (2 * m + 1) := by
    exact_mod_cast hZ
  have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
  have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hsub, hpow1] at hR
  linarith

private theorem card_twoBridgeSet_pos {c : ℕ} (hc : 3 ≤ c) :
    0 < (twoBridgeSet c).card := by
  rw [card_twoBridgeSet_eq_jacobsthal (by omega)]
  exact jacobsthal_pos (by omega)

private theorem card_twoBridgeK_pos {c : ℕ} (hc : 3 ≤ c) :
    0 < (twoBridgeK c).card := by
  have h2 := two_mul_card_twoBridgeK c
  have hT := card_twoBridgeSet_pos hc
  omega

/-! ### 2. Exact Closed-Form Moments and Variances for Even `c = 2 * m` (`m ≥ 2`) -/

/-- For even crossing number `2 * m` (`m ≥ 2`), the signature mean over `T(2 * m)` vanishes. -/
theorem sigMeanT_even {m : ℕ} (hm : 2 ≤ m) : sigMeanT (2 * m) = 0 := by
  have hne : ((twoBridgeSet (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  rw [sigMeanT_def, div_eq_iff hne, zero_mul]
  exact sum_sig_twoBridgeSet_of_even ⟨m, by omega⟩

/-- For even crossing number `2 * m` (`m ≥ 2`), the Burnside-averaged signature mean over
`K(2 * m)` vanishes. -/
theorem sigMeanK_even {m : ℕ} (hm : 2 ≤ m) : sigMeanK (2 * m) = 0 := by
  have hne : ((twoBridgeK (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeK_pos (by omega))).ne'
  rw [sigMeanK_def, div_eq_iff hne, zero_mul]
  have hterm :
      ∀ σ ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
        (σ : ℝ) * avgKnotSigCount (2 * m) σ =
          (1 / 2 : ℝ) * ((σ : ℝ) * (sigCount (2 * m) σ : ℝ)) := by
    intro σ _
    rw [avgKnotSigCount_def, palSigCount_of_even ⟨m, by omega⟩]
    split_ifs with hσ
    · subst hσ; simp
    · push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← sum_twoBridgeSet_eq_sum_sigCount (2 * m) (fun σ ↦ (σ : ℝ)),
    sum_sig_twoBridgeSet_of_even ⟨m, by omega⟩, mul_zero]

private theorem sum_choose_centered_int (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (2 * (r : ℤ) - (n : ℤ)) * (Nat.choose n r : ℤ) = 0 := by
  have hrefl :
      ∑ r ∈ Finset.range (n + 1), (2 * (r : ℤ) - (n : ℤ)) * (Nat.choose n r : ℤ) =
        ∑ r ∈ Finset.range (n + 1), -((2 * (r : ℤ) - (n : ℤ)) * (Nat.choose n r : ℤ)) := by
    refine Finset.sum_bij (fun r _ ↦ n - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hle : r ≤ n := by omega
      rw [Nat.choose_symm hle]
      have hsub : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Int.ofNat_sub hle
      rw [hsub]
      ring
  rw [Finset.sum_neg_distrib] at hrefl
  linarith

private theorem sum_choose_succ_split (n : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range (n + 2), f r * (Nat.choose (n + 1) r : ℤ) =
      (∑ r ∈ Finset.range (n + 1), f r * (Nat.choose n r : ℤ)) +
        (∑ r ∈ Finset.range (n + 1), f (r + 1) * (Nat.choose n r : ℤ)) := by
  rw [Finset.sum_range_succ' (fun r ↦ f r * (Nat.choose (n + 1) r : ℤ)) (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hpascal :
      ∑ r ∈ Finset.range (n + 1), f (r + 1) * (Nat.choose (n + 1) (r + 1) : ℤ) =
        (∑ r ∈ Finset.range (n + 1), f (r + 1) * (Nat.choose n r : ℤ)) +
          (∑ r ∈ Finset.range (n + 1), f (r + 1) * (Nat.choose n (r + 1) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hpascal]
  have hshift :
      ∑ r ∈ Finset.range (n + 1), f (r + 1) * (Nat.choose n (r + 1) : ℤ) + f 0 =
        ∑ r ∈ Finset.range (n + 1), f r * (Nat.choose n r : ℤ) := by
    rw [Finset.sum_range_succ (fun r ↦ f (r + 1) * (Nat.choose n (r + 1) : ℤ)) n,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero, add_zero,
      Finset.sum_range_succ' (fun r ↦ f r * (Nat.choose n r : ℤ)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  linarith

/-- Integer centered second moment of the symmetric binomial distribution:
`∑_{r=0}^n (2 r - n)^2 C(n, r) = n * 2^n`. -/
theorem sum_choose_centered_sq_int (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (2 * (r : ℤ) - (n : ℤ)) ^ 2 * (Nat.choose n r : ℤ) =
      (n : ℤ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_choose_succ_split n (fun r ↦ (2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2),
      ← Finset.sum_add_distrib]
    have hcomb :
        ∑ r ∈ Finset.range (n + 1),
            ((2 * (r : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 * (Nat.choose n r : ℤ) +
              (2 * ((r + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 * (Nat.choose n r : ℤ)) =
          2 * (∑ r ∈ Finset.range (n + 1), (2 * (r : ℤ) - (n : ℤ)) ^ 2 * (Nat.choose n r : ℤ)) +
            2 * (∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring
    have hsumC : (∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℤ)) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hcomb, ih, hsumC]
    push_cast
    ring

/-- Real centered second moment of the even-order symmetric binomial distribution `Bin(2 k, 1 / 2)`.
-/
theorem sum_choose_even_centered_sq (k : ℕ) :
    ∑ r ∈ Finset.range (2 * k + 1),
        ((2 * (r : ℤ) - 2 * (k : ℤ)) ^ 2 : ℝ) * (Nat.choose (2 * k) r : ℝ) =
      (2 * (k : ℝ)) * (4 : ℝ) ^ k := by
  have hZ := sum_choose_centered_sq_int (2 * k)
  have hR :
      ∑ r ∈ Finset.range (2 * k + 1),
          ((2 * (r : ℤ) - ((2 * k : ℕ) : ℤ)) ^ 2 : ℝ) * (Nat.choose (2 * k) r : ℝ) =
        ((2 * k : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) := by
    exact_mod_cast hZ
  have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
    rw [pow_mul]
    norm_num
  simpa [h4, Nat.cast_mul, Nat.cast_ofNat] using hR

private theorem sum_two_mul_four_pow {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (m - 1), (2 * (k : ℝ)) * (4 : ℝ) ^ k =
      (2 * (3 * (m : ℝ) - 7) * (4 : ℝ) ^ (m - 1) + 8) / 9 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h1 : m = 1
    · subst h1
      norm_num
    · have hm2 : 2 ≤ m := by omega
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, ih hm2]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast, pow_succ]
      push_cast
      ring

private theorem sum_twoBridgeSet_even_eq_sum_half (m : ℕ) (f : ℤ → ℝ) :
    ∑ b ∈ twoBridgeSet (2 * m), f (knotSig b) =
      ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f (2 * n) * (sigCount (2 * m) (2 * n) : ℝ) := by
  rw [sum_twoBridgeSet_eq_sum_sigCount]
  have hsub :
      (Finset.Icc (-(m : ℤ)) (m : ℤ)).image (fun n : ℤ ↦ 2 * n) ⊆
        Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  · intro σ hσ hnot
    rw [Finset.mem_Icc] at hσ
    by_cases hev : Even σ
    · exfalso
      rcases hev with ⟨n, rfl⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · have hodd : Odd σ := Int.not_even_iff_odd.mp hev
      rw [sigCount_eq_zero_of_odd hodd, Nat.cast_zero, mul_zero]

/-- Exact closed-form second moment sum of `knotSig` over `T(2 * m)` (`m ≥ 2`). -/
theorem sum_sq_sig_twoBridgeSet_even {m : ℕ} (hm : 2 ≤ m) :
    ∑ b ∈ twoBridgeSet (2 * m), ((knotSig b : ℝ) ^ 2) =
      (2 * (3 * (m : ℝ) - 7) * (4 : ℝ) ^ (m - 1) + 8) / 9 := by
  rw [sum_twoBridgeSet_even_eq_sum_half m (fun σ ↦ (σ : ℝ) ^ 2)]
  have hexpand :
      ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          ((2 * n : ℤ) : ℝ) ^ 2 * (sigCount (2 * m) (2 * n) : ℝ) =
        ∑ k ∈ Finset.range (m - 1),
          ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            ((2 * n : ℤ) : ℝ) ^ 2 *
              (if 0 ≤ (k : ℤ) + n then (Nat.choose (2 * k) ((k : ℤ) + n).toNat : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sigCount_even_eq_sum_k hm n, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hexpand]
  have hinner :
      ∀ k ∈ Finset.range (m - 1),
        ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            ((2 * n : ℤ) : ℝ) ^ 2 *
              (if 0 ≤ (k : ℤ) + n then (Nat.choose (2 * k) ((k : ℤ) + n).toNat : ℝ) else 0) =
          (2 * (k : ℝ)) * (4 : ℝ) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← sum_choose_even_centered_sq k]
    have hsub :
        (Finset.range (2 * k + 1)).image (fun r : ℕ ↦ (r : ℤ) - (k : ℤ)) ⊆
          Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnn : 0 ≤ (k : ℤ) + ((r : ℤ) - (k : ℤ)) := by omega
      have htoNat : ((k : ℤ) + ((r : ℤ) - (k : ℤ))).toNat = r := by omega
      simp only [hnn, ↓reduceIte, htoNat]
      push_cast
      ring
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn
      split_ifs with hnn
      · have hgt : 2 * k < ((k : ℤ) + n).toNat := by
          by_contra hle
          apply hnot
          refine Finset.mem_image.mpr
            ⟨((k : ℤ) + n).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
      · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner, sum_two_mul_four_pow hm]

/-- Exact closed-form signature variance over `T(2 * m)` (`m ≥ 2`). -/
theorem sigVarT_even_eq {m : ℕ} (hm : 2 ≤ m) :
    sigVarT (2 * m) =
      (2 * (m : ℝ) - 5) + 1 / 3 + 2 * ((m : ℝ) - 1) / ((4 : ℝ) ^ (m - 1) - 1) := by
  rw [sigVarT_def, sigMeanT_even hm]
  simp only [sub_zero]
  rw [sum_sq_sig_twoBridgeSet_even hm]
  have hcard3 := three_mul_card_twoBridgeSet_even (m := m) (by omega)
  have hcard_pos : (0 : ℝ) < ((twoBridgeSet (2 * m)).card : ℝ) :=
    Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
  have hcard_ne : ((twoBridgeSet (2 * m)).card : ℝ) ≠ 0 := hcard_pos.ne'
  have hden_ne : (4 : ℝ) ^ (m - 1) - 1 ≠ 0 := by linarith
  have hcard_eq : ((twoBridgeSet (2 * m)).card : ℝ) = ((4 : ℝ) ^ (m - 1) - 1) / 3 := by
    linarith
  rw [hcard_eq]
  field_simp [hden_ne]
  ring

/-- Exact scaling relation between `sigVarK (2 * m)` and `sigVarT (2 * m)` for even crossing
numbers `2 * m` (`m ≥ 2`). -/
theorem sigVarK_even_eq {m : ℕ} (hm : 2 ≤ m) :
    sigVarK (2 * m) =
      (((twoBridgeSet (2 * m)).card : ℝ) / (2 * ((twoBridgeK (2 * m)).card : ℝ))) *
        sigVarT (2 * m) := by
  rw [sigVarK_def, sigMeanK_even hm, sigVarT_def, sigMeanT_even hm]
  simp only [sub_zero]
  have hnum :
      ∑ σ ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
          (σ : ℝ) ^ 2 * avgKnotSigCount (2 * m) σ =
        (1 / 2 : ℝ) * ∑ b ∈ twoBridgeSet (2 * m), (knotSig b : ℝ) ^ 2 := by
    have hterm :
        ∀ σ ∈ Finset.Icc (-((2 * m : ℕ) : ℤ)) ((2 * m : ℕ) : ℤ),
          (σ : ℝ) ^ 2 * avgKnotSigCount (2 * m) σ =
            (1 / 2 : ℝ) * ((σ : ℝ) ^ 2 * (sigCount (2 * m) σ : ℝ)) := by
      intro σ _
      rw [avgKnotSigCount_def, palSigCount_of_even ⟨m, by omega⟩]
      split_ifs with hσ
      · subst hσ; simp
      · push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      ← sum_twoBridgeSet_eq_sum_sigCount (2 * m) (fun σ ↦ (σ : ℝ) ^ 2)]
  rw [hnum]
  have hT_ne : ((twoBridgeSet (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  have hK_ne : ((twoBridgeK (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeK_pos (by omega))).ne'
  field_simp [hT_ne, hK_ne]

/-- For even crossing number `2 * m` (`m ≥ 2`), the Burnside-averaged variance `sigVarK (2 * m)`
equals the genuine quotient second moment of `absKnotSig` over `twoBridgeK (2 * m)`. -/
theorem sigVarK_even_eq_absKnotSig {m : ℕ} (hm : 2 ≤ m) :
    sigVarK (2 * m) =
      (∑ K ∈ twoBridgeK (2 * m), ((absKnotSig K : ℝ) ^ 2)) /
        ((twoBridgeK (2 * m)).card : ℝ) := by
  have hsum :
      ∑ b ∈ twoBridgeSet (2 * m), (knotSig b : ℝ) ^ 2 =
        2 * ∑ K ∈ twoBridgeK (2 * m), (absKnotSig K : ℝ) ^ 2 := by
    rw [Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk twoBridgeSetoid)
        (t := twoBridgeK (2 * m)) (fun b hb ↦ mem_twoBridgeK_iff.mpr ⟨b, hb, rfl⟩)]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rcases mem_twoBridgeK_iff.mp hK with ⟨b₀, hb₀, rfl⟩
    have hrev_mem : revInv b₀ ∈ twoBridgeSet (2 * m) := revInv_mem_twoBridgeSet_iff.mpr hb₀
    have hfiber :
        (twoBridgeSet (2 * m)).filter
            (fun b ↦ Quotient.mk twoBridgeSetoid b = Quotient.mk twoBridgeSetoid b₀) =
          {b₀, revInv b₀} := by
      ext b
      simp only [Finset.mem_filter, twoBridgeKnot_mk_eq_iff, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl; exacts [hb₀, hrev_mem], h⟩⟩
    rw [hfiber, absKnotSig_mk]
    have hcross : Even (KnotTheory.TwoBridge.evenCFCrossing b₀.val) := by
      rw [mem_twoBridgeSet_iff.mp hb₀]
      exact ⟨m, by omega⟩
    have hsq_abs : ((knotSig b₀).natAbs : ℝ) ^ 2 = (knotSig b₀ : ℝ) ^ 2 := by
      simp
    by_cases hfix : revInv b₀ = b₀
    · have hpair : ({b₀, revInv b₀} : Finset KnotTheory.TwoBridge.PosHeadEvenCF) = {b₀} := by
        simp [hfix]
      have hzero : knotSig b₀ = 0 := knotSig_eq_zero_of_pal_of_even hcross hfix
      rw [hpair, Finset.sum_singleton, hsq_abs, hzero]
      norm_num
    · have hne : b₀ ≠ revInv b₀ := fun h ↦ hfix h.symm
      rw [Finset.sum_pair hne, knotSig_revInv_of_even hcross, Int.cast_neg, neg_sq, hsq_abs]
      ring
  rw [sigVarK_even_eq hm, sigVarT_def, sigMeanT_even hm]
  simp only [sub_zero]
  rw [hsum]
  have hT_ne : ((twoBridgeSet (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  have hK_ne : ((twoBridgeK (2 * m)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeK_pos (by omega))).ne'
  field_simp [hT_ne, hK_ne]

/-! ### 3. Exact Closed-Form Moments and Variances for Odd `c = 2 * m + 1` (`m ≥ 1`) -/

private theorem sum_odd_add_even_eq_choose {m : ℕ} (hm : 1 ≤ m) (f : ℤ → ℝ) :
    (∑ b ∈ twoBridgeSet (2 * m + 1), f (knotSig b)) +
      (∑ b ∈ twoBridgeSet (2 * m + 2), f (knotSig b)) =
      ∑ k ∈ Finset.range (2 * m),
        f (2 * (k : ℤ) - 2 * (m : ℤ) + 2) * (Nat.choose (2 * m - 1) k : ℝ) := by
  rw [sum_twoBridgeSet_eq_sum_sigCount (2 * m + 1) f,
    sum_twoBridgeSet_eq_sum_sigCount (2 * m + 2) f]
  have hext :
      ∑ σ ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ)) ((2 * m + 1 : ℕ) : ℤ),
          f σ * (sigCount (2 * m + 1) σ : ℝ) =
        ∑ σ ∈ Finset.Icc (-((2 * m + 2 : ℕ) : ℤ)) ((2 * m + 2 : ℕ) : ℤ),
          f σ * (sigCount (2 * m + 1) σ : ℝ) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
    intro σ hσ hnot
    rw [Finset.mem_Icc] at hσ hnot
    rw [sigCount_eq_zero_of_lt_natAbs (by omega), Nat.cast_zero, mul_zero]
  rw [hext, ← Finset.sum_add_distrib]
  have hcombine :
      ∑ σ ∈ Finset.Icc (-((2 * m + 2 : ℕ) : ℤ)) ((2 * m + 2 : ℕ) : ℤ),
          (f σ * (sigCount (2 * m + 1) σ : ℝ) + f σ * (sigCount (2 * m + 2) σ : ℝ)) =
        ∑ σ ∈ Finset.Icc (-((2 * m + 2 : ℕ) : ℤ)) ((2 * m + 2 : ℕ) : ℤ),
          f σ * ((sigCount (2 * m + 1) σ + sigCount (2 * m + 2) σ : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    push_cast
    ring
  rw [hcombine]
  have hsub :
      (Finset.range (2 * m)).image (fun k : ℕ ↦ 2 * (k : ℤ) - 2 * (m : ℤ) + 2) ⊆
        Finset.Icc (-((2 * m + 2 : ℕ) : ℤ)) ((2 * m + 2 : ℕ) : ℤ) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sigCount_odd_add_even_eq_choose hm k]
  · intro σ hσ hnot
    rw [Finset.mem_Icc] at hσ
    by_cases hodd : Odd σ
    · rw [sigCount_eq_zero_of_odd hodd, sigCount_eq_zero_of_odd hodd]
      simp
    · have hev : Even σ := Int.not_odd_iff_even.mp hodd
      by_cases hlt : σ < 2 - 2 * (m : ℤ)
      · rw [sigCount_odd_add_even_eq_zero_of_lt hm hlt, Nat.cast_zero, mul_zero]
      · rcases hev with ⟨q, rfl⟩
        have hge : 2 - 2 * (m : ℤ) ≤ q + q := by omega
        set k : ℕ := (q + (m : ℤ) - 1).toNat
        have hk_eq : q + q = 2 * (k : ℤ) - 2 * (m : ℤ) + 2 := by omega
        have hk_ge : 2 * m ≤ k := by
          by_contra hlt_k
          apply hnot
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk_eq.symm⟩
        rw [hk_eq, sigCount_odd_add_even_eq_choose hm k,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Exact sum of knot signatures over `T(2 * m + 1)` (`m ≥ 1`). -/
theorem sum_sig_twoBridgeSet_odd {m : ℕ} (hm : 1 ≤ m) :
    ∑ b ∈ twoBridgeSet (2 * m + 1), (knotSig b : ℝ) = (2 : ℝ) ^ (2 * m - 1) := by
  have hsum := sum_odd_add_even_eq_choose hm (fun σ ↦ (σ : ℝ))
  have hev : ∑ b ∈ twoBridgeSet (2 * m + 2), (knotSig b : ℝ) = 0 :=
    sum_sig_twoBridgeSet_of_even ⟨m + 1, by omega⟩
  rw [hev, add_zero] at hsum
  rw [hsum]
  set n : ℕ := 2 * m - 1
  have hn : 2 * m = n + 1 := by omega
  rw [hn]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
          ((2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) : ℝ) * (Nat.choose n k : ℝ) =
        (∑ k ∈ Finset.range (n + 1), ((2 * (k : ℤ) - (n : ℤ)) : ℝ) * (Nat.choose n k : ℝ)) +
          (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hZ : (2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) = (2 * (k : ℤ) - (n : ℤ)) + 1 := by omega
    rw [hZ]
    push_cast
    ring
  have hcent :
      ∑ k ∈ Finset.range (n + 1), ((2 * (k : ℤ) - (n : ℤ)) : ℝ) * (Nat.choose n k : ℝ) = 0 := by
    exact_mod_cast sum_choose_centered_int n
  have hbin : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsplit, hcent, hbin, zero_add]

/-- Exact mean of the knot signature over `T(2 * m + 1)` (`m ≥ 1`). -/
theorem sigMeanT_odd_eq {m : ℕ} (hm : 1 ≤ m) :
    sigMeanT (2 * m + 1) = 3 - 1 / ((twoBridgeSet (2 * m + 1)).card : ℝ) := by
  rw [sigMeanT_def, sum_sig_twoBridgeSet_odd hm]
  have hcard3 := three_mul_card_twoBridgeSet_odd hm
  have hcard_ne : ((twoBridgeSet (2 * m + 1)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  have hpow : (2 : ℝ) ^ (2 * m - 1) = 3 * ((twoBridgeSet (2 * m + 1)).card : ℝ) - 1 := by
    linarith
  rw [hpow]
  field_simp [hcard_ne]

/-- Exact closed-form second moment sum of `knotSig` over `T(2 * m + 1)` (`m ≥ 1`). -/
theorem sum_sq_sig_twoBridgeSet_odd {m : ℕ} (hm : 1 ≤ m) :
    ∑ b ∈ twoBridgeSet (2 * m + 1), ((knotSig b : ℝ) ^ 2) =
      ((3 * (m : ℝ) + 8) * (4 : ℝ) ^ m - 8) / 9 := by
  have hsum := sum_odd_add_even_eq_choose hm (fun σ ↦ (σ : ℝ) ^ 2)
  set n : ℕ := 2 * m - 1
  have hn : 2 * m = n + 1 := by omega
  have hrhs :
      ∑ k ∈ Finset.range (2 * m),
          ((2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) : ℝ) ^ 2 * (Nat.choose (2 * m - 1) k : ℝ) =
        (m : ℝ) * (4 : ℝ) ^ m := by
    change ∑ k ∈ Finset.range (2 * m),
        ((2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) : ℝ) ^ 2 * (Nat.choose n k : ℝ) = _
    rw [hn]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) : ℝ) ^ 2 * (Nat.choose n k : ℝ) =
          (∑ k ∈ Finset.range (n + 1),
              ((2 * (k : ℤ) - (n : ℤ)) ^ 2 : ℝ) * (Nat.choose n k : ℝ)) +
            2 * (∑ k ∈ Finset.range (n + 1),
              ((2 * (k : ℤ) - (n : ℤ)) : ℝ) * (Nat.choose n k : ℝ)) +
            (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hZ : (2 * (k : ℤ) - 2 * (m : ℤ) + 2 : ℤ) = (2 * (k : ℤ) - (n : ℤ)) + 1 := by omega
      rw [hZ]
      push_cast
      ring
    have hsq :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * (k : ℤ) - (n : ℤ)) ^ 2 : ℝ) * (Nat.choose n k : ℝ) =
          (n : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast sum_choose_centered_sq_int n
    have hcent :
        ∑ k ∈ Finset.range (n + 1), ((2 * (k : ℤ) - (n : ℤ)) : ℝ) * (Nat.choose n k : ℝ) = 0 := by
      exact_mod_cast sum_choose_centered_int n
    have hbin : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hsplit, hsq, hcent, hbin]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ n = (4 : ℝ) ^ m := by
      calc
        (2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by rw [pow_succ']
        _ = (2 : ℝ) ^ (2 * m) := by rw [hn]
        _ = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have hnR : (n : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hn.symm
    calc
      (n : ℝ) * (2 : ℝ) ^ n + 2 * 0 + (2 : ℝ) ^ n
          = ((n : ℝ) + 1) * (2 : ℝ) ^ n := by ring
      _ = (2 * (m : ℝ)) * (2 : ℝ) ^ n := by rw [hnR]
      _ = (m : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ n) := by ring
      _ = (m : ℝ) * (4 : ℝ) ^ m := by rw [hpow]
  have hev :
      ∑ b ∈ twoBridgeSet (2 * m + 2), ((knotSig b : ℝ) ^ 2) =
        (2 * (3 * (m : ℝ) - 4) * (4 : ℝ) ^ m + 8) / 9 := by
    have h := sum_sq_sig_twoBridgeSet_even (m := m + 1) (by omega)
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, show m + 1 - 1 = m by omega] at h
    rw [h]
    push_cast
    ring
  rw [hrhs, hev] at hsum
  linarith

/-- Exact closed-form signature variance over `T(2 * m + 1)` (`m ≥ 1`). -/
theorem sigVarT_odd_eq {m : ℕ} (hm : 1 ≤ m) :
    sigVarT (2 * m + 1) =
      ((2 * m + 1 : ℕ) : ℝ) - 5 + 1 / 3 +
        (10 - 2 * (m : ℝ)) / (3 * ((twoBridgeSet (2 * m + 1)).card : ℝ)) -
        1 / ((twoBridgeSet (2 * m + 1)).card : ℝ) ^ 2 := by
  have hcard_ne : ((twoBridgeSet (2 * m + 1)).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))).ne'
  rw [sigVarT_def, sigMeanT_def,
    sum_sq_sub_mean_div (twoBridgeSet (2 * m + 1)) (fun b ↦ (knotSig b : ℝ)) hcard_ne,
    ← sigMeanT_def, sigMeanT_odd_eq hm, sum_sq_sig_twoBridgeSet_odd hm]
  have hcard3 := three_mul_card_twoBridgeSet_odd hm
  have h4m : (4 : ℝ) ^ m = 6 * ((twoBridgeSet (2 * m + 1)).card : ℝ) - 2 := by
    have hpow : (4 : ℝ) ^ m = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      calc
        (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
        _ = (2 : ℝ) ^ ((2 * m - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 2 * (2 : ℝ) ^ (2 * m - 1) := by rw [pow_succ']
    linarith
  rw [h4m]
  push_cast
  field_simp [hcard_ne]
  ring

/-! ### 4. Asymptotic Resolution of the Section 5 Variance Conjecture -/

private theorem sq_add_one_le_four_pow {k : ℕ} (hk : 1 ≤ k) :
    k ^ 2 + 1 ≤ 4 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst h0; norm_num
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hstep : (k + 1) ^ 2 + 1 ≤ 4 * (k ^ 2 + 1) := by nlinarith
      rw [pow_succ' 4 k]
      exact le_trans hstep (Nat.mul_le_mul_left 4 hih)

private theorem sq_le_two_pow_odd_add_one {m : ℕ} (hm : 1 ≤ m) :
    m ^ 2 ≤ 2 ^ (2 * m - 1) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst h0; norm_num
    · by_cases h1 : m = 1
      · subst h1; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hih := ih (by omega)
        have hpow : 2 ^ (2 * (m + 1) - 1) = 4 * 2 ^ (2 * m - 1) := by
          rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]
          ring
        have hstep : (m + 1) ^ 2 + 3 ≤ 4 * m ^ 2 := by nlinarith
        rw [hpow]
        omega

/-- Even subsequence limit: `Var_{T(2 m)} - (2 m - 5) → 1 / 3` as `m → ∞`. -/
theorem tendsto_sigVarT_sub_even :
    Tendsto (fun m : ℕ ↦ sigVarT (2 * m) - ((2 * m : ℕ) : ℝ) + 5) atTop (𝓝 (1 / 3 : ℝ)) := by
  have herr : Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) - 1) / ((4 : ℝ) ^ (m - 1) - 1)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ (2 : ℝ) / ((m - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_sub_atTop_nat 1)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      have hnum : 0 ≤ 2 * ((m : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hden : 0 < (4 : ℝ) ^ (m - 1) - 1 := by
        have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact div_nonneg hnum hden.le
    · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
      set k : ℕ := m - 1
      have hk1 : 1 ≤ k := by omega
      have hkR : (k : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k - 1 := by
        have hnat : (k : ℝ) ^ 2 + 1 ≤ (4 : ℝ) ^ k := by
          exact_mod_cast sq_add_one_le_four_pow hk1
        linarith
      have hden_pos : 0 < (4 : ℝ) ^ k - 1 := by nlinarith
      rw [← hkR, div_le_div_iff₀ hden_pos hkpos]
      nlinarith
  have hlim :
      Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) + 2 * ((m : ℝ) - 1) / ((4 : ℝ) ^ (m - 1) - 1))
        atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add herr
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  rw [sigVarT_even_eq hm]
  push_cast
  ring

/-- Odd subsequence limit: `Var_{T(2 m + 1)} - (2 m + 1 - 5) → 1 / 3` as `m → ∞`. -/
theorem tendsto_sigVarT_sub_odd :
    Tendsto (fun m : ℕ ↦ sigVarT (2 * m + 1) - ((2 * m + 1 : ℕ) : ℝ) + 5)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have h1 :
      Tendsto (fun m : ℕ ↦ (10 - 2 * (m : ℝ)) / (3 * ((twoBridgeSet (2 * m + 1)).card : ℝ)))
        atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ (12 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard3 := three_mul_card_twoBridgeSet_odd hm
    have hsq : (m : ℝ) ^ 2 ≤ 3 * ((twoBridgeSet (2 * m + 1)).card : ℝ) := by
      have hnat : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m - 1) + 1 := by
        exact_mod_cast sq_le_two_pow_odd_add_one hm
      linarith
    have hden_pos : 0 < 3 * ((twoBridgeSet (2 * m + 1)).card : ℝ) := by nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hmpos]
    have habs : |10 - 2 * (m : ℝ)| ≤ 12 * (m : ℝ) := by
      rw [abs_le]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      constructor <;> linarith
    nlinarith
  have h2 :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((twoBridgeSet (2 * m + 1)).card : ℝ) ^ 2)
        atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ (9 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop 1] with m _
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
      have hcard3 := three_mul_card_twoBridgeSet_odd hm
      have hsq : (m : ℝ) ^ 2 ≤ 3 * ((twoBridgeSet (2 * m + 1)).card : ℝ) := by
        have hnat : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m - 1) + 1 := by
          exact_mod_cast sq_le_two_pow_odd_add_one hm
        linarith
      have hcard_pos : (0 : ℝ) < ((twoBridgeSet (2 * m + 1)).card : ℝ) :=
        Nat.cast_pos.mpr (card_twoBridgeSet_pos (by omega))
      rw [div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hmpos]
      have hsq2 : (m : ℝ) ^ 4 ≤ 9 * ((twoBridgeSet (2 * m + 1)).card : ℝ) ^ 2 := by nlinarith
      have h1pow : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
      have hm_le : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
        calc
          (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
          _ ≤ (m : ℝ) * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1pow hmpos.le
          _ = (m : ℝ) ^ 4 := by ring
      linarith
  have hlim :
      Tendsto (fun m : ℕ ↦
          (1 / 3 : ℝ) +
            (10 - 2 * (m : ℝ)) / (3 * ((twoBridgeSet (2 * m + 1)).card : ℝ)) -
            1 / ((twoBridgeSet (2 * m + 1)).card : ℝ) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa only [add_zero, sub_zero] using ((tendsto_const_nhds (x := (1 / 3 : ℝ))).add h1).sub h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [sigVarT_odd_eq hm]
  ring

/-- As `c → ∞`, the excess signature variance `Var_{T(c)} - (c - 5)` converges to `1 / 3`. -/
theorem tendsto_sigVarT_sub_linear :
    Tendsto (fun c : ℕ ↦ sigVarT c - ((c : ℝ) - 5)) atTop (𝓝 (1 / 3 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp tendsto_sigVarT_sub_even) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp tendsto_sigVarT_sub_odd) ε hε
  refine ⟨2 * max N₁ N₂ + 1, fun c hc ↦ ?_⟩
  rcases Nat.even_or_odd c with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have hm : N₁ ≤ m := by omega
    rw [show sigVarT (2 * m) - (((2 * m : ℕ) : ℝ) - 5) =
        sigVarT (2 * m) - ((2 * m : ℕ) : ℝ) + 5 by ring]
    exact hN₁ m hm
  · have hm : N₂ ≤ m := by omega
    rw [show sigVarT (2 * m + 1) - (((2 * m + 1 : ℕ) : ℝ) - 5) =
        sigVarT (2 * m + 1) - ((2 * m + 1 : ℕ) : ℝ) + 5 by ring]
    exact hN₂ m hm

/-! ### 5. Concrete Variance Values and Counterexamples -/

/-- For every even crossing number `2 * m ≥ 6`, the signature variance over `K(2 * m)` is strictly
smaller than the signature variance over `T(2 * m)`. -/
theorem sigVarK_even_lt_sigVarT_even {m : ℕ} (hm : 3 ≤ m) :
    sigVarK (2 * m) < sigVarT (2 * m) := by
  rw [sigVarK_even_eq (by omega)]
  have hvar_pos : 0 < sigVarT (2 * m) := by
    rw [sigVarT_even_eq (by omega)]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h4 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfrac : 0 ≤ 2 * ((m : ℝ) - 1) / ((4 : ℝ) ^ (m - 1) - 1) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  have hpal_pos : 0 < (twoBridgePalindromes (2 * m)).card := by
    rw [card_twoBridgePalindromes_even (by omega)]
    exact jacobsthal_pos (by omega)
  have h2K := two_mul_card_twoBridgeK (2 * m)
  have hK_pos : (0 : ℝ) < 2 * ((twoBridgeK (2 * m)).card : ℝ) := by
    have : 0 < (twoBridgeK (2 * m)).card := card_twoBridgeK_pos (by omega)
    positivity
  have hratio_lt :
      ((twoBridgeSet (2 * m)).card : ℝ) / (2 * ((twoBridgeK (2 * m)).card : ℝ)) < 1 := by
    rw [div_lt_one hK_pos]
    have hlt : (twoBridgeSet (2 * m)).card < 2 * (twoBridgeK (2 * m)).card := by omega
    exact_mod_cast hlt
  nlinarith

/-- At crossing number `c = 6`, `Var_{T(6)} = 8 / 5` while `Var_{K(6)} = 4 / 3`, so the two
variances are distinct. -/
theorem sigVar_six_counterexample :
    sigVarT 6 = 8 / 5 ∧ sigVarK 6 = 4 / 3 ∧ sigVarK 6 ≠ sigVarT 6 := by
  have hT6 : sigVarT 6 = 8 / 5 := by
    have h := sigVarT_even_eq (m := 3) (by omega)
    norm_num at h ⊢
    exact h
  have hK6 : sigVarK 6 = 4 / 3 := by
    have h := sigVarK_even_eq (m := 3) (by omega)
    have hcardT : (twoBridgeSet 6).card = 5 := card_twoBridgeSet_six
    have hcardP : (twoBridgePalindromes 6).card = 1 := by
      have hp := card_twoBridgePalindromes_even (m := 3) (by omega)
      norm_num [jacobsthal_add_two] at hp
      exact hp
    have h2K := two_mul_card_twoBridgeK 6
    have hcardK : (twoBridgeK 6).card = 3 := by omega
    norm_num [hT6, hcardT, hcardK] at h ⊢
    exact h
  exact ⟨hT6, hK6, by rw [hT6, hK6]; norm_num⟩

/-- Exact signature variance over `T(6)`: `Var_{T(6)} = 8 / 5`. -/
theorem sigVarT_six : sigVarT 6 = 8 / 5 :=
  sigVar_six_counterexample.1

/-- Exact signature variance over `T(8)`: `Var_{T(8)} = 24 / 7`. -/
theorem sigVarT_eight : sigVarT 8 = 24 / 7 := by
  have h := sigVarT_even_eq (m := 4) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(10)`: `Var_{T(10)} = 456 / 85`. -/
theorem sigVarT_ten : sigVarT 10 = 456 / 85 := by
  have h := sigVarT_even_eq (m := 5) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(12)`: `Var_{T(12)} = 2504 / 341`. -/
theorem sigVarT_twelve : sigVarT 12 = 2504 / 341 := by
  have h := sigVarT_even_eq (m := 6) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(14)`: `Var_{T(14)} = 4248 / 455`. -/
theorem sigVarT_fourteen : sigVarT 14 = 4248 / 455 := by
  have h := sigVarT_even_eq (m := 7) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(16)`: `Var_{T(16)} = 61896 / 5461`. -/
theorem sigVarT_sixteen : sigVarT 16 = 61896 / 5461 := by
  have h := sigVarT_even_eq (m := 8) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(18)`: `Var_{T(18)} = 291272 / 21845`. -/
theorem sigVarT_eighteen : sigVarT 18 = 291272 / 21845 := by
  have h := sigVarT_even_eq (m := 9) (by omega)
  norm_num at h ⊢
  exact h

/-- Exact signature variance over `T(20)`: `Var_{T(20)} = 148872 / 9709`. -/
theorem sigVarT_twenty : sigVarT 20 = 148872 / 9709 := by
  have h := sigVarT_even_eq (m := 10) (by omega)
  norm_num at h ⊢
  exact h

/-- Divisibility check for `455`: `455 ∣ |T(14)| = 1365`, whereas `455` does not divide
`|T(16)| = 5461`, `|T(18)| = 21845`, or `|T(20)| = 87381`. -/
theorem card_twoBridgeSet_not_dvd_455 :
    455 ∣ (twoBridgeSet 14).card ∧ ¬ (455 ∣ (twoBridgeSet 16).card) ∧
      ¬ (455 ∣ (twoBridgeSet 18).card) ∧ ¬ (455 ∣ (twoBridgeSet 20).card) := by
  have h14 : (twoBridgeSet 14).card = 1365 := by
    have h := card_twoBridgeSet_closed_form (c := 14) (by omega)
    norm_num at h
    omega
  have h16 : (twoBridgeSet 16).card = 5461 := by
    have h := card_twoBridgeSet_closed_form (c := 16) (by omega)
    norm_num at h
    omega
  have h18 : (twoBridgeSet 18).card = 21845 := by
    have h := card_twoBridgeSet_closed_form (c := 18) (by omega)
    norm_num at h
    omega
  have h20 : (twoBridgeSet 20).card = 87381 := by
    have h := card_twoBridgeSet_closed_form (c := 20) (by omega)
    norm_num at h
    omega
  rw [h14, h16, h18, h20]
  decide

/-- Strict upper bounds for even signature variances at `c = 16, 18, 20`: `Var_{T(16)} < 11.335`,
`Var_{T(18)} < 13.334`, and `Var_{T(20)} < 15.334`. -/
theorem sigVarT_table3_disproof :
    sigVarT 16 < 11.335 ∧ sigVarT 18 < 13.334 ∧ sigVarT 20 < 15.334 := by
  rw [sigVarT_sixteen, sigVarT_eighteen, sigVarT_twenty]
  norm_num

/-- Exact signature variance over `T(7)`: `Var_{T(7)} = 296 / 121`. -/
theorem sigVarT_seven : sigVarT 7 = 296 / 121 := by
  have h := sigVarT_odd_eq (m := 3) (by omega)
  have hc : (twoBridgeSet 7).card = 11 := by
    have hz := card_twoBridgeSet_closed_form (c := 7) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(9)`: `Var_{T(9)} = 8040 / 1849`. -/
theorem sigVarT_nine : sigVarT 9 = 8040 / 1849 := by
  have h := sigVarT_odd_eq (m := 4) (by omega)
  have hc : (twoBridgeSet 9).card = 43 := by
    have hz := card_twoBridgeSet_closed_form (c := 9) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(11)`: `Var_{T(11)} = 185192 / 29241`. -/
theorem sigVarT_eleven : sigVarT 11 = 185192 / 29241 := by
  have h := sigVarT_odd_eq (m := 5) (by omega)
  have hc : (twoBridgeSet 11).card = 171 := by
    have hz := card_twoBridgeSet_closed_form (c := 11) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(13)`: `Var_{T(13)} = 3886952 / 466489`. -/
theorem sigVarT_thirteen : sigVarT 13 = 3886952 / 466489 := by
  have h := sigVarT_odd_eq (m := 6) (by omega)
  have hc : (twoBridgeSet 13).card = 683 := by
    have hz := card_twoBridgeSet_closed_form (c := 13) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(15)`: `Var_{T(15)} = 77066088 / 7458361`. -/
theorem sigVarT_fifteen : sigVarT 15 = 77066088 / 7458361 := by
  have h := sigVarT_odd_eq (m := 7) (by omega)
  have hc : (twoBridgeSet 15).card = 2731 := by
    have hz := card_twoBridgeSet_closed_form (c := 15) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(17)`: `Var_{T(17)} = 1471491944 / 119311929`. -/
theorem sigVarT_seventeen : sigVarT 17 = 1471491944 / 119311929 := by
  have h := sigVarT_odd_eq (m := 8) (by omega)
  have hc : (twoBridgeSet 17).card = 10923 := by
    have hz := card_twoBridgeSet_closed_form (c := 17) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Exact signature variance over `T(19)`: `Var_{T(19)} = 27360833384 / 1908903481`. -/
theorem sigVarT_nineteen : sigVarT 19 = 27360833384 / 1908903481 := by
  have h := sigVarT_odd_eq (m := 9) (by omega)
  have hc : (twoBridgeSet 19).card = 43691 := by
    have hz := card_twoBridgeSet_closed_form (c := 19) (by omega)
    norm_num at hz
    omega
  norm_num [hc] at h ⊢
  exact h

/-- Strict upper bounds for odd signature variances at `c = 7, 15, 17, 19`: `Var_{T(7)} < 2.447`,
`Var_{T(15)} < 10.333`, `Var_{T(17)} < 12.334`, and `Var_{T(19)} < 14.334`. -/
theorem sigVarT_table4_disproof :
    sigVarT 7 < 2.447 ∧ sigVarT 15 < 10.333 ∧ sigVarT 17 < 12.334 ∧ sigVarT 19 < 14.334 := by
  rw [sigVarT_seven, sigVarT_fifteen, sigVarT_seventeen, sigVarT_nineteen]
  norm_num

/-- At `c = 6, σ = 2`, the Burnside-averaged count `(s(6, 2) + s_p(6, 2)) / 2` equals `1 / 2`,
which is not an integer. -/
theorem avgKnotSigCount_six_two_not_int : avgKnotSigCount 6 2 = 1 / 2 := by
  rw [avgKnotSigCount_def, sigCount_six, palSigCount_of_even ⟨3, rfl⟩]
  norm_num

/-- At `m = 2, t = 0`, the negated threshold `(t / 2) √(2 m + 1) - m + 1 = -1` yields
`binCum 3 (-1) = 0`, whereas the shifted threshold `(t / 2) √(2 m + 1) + m - 1 = 1` yields
`binCum 3 1 = 4 = s(5, ≤ 0) + s(6, ≤ 0)`. -/
theorem odd_binCum_threshold_counterexample :
    binCum (2 * 2 - 1) ((0 / 2) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) - (2 : ℝ) + 1) = 0 ∧
      binCum (2 * 2 - 1) ((0 / 2) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) + (2 : ℝ) - 1) = 4 ∧
      cumSigCount 5 0 + cumSigCount 6 0 = 4 := by
  have h1 : binCum (2 * 2 - 1) ((0 / 2) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) - (2 : ℝ) + 1) = 0 := by
    have hlt : (0 / 2 : ℝ) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) - (2 : ℝ) + 1 < 0 := by norm_num
    exact binCum_of_neg hlt
  have h2 : binCum (2 * 2 - 1) ((0 / 2) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) + (2 : ℝ) - 1) = 4 := by
    have heq : (0 / 2 : ℝ) * Real.sqrt ((2 * 2 + 1 : ℕ) : ℝ) + (2 : ℝ) - 1 = ((1 : ℕ) : ℝ) := by
      norm_num
    rw [heq, binCum_eq_sum_range_add_one]
    decide
  have h5 : cumSigCount 5 0 = 0 := by
    rw [cumSigCount_eq_sum_sigCount]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hle : (σ : ℝ) ≤ 0 := (Finset.mem_filter.mp hσ).2
    have hleZ : σ ≤ 0 := by exact_mod_cast hle
    rw [sigCount_five]
    split_ifs <;> omega
  have h6 : cumSigCount 6 0 = 4 := by
    rw [cumSigCount_eq_sum_sigCount]
    have hfilt :
        @Finset.filter ℤ (fun σ : ℤ ↦ (σ : ℝ) ≤ 0) (fun _ ↦ Classical.propDecidable _)
            (Finset.Icc (-(6 : ℤ)) (6 : ℤ)) =
          Finset.Icc (-6 : ℤ) 0 := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        have hleZ : σ ≤ 0 := by exact_mod_cast h.2
        exact ⟨h.1.1, hleZ⟩
      · intro h
        exact ⟨⟨h.1, by omega⟩, by exact_mod_cast h.2⟩
    simp only [Nat.cast_ofNat]
    rw [hfilt]
    have hcongr :
        ∑ σ ∈ Finset.Icc (-6 : ℤ) 0, sigCount 6 σ =
          ∑ σ ∈ Finset.Icc (-6 : ℤ) 0,
            (if σ = -2 then 1 else if σ = 0 then 3 else if σ = 2 then 1 else 0) :=
      Finset.sum_congr rfl fun σ _ ↦ sigCount_six σ
    rw [hcongr]
    decide
  exact ⟨h1, h2, by omega⟩

end Papers.arxiv_2604_21107
