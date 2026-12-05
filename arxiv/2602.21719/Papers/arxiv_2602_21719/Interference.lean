module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni J. Takalo, "Prime-Weighted
   Interference Patterns Inspired by the Euler Product", arXiv:2602.21719,
   https://arxiv.org/abs/2602.21719. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21719.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Prime-Weighted Interference Model: Destructive Interference and Zero-Like Crossings

This module formalizes the destructive-interference analysis and zero-like crossing existence
results for the prime-weighted cosine superposition `S_{P,x}(t)` and phase-referenced signal
`W_{N,x}(t)` from Jouni J. Takalo, *Prime-Weighted Interference Patterns Inspired by the Euler
Product* (`arXiv:2602.21719`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_21719.cos_mul_log_eq_neg_one_iff`: exact condition for a single prime
  mode `cos (t * log p)` to attain its minimum `-1`.
* `Papers.arxiv_2602_21719.ne_of_cos_mul_log_eq_neg_one`: distinct primes cannot simultaneously
  attain `-1` at the same time `t`.
* `Papers.arxiv_2602_21719.strict_gt_neg_sum_of_card_primesLE_ge_two`: strict lower bound
  above the negative amplitude sum for `P ≥ 3`.
* `Papers.arxiv_2602_21719.rawPrimeCosSignal_le_of_phase_alignment` and
  `Papers.arxiv_2602_21719.phaseReferencedSignal_le_of_phase_alignment`: quantitative
  destructive-interference upper bounds from subset phase alignment.
* `Papers.arxiv_2602_21719.exists_gt_simultaneous_phase_alignment`,
  `Papers.arxiv_2602_21719.exists_gt_rawPrimeCosSignal_neg`, and
  `Papers.arxiv_2602_21719.exists_gt_rawPrimeCosSignal_pos`: unconditional Kronecker
  simultaneous alignment giving arbitrarily large negative and positive excursions for all `P ≥ 2`
  and `x`.
* `Papers.arxiv_2602_21719.exists_gt_isZeroLikeCrossing_rawPrimeCosSignal` and
  `Papers.arxiv_2602_21719.infinite_isZeroLikeCrossing_rawPrimeCosSignal`: unconditional
  existence of infinitely many genuine zero-like crossings for every `P ≥ 2` and `x`.
* `Papers.arxiv_2602_21719.isZeroLikeCrossing_rawPrimeCosSignal_two` and
  `Papers.arxiv_2602_21719.exists_isZeroLikeCrossing_rawPrimeCosSignal_three_in_Ioo`: explicit
  crossings for `P = 2` and `P = 3`.

## Source correspondence

* Section 3 (lines 94–110, Proposition 1) of `Manuscript_1.tex`:
  single-prime cosine minima, non-coincidence across distinct primes, quantitative phase-alignment
  well bounds, and unconditional Kronecker crossing mechanism.
* Section 6.1 and Figure 1 (lines 176–188) of `Manuscript_1.tex`:
  phase-referenced destructive-interference bound `phaseReferencedSignal_le_of_phase_alignment`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2602_21719

section ArithmeticLogIndependence

private lemma not_dvd_prod_of_prime_zero {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    {p : ℕ} (hp : p.Prime) {f : ℕ → ℕ} (hf : f p = 0) :
    ¬ p ∣ ∏ r ∈ S, r ^ f r := by
  classical
  induction S using Finset.induction with
  | empty => simpa using hp.not_dvd_one
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with ha | hs
    · by_cases hap : a = p
      · subst hap
        rw [hf, pow_zero] at ha
        exact hp.not_dvd_one ha
      · have hpa : p ∣ a := hp.dvd_of_dvd_pow ha
        have ha_prime := hS a (Finset.mem_insert_self a s)
        exact hap ((Nat.prime_dvd_prime_iff_eq hp ha_prime).mp hpa).symm
    · exact ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)) hs

private lemma eq_zero_of_sum_int_mul_log_eq_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a : ℕ → ℤ} (hsum : ∑ p ∈ S, (a p : ℝ) * Real.log (p : ℝ) = 0) :
    ∀ p ∈ S, a p = 0 := by
  let A : ℕ := ∏ p ∈ S, p ^ (a p).toNat
  let B : ℕ := ∏ p ∈ S, p ^ (-a p).toNat
  have hA_pos : 0 < A := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
  have hB_pos : 0 < B := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
  have hlogA : Real.log (A : ℝ) = ∑ p ∈ S, ((a p).toNat : ℝ) * Real.log (p : ℝ) := by
    have hcast : (A : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (a p).toNat := by
      simp [A, Nat.cast_prod, Nat.cast_pow]
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)
  have hlogB : Real.log (B : ℝ) = ∑ p ∈ S, ((-a p).toNat : ℝ) * Real.log (p : ℝ) := by
    have hcast : (B : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (-a p).toNat := by
      simp [B, Nat.cast_prod, Nat.cast_pow]
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.log_pow]
    · intro p hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)
  have hlog_eq : Real.log (A : ℝ) = Real.log (B : ℝ) := by
    rw [← sub_eq_zero, hlogA, hlogB, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) hsum
    have hsplit : (a p : ℝ) = ((a p).toNat : ℝ) - ((-a p).toNat : ℝ) := by
      exact_mod_cast (show a p = (a p).toNat - (-a p).toNat by omega)
    rw [hsplit]
    ring
  have hAB : A = B := by
    have hreal : (A : ℝ) = (B : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hA_pos))
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hB_pos)) hlog_eq
    exact_mod_cast hreal
  intro p hp
  by_contra hap
  rcases lt_or_gt_of_ne hap with hneg | hpos
  · have hpos_neg : 0 < (-a p).toNat := by omega
    have hzero : (a p).toNat = 0 := by omega
    have hdvdB : p ∣ B :=
      dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
    rw [← hAB] at hdvdB
    exact not_dvd_prod_of_prime_zero hS (hS p hp) hzero hdvdB
  · have hpos_pos : 0 < (a p).toNat := by omega
    have hzero : (-a p).toNat = 0 := by omega
    have hdvdA : p ∣ A :=
      dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
    rw [hAB] at hdvdA
    exact not_dvd_prod_of_prime_zero hS (hS p hp) hzero hdvdA

end ArithmeticLogIndependence

section SinglePrimeMinima

/-- Exact time locations where a single prime cosine component `cos (t * log p)` attains its
minimum `-1`. -/
theorem cos_mul_log_eq_neg_one_iff_eq_div {p : ℕ} (hp : p.Prime) {t : ℝ} :
    Real.cos (t * Real.log (p : ℝ)) = -1 ↔
      ∃ k : ℤ, t = (2 * (k : ℝ) - 1) * Real.pi / Real.log (p : ℝ) := by
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [Real.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [eq_div_iff hlog]
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have hk' : t * Real.log (p : ℝ) = (2 * (k : ℝ) - 1) * Real.pi := (eq_div_iff hlog).mp hk
    push_cast
    linarith

/-- A single prime cosine component `cos (t * log p)` equals `-1` iff `t * log p` is an odd
integer multiple of `π`. -/
theorem cos_mul_log_eq_neg_one_iff {p : ℕ} (hp : p.Prime) {t : ℝ} :
    Real.cos (t * Real.log (p : ℝ)) = -1 ↔
      ∃ k : ℤ, t * Real.log (p : ℝ) = (2 * (k : ℝ) - 1) * Real.pi := by
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [cos_mul_log_eq_neg_one_iff_eq_div hp]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k, (eq_div_iff hlog).mp hk⟩
  · exact ⟨k, (eq_div_iff hlog).mpr hk⟩

/-- Distinct primes cannot simultaneously attain their cosine minimum `-1` at the same `t`. -/
theorem ne_of_cos_mul_log_eq_neg_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} (hpt : Real.cos (t * Real.log (p : ℝ)) = -1) :
    Real.cos (t * Real.log (q : ℝ)) ≠ -1 := by
  intro hqt
  obtain ⟨k₁, hk₁⟩ := (cos_mul_log_eq_neg_one_iff hp).mp hpt
  obtain ⟨k₂, hk₂⟩ := (cos_mul_log_eq_neg_one_iff hq).mp hqt
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul] at hk₁
    have hodd : (2 * (k₁ : ℝ) - 1) ≠ 0 := by exact_mod_cast (by omega : 2 * k₁ - 1 ≠ 0)
    exact mul_ne_zero hodd Real.pi_ne_zero hk₁.symm
  have hrel : ((2 * k₂ - 1 : ℤ) : ℝ) * Real.log (p : ℝ) +
      ((-(2 * k₁ - 1) : ℤ) : ℝ) * Real.log (q : ℝ) = 0 := by
    have hmul : t * (((2 * k₂ - 1 : ℤ) : ℝ) * Real.log (p : ℝ) +
        ((-(2 * k₁ - 1) : ℤ) : ℝ) * Real.log (q : ℝ)) = 0 := by
      push_cast
      calc
        t * ((2 * (k₂ : ℝ) - 1) * Real.log (p : ℝ) + -(2 * (k₁ : ℝ) - 1) * Real.log (q : ℝ))
            = (2 * (k₂ : ℝ) - 1) * (t * Real.log (p : ℝ)) -
                (2 * (k₁ : ℝ) - 1) * (t * Real.log (q : ℝ)) := by ring
        _ = (2 * (k₂ : ℝ) - 1) * ((2 * (k₁ : ℝ) - 1) * Real.pi) -
              (2 * (k₁ : ℝ) - 1) * ((2 * (k₂ : ℝ) - 1) * Real.pi) := by rw [hk₁, hk₂]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left ht_ne
  let S : Finset ℕ := {p, q}
  let a : ℕ → ℤ := fun r ↦ if r = p then 2 * k₂ - 1 else -(2 * k₁ - 1)
  have hS : ∀ r ∈ S, r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hp
    · rw [Finset.mem_singleton.mp hr']
      exact hq
  have hsum : ∑ r ∈ S, (a r : ℝ) * Real.log (r : ℝ) = 0 := by
    rw [Finset.sum_pair hpq]
    simpa [a, hpq.symm] using hrel
  have hap : a p = 0 := eq_zero_of_sum_int_mul_log_eq_zero hS hsum p (Finset.mem_insert_self p {q})
  simp only [a, ↓reduceIte] at hap
  omega

/-- For `P ≥ 3`, the raw prime cosine signal is strictly greater than the negative sum of prime
weights at every time `t`. -/
theorem strict_gt_neg_sum_of_card_primesLE_ge_two {P : ℝ} (hP : 3 ≤ P) (x t : ℝ) :
    -∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) < rawPrimeCosSignal P x t := by
  rw [rawPrimeCosSignal_def, ← Finset.sum_neg_distrib]
  have h3le : 3 ≤ ⌊P⌋₊ := (Nat.le_floor_iff' (by norm_num)).2 (by norm_num; exact hP)
  have h2mem : 2 ∈ Nat.primesLE ⌊P⌋₊ := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have h3mem : 3 ∈ Nat.primesLE ⌊P⌋₊ := Nat.mem_primesLE.mpr ⟨h3le, Nat.prime_three⟩
  have hle : ∀ p ∈ Nat.primesLE ⌊P⌋₊,
      -((p : ℝ) ^ (-x)) ≤ (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) := by
    intro p _
    have hw : 0 ≤ (p : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg p) (-x)
    nlinarith [Real.neg_one_le_cos (t * Real.log (p : ℝ))]
  have hlt_of_ne {p : ℕ} (hp_pos : 0 < (p : ℝ) ^ (-x))
      (hne : Real.cos (t * Real.log (p : ℝ)) ≠ -1) :
      -((p : ℝ) ^ (-x)) < (p : ℝ) ^ (-x) * Real.cos (t * Real.log (p : ℝ)) := by
    have hgt : -1 < Real.cos (t * Real.log (p : ℝ)) :=
      lt_of_le_of_ne (Real.neg_one_le_cos _) hne.symm
    nlinarith
  by_cases h2 : Real.cos (t * Real.log (2 : ℝ)) = -1
  · have h3 : Real.cos (t * Real.log (3 : ℝ)) ≠ -1 :=
      ne_of_cos_mul_log_eq_neg_one Nat.prime_two Nat.prime_three (by decide) h2
    exact Finset.sum_lt_sum hle ⟨3, h3mem, hlt_of_ne (Real.rpow_pos_of_pos (by norm_num) _) h3⟩
  · exact Finset.sum_lt_sum hle ⟨2, h2mem, hlt_of_ne (Real.rpow_pos_of_pos (by norm_num) _) h2⟩

end SinglePrimeMinima

section QuantitativeWell

private lemma cos_le_neg_cos_of_abs_sub_le {θ δ : ℝ} {k : ℤ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi) (hθ : |θ - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ) :
    Real.cos θ ≤ -Real.cos δ := by
  let u : ℝ := θ - (2 * (k : ℝ) - 1) * Real.pi
  have hθ_eq : θ = (u - Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    dsimp [u]
    ring
  have hcos : Real.cos θ = -Real.cos |u| := by
    rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi, Real.cos_abs]
  rw [hcos, neg_le_neg_iff]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg u, hθ.trans hδ⟩ ⟨hδ0, hδ⟩ hθ

/-- Quantitative destructive-interference well bound for `rawPrimeCosSignal` when a subset `A` of
primes is aligned within `δ ≤ π` of odd multiples of `π`. -/
theorem rawPrimeCosSignal_le_of_phase_alignment {P x t₀ δ : ℝ} {A : Finset ℕ}
    (hA : A ⊆ Nat.primesLE ⌊P⌋₊) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi)
    (halign : ∀ p ∈ A, ∃ k : ℤ, |t₀ * Real.log (p : ℝ) - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ) :
    rawPrimeCosSignal P x t₀ ≤
      -Real.cos δ * (∑ p ∈ A, (p : ℝ) ^ (-x)) + ∑ p ∈ Nat.primesLE ⌊P⌋₊ \ A, (p : ℝ) ^ (-x) := by
  rw [rawPrimeCosSignal_def, ← Finset.sum_sdiff hA]
  have h1 : ∑ p ∈ Nat.primesLE ⌊P⌋₊ \ A, (p : ℝ) ^ (-x) * Real.cos (t₀ * Real.log (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE ⌊P⌋₊ \ A, (p : ℝ) ^ (-x) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))
      (Real.cos_le_one _)
  have h2 : ∑ p ∈ A, (p : ℝ) ^ (-x) * Real.cos (t₀ * Real.log (p : ℝ)) ≤
      -Real.cos δ * ∑ p ∈ A, (p : ℝ) ^ (-x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨k, hk⟩ := halign p hp
    have hcos : Real.cos (t₀ * Real.log (p : ℝ)) ≤ -Real.cos δ :=
      cos_le_neg_cos_of_abs_sub_le hδ0 hδ hk
    have hw : 0 ≤ (p : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg p) (-x)
    nlinarith
  linarith

/-- Quantitative destructive-interference well bound for `phaseReferencedSignal` when a subset `A`
of primes has phase difference aligned within `δ ≤ π` of odd multiples of `π`. -/
theorem phaseReferencedSignal_le_of_phase_alignment {N x t₀ δ : ℝ} {θ : ℝ → ℝ} {A : Finset ℕ}
    (hA : A ⊆ Nat.primesLE ⌊N⌋₊) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi)
    (halign : ∀ p ∈ A,
      ∃ k : ℤ, |θ t₀ - t₀ * Real.log (p : ℝ) - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ) :
    phaseReferencedSignal N x θ t₀ ≤
      -2 * Real.cos δ * (∑ p ∈ A, (p : ℝ) ^ (-x)) +
        2 * ∑ p ∈ Nat.primesLE ⌊N⌋₊ \ A, (p : ℝ) ^ (-x) := by
  rw [phaseReferencedSignal_def, ← Finset.sum_sdiff hA]
  have h1 : ∑ p ∈ Nat.primesLE ⌊N⌋₊ \ A,
      (p : ℝ) ^ (-x) * Real.cos (θ t₀ - t₀ * Real.log (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE ⌊N⌋₊ \ A, (p : ℝ) ^ (-x) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))
      (Real.cos_le_one _)
  have h2 : ∑ p ∈ A, (p : ℝ) ^ (-x) * Real.cos (θ t₀ - t₀ * Real.log (p : ℝ)) ≤
      -Real.cos δ * ∑ p ∈ A, (p : ℝ) ^ (-x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨k, hk⟩ := halign p hp
    have hcos : Real.cos (θ t₀ - t₀ * Real.log (p : ℝ)) ≤ -Real.cos δ :=
      cos_le_neg_cos_of_abs_sub_le hδ0 hδ hk
    have hw : 0 ≤ (p : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg p) (-x)
    nlinarith
  linarith

/-- If an aligned subset `A` dominates the unaligned complement in weighted cosine bound, then
`rawPrimeCosSignal P x t₀` is strictly negative. -/
theorem rawPrimeCosSignal_neg_of_phase_alignment {P x t₀ δ : ℝ} {A : Finset ℕ}
    (hA : A ⊆ Nat.primesLE ⌊P⌋₊) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.pi)
    (halign : ∀ p ∈ A, ∃ k : ℤ, |t₀ * Real.log (p : ℝ) - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ)
    (hdom : ∑ p ∈ Nat.primesLE ⌊P⌋₊ \ A, (p : ℝ) ^ (-x) <
      Real.cos δ * ∑ p ∈ A, (p : ℝ) ^ (-x)) :
    rawPrimeCosSignal P x t₀ < 0 := by
  have hle := rawPrimeCosSignal_le_of_phase_alignment (x := x) hA hδ0 hδ halign
  linarith

end QuantitativeWell

section KroneckerInterference

private lemma exists_gt_prime_log_phase_alignment (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (θ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t₀ > T, ∀ p ∈ S, ∃ k : ℤ,
      |t₀ * Real.log (p : ℝ) - 2 * Real.pi * ((k : ℝ) + θ p)| ≤ ε := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have hq_notMem : q ∉ S := fun hqS ↦ by
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hqS
    omega
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq_prime.one_lt)
  let ι := {p : ℕ // p ∈ S}
  let α : ι → ℝ := fun i ↦ Real.log (i.1 : ℝ) / Real.log (q : ℝ)
  have hα : ∀ x : ℤ × (ι → ℤ), (x.1 : ℝ) + ∑ i : ι, (x.2 i : ℝ) * α i = 0 → x = 0 := by
    intro x hx
    have hx' : (x.1 : ℝ) * Real.log (q : ℝ) +
        ∑ i : ι, (x.2 i : ℝ) * Real.log (i.1 : ℝ) = 0 := by
      have hmul := congrArg (· * Real.log (q : ℝ)) hx
      simp only [zero_mul, add_mul, Finset.sum_mul, α] at hmul
      refine Eq.trans ?_ hmul
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hlogq_pos.ne']
    let a : ℕ → ℤ := fun p ↦ if hp : p ∈ S then x.2 ⟨p, hp⟩ else if p = q then x.1 else 0
    have hT_prime : ∀ p ∈ insert q S, p.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hq_prime
      · exact hS p hpS
    have hsum_zero : ∑ p ∈ insert q S, (a p : ℝ) * Real.log (p : ℝ) = 0 := by
      rw [Finset.sum_insert hq_notMem]
      have haq : a q = x.1 := by simp [a, hq_notMem]
      have hsub : ∑ p ∈ S, (a p : ℝ) * Real.log (p : ℝ) =
          ∑ i : ι, (x.2 i : ℝ) * Real.log (i.1 : ℝ) := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [a, i.2]
      rw [haq, hsub]
      exact hx'
    have hall_zero := eq_zero_of_sum_int_mul_log_eq_zero hT_prime hsum_zero
    have hx1 : x.1 = 0 := by
      have h0 := hall_zero q (Finset.mem_insert_self q S)
      simpa [a, hq_notMem] using h0
    have hx2 : x.2 = 0 := by
      ext i
      have h0 := hall_zero i.1 (Finset.mem_insert_of_mem i.2)
      simpa [a, i.2] using h0
    exact Prod.ext hx1 hx2
  have hε' : 0 < ε / (2 * Real.pi) := div_pos hε (by positivity)
  have hinf := TauCeti.kronecker_approximation_nat hα (fun i : ι ↦ θ i.1) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (T * Real.log (q : ℝ) / (2 * Real.pi))
  obtain ⟨n, ⟨x, hx⟩, hn⟩ := hinf.exists_gt N
  let t₀ : ℝ := (2 * Real.pi / Real.log (q : ℝ)) * (n : ℝ)
  have ht0 : T < t₀ := by
    have hNn : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    have hTlt : T * Real.log (q : ℝ) / (2 * Real.pi) < (n : ℝ) := hN.trans hNn
    have hpos_scale : 0 < 2 * Real.pi / Real.log (q : ℝ) := div_pos (by positivity) hlogq_pos
    calc
      T = (2 * Real.pi / Real.log (q : ℝ)) * (T * Real.log (q : ℝ) / (2 * Real.pi)) := by
          field_simp [hlogq_pos.ne', Real.pi_ne_zero]
      _ < (2 * Real.pi / Real.log (q : ℝ)) * (n : ℝ) :=
          mul_lt_mul_of_pos_left hTlt hpos_scale
  refine ⟨t₀, ht0, fun p hp ↦ ?_⟩
  refine ⟨x ⟨p, hp⟩, ?_⟩
  have hbound := hx ⟨p, hp⟩
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hmul : (2 * Real.pi) * |α ⟨p, hp⟩ * n - x ⟨p, hp⟩ - θ p| ≤ ε := by
    calc
      (2 * Real.pi) * |α ⟨p, hp⟩ * n - x ⟨p, hp⟩ - θ p|
          ≤ (2 * Real.pi) * (ε / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hbound h2pi_pos.le
      _ = ε := mul_div_cancel₀ ε h2pi_pos.ne'
  rw [← abs_of_pos h2pi_pos, ← abs_mul] at hmul
  convert hmul using 2
  dsimp [t₀, α]
  field_simp [hlogq_pos.ne']
  ring

/-- For every cutoff `P`, tolerance `δ > 0`, and threshold `T`, there exists `t₀ > T` at which
every prime `p ≤ P` simultaneously lies within `δ` of an odd multiple of `π`. -/
theorem exists_gt_simultaneous_phase_alignment (P : ℝ) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ t₀ > T, ∀ p ∈ Nat.primesLE ⌊P⌋₊,
      ∃ k : ℤ, |t₀ * Real.log (p : ℝ) - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ := by
  obtain ⟨t₀, ht₀, halign⟩ := exists_gt_prime_log_phase_alignment (Nat.primesLE ⌊P⌋₊)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun _ ↦ 1 / 2) hδ T
  refine ⟨t₀, ht₀, fun p hp ↦ ?_⟩
  obtain ⟨k, hk⟩ := halign p hp
  refine ⟨k + 1, ?_⟩
  convert hk using 2
  push_cast
  ring

/-- For every cutoff `P`, exponent `x`, tolerance `0 < δ ≤ π`, and threshold `T`, there exists
`t₀ > T` producing a destructive-interference excursion at least `-cos δ` times the total weight
sum. -/
theorem exists_gt_rawPrimeCosSignal_le_neg_cos_mul {P : ℝ} (x : ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi) (T : ℝ) :
    ∃ t₀ > T,
      rawPrimeCosSignal P x t₀ ≤ -Real.cos δ * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) := by
  obtain ⟨t₀, ht₀, halign⟩ := exists_gt_simultaneous_phase_alignment P hδ0 T
  refine ⟨t₀, ht₀, ?_⟩
  have hbound := rawPrimeCosSignal_le_of_phase_alignment (x := x)
    (Subset.rfl : Nat.primesLE ⌊P⌋₊ ⊆ _) hδ0.le hδ halign
  simpa using hbound

/-- For every `P ≥ 2`, `x : ℝ`, and `T : ℝ`, `rawPrimeCosSignal P x` attains strictly negative
values at arbitrarily large times `t₀ > T`. -/
theorem exists_gt_rawPrimeCosSignal_neg {P : ℝ} (hP : 2 ≤ P) (x T : ℝ) :
    ∃ t₀ > T, rawPrimeCosSignal P x t₀ < 0 := by
  have hpi3 : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  obtain ⟨t₀, ht₀, hle⟩ := exists_gt_rawPrimeCosSignal_le_neg_cos_mul (P := P) x
    (δ := Real.pi / 3) (by positivity) hpi3 T
  refine ⟨t₀, ht₀, lt_of_le_of_lt hle ?_⟩
  rw [Real.cos_pi_div_three, ← rawPrimeCosSignal_zero_time]
  have hpos : 0 < rawPrimeCosSignal P x 0 := rawPrimeCosSignal_zero_time_pos hP x
  linarith

/-- For every `P ≥ 2`, `x : ℝ`, and `T : ℝ`, `rawPrimeCosSignal P x` attains strictly positive
values at arbitrarily large times `t₁ > T`. -/
theorem exists_gt_rawPrimeCosSignal_pos {P : ℝ} (hP : 2 ≤ P) (x T : ℝ) :
    ∃ t₁ > T, 0 < rawPrimeCosSignal P x t₁ := by
  obtain ⟨t₁, ht₁, halign⟩ := exists_gt_prime_log_phase_alignment (Nat.primesLE ⌊P⌋₊)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun _ ↦ 0) (ε := Real.pi / 3) (by positivity) T
  refine ⟨t₁, ht₁, ?_⟩
  have hge : (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) ≤
      rawPrimeCosSignal P x t₁ := by
    rw [rawPrimeCosSignal_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨k, hk⟩ := halign p hp
    let u : ℝ := t₁ * Real.log (p : ℝ) - (k : ℝ) * (2 * Real.pi)
    have hu_abs : |u| ≤ Real.pi / 3 := by
      simpa [u, mul_comm, mul_assoc, mul_left_comm] using hk
    have hcos_eq : Real.cos (t₁ * Real.log (p : ℝ)) = Real.cos |u| := by
      have harg : t₁ * Real.log (p : ℝ) = u + (k : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_abs]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (t₁ * Real.log (p : ℝ)) := by
      rw [hcos_eq, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
        (by linarith [Real.pi_pos]) hu_abs
    have hw : 0 ≤ (p : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg p) (-x)
    nlinarith
  rw [← rawPrimeCosSignal_zero_time] at hge
  have hpos : 0 < rawPrimeCosSignal P x 0 := rawPrimeCosSignal_zero_time_pos hP x
  linarith

end KroneckerInterference

section UniversalZeroLikeCrossings

/-- For every cutoff `P ≥ 2`, exponent `x : ℝ`, and threshold `T : ℝ`, `rawPrimeCosSignal P x`
admits a genuine zero-like crossing at some `t₀ > T`. -/
theorem exists_gt_isZeroLikeCrossing_rawPrimeCosSignal {P : ℝ} (hP : 2 ≤ P) (x T : ℝ) :
    ∃ t₀ > T, IsZeroLikeCrossing (rawPrimeCosSignal P x) t₀ := by
  let S : Finset ℕ := Nat.primesLE ⌊P⌋₊
  let W : ℝ := ∑ p ∈ S, (p : ℝ) ^ (-x)
  let L : ℝ := ∑ p ∈ S, (p : ℝ) ^ (-x) * Real.log (p : ℝ)
  have h2le : 2 ≤ ⌊P⌋₊ := (Nat.le_floor_iff' (by norm_num)).2 (by norm_num; exact hP)
  have h2mem : 2 ∈ S := Nat.mem_primesLE.mpr ⟨h2le, Nat.prime_two⟩
  have hW_pos : 0 < W := by
    simpa [W, S, rawPrimeCosSignal_zero_time] using rawPrimeCosSignal_zero_time_pos hP x
  have hL_pos : 0 < L := by
    refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨2, h2mem, ?_⟩
    · have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
      have hlog : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-x)) hlog
    · exact mul_pos (Real.rpow_pos_of_pos (by norm_num) (-x)) (Real.log_pos (by norm_num))
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  let h : ℝ := Real.pi / (6 * Real.log P)
  have hh_pos : 0 < h := by positivity
  let ε : ℝ := min (Real.pi / 6) ((L * h) / (4 * W))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_pi6 : ε ≤ Real.pi / 6 := min_le_left _ _
  have hεW : ε * W ≤ L * h / 4 := by
    calc
      ε * W ≤ ((L * h) / (4 * W)) * W :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hW_pos.le
      _ = L * h / 4 := by field_simp [hW_pos.ne']
  obtain ⟨t_star, ht_star, halign⟩ := exists_gt_prime_log_phase_alignment S
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun _ ↦ 1 / 4) hε_pos (T + h)
  have hval_star : |rawPrimeCosSignal P x t_star| ≤ L * h / 4 := by
    rw [rawPrimeCosSignal_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ p ∈ S, |(p : ℝ) ^ (-x) * Real.cos (t_star * Real.log (p : ℝ))|
          ≤ ∑ p ∈ S, (p : ℝ) ^ (-x) * ε := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨k, hk⟩ := halign p hp
            let v₀ : ℝ := t_star * Real.log (p : ℝ) - (Real.pi / 2 + (k : ℝ) * (2 * Real.pi))
            have hv₀ : |v₀| ≤ ε := by
              have harg : v₀ = t_star * Real.log (p : ℝ) - 2 * Real.pi * ((k : ℝ) + 1 / 4) := by
                dsimp [v₀]
                ring
              rwa [harg]
            have hcos_eq : Real.cos (t_star * Real.log (p : ℝ)) = -Real.sin v₀ := by
              have harg : t_star * Real.log (p : ℝ) =
                  (v₀ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
                dsimp [v₀]
                ring
              rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two]
            have hcos_abs : |Real.cos (t_star * Real.log (p : ℝ))| ≤ ε := by
              rw [hcos_eq, abs_neg]
              exact Real.abs_sin_le_abs.trans hv₀
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))]
            exact mul_le_mul_of_nonneg_left hcos_abs (Real.rpow_nonneg (Nat.cast_nonneg p) (-x))
      _ = ε * W := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ L * h / 4 := hεW
  have hslope_Icc : ∀ t ∈ Set.Icc (t_star - h) (t_star + h),
      rawPrimeCosSignalSlope P x t ≤ -(1 / 2 : ℝ) * L := by
    intro t ht
    rw [rawPrimeCosSignalSlope_def]
    have hsum_ge : (1 / 2 : ℝ) * L ≤
        ∑ p ∈ S, (p : ℝ) ^ (-x) * Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨k, hk⟩ := halign p hp
      let v : ℝ := (t - t_star) * Real.log (p : ℝ) +
        (t_star * Real.log (p : ℝ) - (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)))
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      have hp_le_P : (p : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le (by linarith))
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log P := Real.log_le_log hp_pos hp_le_P
      have htdiff : |t - t_star| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hv_abs : |v| ≤ Real.pi / 3 := by
        have hpart1 : |(t - t_star) * Real.log (p : ℝ)| ≤ Real.pi / 6 := by
          rw [abs_mul, abs_of_nonneg hlogp_nonneg]
          calc
            |t - t_star| * Real.log (p : ℝ) ≤ h * Real.log P :=
              mul_le_mul htdiff hlogp_le hlogp_nonneg hh_pos.le
            _ = Real.pi / 6 := by
              dsimp [h]
              field_simp [hlogP_pos.ne']
        have hpart2 : |t_star * Real.log (p : ℝ) - (Real.pi / 2 + (k : ℝ) * (2 * Real.pi))| ≤
            Real.pi / 6 := by
          have harg : t_star * Real.log (p : ℝ) - (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) =
              t_star * Real.log (p : ℝ) - 2 * Real.pi * ((k : ℝ) + 1 / 4) := by ring
          rw [harg]
          exact hk.trans hε_pi6
        calc
          |v| ≤ |(t - t_star) * Real.log (p : ℝ)| +
              |t_star * Real.log (p : ℝ) - (Real.pi / 2 + (k : ℝ) * (2 * Real.pi))| :=
            abs_add_le _ _
          _ ≤ Real.pi / 6 + Real.pi / 6 := add_le_add hpart1 hpart2
          _ = Real.pi / 3 := by ring
      have hsin_eq : Real.sin (t * Real.log (p : ℝ)) = Real.cos |v| := by
        have harg : t * Real.log (p : ℝ) = (v + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
          dsimp [v]
          ring
        rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two, Real.cos_abs]
      have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (t * Real.log (p : ℝ)) := by
        rw [hsin_eq, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg v)
          (by linarith [Real.pi_pos]) hv_abs
      have hw_nonneg : 0 ≤ (p : ℝ) ^ (-x) * Real.log (p : ℝ) :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-x)) hlogp_nonneg
      calc
        1 / 2 * ((p : ℝ) ^ (-x) * Real.log (p : ℝ))
            = (p : ℝ) ^ (-x) * Real.log (p : ℝ) * (1 / 2) := by ring
        _ ≤ (p : ℝ) ^ (-x) * Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hsin_ge hw_nonneg
    linarith
  have hmvt_left : rawPrimeCosSignal P x t_star - rawPrimeCosSignal P x (t_star - h) ≤
      (-(1 / 2 : ℝ) * L) * (t_star - (t_star - h)) := by
    refine (convex_Icc (t_star - h) (t_star + h)).image_sub_le_mul_sub_of_deriv_le
      (continuous_rawPrimeCosSignal P x).continuousOn
      (differentiable_rawPrimeCosSignal P x).differentiableOn
      (fun t ht ↦ ?_) (t_star - h) ⟨le_rfl, by linarith⟩
      t_star ⟨by linarith, by linarith⟩ (by linarith)
    rw [deriv_rawPrimeCosSignal]
    exact hslope_Icc t (interior_subset ht)
  have hmvt_right : rawPrimeCosSignal P x (t_star + h) - rawPrimeCosSignal P x t_star ≤
      (-(1 / 2 : ℝ) * L) * ((t_star + h) - t_star) := by
    refine (convex_Icc (t_star - h) (t_star + h)).image_sub_le_mul_sub_of_deriv_le
      (continuous_rawPrimeCosSignal P x).continuousOn
      (differentiable_rawPrimeCosSignal P x).differentiableOn
      (fun t ht ↦ ?_) t_star ⟨by linarith, by linarith⟩
      (t_star + h) ⟨by linarith, le_rfl⟩ (by linarith)
    rw [deriv_rawPrimeCosSignal]
    exact hslope_Icc t (interior_subset ht)
  have hstar_bounds := abs_le.mp hval_star
  have hleft_pos : 0 < rawPrimeCosSignal P x (t_star - h) := by
    have hmul : (-(1 / 2 : ℝ) * L) * (t_star - (t_star - h)) = -(1 / 2 * L * h) := by ring
    linarith [hmvt_left, hstar_bounds.1, hmul, mul_pos hL_pos hh_pos]
  have hright_neg : rawPrimeCosSignal P x (t_star + h) < 0 := by
    have hmul : (-(1 / 2 : ℝ) * L) * ((t_star + h) - t_star) = -(1 / 2 * L * h) := by ring
    linarith [hmvt_right, hstar_bounds.2, hmul, mul_pos hL_pos hh_pos]
  have hivt : (0 : ℝ) ∈ rawPrimeCosSignal P x '' Set.Icc (t_star - h) (t_star + h) := by
    refine intermediate_value_Icc' (by linarith)
      (continuous_rawPrimeCosSignal P x).continuousOn ?_
    exact ⟨hright_neg.le, hleft_pos.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := hivt
  have ht₀_ne_left : t₀ ≠ t_star - h := by
    intro h_eq
    rw [h_eq] at ht₀_zero
    linarith
  have ht₀_gt : T < t₀ := by
    have hlt : t_star - h < t₀ := lt_of_le_of_ne ht₀_mem.1 ht₀_ne_left.symm
    linarith
  have hslope_ne : rawPrimeCosSignalSlope P x t₀ ≠ 0 := by
    have hle := hslope_Icc t₀ ht₀_mem
    linarith
  exact ⟨t₀, ht₀_gt, isZeroLikeCrossing_rawPrimeCosSignal_iff.mpr ⟨ht₀_zero, hslope_ne⟩⟩

/-- For every `P ≥ 2` and `x : ℝ`, `rawPrimeCosSignal P x` has infinitely many zero-like
crossings. -/
theorem infinite_isZeroLikeCrossing_rawPrimeCosSignal {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    {t₀ : ℝ | IsZeroLikeCrossing (rawPrimeCosSignal P x) t₀}.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨t₀, ht₀_gt, ht₀_cross⟩ := exists_gt_isZeroLikeCrossing_rawPrimeCosSignal hP x M
  exact absurd (hM ht₀_cross) (not_le_of_gt ht₀_gt)

end UniversalZeroLikeCrossings

section ExplicitWitnesses

/-- At cutoff `P = 2`, the points `((2 * k + 1) * π) / (2 * log 2)` are exact zero-like crossings
of `rawPrimeCosSignal 2 x`. -/
theorem isZeroLikeCrossing_rawPrimeCosSignal_two (x : ℝ) (k : ℤ) :
    IsZeroLikeCrossing (rawPrimeCosSignal 2 x)
      (((2 * (k : ℝ) + 1) * Real.pi) / (2 * Real.log 2)) := by
  let t₀ : ℝ := ((2 * (k : ℝ) + 1) * Real.pi) / (2 * Real.log 2)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have harg : t₀ * Real.log 2 = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    dsimp [t₀]
    field_simp [hlog2]
  have hcos : Real.cos (t₀ * Real.log 2) = 0 :=
    Real.cos_eq_zero_iff.mpr ⟨k, harg⟩
  have hsig : rawPrimeCosSignal 2 x t₀ = 0 := by
    rw [rawPrimeCosSignal_two, hcos, mul_zero]
  have hsin_ne : Real.sin (t₀ * Real.log 2) ≠ 0 := by
    intro hsin
    have hsq := Real.sin_sq_add_cos_sq (t₀ * Real.log 2)
    rw [hsin, hcos] at hsq
    norm_num at hsq
  have hslope : rawPrimeCosSignalSlope 2 x t₀ ≠ 0 := by
    have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
    have hprimes : Nat.primesLE 2 = {2} := by decide
    rw [rawPrimeCosSignalSlope_def, hfloor, hprimes, Finset.sum_singleton, Nat.cast_ofNat]
    have hw : (2 : ℝ) ^ (-x) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (-x)).ne'
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hw hlog2) hsin_ne)
  exact isZeroLikeCrossing_rawPrimeCosSignal_iff.mpr ⟨hsig, hslope⟩

/-- At cutoff `P = 3`, `rawPrimeCosSignal 3 x` has a genuine zero-like crossing in the open
interval `(0, π / log 3)`. -/
theorem exists_isZeroLikeCrossing_rawPrimeCosSignal_three_in_Ioo (x : ℝ) :
    ∃ t₀ ∈ Set.Ioo 0 (Real.pi / Real.log 3), IsZeroLikeCrossing (rawPrimeCosSignal 3 x) t₀ := by
  have hfloor : ⌊(3 : ℝ)⌋₊ = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hprimes : Nat.primesLE 3 = {2, 3} := by decide
  have hsig_eq (t : ℝ) : rawPrimeCosSignal 3 x t =
      (2 : ℝ) ^ (-x) * Real.cos (t * Real.log 2) +
        (3 : ℝ) ^ (-x) * Real.cos (t * Real.log 3) := by
    rw [rawPrimeCosSignal_def, hfloor, hprimes, Finset.sum_pair (by decide)]
    norm_num
  have hslope_eq (t : ℝ) : rawPrimeCosSignalSlope 3 x t =
      -((2 : ℝ) ^ (-x) * Real.log 2 * Real.sin (t * Real.log 2) +
        (3 : ℝ) ^ (-x) * Real.log 3 * Real.sin (t * Real.log 3)) := by
    rw [rawPrimeCosSignalSlope_def, hfloor, hprimes, Finset.sum_pair (by decide)]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let t₁ : ℝ := Real.pi / Real.log 3
  have ht1_pos : 0 < t₁ := div_pos Real.pi_pos hlog3_pos
  have h0_pos : 0 < rawPrimeCosSignal 3 x 0 := rawPrimeCosSignal_zero_time_pos (by norm_num) x
  have ht1_neg : rawPrimeCosSignal 3 x t₁ < 0 := by
    rw [hsig_eq]
    have hcos3 : Real.cos (t₁ * Real.log 3) = -1 := by
      have harg : t₁ * Real.log 3 = Real.pi := by
        dsimp [t₁]
        field_simp [hlog3_pos.ne']
      rw [harg, Real.cos_pi]
    have harg2_lt : t₁ * Real.log 2 < Real.pi := by
      have hlog2_lt_log3 : Real.log 2 < Real.log 3 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      calc
        t₁ * Real.log 2 = Real.pi * (Real.log 2 / Real.log 3) := by dsimp [t₁]; ring
        _ < Real.pi * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one hlog3_pos).mpr hlog2_lt_log3) Real.pi_pos
        _ = Real.pi := mul_one _
    have harg2_gt : Real.pi / 2 < t₁ * Real.log 2 := by
      have h3_lt_4 : Real.log 3 < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have hlog3_lt_2log2 : Real.log 3 < 2 * Real.log 2 := by
        simpa [Real.log_pow] using h3_lt_4
      have hhalf_lt : 1 / 2 < Real.log 2 / Real.log 3 := by
        rw [lt_div_iff₀ hlog3_pos]
        linarith
      calc
        Real.pi / 2 = Real.pi * (1 / 2) := by ring
        _ < Real.pi * (Real.log 2 / Real.log 3) := mul_lt_mul_of_pos_left hhalf_lt Real.pi_pos
        _ = t₁ * Real.log 2 := by dsimp [t₁]; ring
    have hcos2_neg : Real.cos (t₁ * Real.log 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt harg2_gt (by linarith [Real.pi_pos])
    have hw2 : 0 < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) (-x)
    have hw3 : 0 < (3 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) (-x)
    nlinarith
  have hivt : (0 : ℝ) ∈ rawPrimeCosSignal 3 x '' Set.Icc 0 t₁ := by
    refine intermediate_value_Icc' ht1_pos.le (continuous_rawPrimeCosSignal 3 x).continuousOn ?_
    exact ⟨ht1_neg.le, h0_pos.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := hivt
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0
    rw [h0] at ht₀_zero
    linarith
  have ht₀_ne1 : t₀ ≠ t₁ := by
    intro h1
    rw [h1] at ht₀_zero
    linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 t₁ :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  have hslope_ne : rawPrimeCosSignalSlope 3 x t₀ ≠ 0 := by
    rw [hslope_eq]
    have harg3_pos : 0 < t₀ * Real.log 3 := mul_pos ht₀_Ioo.1 hlog3_pos
    have harg3_lt : t₀ * Real.log 3 < Real.pi := by
      calc
        t₀ * Real.log 3 < t₁ * Real.log 3 := mul_lt_mul_of_pos_right ht₀_Ioo.2 hlog3_pos
        _ = Real.pi := by dsimp [t₁]; field_simp [hlog3_pos.ne']
    have harg2_pos : 0 < t₀ * Real.log 2 := mul_pos ht₀_Ioo.1 hlog2_pos
    have harg2_lt : t₀ * Real.log 2 < Real.pi := by
      have hlog2_lt_log3 : Real.log 2 < Real.log 3 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      exact (mul_lt_mul_of_pos_left hlog2_lt_log3 ht₀_Ioo.1).trans harg3_lt
    have hsin2_pos : 0 < Real.sin (t₀ * Real.log 2) :=
      Real.sin_pos_of_pos_of_lt_pi harg2_pos harg2_lt
    have hsin3_pos : 0 < Real.sin (t₀ * Real.log 3) :=
      Real.sin_pos_of_pos_of_lt_pi harg3_pos harg3_lt
    have hw2 : 0 < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) (-x)
    have hw3 : 0 < (3 : ℝ) ^ (-x) := Real.rpow_pos_of_pos (by norm_num) (-x)
    have hterm2 : 0 < (2 : ℝ) ^ (-x) * Real.log 2 * Real.sin (t₀ * Real.log 2) :=
      mul_pos (mul_pos hw2 hlog2_pos) hsin2_pos
    have hterm3 : 0 < (3 : ℝ) ^ (-x) * Real.log 3 * Real.sin (t₀ * Real.log 3) :=
      mul_pos (mul_pos hw3 hlog3_pos) hsin3_pos
    linarith
  exact ⟨t₀, ht₀_Ioo, isZeroLikeCrossing_rawPrimeCosSignal_iff.mpr ⟨ht₀_zero, hslope_ne⟩⟩

/-- For every `P ≥ 2` and `x : ℝ`, the zero-phase-referenced signal
`phaseReferencedSignal P x 0` has infinitely many zero-like crossings. -/
theorem infinite_isZeroLikeCrossing_phaseReferencedSignal_zero {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    {t₀ : ℝ | IsZeroLikeCrossing (phaseReferencedSignal P x 0) t₀}.Infinite := by
  have hset : {t₀ : ℝ | IsZeroLikeCrossing (phaseReferencedSignal P x 0) t₀} =
      {t₀ : ℝ | IsZeroLikeCrossing (rawPrimeCosSignal P x) t₀} := by
    ext t₀
    exact isZeroLikeCrossing_phaseReferencedSignal_zero_iff
  rw [hset]
  exact infinite_isZeroLikeCrossing_rawPrimeCosSignal hP x

/-- Non-vacuity witness for `rawPrimeCosSignal_neg_of_phase_alignment` at every `P ≥ 2` and
`x : ℝ` with `A = Nat.primesLE ⌊P⌋₊` and `δ = π / 3`. -/
theorem exists_nondegenerate_destructive_well_witness {P : ℝ} (hP : 2 ≤ P) (x : ℝ) :
    ∃ t₀ > 0, ∃ δ > 0, ∃ A : Finset ℕ,
      A.Nonempty ∧ A ⊆ Nat.primesLE ⌊P⌋₊ ∧ δ ≤ Real.pi ∧
        (∀ p ∈ A, ∃ k : ℤ, |t₀ * Real.log (p : ℝ) - (2 * (k : ℝ) - 1) * Real.pi| ≤ δ) ∧
        (∑ p ∈ Nat.primesLE ⌊P⌋₊ \ A, (p : ℝ) ^ (-x) <
          Real.cos δ * ∑ p ∈ A, (p : ℝ) ^ (-x)) ∧
        rawPrimeCosSignal P x t₀ < 0 := by
  obtain ⟨t₀, ht₀, halign⟩ :=
    exists_gt_simultaneous_phase_alignment P (by positivity : 0 < Real.pi / 3) 0
  have hpi3 : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hAne : (Nat.primesLE ⌊P⌋₊).Nonempty := ⟨2, Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff' (by norm_num)).2 (by norm_num; exact hP), Nat.prime_two⟩⟩
  have hdom : ∑ p ∈ Nat.primesLE ⌊P⌋₊ \ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) <
      Real.cos (Real.pi / 3) * ∑ p ∈ Nat.primesLE ⌊P⌋₊, (p : ℝ) ^ (-x) := by
    rw [Finset.sdiff_self, Finset.sum_empty, Real.cos_pi_div_three, ← rawPrimeCosSignal_zero_time]
    linarith [rawPrimeCosSignal_zero_time_pos hP x]
  exact ⟨t₀, ht₀, Real.pi / 3, by positivity, Nat.primesLE ⌊P⌋₊, hAne, Subset.rfl, hpi3, halign,
    hdom, rawPrimeCosSignal_neg_of_phase_alignment Subset.rfl (by positivity) hpi3 halign hdom⟩

end ExplicitWitnesses

end Papers.arxiv_2602_21719
