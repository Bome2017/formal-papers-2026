module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "A proof of Spence's formula
   using the reciprocity law for Dedekind sums", arXiv:2601.21034 (Spence_proof_Arxiv.tex,
   2026-01-28), https://arxiv.org/abs/2601.21034. Original paper copyright (c) 2026 Steven Brown,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2601_21034.Defs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Divisors

/-!
# Delange's Divisor-GCD Möbius Double Sum Identity

This module proves Delange's divisor-GCD identity for the Möbius function and Euler's totient:
for every integer `n > 1`,
$$\sum_{d_1 \mid n} \sum_{d_2 \mid n}
  \mu(d_1)\mu(d_2)\,\frac{d_1 d_2}{n^2}\,\gcd\!\left(\frac{n}{d_1}, \frac{n}{d_2}\right)^2
  = \frac{2^{\omega(n)} \varphi(n)}{n},$$
both over `ℚ` and over `ℝ`, together with the elementary divisor-GCD identity
`d₁ * d₂ * gcd (n / d₁) (n / d₂) = n * gcd d₁ d₂`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_21034

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega

/-- Divisor-GCD identity: for any divisors `d₁` and `d₂` of `n`,
`d₁ * d₂ * gcd (n / d₁) (n / d₂) = n * gcd d₁ d₂`. -/
theorem mul_gcd_div_eq_mul_gcd {n d₁ d₂ : ℕ} (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    d₁ * d₂ * (n / d₁).gcd (n / d₂) = n * d₁.gcd d₂ := by
  calc
    d₁ * d₂ * (n / d₁).gcd (n / d₂)
      = (d₁ * d₂ * (n / d₁)).gcd (d₁ * d₂ * (n / d₂)) := (Nat.gcd_mul_left _ _ _).symm
    _ = (d₂ * (d₁ * (n / d₁))).gcd (d₁ * (d₂ * (n / d₂))) := by ring_nf
    _ = (n * d₂).gcd (n * d₁) := by
        rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂, mul_comm d₂ n, mul_comm d₁ n]
    _ = n * d₁.gcd d₂ := by rw [Nat.gcd_mul_left, Nat.gcd_comm]

private noncomputable def delangeDoubleSum (n : ℕ) : ℚ :=
  ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
    (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁.gcd d₂ : ℚ) ^ 2 / ((d₁ : ℚ) * (d₂ : ℚ)))

private theorem sum_divisors_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) (f : ℕ → ℚ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ d ∈ a.divisors, ∑ δ ∈ b.divisors, f (d * δ) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · exact hcop.mul_injOn_divisors
  · intro x hx
    rw [Nat.mem_divisors] at hx
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hx.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hx.2
    refine ⟨(x.gcd a, x.gcd b), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right x a, ha0⟩, ⟨Nat.gcd_dvd_right x b, hb0⟩⟩
    · exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hx.1

private theorem gcd_mul_mul_of_coprime {a b d₁ d₂ δ₁ δ₂ : ℕ} (hcop : a.Coprime b)
    (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ a) (hδ₁ : δ₁ ∣ b) (hδ₂ : δ₂ ∣ b) :
    (d₁ * δ₁).gcd (d₂ * δ₂) = d₁.gcd d₂ * δ₁.gcd δ₂ := by
  set g := (d₁ * δ₁).gcd (d₂ * δ₂)
  have hx_dvd : g ∣ a * b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.mul_dvd_mul hd₁ hδ₁)
  have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hx_dvd
  have hga : g.gcd a = d₁.gcd d₂ := by
    refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_)
      (Nat.dvd_gcd ?_ (dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd₁))
    · have h1 : g.gcd a ∣ d₁ * δ₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).coprime_dvd_right
        hδ₁).dvd_of_dvd_mul_right h1
    · have h2 : g.gcd a ∣ d₂ * δ₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).coprime_dvd_right
        hδ₂).dvd_of_dvd_mul_right h2
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d₁ d₂) δ₁)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d₁ d₂) δ₂)
  have hgb : g.gcd b = δ₁.gcd δ₂ := by
    refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ ?_)
      (Nat.dvd_gcd ?_ (dvd_trans (Nat.gcd_dvd_left δ₁ δ₂) hδ₁))
    · have h1 : g.gcd b ∣ d₁ * δ₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      exact ((hcop.coprime_dvd_left hd₁).coprime_dvd_right
        (Nat.gcd_dvd_right g b)).symm.dvd_of_dvd_mul_left h1
    · have h2 : g.gcd b ∣ d₂ * δ₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact ((hcop.coprime_dvd_left hd₂).coprime_dvd_right
        (Nat.gcd_dvd_right g b)).symm.dvd_of_dvd_mul_left h2
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left δ₁ δ₂) d₁)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right δ₁ δ₂) d₂)
  rw [← hsplit, hga, hgb]

private theorem delangeDoubleSum_one : delangeDoubleSum 1 = 1 := by
  simp [delangeDoubleSum]

private theorem delangeDoubleSum_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    delangeDoubleSum (a * b) = delangeDoubleSum a * delangeDoubleSum b := by
  unfold delangeDoubleSum
  rw [sum_divisors_mul_of_coprime hcop]
  simp_rw [sum_divisors_mul_of_coprime hcop]
  have hterm : ∀ d₁ ∈ a.divisors, ∀ δ₁ ∈ b.divisors, ∀ d₂ ∈ a.divisors, ∀ δ₂ ∈ b.divisors,
      (μ (d₁ * δ₁) : ℚ) * (μ (d₂ * δ₂) : ℚ) *
        (((d₁ * δ₁).gcd (d₂ * δ₂) : ℚ) ^ 2 / (((d₁ * δ₁ : ℕ) : ℚ) * ((d₂ * δ₂ : ℕ) : ℚ))) =
      ((μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁.gcd d₂ : ℚ) ^ 2 / ((d₁ : ℚ) * (d₂ : ℚ)))) *
        ((μ δ₁ : ℚ) * (μ δ₂ : ℚ) * ((δ₁.gcd δ₂ : ℚ) ^ 2 / ((δ₁ : ℚ) * (δ₂ : ℚ)))) := by
    intro d₁ hd₁ δ₁ hδ₁ d₂ hd₂ δ₂ hδ₂
    rw [Nat.mem_divisors] at hd₁ hδ₁ hd₂ hδ₂
    have h1 : d₁.Coprime δ₁ := (hcop.coprime_dvd_left hd₁.1).coprime_dvd_right hδ₁.1
    have h2 : d₂.Coprime δ₂ := (hcop.coprime_dvd_left hd₂.1).coprime_dvd_right hδ₂.1
    have hμ1 : μ (d₁ * δ₁) = μ d₁ * μ δ₁ :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h1
    have hμ2 : μ (d₂ * δ₂) = μ d₂ * μ δ₂ :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2
    have hgcd : (d₁ * δ₁).gcd (d₂ * δ₂) = d₁.gcd d₂ * δ₁.gcd δ₂ :=
      gcd_mul_mul_of_coprime hcop hd₁.1 hd₂.1 hδ₁.1 hδ₂.1
    rw [hμ1, hμ2, hgcd]
    push_cast
    ring
  calc
    ∑ d₁ ∈ a.divisors, ∑ δ₁ ∈ b.divisors, ∑ d₂ ∈ a.divisors, ∑ δ₂ ∈ b.divisors,
        (μ (d₁ * δ₁) : ℚ) * (μ (d₂ * δ₂) : ℚ) *
          (((d₁ * δ₁).gcd (d₂ * δ₂) : ℚ) ^ 2 / (((d₁ * δ₁ : ℕ) : ℚ) * ((d₂ * δ₂ : ℕ) : ℚ)))
      = ∑ d₁ ∈ a.divisors, ∑ δ₁ ∈ b.divisors, ∑ d₂ ∈ a.divisors, ∑ δ₂ ∈ b.divisors,
          ((μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁.gcd d₂ : ℚ) ^ 2 / ((d₁ : ℚ) * (d₂ : ℚ)))) *
            ((μ δ₁ : ℚ) * (μ δ₂ : ℚ) *
              ((δ₁.gcd δ₂ : ℚ) ^ 2 / ((δ₁ : ℚ) * (δ₂ : ℚ)))) := by
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun δ₁ hδ₁ ↦
            Finset.sum_congr rfl fun d₂ hd₂ ↦ Finset.sum_congr rfl fun δ₂ hδ₂ ↦
              hterm d₁ hd₁ δ₁ hδ₁ d₂ hd₂ δ₂ hδ₂
    _ = (∑ d₁ ∈ a.divisors, ∑ d₂ ∈ a.divisors,
          (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁.gcd d₂ : ℚ) ^ 2 / ((d₁ : ℚ) * (d₂ : ℚ)))) *
        (∑ δ₁ ∈ b.divisors, ∑ δ₂ ∈ b.divisors,
          (μ δ₁ : ℚ) * (μ δ₂ : ℚ) * ((δ₁.gcd δ₂ : ℚ) ^ 2 / ((δ₁ : ℚ) * (δ₂ : ℚ)))) := by
          simp_rw [← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]

private theorem sum_range_succ_succ_of_eq_zero {m : ℕ} (g : ℕ → ℚ)
    (hg : ∀ i, 2 ≤ i → g i = 0) :
    ∑ i ∈ Finset.range (m + 2), g i = g 0 + g 1 := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · simp
  · intro x hx hnx
    rw [Finset.mem_range] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnx
    exact hg x (by omega)

private theorem delangeDoubleSum_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    delangeDoubleSum (p ^ k) = 2 * ((p ^ k).totient : ℚ) / ((p ^ k : ℕ) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold delangeDoubleSum
  rw [Nat.divisors_prime_pow hp (m + 1)]
  simp_rw [Finset.sum_map, Function.Embedding.coeFn_mk]
  have houter : ∀ i, 2 ≤ i →
      (∑ j ∈ Finset.range (m + 2),
        (μ (p ^ i) : ℚ) * (μ (p ^ j) : ℚ) *
          (((p ^ i).gcd (p ^ j) : ℚ) ^ 2 / (((p ^ i : ℕ) : ℚ) * ((p ^ j : ℕ) : ℚ)))) = 0 := by
    intro i hi
    have hμ : μ (p ^ i) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show i ≠ 1 by omega]
    simp [hμ]
  rw [sum_range_succ_succ_of_eq_zero _ houter]
  have hinner : ∀ i,
      (∑ j ∈ Finset.range (m + 2),
        (μ (p ^ i) : ℚ) * (μ (p ^ j) : ℚ) *
          (((p ^ i).gcd (p ^ j) : ℚ) ^ 2 / (((p ^ i : ℕ) : ℚ) * ((p ^ j : ℕ) : ℚ)))) =
      (μ (p ^ i) : ℚ) * (μ (p ^ 0) : ℚ) *
          (((p ^ i).gcd (p ^ 0) : ℚ) ^ 2 / (((p ^ i : ℕ) : ℚ) * ((p ^ 0 : ℕ) : ℚ))) +
        (μ (p ^ i) : ℚ) * (μ (p ^ 1) : ℚ) *
          (((p ^ i).gcd (p ^ 1) : ℚ) ^ 2 / (((p ^ i : ℕ) : ℚ) * ((p ^ 1 : ℕ) : ℚ))) := by
    intro i
    refine sum_range_succ_succ_of_eq_zero _ fun j hj ↦ ?_
    have hμ : μ (p ^ j) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show j ≠ 1 by omega]
    simp [hμ]
  rw [hinner 0, hinner 1]
  have hμp : μ p = -1 := ArithmeticFunction.moebius_apply_prime hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.totient_prime_pow_succ hp m]
  simp only [pow_zero, pow_one]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_one, hμp]
  simp only [Int.cast_one, Nat.gcd_one_right, Nat.gcd_one_left, Nat.gcd_self, Nat.cast_one,
    Int.cast_neg, one_pow, mul_one, one_mul]
  push_cast
  rw [Nat.cast_sub hp.pos]
  push_cast
  field_simp
  rw [pow_succ]
  ring

private theorem delangeDoubleSum_eq {n : ℕ} (hn : 0 < n) :
    delangeDoubleSum n = (2 : ℚ) ^ (ω n) * (n.totient : ℚ) / (n : ℚ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [delangeDoubleSum_prime_pow hp hk,
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne', pow_one]
  | zero => omega
  | one => simp [delangeDoubleSum_one]
  | coprime a b ha hb hcop iha ihb =>
    rw [delangeDoubleSum_mul_of_coprime hcop, iha (by omega), ihb (by omega),
      ArithmeticFunction.cardDistinctFactors_mul hcop, Nat.totient_mul hcop, pow_add]
    push_cast
    ring

/-- Delange's divisor-GCD identity over `ℚ`: for every integer `n > 1`,
`∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors, μ d₁ * μ d₂ * (d₁ * d₂ / n^2) * gcd(n/d₁, n/d₂)^2`
equals `2 ^ ω(n) * φ(n) / n`. -/
theorem sum_divisors_moebius_mul_gcd_div_sq {n : ℕ} (hn : 1 < n) :
    ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁ : ℚ) * (d₂ : ℚ) / (n : ℚ) ^ 2) *
        (((n / d₁).gcd (n / d₂) : ℚ) ^ 2) =
      (2 : ℚ) ^ (ω n) * (n.totient : ℚ) / (n : ℚ) := by
  rw [← delangeDoubleSum_eq (by omega), delangeDoubleSum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  rw [Nat.mem_divisors] at hd₁ hd₂
  have hgcd : (d₁ : ℚ) * (d₂ : ℚ) * ((n / d₁).gcd (n / d₂) : ℚ) =
      (n : ℚ) * (d₁.gcd d₂ : ℚ) := by
    exact_mod_cast mul_gcd_div_eq_mul_gcd hd₁.1 hd₂.1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁0 : (d₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hd₁.1 (by omega)))
  have hd₂0 : (d₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hd₂.1 (by omega)))
  calc
    (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁ : ℚ) * (d₂ : ℚ) / (n : ℚ) ^ 2) *
        (((n / d₁).gcd (n / d₂) : ℚ) ^ 2)
      = (μ d₁ : ℚ) * (μ d₂ : ℚ) *
          (((d₁ : ℚ) * (d₂ : ℚ) * ((n / d₁).gcd (n / d₂) : ℚ)) ^ 2 /
            ((n : ℚ) ^ 2 * (d₁ : ℚ) * (d₂ : ℚ))) := by
          field_simp
    _ = (μ d₁ : ℚ) * (μ d₂ : ℚ) *
          (((n : ℚ) * (d₁.gcd d₂ : ℚ)) ^ 2 / ((n : ℚ) ^ 2 * (d₁ : ℚ) * (d₂ : ℚ))) := by
          rw [hgcd]
    _ = (μ d₁ : ℚ) * (μ d₂ : ℚ) * ((d₁.gcd d₂ : ℚ) ^ 2 / ((d₁ : ℚ) * (d₂ : ℚ))) := by
          field_simp

/-- Delange's divisor-GCD identity over `ℝ`: for every integer `n > 1`,
`∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors, μ d₁ * μ d₂ * (d₁ * d₂ / n^2) * gcd(n/d₁, n/d₂)^2`
equals `2 ^ ω(n) * φ(n) / n`. -/
theorem sum_divisors_moebius_mul_gcd_div_sq_real {n : ℕ} (hn : 1 < n) :
    ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ n.divisors,
      (μ d₁ : ℝ) * (μ d₂ : ℝ) * ((d₁ : ℝ) * (d₂ : ℝ) / (n : ℝ) ^ 2) *
        (((n / d₁).gcd (n / d₂) : ℝ) ^ 2) =
      (2 : ℝ) ^ (ω n) * (n.totient : ℝ) / (n : ℝ) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (sum_divisors_moebius_mul_gcd_div_sq hn)
  simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_intCast, Rat.cast_ofNat] using hq

end Papers.arxiv_2601_21034
