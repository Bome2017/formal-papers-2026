module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Karatarakis, Sumandeep Kaur,
   "Monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials",
   arXiv:2609.38844, https://arxiv.org/abs/2609.38844. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38844.CyclotomicEngine
public import Papers.arxiv_2609_38844.Dickson

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Main Monogenity Results for $(k,t)$-Fibonacci, $(k,t)$-Lucas, and Chebyshev Polynomials

This module formalizes the main theorems and corollaries of Karatarakis and Kaur's paper:
* Theorem 1.2 (`thm_main_pos_fibonacci`, `thm_main_pos_lucas`, `thm_main_neg_fibonacci`,
  `thm_main_neg_lucas`, and the unified `thm_main`),
* Theorem 1.1 / Corollary 1.3 (`cor_CGH_fibonacci`, `cor_CGH_lucas`, `cor_CGH`),
* Corollary 4.2 (`cor_cheb_part1`, `cor_cheb_part2`),
* Unconditional non-degenerate joint-hypothesis witness theorems for the headline results.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_38844

open Polynomial
open scoped IntermediateField

/-- The rescaled element $(k x) / s$ lies in $\mathbb{Q}(x)$ for any integers $k, s$. -/
theorem mul_div_mem_adjoin_simple {k s : ℤ} (x : ℂ) :
    (k : ℂ) * x / (s : ℂ) ∈ ℚ⟮x⟯ :=
  div_mem (mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ x)) (by simp)

/-- For nonzero integers $k, s$ and any $x \in \mathbb{C}$, the fields $\mathbb{Q}(k x / s)$ and
$\mathbb{Q}(x)$ coincide. -/
theorem adjoin_mul_div_eq {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) (x : ℂ) :
    ℚ⟮(k : ℂ) * x / (s : ℂ)⟯ = ℚ⟮x⟯ := by
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (mul_div_mem_adjoin_simple x)) ?_
  refine IntermediateField.adjoin_simple_le_iff.mpr ?_
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hsC : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs
  set y : ℂ := (k : ℂ) * x / (s : ℂ)
  have hx : (s : ℂ) * y / (k : ℂ) = x := by dsimp only [y]; field_simp [hkC, hsC]
  exact hx ▸ mul_div_mem_adjoin_simple (k := s) (s := k) y

private lemma transfer_monogenic_of_eq {K L : IntermediateField ℚ ℂ} (hKL : K = L)
    {u : ℂ} (huK : u ∈ K) (huL : u ∈ L)
    (hic : integralClosure ℤ K = Algebra.adjoin ℤ ({⟨u, huK⟩} : Set K))
    (hmon : TauCeti.NumberField.IsMonogenic K) :
    integralClosure ℤ L = Algebra.adjoin ℤ ({⟨u, huL⟩} : Set L) ∧
      TauCeti.NumberField.IsMonogenic L := by
  subst hKL; exact ⟨hic, hmon⟩

private lemma map_dickson_int (j : ℕ) (a : ℤ) (n : ℕ) :
    (dickson j a n).map (Int.castRingHom ℂ) = dickson j (a : ℂ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dickson_zero]
  | one => simp [dickson_one]
  | more n ih0 ih1 =>
    rw [dickson_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, ih1, ih0, dickson_add_two]

private lemma rescale_dickson_root {k s : ℤ} (hs : s ≠ 0) (j : ℕ) (a : ℂ) (m : ℕ) {x : ℂ}
    (hx : (dickson j ((s : ℂ) ^ 2 * a) m).eval ((k : ℂ) * x) = 0) :
    (dickson j a m).eval ((k : ℂ) * x / (s : ℂ)) = 0 := by
  let sU : ℂˣ := Units.mk0 (s : ℂ) (Int.cast_ne_zero.mpr hs)
  have h := lem_rescale_root j a sU ((k : ℂ) * x) m hx
  rwa [show ((sU⁻¹ : ℂˣ) : ℂ) * ((k : ℂ) * x) = (k : ℂ) * x / (s : ℂ) by
    simp [sU, div_eq_inv_mul]] at h

private lemma eval_dickson_of_genFibonacci {k s t : ℤ} (hs : s ≠ 0) {a : ℂ}
    (ht : ((-t : ℤ) : ℂ) = (s : ℂ) ^ 2 * a) {m : ℕ} {x : ℂ}
    (hx : Polynomial.aeval x (genFibonacciPoly k t (m + 1)) = 0) :
    (dicksonSecond a m).eval ((k : ℂ) * x / (s : ℂ)) = 0 := by
  rw [lem_kt_is_dickson_fibonacci, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, eq_intCast, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx
  change ((dickson 2 (-t) m).map (Int.castRingHom ℂ)).eval ((k : ℂ) * x) = 0 at hx
  rw [map_dickson_int, ht] at hx
  exact rescale_dickson_root hs 2 a m hx

private lemma eval_dickson_of_genLucas {k s t : ℤ} (hs : s ≠ 0) {a : ℂ}
    (ht : ((-t : ℤ) : ℂ) = (s : ℂ) ^ 2 * a) {n : ℕ} {x : ℂ}
    (hx : Polynomial.aeval x (genLucasPoly k t n) = 0) :
    (dicksonFirst a n).eval ((k : ℂ) * x / (s : ℂ)) = 0 := by
  rw [lem_kt_is_dickson_lucas, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, eq_intCast, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx
  change ((dickson 1 (-t) n).map (Int.castRingHom ℂ)).eval ((k : ℂ) * x) = 0 at hx
  rw [map_dickson_int, ht] at hx
  exact rescale_dickson_root hs 1 a n hx

private lemma isIntegral_of_pow_eq_one {α : ℂ} {m : ℕ} (hm : 0 < m) (hα : α ^ m = 1) :
    IsIntegral ℤ α ∧ IsIntegral ℤ α⁻¹ := by
  have h1 : IsIntegral ℤ α := ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hα]⟩
  have hinv : α⁻¹ = α ^ (m - 1) :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hm, hα])
  exact ⟨h1, hinv ▸ h1.pow (m - 1)⟩

private lemma monogenic_of_dickson_neg_one {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {x : ℂ}
    (hres : (∃ m : ℕ, Odd (m + 1) ∧ (dicksonSecond (-1 : ℂ) m).eval ((k : ℂ) * x / (s : ℂ)) = 0) ∨
      (∃ n : ℕ, Even n ∧ 2 ≤ n ∧ (dicksonFirst (-1 : ℂ) n).eval ((k : ℂ) * x / (s : ℂ)) = 0)) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ - ξ⁻¹ := by
  intro θ
  obtain ⟨α, β, _, hsum, hprod⟩ := exists_roots_charPoly θ (-1)
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod
  have hβ : β = -α⁻¹ := by
    have h := congrArg (α⁻¹ * ·) hprod
    rwa [← mul_assoc, inv_mul_cancel₀ hα0, one_mul, mul_neg_one] at h
  have hθ : θ = α - α⁻¹ := by rw [← hsum, hβ, sub_eq_add_neg]
  have hne_pow : α ≠ β ∧ ∃ N : ℕ, 1 ≤ N ∧ α ^ (2 * N) = -1 := by
    rcases hres with ⟨m, hodd, hm⟩ | ⟨n, heven, hn2, hn⟩
    · refine ⟨lem_nondeg (a := -1) (by decide) hsum (by simpa using hprod) m
        (Or.inr (by simpa using hm)), m + 1, by omega, ?_⟩
      simpa [hodd.neg_one_pow] using lem_alpha_second (a := -1) hsum
        (by simpa using hprod) m (by simpa using hm)
    · refine ⟨lem_nondeg (a := -1) (by decide) hsum (by simpa using hprod) n
        (Or.inl (by simpa using hn)), n, by omega, ?_⟩
      simpa [heven.neg_one_pow] using lem_alpha_first (a := -1) hsum
        (by simpa using hprod) n (by simpa using hn)
  obtain ⟨hne, N, hN, hpow⟩ := hne_pow
  have hsq : α ^ 2 ≠ -1 := fun hsq ↦ hne <| by
    rw [hβ]; have h := congrArg (α⁻¹ * ·) hsq
    rwa [sq, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul, mul_neg_one] at h
  have h4N : α ^ (4 * N) = 1 := by
    rw [show 4 * N = 2 * N * 2 by ring, pow_mul, hpow]; norm_num
  have hint := isIntegral_of_pow_eq_one (by omega) h4N
  have hF : ℚ⟮θ⟯ = ℚ⟮x⟯ := adjoin_mul_div_eq hk hs x
  have hA := prop_critA hN hpow hsq; rw [← hθ] at hA
  obtain ⟨hic, hmon⟩ := transfer_monogenic_of_eq hF
    (IntermediateField.mem_adjoin_simple_self ℚ θ) (mul_div_mem_adjoin_simple x) hA.1 hA.2
  exact ⟨hθ ▸ hint.1.sub hint.2, hF, hic, hmon, α, ⟨4 * N, by omega, h4N⟩, hθ⟩

private lemma monogenic_of_dickson_pos_one {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {x : ℂ}
    (hres : (∃ m : ℕ, (dicksonSecond (1 : ℂ) m).eval ((k : ℂ) * x / (s : ℂ)) = 0) ∨
      (∃ n : ℕ, 1 ≤ n ∧ (dicksonFirst (1 : ℂ) n).eval ((k : ℂ) * x / (s : ℂ)) = 0)) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ + ξ⁻¹ := by
  intro θ
  obtain ⟨α, β, _, hsum, hprod⟩ := exists_roots_charPoly θ 1
  have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod
  have hβ : β = α⁻¹ := by
    have h := congrArg (α⁻¹ * ·) hprod
    rwa [← mul_assoc, inv_mul_cancel₀ hα0, one_mul, mul_one] at h
  have hθ : θ = α + α⁻¹ := by rw [← hsum, hβ]
  have hne_pow : α ≠ β ∧ ∃ M : ℕ, 0 < M ∧ α ^ M = 1 := by
    rcases hres with ⟨m, hm⟩ | ⟨n, hn1, hn⟩
    · refine ⟨lem_nondeg (a := 1) (by decide) hsum (by simpa using hprod) m
        (Or.inr (by simpa using hm)), 2 * (m + 1), by omega, ?_⟩
      simpa using lem_alpha_second (a := 1) hsum (by simpa using hprod) m
        (by simpa using hm)
    · refine ⟨lem_nondeg (a := 1) (by decide) hsum (by simpa using hprod) n
        (Or.inl (by simpa using hn)), 4 * n, by omega, ?_⟩
      have h2n : α ^ (2 * n) = -1 := by
        simpa using lem_alpha_first (a := 1) hsum (by simpa using hprod) n
          (by simpa using hn)
      rw [show 4 * n = 2 * n * 2 by ring, pow_mul, h2n]; norm_num
  obtain ⟨hne, M, hM, hpow⟩ := hne_pow
  have hsq : α ^ 2 ≠ 1 := fun hsq ↦ hne <| by
    rw [hβ]; have h := congrArg (α⁻¹ * ·) hsq
    rwa [sq, ← mul_assoc, inv_mul_cancel₀ hα0, one_mul, mul_one] at h
  have hint := isIntegral_of_pow_eq_one hM hpow
  have hF : ℚ⟮θ⟯ = ℚ⟮x⟯ := adjoin_mul_div_eq hk hs x
  have hB := prop_critB ⟨M, hM, hpow⟩ hsq; rw [← hθ] at hB
  obtain ⟨hic, hmon⟩ := transfer_monogenic_of_eq hF
    (IntermediateField.mem_adjoin_simple_self ℚ θ) (mul_div_mem_adjoin_simple x) hB.1 hB.2
  exact ⟨hθ ▸ hint.1.add hint.2, hF, hic, hmon, α, ⟨M, hM, hpow⟩, hθ⟩

private lemma aeval_eq_zero_of_dvd {f g : Polynomial ℤ} {x : ℂ}
    (hf : f ∣ g) (hx : Polynomial.aeval x f = 0) : Polynomial.aeval x g = 0 := by
  obtain ⟨q, rfl⟩ := hf; rw [map_mul, hx, zero_mul]

/-- Monogenity for irreducible factors of $F_n^{(k, s^2)}$ with odd $n$: for any root $x$ of
$f$, the element $\theta = k x / s$ is an algebraic integer with $\mathbb{Q}(\theta) =
\mathbb{Q}(x)$, $\mathcal{O}_{\mathbb{Q}(x)} = \mathbb{Z}[\theta]$, and
$\theta = \xi - \xi^{-1}$ for a root of unity $\xi$. -/
theorem thm_main_pos_fibonacci {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {n : ℕ} (hn : Odd n)
    {f : Polynomial ℤ} (_hf_irr : Irreducible f) (hf_dvd : f ∣ genFibonacciPoly k (s ^ 2) n)
    {x : ℂ} (hx : Polynomial.aeval x f = 0) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ - ξ⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by rcases hn with ⟨r, rfl⟩; omega : 1 ≤ n)
  exact monogenic_of_dickson_neg_one hk hs <| Or.inl ⟨m, hn,
    eval_dickson_of_genFibonacci hs (by push_cast; ring) (aeval_eq_zero_of_dvd hf_dvd hx)⟩

/-- Monogenity for irreducible factors of $L_n^{(k, s^2)}$ with even $n \ge 2$: for any root $x$
of $f$, $\theta = k x / s$ is an algebraic integer with $\mathbb{Q}(\theta) = \mathbb{Q}(x)$,
$\mathcal{O}_{\mathbb{Q}(x)} = \mathbb{Z}[\theta]$, and $\theta = \xi - \xi^{-1}$ for a root of
unity $\xi$. -/
theorem thm_main_pos_lucas {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {n : ℕ}
    (hn_even : Even n) (hn2 : 2 ≤ n) {f : Polynomial ℤ} (_hf_irr : Irreducible f)
    (hf_dvd : f ∣ genLucasPoly k (s ^ 2) n) {x : ℂ} (hx : Polynomial.aeval x f = 0) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ - ξ⁻¹ :=
  monogenic_of_dickson_neg_one hk hs <| Or.inr ⟨n, hn_even, hn2,
    eval_dickson_of_genLucas hs (by push_cast; ring) (aeval_eq_zero_of_dvd hf_dvd hx)⟩

/-- Monogenity for irreducible factors of $F_n^{(k, -s^2)}$ with $n \ge 1$: for any root $x$ of
$f$, $\theta = k x / s$ is an algebraic integer with $\mathbb{Q}(\theta) = \mathbb{Q}(x)$,
$\mathcal{O}_{\mathbb{Q}(x)} = \mathbb{Z}[\theta]$, and $\theta = \xi + \xi^{-1}$ for a root of
unity $\xi$. -/
theorem thm_main_neg_fibonacci {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {f : Polynomial ℤ} (_hf_irr : Irreducible f)
    (hf_dvd : f ∣ genFibonacciPoly k (-(s ^ 2)) n) {x : ℂ} (hx : Polynomial.aeval x f = 0) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ + ξ⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact monogenic_of_dickson_pos_one hk hs <| Or.inl ⟨m,
    eval_dickson_of_genFibonacci hs (by push_cast; ring) (aeval_eq_zero_of_dvd hf_dvd hx)⟩

/-- Monogenity for irreducible factors of $L_n^{(k, -s^2)}$ with $n \ge 1$: for any root $x$ of
$f$, $\theta = k x / s$ is an algebraic integer with $\mathbb{Q}(\theta) = \mathbb{Q}(x)$,
$\mathcal{O}_{\mathbb{Q}(x)} = \mathbb{Z}[\theta]$, and $\theta = \xi + \xi^{-1}$ for a root of
unity $\xi$. -/
theorem thm_main_neg_lucas {k s : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {f : Polynomial ℤ} (_hf_irr : Irreducible f)
    (hf_dvd : f ∣ genLucasPoly k (-(s ^ 2)) n) {x : ℂ} (hx : Polynomial.aeval x f = 0) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧ θ = ξ + ξ⁻¹ :=
  monogenic_of_dickson_pos_one hk hs <| Or.inr ⟨n, hn,
    eval_dickson_of_genLucas hs (by push_cast; ring) (aeval_eq_zero_of_dvd hf_dvd hx)⟩

/-- Unified monogenity theorem for irreducible factors of $(k, \pm s^2)$-Fibonacci and
$(k, \pm s^2)$-Lucas polynomials across all four parameter regimes. -/
theorem thm_main {k s t : ℤ} (hk : k ≠ 0) (hs : s ≠ 0) {n : ℕ} {f : Polynomial ℤ}
    (hf_irr : Irreducible f) {x : ℂ} (hx : Polynomial.aeval x f = 0)
    (hcase :
      (t = s ^ 2 ∧ Odd n ∧ f ∣ genFibonacciPoly k t n) ∨
      (t = s ^ 2 ∧ Even n ∧ 2 ≤ n ∧ f ∣ genLucasPoly k t n) ∨
      (t = -(s ^ 2) ∧ 1 ≤ n ∧ f ∣ genFibonacciPoly k t n) ∨
      (t = -(s ^ 2) ∧ 1 ≤ n ∧ f ∣ genLucasPoly k t n)) :
    let θ : ℂ := (k : ℂ) * x / (s : ℂ)
    IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = ℚ⟮x⟯ ∧
      integralClosure ℤ ℚ⟮x⟯ = Algebra.adjoin ℤ ({⟨θ, mul_div_mem_adjoin_simple x⟩} : Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ ∧
      ∃ ξ : ℂ, (∃ m : ℕ, 0 < m ∧ ξ ^ m = 1) ∧
        ((t = s ^ 2 ∧ θ = ξ - ξ⁻¹) ∨ (t = -(s ^ 2) ∧ θ = ξ + ξ⁻¹)) := by
  rcases hcase with ⟨rfl, hn, hdvd⟩ | ⟨rfl, hn_even, hn2, hdvd⟩ |
      ⟨rfl, hn, hdvd⟩ | ⟨rfl, hn, hdvd⟩
  · obtain ⟨h1, h2, h3, h4, ξ, hξ, hθ⟩ := thm_main_pos_fibonacci hk hs hn hf_irr hdvd hx
    exact ⟨h1, h2, h3, h4, ξ, hξ, Or.inl ⟨rfl, hθ⟩⟩
  · obtain ⟨h1, h2, h3, h4, ξ, hξ, hθ⟩ := thm_main_pos_lucas hk hs hn_even hn2 hf_irr hdvd hx
    exact ⟨h1, h2, h3, h4, ξ, hξ, Or.inl ⟨rfl, hθ⟩⟩
  · obtain ⟨h1, h2, h3, h4, ξ, hξ, hθ⟩ := thm_main_neg_fibonacci hk hs hn hf_irr hdvd hx
    exact ⟨h1, h2, h3, h4, ξ, hξ, Or.inr ⟨rfl, hθ⟩⟩
  · obtain ⟨h1, h2, h3, h4, ξ, hξ, hθ⟩ := thm_main_neg_lucas hk hs hn hf_irr hdvd hx
    exact ⟨h1, h2, h3, h4, ξ, hξ, Or.inr ⟨rfl, hθ⟩⟩

private lemma natDegree_pos_of_monic_irreducible {f : Polynomial ℤ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) : 0 < f.natDegree := by
  by_contra h0
  have hnd : f.natDegree = 0 := by omega
  have hc : f.coeff 0 = 1 := by rw [← hf_monic.leadingCoeff, Polynomial.leadingCoeff, hnd]
  have hf1 : f = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, hc, map_one]
  exact hf_irr.not_isUnit (hf1 ▸ isUnit_one)

private lemma exists_complex_root_of_monic_irreducible {f : Polynomial ℤ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) : ∃ x : ℂ, Polynomial.aeval x f = 0 := by
  have hdegC : 0 < (f.map (Int.castRingHom ℂ)).degree := by
    rw [Polynomial.natDegree_pos_iff_degree_pos.symm, hf_monic.natDegree_map]
    exact natDegree_pos_of_monic_irreducible hf_monic hf_irr
  obtain ⟨x, hx⟩ := Complex.exists_root hdegC
  exact ⟨x, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hx⟩

/-- Every monic irreducible factor of the classical Fibonacci polynomial $F_n$ for odd $n$ is
monogenic. -/
theorem cor_CGH_fibonacci {n : ℕ} (hn : Odd n) {f : Polynomial ℤ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_dvd : f ∣ Polynomial.fibonacciPoly ℤ n) :
    IsMonogenicPoly f := by
  obtain ⟨x, hx⟩ := exists_complex_root_of_monic_irreducible hf_monic hf_irr
  have hdvd : f ∣ genFibonacciPoly 1 (1 ^ 2) n := by simpa [genFibonacciPoly_one_one] using hf_dvd
  have h := thm_main_pos_fibonacci (k := 1) (s := 1) (by decide) (by decide) hn hf_irr hdvd hx
  exact (isMonogenicPoly_def f).mpr ⟨hf_monic, hf_irr, x, hx, by simpa using h.2.2.1⟩

/-- Every monic irreducible factor of the classical Lucas polynomial $L_n$ for even $n$ is
monogenic. -/
theorem cor_CGH_lucas {n : ℕ} (hn : Even n) {f : Polynomial ℤ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_dvd : f ∣ Polynomial.lucasPoly ℤ n) :
    IsMonogenicPoly f := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [← genLucasPoly_one_one, genLucasPoly_zero] at hf_dvd
    obtain ⟨q, hq⟩ := hf_dvd
    have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; norm_num at hq
    have hdeg : (2 : ℤ[X]).natDegree = f.natDegree + q.natDegree := by
      rw [hq, hf_monic.natDegree_mul' hq0]
    have h2deg : (2 : ℤ[X]).natDegree = 0 := by
      rw [show (2 : ℤ[X]) = C 2 from rfl, Polynomial.natDegree_C]
    have hpos := natDegree_pos_of_monic_irreducible hf_monic hf_irr
    omega
  · have hn2 : 2 ≤ n := by rcases hn with ⟨r, rfl⟩; omega
    obtain ⟨x, hx⟩ := exists_complex_root_of_monic_irreducible hf_monic hf_irr
    have hdvd : f ∣ genLucasPoly 1 (1 ^ 2) n := by simpa [genLucasPoly_one_one] using hf_dvd
    have h := thm_main_pos_lucas (k := 1) (s := 1) (by decide) (by decide) hn hn2 hf_irr hdvd hx
    exact (isMonogenicPoly_def f).mpr ⟨hf_monic, hf_irr, x, hx, by simpa using h.2.2.1⟩

/-- Monogenity of all monic irreducible factors of classical Fibonacci polynomials of odd index
and classical Lucas polynomials of even index. -/
theorem cor_CGH :
    (∀ {n : ℕ}, Odd n → ∀ {f : Polynomial ℤ}, f.Monic → Irreducible f →
      f ∣ Polynomial.fibonacciPoly ℤ n → IsMonogenicPoly f) ∧
    (∀ {n : ℕ}, Even n → ∀ {f : Polynomial ℤ}, f.Monic → Irreducible f →
      f ∣ Polynomial.lucasPoly ℤ n → IsMonogenicPoly f) :=
  ⟨fun hn _ hm hi hd ↦ cor_CGH_fibonacci hn hm hi hd,
    fun hn _ hm hi hd ↦ cor_CGH_lucas hn hm hi hd⟩

/-- For any $n \ge 1$, every monic irreducible factor of the rescaled Chebyshev polynomial
$S_n$ or $C_n$ is monogenic. -/
theorem cor_cheb_part1 {n : ℕ} (hn : 1 ≤ n) {f : Polynomial ℤ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f)
    (hf_dvd : f ∣ chebyshevS n ∨ f ∣ chebyshevC n) :
    IsMonogenicPoly f := by
  obtain ⟨x, hx⟩ := exists_complex_root_of_monic_irreducible hf_monic hf_irr
  rw [isMonogenicPoly_def]; refine ⟨hf_monic, hf_irr, x, hx, ?_⟩
  rcases hf_dvd with hS | hC
  · have hEq : genFibonacciPoly 1 (-(1 ^ 2)) (n + 1) = chebyshevS n := by
      rw [lem_kt_is_dickson_fibonacci, chebyshevS_eq_dicksonSecond]; simp
    have h := thm_main_neg_fibonacci (k := 1) (s := 1) (by decide) (by decide) (by omega)
      hf_irr (hEq.symm ▸ hS) hx
    simpa using h.2.2.1
  · have hEq : genLucasPoly 1 (-(1 ^ 2)) n = chebyshevC n := by
      rw [lem_kt_is_dickson_lucas, chebyshevC_eq_dicksonFirst]; simp
    have h := thm_main_neg_lucas (k := 1) (s := 1) (by decide) (by decide) hn
      hf_irr (hEq.symm ▸ hC) hx
    simpa using h.2.2.1

/-- For any $n \ge 1$ and any root $x \in \mathbb{C}$ of the Chebyshev polynomial $U_n$ or $T_n$,
the ring of integers of $\mathbb{Q}(x)$ is $\mathbb{Z}[2x]$ and $\mathbb{Q}(x)$ is monogenic. -/
theorem cor_cheb_part2 {n : ℕ} (hn : 1 ≤ n) {x : ℂ}
    (hx : Polynomial.aeval x (chebyshevU n) = 0 ∨ Polynomial.aeval x (chebyshevT n) = 0) :
    integralClosure ℤ ℚ⟮x⟯ =
        Algebra.adjoin ℤ
          ({⟨2 * x, mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ x)⟩} :
            Set ℚ⟮x⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮x⟯ := by
  have h2x : (⟨((2 : ℤ) : ℂ) * x / ((1 : ℤ) : ℂ), mul_div_mem_adjoin_simple x⟩ : ℚ⟮x⟯) =
      ⟨2 * x, mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ x)⟩ :=
    Subtype.ext (by simp)
  rcases hx with hU | hT
  · have hEq : genFibonacciPoly 2 (-(1 ^ 2)) (n + 1) = chebyshevU n := by
      rw [lem_kt_is_dickson_fibonacci, chebyshevU_eq_chebyshevS_comp,
        chebyshevS_eq_dicksonSecond]; simp
    have h := monogenic_of_dickson_pos_one (k := 2) (s := 1) (by decide) (by decide) <|
      Or.inl ⟨n, eval_dickson_of_genFibonacci (by decide) (by push_cast; ring) (hEq.symm ▸ hU)⟩
    exact ⟨h2x ▸ h.2.2.1, h.2.2.2.1⟩
  · have hEq : genLucasPoly 2 (-(1 ^ 2)) n = 2 * chebyshevT n := by
      rw [lem_kt_is_dickson_lucas, two_mul_chebyshevT_eq_chebyshevC_comp,
        chebyshevC_eq_dicksonFirst]; simp
    have hL : Polynomial.aeval x (genLucasPoly 2 (-(1 ^ 2)) n) = 0 := by
      rw [hEq, map_mul, hT, mul_zero]
    have h := monogenic_of_dickson_pos_one (k := 2) (s := 1) (by decide) (by decide) <|
      Or.inr ⟨n, hn, eval_dickson_of_genLucas (by decide) (by push_cast; ring) hL⟩
    exact ⟨h2x ▸ h.2.2.1, h.2.2.2.1⟩

private lemma isUnit_of_natDegree_eq_zero_of_mul_monic {p a b : Polynomial ℤ}
    (hp : p.Monic) (hab : p = a * b) (ha0 : a.natDegree = 0) : IsUnit a := by
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hab
    rwa [hp.leadingCoeff, Polynomial.leadingCoeff_mul, eq_comm] at h
  have hu : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
  have ha_eq : a = C a.leadingCoeff := by
    rw [Polynomial.leadingCoeff, ha0]; exact Polynomial.eq_C_of_natDegree_eq_zero ha0
  exact ha_eq ▸ hu.map C

private lemma irreducible_int_of_monic_deg_le_two {p : Polynomial ℤ}
    (hp : p.Monic) (hd : p.natDegree = 1 ∨ p.natDegree = 2)
    (hno : p.natDegree = 2 → ∀ r : ℤ, p.eval r ≠ 0) : Irreducible p := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact hp.ne_zero hab
  have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact hp.ne_zero hab
  have hsum : a.natDegree + b.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab]
  by_cases ha_deg : a.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero_of_mul_monic hp hab ha_deg)
  · by_cases hb_deg : b.natDegree = 0
    · exact Or.inr
        (isUnit_of_natDegree_eq_zero_of_mul_monic hp (hab.trans (mul_comm a b)) hb_deg)
    · exfalso
      have hp2 : p.natDegree = 2 := by omega
      have ha1 : a.natDegree = 1 := by omega
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        have h := congrArg Polynomial.leadingCoeff hab
        rwa [hp.leadingCoeff, Polynomial.leadingCoeff_mul, eq_comm] at h
      set c1 : ℤ := a.leadingCoeff; set c0 : ℤ := a.coeff 0
      have ha_eq : a = C c1 * X + C c0 := by
        have h1 := Polynomial.as_sum_range_C_mul_X_pow a
        rw [ha1, Finset.sum_range_succ, Finset.sum_range_one] at h1
        have hc1 : a.coeff 1 = c1 := by rw [← ha1]; rfl
        rw [pow_zero, mul_one, pow_one, hc1] at h1
        exact h1.trans (add_comm _ _)
      have hsq : c1 * c1 = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩) with h1 | h1 <;>
          simp [h1]
      have hroot_a : a.eval (-(c1 * c0)) = 0 := by
        rw [ha_eq, eval_add, eval_mul, eval_C, eval_X, eval_C]; linear_combination -c0 * hsq
      exact hno hp2 (-(c1 * c0)) (by rw [hab, eval_mul, hroot_a, zero_mul])

private lemma ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Non-degenerate joint-hypothesis witness for `thm_main_pos_fibonacci` and `cor_CGH_fibonacci`
at $(k, s, n, f, x) = (1, 1, 3, X^2 + 1, i)$. -/
theorem witness_thm_main_pos_fibonacci :
    (1 : ℤ) ≠ 0 ∧ Odd 3 ∧ (X ^ 2 + 1 : Polynomial ℤ).Monic ∧
      Irreducible (X ^ 2 + 1 : Polynomial ℤ) ∧
      (X ^ 2 + 1 : Polynomial ℤ) ∣ genFibonacciPoly 1 (1 ^ 2) 3 ∧
      (X ^ 2 + 1 : Polynomial ℤ) ∣ Polynomial.fibonacciPoly ℤ 3 ∧
      Polynomial.aeval Complex.I (X ^ 2 + 1 : Polynomial ℤ) = 0 := by
  have hm : (X ^ 2 + 1 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_add_C 1 (by decide)
  have hirr : Irreducible (X ^ 2 + 1 : Polynomial ℤ) :=
    irreducible_int_of_monic_deg_le_two hm (Or.inr Polynomial.natDegree_X_pow_add_C) fun _ r ↦ by
      simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith
  have hF3 : genFibonacciPoly 1 (1 ^ 2) 3 = X ^ 2 + 1 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, genFibonacciPoly_add_two, show (2 : ℕ) = 0 + 2 by rfl,
      genFibonacciPoly_add_two]; simp; ring
  have hF3' : Polynomial.fibonacciPoly ℤ 3 = X ^ 2 + 1 := by
    rw [← genFibonacciPoly_one_one]; simpa using hF3
  exact ⟨by decide, ⟨1, rfl⟩, hm, hirr, hF3 ▸ dvd_refl _, hF3' ▸ dvd_refl _, by simp⟩

/-- Non-degenerate joint-hypothesis witness for `thm_main_pos_lucas` and `cor_CGH_lucas` at
$(k, s, n, f, x) = (1, 1, 2, X^2 + 2, i\sqrt{2})$. -/
theorem witness_thm_main_pos_lucas :
    (1 : ℤ) ≠ 0 ∧ Even 2 ∧ 2 ≤ 2 ∧ (X ^ 2 + 2 : Polynomial ℤ).Monic ∧
      Irreducible (X ^ 2 + 2 : Polynomial ℤ) ∧
      (X ^ 2 + 2 : Polynomial ℤ) ∣ genLucasPoly 1 (1 ^ 2) 2 ∧
      (X ^ 2 + 2 : Polynomial ℤ) ∣ Polynomial.lucasPoly ℤ 2 ∧
      Polynomial.aeval (Complex.I * (Real.sqrt 2 : ℂ)) (X ^ 2 + 2 : Polynomial ℤ) = 0 := by
  have hm : (X ^ 2 + 2 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_add_C (2 : ℤ) (by decide)
  have hirr : Irreducible (X ^ 2 + 2 : Polynomial ℤ) :=
    irreducible_int_of_monic_deg_le_two hm (Or.inr Polynomial.natDegree_X_pow_add_C) fun _ r ↦ by
      simp only [eval_add, eval_pow, eval_X, eval_ofNat]; nlinarith
  have hL2 : genLucasPoly 1 (1 ^ 2) 2 = X ^ 2 + 2 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, genLucasPoly_add_two]; simp; ring
  have hL2' : Polynomial.lucasPoly ℤ 2 = X ^ 2 + 2 := by
    rw [← genLucasPoly_one_one]; simpa using hL2
  refine ⟨by decide, ⟨1, rfl⟩, le_rfl, hm, hirr, hL2 ▸ dvd_refl _, hL2' ▸ dvd_refl _, ?_⟩
  simp only [map_add, map_pow, aeval_X, map_ofNat, mul_pow, Complex.I_sq, ofReal_sqrt_two_sq]; ring

/-- Non-degenerate joint-hypothesis witness for `thm_main_neg_fibonacci` and `cor_cheb_part1` at
$(k, s, n, f, x) = (1, 1, 3, X - 1, 1)$. -/
theorem witness_thm_main_neg_fibonacci :
    (1 : ℤ) ≠ 0 ∧ 1 ≤ 3 ∧ (X - 1 : Polynomial ℤ).Monic ∧
      Irreducible (X - 1 : Polynomial ℤ) ∧
      (X - 1 : Polynomial ℤ) ∣ genFibonacciPoly 1 (-(1 ^ 2)) 3 ∧
      (X - 1 : Polynomial ℤ) ∣ chebyshevS 2 ∧
      Polynomial.aeval (1 : ℂ) (X - 1 : Polynomial ℤ) = 0 := by
  have hm : (X - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C 1
  have hirr : Irreducible (X - 1 : Polynomial ℤ) :=
    irreducible_int_of_monic_deg_le_two hm (Or.inl (Polynomial.natDegree_X_sub_C 1))
      fun h ↦ absurd (h.symm.trans (Polynomial.natDegree_X_sub_C 1)) (by decide)
  have hF3 : genFibonacciPoly 1 (-(1 ^ 2)) 3 = (X - 1) * (X + 1) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, genFibonacciPoly_add_two, show (2 : ℕ) = 0 + 2 by rfl,
      genFibonacciPoly_add_two]; simp; ring
  have hS2 : chebyshevS 2 = (X - 1) * (X + 1) := by
    rw [chebyshevS_eq_dicksonSecond, dicksonSecond_def, dickson_two]; norm_num; ring
  exact ⟨by decide, by decide, hm, hirr, ⟨X + 1, hF3⟩, ⟨X + 1, hS2⟩, by simp⟩

/-- Non-degenerate joint-hypothesis witness for `thm_main_neg_lucas` and `cor_cheb_part1` at
$(k, s, n, f, x) = (1, 1, 2, X^2 - 2, \sqrt{2})$. -/
theorem witness_thm_main_neg_lucas :
    (1 : ℤ) ≠ 0 ∧ 1 ≤ 2 ∧ (X ^ 2 - 2 : Polynomial ℤ).Monic ∧
      Irreducible (X ^ 2 - 2 : Polynomial ℤ) ∧
      (X ^ 2 - 2 : Polynomial ℤ) ∣ genLucasPoly 1 (-(1 ^ 2)) 2 ∧
      (X ^ 2 - 2 : Polynomial ℤ) ∣ chebyshevC 2 ∧
      Polynomial.aeval (Real.sqrt 2 : ℂ) (X ^ 2 - 2 : Polynomial ℤ) = 0 := by
  have hm : (X ^ 2 - 2 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_sub_C (2 : ℤ) (by decide)
  have hirr : Irreducible (X ^ 2 - 2 : Polynomial ℤ) :=
    irreducible_int_of_monic_deg_le_two hm (Or.inr (Polynomial.natDegree_X_pow_sub_C (2 : ℤ)))
      fun _ r ↦ by
        simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
        rcases (by omega : r ≤ -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ 2 ≤ r) with
          h | rfl | rfl | rfl | h <;> nlinarith
  have hL2 : genLucasPoly 1 (-(1 ^ 2)) 2 = X ^ 2 - 2 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, genLucasPoly_add_two]; simp; ring
  have hC2 : chebyshevC 2 = X ^ 2 - 2 := by
    rw [chebyshevC_eq_dicksonFirst, dicksonFirst_def, dickson_two]; norm_num
  refine ⟨by decide, by decide, hm, hirr, hL2 ▸ dvd_refl _, hC2 ▸ dvd_refl _, ?_⟩
  simp only [map_sub, map_pow, aeval_X, map_ofNat, ofReal_sqrt_two_sq, sub_self]

/-- Non-degenerate joint-hypothesis witness for `cor_cheb_part2` at $n = 2$,
$x = \sqrt{2}/2$. -/
theorem witness_cor_cheb_part2 :
    1 ≤ 2 ∧ Polynomial.aeval ((Real.sqrt 2 : ℂ) / 2) (chebyshevT 2) = 0 := by
  refine ⟨by decide, ?_⟩
  have hT2 : chebyshevT 2 = 2 * X ^ 2 - 1 := by
    change Chebyshev.T ℤ 2 = 2 * X ^ 2 - 1; simp [Chebyshev.T_two]
  rw [hT2]
  simp only [map_sub, map_mul, map_ofNat, map_pow, aeval_X, map_one, div_pow, ofReal_sqrt_two_sq]
  norm_num

/-- Non-degenerate joint-hypothesis witness for `prop_main` at $m = 5$, $c = 1$,
$\zeta = \zeta_5$. -/
theorem witness_prop_main :
    1 < 5 ∧ IsPrimitiveRoot (zeta 5) 5 ∧
      ℚ⟮zeta 5 + ((1 : ℤ) : ℂ) * (zeta 5)⁻¹⟯ < ℚ⟮zeta 5⟯ := by
  have hζ : IsPrimitiveRoot (zeta 5) 5 := by
    rw [zeta_def]; exact Complex.isPrimitiveRoot_exp 5 (by decide)
  refine ⟨by decide, hζ, (lem_proper (by decide) hζ 1).mpr ⟨(zeta 5)⁻¹, hζ.inv, ?_, ?_⟩⟩
  · intro heq
    have hsq : (zeta 5) ^ 2 = 1 := by
      have h := congrArg (· * zeta 5) heq
      rwa [inv_mul_cancel₀ (hζ.ne_zero (by decide)), ← sq, eq_comm] at h
    have hdvd : 5 ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
    omega
  · simp [add_comm]

end Papers.arxiv_2609_38844
