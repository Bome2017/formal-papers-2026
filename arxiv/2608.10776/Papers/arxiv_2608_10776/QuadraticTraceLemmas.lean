module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Permutation polynomials from the trace functions", arXiv:2608.10776v1,
   https://arxiv.org/abs/2608.10776v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_10776.Basic

/-!
# Preliminary Permutation Polynomials with Quadratic and Inversive Trace Terms

This module formalizes the foundational permutation polynomial constructions from Section 2
(`PPs_Trace.tex`, lines 182–198) that underpin the main
characterizations over $\mathbb{F}_{q^2}$ and $\mathbb{F}_{q^3}$ in Section 3:

1. **`lemma2_1` (`\label{L21}`, Zha–Hu–Zhang, Theorem 10)**: over any finite field extension
   $L / K$ of cardinality $q = |K|$ and degree $n = [L : K]$, for every $\gamma \in K^\times$,
   $$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^2 - X^{q+1})$$
   is a permutation polynomial over $L$.
2. **`lemma2_2` (`\label{L22}`, Jiang–Yuan–Li–Qu, Theorem 4.1)**: over a quadratic extension
   $L / K$ of finite fields in characteristic $2$ with $|K| = q = 2^m$,
   $$f(X) = X + \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1})$$
   is a permutation polynomial over $L$.
3. **`lemma2_3` (`\label{L23}`, Jiang–Yuan–Li–Qu, Theorem 4.2)**: over a quadratic extension
   $L / K$ of finite fields in characteristic $2$ with $|K| = q = 2^m$,
   $$f(X) = X + \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1})$$
   is a permutation polynomial over $L$.

## Main declarations

* `Papers.«arxiv-2608.10776».lemma2_1`: Zha–Hu–Zhang permutation polynomial
  $X + \gamma \mathrm{Tr}_{L/K}(X^2 - X^{q+1})$.
* `Papers.«arxiv-2608.10776».lemma2_2`: Jiang–Yuan–Li–Qu permutation polynomial
  $X + \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1})$ over $\mathbb{F}_{q^2}$.
* `Papers.«arxiv-2608.10776».lemma2_3`: Jiang–Yuan–Li–Qu permutation polynomial
  $X + \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1})$ over $\mathbb{F}_{q^2}$.

## Source correspondence

* `PPs_Trace.tex`:
  * `\label{L21}` (lines 184–191): `lemma2_1`.
  * `\label{L22}` (lines 192–194): `lemma2_2`.
  * `\label{L23}` (lines 195–197): `lemma2_3`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section Lemma21

/-- **Lemma 2.1 (`\label{L21}`, Zha–Hu–Zhang, Theorem 10)**: for any finite field extension
$L / K$ with $q = |K|$ and any $\gamma \in K^\times$, the polynomial
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^2 - X^{q+1}) \in L[X]$ permutes $L$. -/
theorem lemma2_1
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]
    {γ : K} (_hγ : γ ≠ 0) :
    (X + C (algebraMap K L γ) *
      relTracePoly K L (X ^ 2 - X ^ (Nat.card K + 1))).IsPermutation := by
  let q := Nat.card K
  let f : L[X] := X + C (algebraMap K L γ) * relTracePoly K L (X ^ 2 - X ^ (q + 1))
  have hshift : ∀ (a : L) (u : K),
      let c := algebraMap K L (γ * u)
      Algebra.trace K L ((a - c) ^ 2 - (a - c) ^ (q + 1)) =
        Algebra.trace K L (a ^ 2 - a ^ (q + 1)) := by
    intro a u
    dsimp only
    set c : L := algebraMap K L (γ * u)
    have hcq : c ^ q = c := algebraMap_pow_natCard K L (γ * u)
    have hid : (a - c) ^ 2 - (a - c) ^ (q + 1) =
        (a ^ 2 - a ^ (q + 1)) + c * (a ^ q - a) := by
      rw [pow_succ (a - c) q, sub_pow_two]
      have hsubq : (a - c) ^ q = a ^ q - c := by
        have hfr : (a - c) ^ Nat.card K = a ^ Nat.card K - c ^ Nat.card K := by
          let _ := Fintype.ofFinite K
          simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
            map_sub (FiniteField.frobeniusAlgHom K L) a c
        change (a - c) ^ Nat.card K = a ^ Nat.card K - c
        rw [hfr, hcq]
      rw [hsubq, pow_succ a q]
      ring
    rw [hid, map_add]
    have hmul : Algebra.trace K L (c * (a ^ q - a)) =
        (γ * u) * Algebra.trace K L (a ^ q - a) := by
      have hsmul : c * (a ^ q - a) = (γ * u) • (a ^ q - a) :=
        (Algebra.smul_def (γ * u) (a ^ q - a)).symm
      rw [hsmul, map_smul, smul_eq_mul]
    rw [hmul, trace_pow_natCard_sub_self K L a, mul_zero, add_zero]
  rw [Polynomial.isPermutation_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨
    fun a : L ↦ a - algebraMap K L (γ * Algebra.trace K L (a ^ 2 - a ^ (q + 1))),
    fun x : L ↦ ?_,
    fun a : L ↦ ?_⟩
  · dsimp only
    have hev : f.eval x =
        x + algebraMap K L (γ * Algebra.trace K L (x ^ 2 - x ^ (q + 1))) := by
      simp [f]
    rw [hev]
    set u : K := Algebra.trace K L (x ^ 2 - x ^ (q + 1))
    set a : L := x + algebraMap K L (γ * u)
    have hx : x = a - algebraMap K L (γ * u) := by simp [a]
    have htr : Algebra.trace K L (a ^ 2 - a ^ (q + 1)) = u := by
      rw [← hshift a u, ← hx]
    rw [htr]
    simp [a]
  · dsimp only
    set u0 : K := Algebra.trace K L (a ^ 2 - a ^ (q + 1))
    have hev : f.eval (a - algebraMap K L (γ * u0)) =
        (a - algebraMap K L (γ * u0)) +
          algebraMap K L (γ * Algebra.trace K L
            ((a - algebraMap K L (γ * u0)) ^ 2 - (a - algebraMap K L (γ * u0)) ^ (q + 1))) := by
      simp [f]
    rw [hev, hshift a u0]
    simp [u0]

end Lemma21

section QuadraticCharTwoHelpers

private lemma eq_of_add_eq_two_mul {R : Type*} [Ring R] [CharP R 2] {a b : R} (c : R)
    (h : a + b = 2 * c) : a = b :=
  CharTwo.add_eq_zero.mp (by rw [h, CharTwo.two_eq_zero, zero_mul])

private lemma add_pow_natCard
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] (a b : L) :
    (a + b) ^ Nat.card K = a ^ Nat.card K + b ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom K L) a b

private lemma algebraMap_trace_eq_add_pow_of_finrank_two
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : Module.finrank K L = 2) (y : L) :
    algebraMap K L (Algebra.trace K L y) = y + y ^ Nat.card K := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L y, hdeg, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one]

private lemma quadratic_ext_sq_pow_natCard
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : Module.finrank K L = 2) (y : L) :
    (y ^ Nat.card K) ^ Nat.card K = y := by
  have hq2 : Nat.card K ^ 2 = Nat.card L := by
    rw [← hdeg]
    exact (Module.natCard_eq_pow_finrank (K := K) (V := L)).symm
  rw [← pow_mul, ← sq, hq2]
  let _ := Fintype.ofFinite L
  simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card y

private lemma trace_inversive_term_of_finrank_two
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {x : L} (hx : x ≠ 0) :
    let q := Nat.card K
    let t := x + x ^ q
    let N := x ^ (q + 1)
    algebraMap K L (Algebra.trace K L (x ^ (2 * q - 1))) = t * (t ^ 2 + N) / N := by
  intro q t N
  have hq_pos : 0 < q := Finite.card_pos
  have hN0 : N ≠ 0 := pow_ne_zero (q + 1) hx
  rw [algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg]
  have h1 : x ^ (2 * q - 1) * N = x ^ (3 * q) := by
    dsimp only [N]
    rw [← pow_add]
    congr 1
    omega
  have h2 : (x ^ (2 * q - 1)) ^ q * N = x ^ 3 := by
    rw [← pow_mul]
    have hsplit : (2 * q - 1) * q = 2 * (q * q) - q := by
      rw [Nat.sub_mul, one_mul, mul_assoc]
    have hqq : x ^ (q * q) = x := by
      rw [pow_mul]
      exact quadratic_ext_sq_pow_natCard K L hdeg x
    have h2qq : x ^ (2 * (q * q)) = x ^ 2 := by
      rw [mul_comm 2, pow_mul, hqq]
    have hge : q ≤ 2 * (q * q) := by
      have h1le : 1 ≤ q := hq_pos
      nlinarith
    have hmul_back : x ^ (2 * (q * q) - q) * x ^ q = x ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hge, h2qq]
    calc x ^ ((2 * q - 1) * q) * N
        = x ^ (2 * (q * q) - q) * (x ^ q * x) := by
            rw [hsplit]
            dsimp only [N]
            rw [pow_succ]
      _ = (x ^ (2 * (q * q) - q) * x ^ q) * x := by ring
      _ = x ^ 2 * x := by rw [hmul_back]
      _ = x ^ 3 := by ring
  have hnum : (x ^ (2 * q - 1) + (x ^ (2 * q - 1)) ^ q) * N = t * (t ^ 2 + N) := by
    rw [add_mul, h1, h2]
    have h3q : x ^ (3 * q) = (x ^ q) ^ 3 := by rw [mul_comm 3, pow_mul]
    rw [h3q]
    dsimp only [t, N]
    rw [pow_succ]
    exact eq_of_add_eq_two_mul
      ((x ^ q) ^ 3 + x ^ 3 + x ^ 2 * x ^ q * 2 + x * (x ^ q) ^ 2 * 2) (by ring)
  rw [eq_div_iff hN0]
  exact hnum

private lemma not_exists_shift_of_inversive_cubic
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {x u : L} (huq : u ^ Nat.card K = u)
    (hu0 : u ≠ 0) (ht0 : x + x ^ Nat.card K ≠ 0)
    (hcancel : x ^ (Nat.card K + 1) * (x + u) ^ (Nat.card K + 1) =
      (x + x ^ Nat.card K) ^ 3 * ((x + x ^ Nat.card K) + u)) :
    False := by
  let q := Nat.card K
  let t := x + x ^ q
  let N := x ^ (q + 1)
  have hq_pos : 0 < q := Finite.card_pos
  have hxq : (x + u) ^ q = x ^ q + u := by
    rw [add_pow_natCard K L x u, huq]
  have hN2 : (x + u) ^ (q + 1) = N + u * t + u ^ 2 := by
    dsimp only [N, t]
    rw [pow_succ, hxq, pow_succ]
    ring
  change N * (x + u) ^ (q + 1) = t ^ 3 * (t + u) at hcancel
  rw [hN2] at hcancel
  let z := x / t
  let w := u / t
  have hw0 : w ≠ 0 := div_ne_zero hu0 ht0
  have htq : t ^ q = t := by
    dsimp only [t]
    rw [add_pow_natCard K L x (x ^ q), quadratic_ext_sq_pow_natCard K L hdeg x, add_comm]
  have hwq : w ^ q = w := by
    dsimp only [w]
    rw [div_pow, huq, htq]
  have hzq : z ^ q = z + 1 := by
    dsimp only [z]
    rw [div_pow, htq]
    have hadd : x ^ q + t = x := by
      dsimp only [t]
      exact eq_of_add_eq_two_mul (x ^ q + x) (by ring)
    calc x ^ q / t = x ^ q / t + 1 - 1 := by ring
      _ = x ^ q / t + t / t - 1 := by rw [div_self ht0]
      _ = (x ^ q + t) / t - 1 := by rw [← add_div]
      _ = z - 1 := by rw [hadd]
      _ = z + 1 := eq_of_add_eq_two_mul z (by ring)
  have hN_eq : N = t ^ 2 * (z ^ 2 + z) := by
    have hxz : x = t * z := (mul_div_cancel₀ x ht0).symm
    have hxq_eq : x ^ q = t * (z + 1) := by
      have h1 : (x / t) ^ q * t = (z + 1) * t := by rw [hzq]
      rw [div_pow, htq, div_mul_cancel₀ _ ht0] at h1
      simpa [mul_comm] using h1
    calc N = x ^ q * x := by dsimp only [N]; rw [pow_succ]
      _ = (t * (z + 1)) * (t * z) := by rw [hxq_eq, hxz]
      _ = t ^ 2 * (z ^ 2 + z) := by ring
  have hpoly : (z ^ 2 + (w + 1) * z + 1) * (z ^ 2 + (w + 1) * z + (w + 1)) = 0 := by
    have hdiv : (N * (N + u * t + u ^ 2) + t ^ 3 * (t + u)) / t ^ 4 = 0 := by
      rw [CharTwo.add_eq_zero.mpr hcancel, zero_div]
    have hu_eq : u = t * w := (mul_div_cancel₀ u ht0).symm
    rw [hN_eq, hu_eq] at hdiv
    have hquot :
        (t ^ 2 * (z ^ 2 + z) * (t ^ 2 * (z ^ 2 + z) + t * w * t + (t * w) ^ 2) +
          t ^ 3 * (t + t * w)) / t ^ 4 =
        (z ^ 2 + (w + 1) * z + 1) * (z ^ 2 + (w + 1) * z + (w + 1)) := by
      rw [div_eq_iff (pow_ne_zero 4 ht0)]
      have hgen : ∀ (T : L),
          T ^ 2 * (z ^ 2 + z) * (T ^ 2 * (z ^ 2 + z) + T * w * T + (T * w) ^ 2) +
            T ^ 3 * (T + T * w) =
          (z ^ 2 + (w + 1) * z + 1) * (z ^ 2 + (w + 1) * z + (w + 1)) * T ^ 4 := fun T ↦
        eq_of_add_eq_two_mul
          (T ^ 4 * (z ^ 4 + z ^ 3 * w + z ^ 3 * 2 + z ^ 2 * w ^ 2 + z ^ 2 * w * 2 +
            z ^ 2 * 2 + z * w ^ 2 + z * w * 2 + z + w + 1)) (by ring)
      exact hgen t
    rwa [hquot] at hdiv
  have hfac_rel :
      (z ^ 2 + (w + 1) * z + 1) ^ q = z ^ 2 + (w + 1) * z + (w + 1) := by
    rw [add_pow_natCard K L, add_pow_natCard K L, mul_pow, add_pow_natCard K L w 1,
      one_pow, ← pow_mul, mul_comm 2, pow_mul, hzq, hwq]
    exact eq_of_add_eq_two_mul (z ^ 2 + z * w + z * 2 + w + 2) (by ring)
  have hfac_rel2 :
      (z ^ 2 + (w + 1) * z + (w + 1)) ^ q = z ^ 2 + (w + 1) * z + 1 := by
    have hq2 : q ^ 2 = Nat.card L := by
      rw [← hdeg]
      exact (Module.natCard_eq_pow_finrank (K := K) (V := L)).symm
    rw [← hfac_rel, ← pow_mul, ← sq, hq2]
    let _ := Fintype.ofFinite L
    simpa [Nat.card_eq_fintype_card] using
      FiniteField.pow_card (z ^ 2 + (w + 1) * z + 1)
  rcases mul_eq_zero.mp hpoly with hf1 | hf2
  · have hf2' : z ^ 2 + (w + 1) * z + (w + 1) = 0 := by
      rw [← hfac_rel, hf1, zero_pow hq_pos.ne']
    have hw_zero : w = 0 := by
      have hdiff : (z ^ 2 + (w + 1) * z + 1) + (z ^ 2 + (w + 1) * z + (w + 1)) = 0 := by
        rw [hf1, hf2', add_zero]
      have hsimp :
          (z ^ 2 + (w + 1) * z + 1) + (z ^ 2 + (w + 1) * z + (w + 1)) = w :=
        eq_of_add_eq_two_mul (z ^ 2 + w * z + z + w + 1) (by ring)
      rwa [hsimp] at hdiff
    exact hw0 hw_zero
  · have hf1' : z ^ 2 + (w + 1) * z + 1 = 0 := by
      rw [← hfac_rel2, hf2, zero_pow hq_pos.ne']
    have hw_zero : w = 0 := by
      have hdiff : (z ^ 2 + (w + 1) * z + 1) + (z ^ 2 + (w + 1) * z + (w + 1)) = 0 := by
        rw [hf1', hf2, add_zero]
      have hsimp :
          (z ^ 2 + (w + 1) * z + 1) + (z ^ 2 + (w + 1) * z + (w + 1)) = w :=
        eq_of_add_eq_two_mul (z ^ 2 + w * z + z + w + 1) (by ring)
      rwa [hsimp] at hdiff
    exact hw0 hw_zero

private lemma isPermutation_of_inversive_trace_form
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) (H : L[X]) (g : L → L)
    (hg0 : g 0 = 0)
    (hH0 : H.eval 0 = 0)
    (hev : ∀ x : L, x ≠ 0 →
      (relTracePoly K L H).eval x =
        g (x + x ^ Nat.card K) + (x + x ^ Nat.card K) ^ 3 / x ^ (Nat.card K + 1)) :
    (X + relTracePoly K L H).IsPermutation := by
  let q := Nat.card K
  let f : L[X] := X + relTracePoly K L H
  have hq_pos : 0 < q := Finite.card_pos
  have hf0 : f.eval 0 = 0 := by
    simp [f, eval_relTracePoly, hH0]
  rw [Polynomial.isPermutation_iff_injective]
  intro x₁ x₂ hfeq
  have hu₁q : ((relTracePoly K L H).eval x₁) ^ q = (relTracePoly K L H).eval x₁ := by
    rw [eval_relTracePoly]
    exact algebraMap_pow_natCard K L _
  have hu₂q : ((relTracePoly K L H).eval x₂) ^ q = (relTracePoly K L H).eval x₂ := by
    rw [eval_relTracePoly]
    exact algebraMap_pow_natCard K L _
  have hsum : x₁ + (relTracePoly K L H).eval x₁ = x₂ + (relTracePoly K L H).eval x₂ := by
    simpa [f] using hfeq
  set u := (relTracePoly K L H).eval x₁ + (relTracePoly K L H).eval x₂
  have huq : u ^ q = u := by
    rw [add_pow_natCard K L, hu₁q, hu₂q]
  have hx₂ : x₂ = x₁ + u := by
    have h1 : x₂ + (relTracePoly K L H).eval x₂ + (relTracePoly K L H).eval x₂ =
        (x₁ + (relTracePoly K L H).eval x₁) + (relTracePoly K L H).eval x₂ := by rw [hsum]
    simpa [u, add_assoc, CharTwo.add_self_eq_zero] using h1
  by_cases hu0 : u = 0
  · rw [hx₂, hu0, add_zero]
  · exfalso
    have ht_eq : x₂ + x₂ ^ q = x₁ + x₁ ^ q := by
      rw [hx₂, add_pow_natCard K L x₁ u, huq]
      exact eq_of_add_eq_two_mul (x₁ + x₁ ^ q + u) (by ring)
    have hx₁0 : x₁ ≠ 0 := by
      intro hx₁_eq
      have h20 : f.eval x₂ = 0 := by
        have h' : f.eval x₁ = f.eval x₂ := hfeq
        rw [hx₁_eq, hf0] at h'
        exact h'.symm
      by_cases hx₂_eq : x₂ = 0
      · apply hu0
        have : x₂ = x₁ + u := hx₂
        rw [hx₁_eq, hx₂_eq, zero_add] at this
        exact this.symm
      · have hx₂_u : x₂ = u := by simpa [hx₁_eq] using hx₂
        have ht2 : x₂ + x₂ ^ q = 0 := by
          rw [hx₂_u, huq, CharTwo.add_self_eq_zero]
        have hev2 : f.eval x₂ = x₂ + (relTracePoly K L H).eval x₂ := by simp [f]
        rw [hev2, hev x₂ hx₂_eq, ht2, hg0, zero_pow (by positivity), zero_div, add_zero, add_zero]
          at h20
        exact hu0 (hx₂_u ▸ h20)
    have hx₂0 : x₂ ≠ 0 := by
      intro hx₂_eq
      have h10 : f.eval x₁ = 0 := by
        have h' : f.eval x₁ = f.eval x₂ := hfeq
        rw [hx₂_eq, hf0] at h'
        exact h'
      have hx₁_u : x₁ = u := by
        have h' : x₁ + u + u = 0 + u := by
          have : (0 : L) = x₁ + u := hx₂_eq ▸ hx₂
          rw [← this]
        simpa [add_assoc, CharTwo.add_self_eq_zero] using h'
      have ht1 : x₁ + x₁ ^ q = 0 := by
        rw [hx₁_u, huq, CharTwo.add_self_eq_zero]
      have hev1 : f.eval x₁ = x₁ + (relTracePoly K L H).eval x₁ := by simp [f]
      rw [hev1, hev x₁ hx₁0, ht1, hg0, zero_pow (by positivity), zero_div, add_zero, add_zero]
        at h10
      exact hu0 (hx₁_u ▸ h10)
    have ht0 : x₁ + x₁ ^ q ≠ 0 := by
      intro htz
      have hu1_zero : (relTracePoly K L H).eval x₁ = 0 := by
        rw [hev x₁ hx₁0, htz, hg0, zero_pow (by positivity), zero_div, add_zero]
      have hu2_zero : (relTracePoly K L H).eval x₂ = 0 := by
        rw [hev x₂ hx₂0, ht_eq, htz, hg0, zero_pow (by positivity), zero_div, add_zero]
      apply hu0
      simp [u, hu1_zero, hu2_zero]
    have hu1_val : (relTracePoly K L H).eval x₁ =
        g (x₁ + x₁ ^ q) + (x₁ + x₁ ^ q) ^ 3 / x₁ ^ (q + 1) :=
      hev x₁ hx₁0
    have hu2_val : (relTracePoly K L H).eval x₂ =
        g (x₁ + x₁ ^ q) + (x₁ + x₁ ^ q) ^ 3 / x₂ ^ (q + 1) := by
      have h' := hev x₂ hx₂0
      rwa [ht_eq] at h'
    have hN10 : x₁ ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx₁0
    have hN20 : x₂ ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx₂0
    have hu_rel : u = (x₁ + x₁ ^ q) ^ 3 / x₁ ^ (q + 1) + (x₁ + x₁ ^ q) ^ 3 / x₂ ^ (q + 1) := by
      dsimp only [u]
      rw [hu1_val, hu2_val]
      exact eq_of_add_eq_two_mul
        (g (x₁ + x₁ ^ q) + (x₁ + x₁ ^ q) ^ 3 / x₁ ^ (q + 1) +
          (x₁ + x₁ ^ q) ^ 3 / x₂ ^ (q + 1)) (by ring)
    have hxu_q : (x₁ + u) ^ q = x₁ ^ q + u := by
      change (x₁ + u) ^ Nat.card K = x₁ ^ Nat.card K + u
      rw [add_pow_natCard K L x₁ u, huq]
    have hN12 : x₁ ^ (q + 1) + x₂ ^ (q + 1) = u * ((x₁ + x₁ ^ q) + u) := by
      rw [hx₂, pow_succ (x₁ + u) q, hxu_q, pow_succ x₁ q]
      have hgen : ∀ U : L,
          x₁ ^ q * x₁ + (x₁ ^ q + U) * (x₁ + U) = U * (x₁ + x₁ ^ q + U) := fun U ↦
        eq_of_add_eq_two_mul (x₁ ^ q * x₁ + U * (x₁ + x₁ ^ q + U)) (by ring)
      exact hgen u
    have hm : u * (x₁ ^ (q + 1) * x₂ ^ (q + 1)) =
        u * ((x₁ + x₁ ^ q) ^ 3 * ((x₁ + x₁ ^ q) + u)) := by
      calc u * (x₁ ^ (q + 1) * x₂ ^ (q + 1))
          = ((x₁ + x₁ ^ q) ^ 3 / x₁ ^ (q + 1) + (x₁ + x₁ ^ q) ^ 3 / x₂ ^ (q + 1)) *
              (x₁ ^ (q + 1) * x₂ ^ (q + 1)) := by rw [← hu_rel]
        _ = (x₁ + x₁ ^ q) ^ 3 * (x₁ ^ (q + 1) + x₂ ^ (q + 1)) := by
              field_simp [hN10, hN20]
              ring
        _ = (x₁ + x₁ ^ q) ^ 3 * (u * ((x₁ + x₁ ^ q) + u)) := by rw [hN12]
        _ = u * ((x₁ + x₁ ^ q) ^ 3 * ((x₁ + x₁ ^ q) + u)) := by ring
    have hprod : x₁ ^ (q + 1) * (x₁ + u) ^ (q + 1) =
        (x₁ + x₁ ^ q) ^ 3 * ((x₁ + x₁ ^ q) + u) := by
      rw [← hx₂]
      exact mul_left_cancel₀ hu0 hm
    exact not_exists_shift_of_inversive_cubic K L hdeg huq hu0 ht0 hprod

end QuadraticCharTwoHelpers

section Lemma22And23

/-- **Lemma 2.2 (`\label{L22}`, Jiang–Yuan–Li–Qu, Theorem 4.1)**: for a quadratic extension
$L / K$ of finite fields in characteristic $2$ with $q = |K|$, the polynomial
$f(X) = X + \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1}) \in L[X]$ permutes $L$. -/
theorem lemma2_2
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) :
    (X + relTracePoly K L (X + X ^ 2 + X ^ (2 * Nat.card K - 1))).IsPermutation := by
  let q := Nat.card K
  have hq_pos : 0 < q := Finite.card_pos
  refine isPermutation_of_inversive_trace_form K L hdeg
    (X + X ^ 2 + X ^ (2 * q - 1)) (fun y : L ↦ y ^ 2)
    (zero_pow two_ne_zero) ?_ ?_
  · have hexp : 2 * q - 1 ≠ 0 := by omega
    simp [hexp]
  · intro x hx
    rw [eval_relTracePoly, eval_add, eval_add, eval_X, eval_pow, eval_X, eval_pow, eval_X,
      map_add (Algebra.trace K L), map_add (Algebra.trace K L),
      map_add (algebraMap K L), map_add (algebraMap K L),
      algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg x,
      algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ 2),
      trace_inversive_term_of_finrank_two K L hdeg hx]
    have hsq : (x ^ 2) ^ q = (x ^ q) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
    rw [hsq]
    have hid1 : (x + x ^ q) + (x ^ 2 + (x ^ q) ^ 2) = (x + x ^ q) ^ 2 + (x + x ^ q) :=
      eq_of_add_eq_two_mul (x ^ 2 + x * x ^ q + (x ^ q) ^ 2 + x + x ^ q) (by ring)
    have hid2 : (x + x ^ q) * ((x + x ^ q) ^ 2 + x ^ (q + 1)) / x ^ (q + 1) =
        (x + x ^ q) ^ 3 / x ^ (q + 1) + (x + x ^ q) := by
      have hN0 : x ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx
      field_simp [hN0]
    rw [hid1, hid2]
    exact eq_of_add_eq_two_mul ((x + x ^ q) ^ 2 + (x + x ^ q) ^ 3 / x ^ (q + 1) + (x + x ^ q))
      (by ring)

/-- **Lemma 2.3 (`\label{L23}`, Jiang–Yuan–Li–Qu, Theorem 4.2)**: for a quadratic extension
$L / K$ of finite fields in characteristic $2$ with $q = |K|$, the polynomial
$f(X) = X + \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1}) \in L[X]$ permutes $L$. -/
theorem lemma2_3
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) :
    (X + relTracePoly K L
      (X + X ^ 3 + X ^ (Nat.card K + 2) + X ^ (2 * Nat.card K - 1))).IsPermutation := by
  let q := Nat.card K
  have hq_pos : 0 < q := Finite.card_pos
  refine isPermutation_of_inversive_trace_form K L hdeg
    (X + X ^ 3 + X ^ (q + 2) + X ^ (2 * q - 1)) (fun y : L ↦ y ^ 3)
    (zero_pow (by decide)) ?_ ?_
  · have hexp : 2 * q - 1 ≠ 0 := by omega
    simp [hexp]
  · intro x hx
    rw [eval_relTracePoly, eval_add, eval_add, eval_add, eval_X, eval_pow, eval_X,
      eval_pow, eval_X, eval_pow, eval_X,
      map_add (Algebra.trace K L), map_add (Algebra.trace K L), map_add (Algebra.trace K L),
      map_add (algebraMap K L), map_add (algebraMap K L), map_add (algebraMap K L),
      algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg x,
      algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ 3),
      algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ (q + 2)),
      trace_inversive_term_of_finrank_two K L hdeg hx]
    have h3q : (x ^ 3) ^ q = (x ^ q) ^ 3 := by rw [← pow_mul, mul_comm 3, pow_mul]
    have hq2q : (x ^ (q + 2)) ^ q = x * (x ^ q) ^ 2 := by
      rw [pow_add, mul_pow, quadratic_ext_sq_pow_natCard K L hdeg x,
        ← pow_mul, mul_comm 2, pow_mul]
    have hxq2_val : x ^ (q + 2) = x ^ q * x ^ 2 := by rw [pow_add]
    rw [h3q, hq2q, hxq2_val]
    have hid1 : (x + x ^ q) + (x ^ 3 + (x ^ q) ^ 3) + (x ^ q * x ^ 2 + x * (x ^ q) ^ 2) =
        (x + x ^ q) ^ 3 + (x + x ^ q) :=
      eq_of_add_eq_two_mul
        (x ^ 3 + (x ^ q) ^ 3 + x ^ 2 * x ^ q * 2 + x * (x ^ q) ^ 2 * 2 + x + x ^ q) (by ring)
    have hid2 : (x + x ^ q) * ((x + x ^ q) ^ 2 + x ^ (q + 1)) / x ^ (q + 1) =
        (x + x ^ q) ^ 3 / x ^ (q + 1) + (x + x ^ q) := by
      have hN0 : x ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx
      field_simp [hN0]
    rw [hid1, hid2]
    exact eq_of_add_eq_two_mul ((x + x ^ q) ^ 3 + (x + x ^ q) ^ 3 / x ^ (q + 1) + (x + x ^ q))
      (by ring)

end Lemma22And23

end Papers.arxiv_2608_10776
