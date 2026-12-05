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

public import «Papers».arxiv_2608_10776.QuadraticTraceLemmas

/-!
# Necessary and Sufficient Conditions over $\mathbb{F}_{q^2}$ and $\mathbb{F}_{q^3}$

This module formalizes Section 3 (`PPs_Trace.tex`, lines 242–457)
of *Permutation polynomials from the trace functions* (`arXiv:2608.10776`), determining exact
necessary and sufficient conditions on the coefficient $\gamma$ in characteristic $2$:

1. **`theorem3_1` (`\label{T31}`, lines 245–319)**: over a cubic extension $L / K$ of finite
   fields in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$,
   $$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^2 + X^{q+1})$$
   is a permutation polynomial over $L$ if and only if $\gamma \in K$ (i.e.,
   $\gamma \in \mathrm{range}(\mathrm{algebraMap}\,K\,L)$).
2. **`theorem3_2` (`\label{T32}`, lines 324–394)**: over a quadratic extension $L / K$ of finite
   fields in characteristic $2$ with $q = |K| = 2^m$, $m$ odd, and $\gamma \in K$,
   $$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1})$$
   is a permutation polynomial over $L$ if and only if $\gamma \in \{0, 1\}$.
3. **`theorem3_3` (`\label{T33}`, lines 398–457)**: over a quadratic extension $L / K$ of finite
   fields in characteristic $2$ with $q = |K| = 2^m$, $m$ odd, and $\gamma \in K$,
   $$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1})$$
   is a permutation polynomial over $L$ if and only if $\gamma \in \{0, 1\}$.

## Main declarations

* `Papers.«arxiv-2608.10776».theorem3_1`: characterization over $\mathbb{F}_{q^3}$ for
  $X + \gamma \mathrm{Tr}_{L/K}(X^2 + X^{q+1})$.
* `Papers.«arxiv-2608.10776».theorem3_2`: characterization over $\mathbb{F}_{q^2}$ ($m$ odd) for
  $X + \gamma \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1})$.
* `Papers.«arxiv-2608.10776».theorem3_3`: characterization over $\mathbb{F}_{q^2}$ ($m$ odd) for
  $X + \gamma \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1})$.

## Source correspondence

* `PPs_Trace.tex`:
  * `\label{T31}` (lines 245–319): `theorem3_1`.
  * `\label{T32}` (lines 324–394): `theorem3_2`.
  * `\label{T33}` (lines 398–457): `theorem3_3`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section Helpers

private lemma eq_of_add_eq_two_mul {R : Type*} [Ring R] [CharP R 2] {a b : R} (c : R)
    (h : a + b = 2 * c) : a = b :=
  CharTwo.add_eq_zero.mp (by rw [h, CharTwo.two_eq_zero, zero_mul])

private lemma add_pow_natCard
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] (a b : L) :
    (a + b) ^ Nat.card K = a ^ Nat.card K + b ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom K L) a b

private lemma algebraMap_trace_eq_sum_three_of_finrank_three
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : Module.finrank K L = 3) (y : L) :
    let q := Nat.card K
    algebraMap K L (Algebra.trace K L y) = y + y ^ q + y ^ (q ^ 2) := by
  intro q
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L y, hdeg]
  simp [Finset.sum_range_succ, add_assoc, q]

private lemma cubic_ext_cube_pow_natCard
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : Module.finrank K L = 3) (y : L) :
    y ^ (Nat.card K ^ 3) = y := by
  have hq3 : Nat.card K ^ 3 = Nat.card L := by
    rw [← hdeg]
    exact (Module.natCard_eq_pow_finrank (K := K) (V := L)).symm
  rw [hq3]
  let _ := Fintype.ofFinite L
  simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card y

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

end Helpers

section Theorem31

/-- **Theorem 3.1 (`\label{T31}`)**: let $L / K$ be a cubic extension of finite fields in
characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$. Then
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^2 + X^{q+1}) \in L[X]$$
is a permutation polynomial over $L$ if and only if $\gamma \in K$ (that is,
$\gamma \in \mathrm{range}(\mathrm{algebraMap}\,K\,L)$). -/
theorem theorem3_1
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 3) (γ : L) :
    (X + C γ * relTracePoly K L (X ^ 2 + X ^ (Nat.card K + 1))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let q := Nat.card K
  let f : L[X] := X + C γ * relTracePoly K L (X ^ 2 + X ^ (q + 1))
  have hq_pos : 0 < q := Finite.card_pos
  refine ⟨?_, ?_⟩
  · intro hf
    rw [Polynomial.isPermutation_iff_injective] at hf
    by_contra hγ_not_mem
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      exact hγ_not_mem ⟨0, map_zero _⟩
    have hγq_ne : γ ^ q ≠ γ := fun hq ↦
      hγ_not_mem ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hq)
    have hγq2_ne : γ ^ (q ^ 2) ≠ γ ^ q := by
      intro hq2
      have hpow := congrArg (· ^ q) hq2
      have hq3 : (γ ^ (q ^ 2)) ^ q = γ := by
        rw [← pow_mul, ← pow_succ]
        exact cubic_ext_cube_pow_natCard K L hdeg γ
      rw [hq3, ← pow_mul, ← sq] at hpow
      exact hγq_ne (hq2.symm.trans hpow.symm)
    set A : K := Algebra.trace K L (γ ^ 2 + γ ^ (q + 1))
    by_cases hA0 : A = 0
    · have hA_map :
          (γ ^ 2 + γ ^ (2 * q) + γ ^ (2 * q ^ 2)) +
            (γ ^ (q + 1) + γ ^ (q ^ 2 + q) + γ ^ (q ^ 2 + 1)) = 0 := by
        have h0 : algebraMap K L A = 0 := by rw [hA0, map_zero]
        rw [algebraMap_trace_eq_sum_three_of_finrank_three K L hdeg] at h0
        have h1 : (γ ^ 2 + γ ^ (q + 1)) ^ q = γ ^ (2 * q) + γ ^ (q ^ 2 + q) := by
          rw [add_pow_natCard K L]; dsimp only [q]; rw [← pow_mul, ← pow_mul]
          congr 2; ring
        have h2 : (γ ^ 2 + γ ^ (q + 1)) ^ (q ^ 2) = γ ^ (2 * q ^ 2) + γ ^ (q ^ 2 + 1) := by
          rw [sq q, pow_mul (γ ^ 2 + γ ^ (q + 1)) q q, h1, add_pow_natCard K L]
          dsimp only [q]
          rw [← pow_mul, ← pow_mul]
          have hq3 : γ ^ ((q ^ 2 + q) * q) = γ ^ (q ^ 2 + 1) := by
            have hexp : (q ^ 2 + q) * q = q ^ 3 + q ^ 2 := by ring
            rw [hexp, pow_add, cubic_ext_cube_pow_natCard K L hdeg γ, mul_comm]
            exact (pow_succ γ (q ^ 2)).symm
          rw [hq3]
          congr 2
          · ring
          · change q ^ 2 + 1 = q * q + 1; ring
        rw [h1, h2] at h0
        exact eq_of_add_eq_two_mul
          (γ ^ 2 + γ ^ (2 * q) + γ ^ (2 * q ^ 2) + γ ^ (q + 1) + γ ^ (q ^ 2 + q) + γ ^ (q ^ 2 + 1))
          (by rw [← h0]; ring)
      have hden0 : γ ^ q + γ ^ (q ^ 2) ≠ 0 := fun hz ↦
        hγq2_ne (CharTwo.add_eq_zero.mp hz).symm
      have hden1 : γ ^ (q ^ 2) + γ ≠ 0 := by
        intro hz
        have h1 := congrArg (· ^ q) hz
        rw [add_pow_natCard K L, zero_pow hq_pos.ne'] at h1
        have hq3 : (γ ^ (q ^ 2)) ^ q = γ := by
          rw [← pow_mul, ← pow_succ]
          exact cubic_ext_cube_pow_natCard K L hdeg γ
        rw [hq3] at h1
        exact hγq_ne (CharTwo.add_eq_zero.mp h1).symm
      have hden2 : γ + γ ^ q ≠ 0 := fun hz ↦
        hγq_ne (CharTwo.add_eq_zero.mp hz).symm
      set a : L := (γ ^ q + γ ^ (q ^ 2))⁻¹
      have haq : a ^ q = (γ ^ (q ^ 2) + γ)⁻¹ := by
        dsimp only [a]
        rw [inv_pow, add_pow_natCard K L]; dsimp only [q]; rw [← pow_mul, ← sq]
        have hq3 : (γ ^ (q ^ 2)) ^ q = γ := by
          rw [← pow_mul, ← pow_succ]
          exact cubic_ext_cube_pow_natCard K L hdeg γ
        rw [hq3]
      have haq2 : a ^ (q ^ 2) = (γ + γ ^ q)⁻¹ := by
        rw [sq q, pow_mul, haq, inv_pow, add_pow_natCard K L]; dsimp only [q]
        have hq3 : (γ ^ (q ^ 2)) ^ q = γ := by
          rw [← pow_mul, ← pow_succ]
          exact cubic_ext_cube_pow_natCard K L hdeg γ
        rw [hq3]
      have ha_sum : a + a ^ q + a ^ (q ^ 2) = 0 := by
        rw [haq, haq2]
        dsimp only [a]
        field_simp [hden0, hden1, hden2]
        refine eq_of_add_eq_two_mul
          (γ * γ ^ q + γ * γ ^ (q ^ 2) + γ ^ q * γ ^ (q ^ 2)) ?_
        calc (γ ^ (q ^ 2) + γ + (γ ^ q + γ ^ (q ^ 2))) * (γ + γ ^ q) +
              (γ ^ q + γ ^ (q ^ 2)) * (γ ^ (q ^ 2) + γ) +
              (γ ^ q + γ ^ (q ^ 2)) * (γ ^ (q ^ 2) + γ) * (γ + γ ^ q) * 0
            = ((γ ^ 2 + γ ^ (2 * q) + γ ^ (2 * q ^ 2)) +
                (γ ^ (q + 1) + γ ^ (q ^ 2 + q) + γ ^ (q ^ 2 + 1))) +
              2 * (γ * γ ^ q + γ * γ ^ (q ^ 2) + γ ^ q * γ ^ (q ^ 2)) := by ring
          _ = 0 + 2 * _ := by rw [hA_map]
          _ = _ := zero_add _
      have ha_trace_zero : Algebra.trace K L (a ^ 2 + a ^ (q + 1)) = 0 := by
        apply FaithfulSMul.algebraMap_injective K L
        rw [map_zero, algebraMap_trace_eq_sum_three_of_finrank_three K L hdeg]
        have ha2_sum : (a ^ 2) + (a ^ 2) ^ q + (a ^ 2) ^ (q ^ 2) = 0 := by
          have h1 : (a ^ 2) ^ q = (a ^ q) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
          have h2 : (a ^ 2) ^ (q ^ 2) = (a ^ (q ^ 2)) ^ 2 := by
            rw [← pow_mul, mul_comm 2, pow_mul]
          rw [h1, h2]
          have hsq0 : (a + a ^ q + a ^ (q ^ 2)) ^ 2 = 0 := by rw [ha_sum, zero_pow two_ne_zero]
          exact eq_of_add_eq_two_mul
            (a ^ 2 + (a ^ q) ^ 2 + (a ^ (q ^ 2)) ^ 2 + a * a ^ q + a * a ^ (q ^ 2) +
              a ^ q * a ^ (q ^ 2)) (by rw [← hsq0]; ring)
        have haq1_sum : a ^ (q + 1) + (a ^ (q + 1)) ^ q + (a ^ (q + 1)) ^ (q ^ 2) = 0 := by
          have h1 : (a ^ (q + 1)) ^ q = a ^ (q ^ 2) * a ^ q := by
            rw [← pow_mul, add_mul, one_mul, ← sq, pow_add]
          have h2 : (a ^ (q + 1)) ^ (q ^ 2) = a ^ (q ^ 2) * a := by
            rw [← pow_mul, add_mul, one_mul, mul_comm q (q ^ 2), ← pow_succ, pow_add,
              cubic_ext_cube_pow_natCard K L hdeg a, mul_comm]
          rw [h1, h2, pow_succ a q, haq, haq2]
          dsimp only [a]
          field_simp [hden0, hden1, hden2]
          exact eq_of_add_eq_two_mul (γ + γ ^ q + γ ^ (q ^ 2)) (by ring)
        have hq_exp : (a ^ 2 + a ^ (q + 1)) ^ q = (a ^ 2) ^ q + (a ^ (q + 1)) ^ q :=
          add_pow_natCard K L (a ^ 2) (a ^ (q + 1))
        have hq2_exp : (a ^ 2 + a ^ (q + 1)) ^ (q ^ 2) =
            (a ^ 2) ^ (q ^ 2) + (a ^ (q + 1)) ^ (q ^ 2) := by
          change (a ^ 2 + a ^ (q + 1)) ^ (Nat.card K ^ 2) =
            (a ^ 2) ^ (Nat.card K ^ 2) + (a ^ (q + 1)) ^ (Nat.card K ^ 2)
          rw [sq (Nat.card K), pow_mul (a ^ 2 + a ^ (q + 1)) (Nat.card K) (Nat.card K),
            add_pow_natCard K L, add_pow_natCard K L, ← pow_mul (a ^ 2), ← pow_mul (a ^ (q + 1))]
        rw [hq_exp, hq2_exp]
        calc (a ^ 2 + a ^ (q + 1)) + ((a ^ 2) ^ q + (a ^ (q + 1)) ^ q) +
              ((a ^ 2) ^ (q ^ 2) + (a ^ (q + 1)) ^ (q ^ 2))
            = (a ^ 2 + (a ^ 2) ^ q + (a ^ 2) ^ (q ^ 2)) +
                (a ^ (q + 1) + (a ^ (q + 1)) ^ q + (a ^ (q + 1)) ^ (q ^ 2)) := by ring
          _ = 0 := by rw [ha2_sum, haq1_sum, add_zero]
      have hcross : Algebra.trace K L (γ ^ q * a + γ * a ^ q) = 1 := by
        rw [map_add]
        have hshift_term : Algebra.trace K L (γ ^ q * a) =
            Algebra.trace K L (γ ^ (q ^ 2) * a ^ q) := by
          rw [← trace_pow_natCard K L (γ ^ q * a), mul_pow, ← pow_mul, ← sq]
        rw [hshift_term, ← map_add, ← add_mul, haq, mul_inv_cancel₀ hden1,
          ← map_one (algebraMap K L), Algebra.trace_algebraMap, hdeg]
        rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : K) = 2 + 1 by norm_num,
          CharTwo.two_eq_zero, zero_add, one_mul]
      have hfeq : f.eval a = f.eval (a + γ) := by
        have hev1 : f.eval a = a := by
          simp [f, eval_relTracePoly, ha_trace_zero]
        have htr2 : Algebra.trace K L ((a + γ) ^ 2 + (a + γ) ^ (q + 1)) = 1 := by
          have hxq_ag : (a + γ) ^ q = a ^ q + γ ^ q := add_pow_natCard K L a γ
          have hexp2 : (a + γ) ^ 2 + (a + γ) ^ (q + 1) =
              (a ^ 2 + a ^ (q + 1)) + (γ ^ 2 + γ ^ (q + 1)) + (γ ^ q * a + γ * a ^ q) := by
            rw [pow_succ (a + γ) q, hxq_ag, pow_succ a q, pow_succ γ q]
            exact eq_of_add_eq_two_mul
              (a ^ 2 + a ^ q * a + a * γ + γ ^ 2 + γ ^ q * γ + γ ^ q * a + γ * a ^ q) (by ring)
          rw [hexp2, map_add, map_add]
          change Algebra.trace K L (a ^ 2 + a ^ (q + 1)) + A +
            Algebra.trace K L (γ ^ q * a + γ * a ^ q) = 1
          rw [ha_trace_zero, hA0, hcross, zero_add, zero_add]
        have hev2 : f.eval (a + γ) = a := by
          have h1 : f.eval (a + γ) = (a + γ) + γ * 1 := by
            simp [f, eval_relTracePoly, htr2]
          rw [h1]
          exact eq_of_add_eq_two_mul (a + γ) (by ring)
        rw [hev1, hev2]
      have ha_eq : a = a + γ := hf hfeq
      apply hγ0
      have hadd := congrArg (a + ·) ha_eq
      rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at hadd
      exact hadd.symm
    · set u : K := A⁻¹
      set x₂ : L := algebraMap K L u * γ
      have hx₂0 : x₂ ≠ 0 :=
        mul_ne_zero ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr
          (inv_ne_zero hA0)) hγ0
      have htr2 : Algebra.trace K L (x₂ ^ 2 + x₂ ^ (q + 1)) = u := by
        have hxq : (algebraMap K L u) ^ q = algebraMap K L u := algebraMap_pow_natCard K L u
        have hx2_id : x₂ ^ 2 + x₂ ^ (q + 1) =
            algebraMap K L (u ^ 2) * (γ ^ 2 + γ ^ (q + 1)) := by
          dsimp only [x₂]
          rw [mul_pow, mul_pow, pow_succ (algebraMap K L u) q, hxq, ← sq, ← map_pow]
          ring
        rw [hx2_id, ← Algebra.smul_def, map_smul, smul_eq_mul]
        change u ^ 2 * A = u
        dsimp only [u]
        rw [sq, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
      have hfeq : f.eval 0 = f.eval x₂ := by
        have hev0 : f.eval 0 = 0 := by
          simp [f, eval_relTracePoly]
        have hev2 : f.eval x₂ = 0 := by
          have h1 : f.eval x₂ = x₂ + γ * algebraMap K L u := by
            simp [f, eval_relTracePoly, htr2]
          rw [h1]
          dsimp only [x₂]
          exact eq_of_add_eq_two_mul (algebraMap K L u * γ) (by ring)
        rw [hev0, hev2]
      exact hx₂0 (hf hfeq).symm
  · rintro ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc
      simp
    · have heq_poly : (X ^ 2 + X ^ (q + 1) : L[X]) = X ^ 2 - X ^ (q + 1) := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      simpa [f, q, heq_poly] using lemma2_1 K L hc

end Theorem31

section Theorem32And33

private lemma exists_distinct_cubic_roots_of_odd
    (K : Type*) [Field K] [Finite K] [CharP K 2] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : Odd m) (hq : Nat.card K = 2 ^ m)
    {γ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    ∃ (N u₁ u₂ : K),
      u₁ ≠ u₂ ∧
      Algebra.trace (ZMod 2) K N = 1 ∧
      γ ^ 2 * u₁ ^ 3 + γ * (1 + γ) * u₁ ^ 2 + (N + γ) * u₁ + (N + 1) = 0 ∧
      γ ^ 2 * u₂ ^ 3 + γ * (1 + γ) * u₂ ^ 2 + (N + γ) * u₂ + (N + 1) = 0 := by
  classical
  let _ := Fintype.ofFinite K
  have hm3 : 3 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · exfalso
      subst hk0
      have hcard2 : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hq]; norm_num
      have h01 : ∀ x : K, x = 0 ∨ x = 1 := by
        intro x
        have hsub : (Finset.univ : Finset K) = {0, 1} :=
          (Finset.eq_of_subset_of_card_le (fun z _ ↦ Finset.mem_univ z)
            (by rw [Finset.card_pair zero_ne_one, Finset.card_univ, hcard2])).symm
        have hx : x ∈ ({0, 1} : Finset K) := hsub ▸ Finset.mem_univ x
        simpa using hx
      rcases h01 γ with rfl | rfl
      · exact hγ0 rfl
      · exact hγ1 rfl
    · omega
  let S₁ : Finset K := univ.filter (fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1)
  let T₁ : Finset K := univ.filter (fun N : K ↦ Algebra.trace (ZMod 2) K N = 1)
  let ψ : K → K := fun v ↦ γ ^ 2 * (v + 1) ^ 2 + γ * (v + 1) + v⁻¹
  have hmaps : ∀ v ∈ S₁, ψ v ∈ T₁ := by
    intro v hv
    obtain ⟨_, hv1⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [ψ]
    rw [map_add, map_add]
    have hsq : Algebra.trace (ZMod 2) K (γ ^ 2 * (v + 1) ^ 2) =
        Algebra.trace (ZMod 2) K (γ * (v + 1)) := by
      rw [← mul_pow]
      simpa [Nat.card_zmod] using trace_pow_natCard (ZMod 2) K (γ * (v + 1))
    rw [hsq, CharTwo.add_self_eq_zero, zero_add, hv1]
  have hcard_eq : S₁.card = T₁.card := by
    refine Finset.card_bij (fun v _ ↦ v⁻¹) ?_ ?_ ?_
    · intro v hv
      obtain ⟨_, hv1⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv1⟩
    · intro v₁ _ v₂ _ h
      exact inv_injective h
    · intro N hN
      have hN1 : Algebra.trace (ZMod 2) K N = 1 := (Finset.mem_filter.mp hN).2
      have hN0 : N ≠ 0 := by
        rintro rfl
        simp at hN1
      refine ⟨N⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hN0, by simpa using hN1⟩,
        inv_inv N⟩
  have hcard_even : ((S₁.card : ℕ) : K) = 0 := by
    rw [hcard_eq]
    have hT_card : T₁.card * 2 = Fintype.card K := by
      have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) K) :=
        FiniteField.trace_surjective (K := ZMod 2) (L := K)
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := Algebra.trace (ZMod 2) K) (s := Finset.univ) (t := Finset.univ)
        (fun x _ ↦ Finset.mem_univ _)
      have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [h01, Finset.sum_pair zero_ne_one] at hfib
      have h0eq1 : (univ.filter fun x : K ↦ Algebra.trace (ZMod 2) K x = 0).card = T₁.card := by
        obtain ⟨w, hw⟩ := htr_surj 1
        refine Finset.card_bij (fun x _ ↦ x + w) ?_ ?_ ?_
        · intro x hx
          have hx0 : Algebra.trace (ZMod 2) K x = 0 := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [map_add, hx0, hw, zero_add]
        · intro x₁ _ x₂ _ h
          exact add_right_cancel h
        · intro y hy
          have hy1 : Algebra.trace (ZMod 2) K y = 1 := (Finset.mem_filter.mp hy).2
          refine ⟨y + w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [map_add, hy1, hw, CharTwo.add_self_eq_zero]
          · exact eq_of_add_eq_two_mul (y + w) (by ring)
      rw [h0eq1] at hfib
      change Fintype.card K = T₁.card + T₁.card at hfib
      omega
    have hcardK : Fintype.card K = 2 ^ m := by rw [← Nat.card_eq_fintype_card, hq]
    have hT_val : T₁.card = 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
      omega
    rw [hT_val, Nat.cast_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_pow (by omega)]
  have hsum_v : ∑ v ∈ S₁, v = 1 := sum_inv_trace_eq_one_self K hm hq
  have hsum_T : ∑ N ∈ T₁, N = 0 := sum_trace_eq_one_eq_zero K hm hm3 hq
  have hsum_inv : ∑ v ∈ S₁, v⁻¹ = 0 := by
    have hbij : ∑ v ∈ S₁, v⁻¹ = ∑ N ∈ T₁, N := by
      refine Finset.sum_bij (fun v _ ↦ v⁻¹) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨_, hv1⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv1⟩
      · intro v₁ _ v₂ _ h; exact inv_injective h
      · intro N hN
        have hN1 : Algebra.trace (ZMod 2) K N = 1 := (Finset.mem_filter.mp hN).2
        have hN0 : N ≠ 0 := by rintro rfl; simp at hN1
        refine ⟨N⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hN0, by simpa using hN1⟩,
          inv_inv N⟩
      · intro _ _; rfl
    rw [hbij, hsum_T]
  have hsum_ψ : ∑ v ∈ S₁, ψ v = γ ^ 2 + γ := by
    dsimp only [ψ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_inv, add_zero]
    have hsq_sum : ∑ v ∈ S₁, (v + 1) ^ 2 = (∑ v ∈ S₁, (v + 1)) ^ 2 := by
      have hchar : ∀ s : Finset K, (∑ v ∈ s, (v + 1)) ^ 2 = ∑ v ∈ s, (v + 1) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          exact eq_of_add_eq_two_mul
            ((a + 1) ^ 2 + (a + 1) * ∑ v ∈ s, (v + 1) + (∑ v ∈ s, (v + 1)) ^ 2) (by ring)
      exact (hchar S₁).symm
    have hlin_sum : ∑ v ∈ S₁, (v + 1) = 1 := by
      rw [Finset.sum_add_distrib, hsum_v, Finset.sum_const, nsmul_one, hcard_even, add_zero]
    rw [hsq_sum, hlin_sum, one_pow, mul_one, mul_one]
  have hnot_inj : ¬ Set.InjOn ψ (S₁ : Set K) := by
    intro hinj
    have himg_sub : S₁.image ψ ⊆ T₁ := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hmaps v hv
    have himg_eq : S₁.image ψ = T₁ :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj, hcard_eq])
    have hsum_eq : ∑ v ∈ S₁, ψ v = ∑ N ∈ T₁, N := by
      rw [← himg_eq, Finset.sum_image hinj]
    rw [hsum_ψ, hsum_T] at hsum_eq
    have hfac : γ * (γ + 1) = 0 := by
      have h1 : γ ^ 2 + γ = γ * (γ + 1) := by ring
      rwa [h1] at hsum_eq
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact hγ0 rfl
    · apply hγ1
      have h2 := congrArg (· + 1) h1
      rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2
      exact h2
  obtain ⟨v₁, hv₁S, v₂, hv₂S, hψ_eq, hv_ne⟩ := by
    unfold Set.InjOn at hnot_inj
    push Not at hnot_inj
    exact hnot_inj
  set N : K := ψ v₁
  have hN_mem : N ∈ T₁ := hmaps v₁ hv₁S
  have hN_tr : Algebra.trace (ZMod 2) K N = 1 := (Finset.mem_filter.mp hN_mem).2
  have hcubic_of_v : ∀ v ∈ S₁, ψ v = N →
      γ ^ 2 * (v + 1) ^ 3 + γ * (1 + γ) * (v + 1) ^ 2 + (N + γ) * (v + 1) + (N + 1) = 0 := by
    intro v hv hψv
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2.1
    have hmul := congrArg (· * v) hψv
    dsimp only [ψ] at hmul
    rw [add_mul, inv_mul_cancel₀ hv0] at hmul
    have h0 : (γ ^ 2 * (v + 1) ^ 2 + γ * (v + 1)) * v + 1 + N * v = 0 :=
      CharTwo.add_eq_zero.mpr hmul
    exact eq_of_add_eq_two_mul
      (1 + γ + 2 * γ * v + γ * v ^ 2 + γ ^ 2 + 3 * γ ^ 2 * v +
        3 * γ ^ 2 * v ^ 2 + γ ^ 2 * v ^ 3 + N * v + N)
      (by rw [← h0]; ring)
  refine ⟨N, v₁ + 1, v₂ + 1, ?_, hN_tr,
    hcubic_of_v v₁ hv₁S rfl, hcubic_of_v v₂ hv₂S hψ_eq.symm⟩
  intro hu_eq
  apply hv_ne
  exact add_right_cancel hu_eq

/-- **Theorem 3.2 (`\label{T32}`)**: let $L / K$ be a quadratic extension of finite fields in
characteristic $2$ with $q = |K| = 2^m$, $m$ odd, and $\gamma \in K$. Then
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^2 + X^{2q-1}) \in L[X]$$
is a permutation polynomial over $L$ if and only if $\gamma \in \{0, 1\}$. -/
theorem theorem3_2
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    [Algebra (ZMod 2) K]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hm : Odd m) (hq : Nat.card K = 2 ^ m)
    (γ : K) :
    (X + C (algebraMap K L γ) *
      relTracePoly K L (X + X ^ 2 + X ^ (2 * Nat.card K - 1))).IsPermutation ↔
      γ = 0 ∨ γ = 1 := by
  let _ := Fintype.ofFinite K
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let q := Nat.card K
  let f : L[X] := X + C (algebraMap K L γ) * relTracePoly K L (X + X ^ 2 + X ^ (2 * q - 1))
  have hq_pos : 0 < q := Finite.card_pos
  refine ⟨?_, ?_⟩
  · intro hf
    rw [Polynomial.isPermutation_iff_injective] at hf
    by_contra hγ_not
    push Not at hγ_not
    obtain ⟨N, u₁, u₂, hu_ne, hN_tr, hc₁, hc₂⟩ :=
      exists_distinct_cubic_roots_of_odd K hm hq hγ_not.1 hγ_not.2
    obtain ⟨a, ha_quad⟩ := exists_root_quadratic_in_quadratic_ext K L hdeg 1 N
    rw [map_one, one_mul] at ha_quad
    have ha_not_K : ¬ ∃ r : K, r ^ 2 + 1 * r + N = 0 :=
      not_exists_root_quadratic_of_trace_eq_one K one_ne_zero (by simpa using hN_tr)
    have ha_not_range : a ∉ Set.range (algebraMap K L) := by
      rintro ⟨r, rfl⟩
      apply ha_not_K
      refine ⟨r, ?_⟩
      apply (algebraMap K L).injective
      simpa using ha_quad
    have haq : a ^ q = a + 1 := by
      have h1 : a ^ q ≠ a := fun hq_eq ↦
        ha_not_range ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hq_eq)
      have hquad_q : (a ^ q) ^ 2 + a ^ q + algebraMap K L N = 0 := by
        have h := congrArg (· ^ q) ha_quad
        rw [add_pow_natCard K L, add_pow_natCard K L, zero_pow hq_pos.ne',
          algebraMap_pow_natCard K L N, ← pow_mul, mul_comm 2, pow_mul] at h
        exact h
      have hdiff : (a ^ q + a) * (a ^ q + a + 1) = 0 := by
        have h0 : (a ^ q) ^ 2 + a ^ q + algebraMap K L N + (a ^ 2 + a + algebraMap K L N) = 0 := by
          rw [hquad_q, ha_quad, add_zero]
        exact eq_of_add_eq_two_mul
          (a ^ 2 + (a ^ q) ^ 2 + a * a ^ q + a + a ^ q + algebraMap K L N) (by rw [← h0]; ring)
      rcases mul_eq_zero.mp hdiff with h0 | h1'
      · exact False.elim (h1 (CharTwo.add_eq_zero.mp h0))
      · refine eq_of_add_eq_two_mul 0 ?_
        calc a ^ q + (a + 1) = a ^ q + a + 1 := by ring
          _ = 0 := h1'
          _ = 2 * 0 := by ring
    have hev_root : ∀ u : K,
        γ ^ 2 * u ^ 3 + γ * (1 + γ) * u ^ 2 + (N + γ) * u + (N + 1) = 0 →
        f.eval (a + algebraMap K L (γ * u)) = a := by
      intro u hcu
      set x : L := a + algebraMap K L (γ * u)
      have hx0 : x ≠ 0 := by
        intro hx
        apply ha_not_range
        refine ⟨γ * u, ?_⟩
        have h := congrArg (· + a) hx
        dsimp only [x] at h
        rw [zero_add, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
        exact h
      have hxq : x ^ q = a + 1 + algebraMap K L (γ * u) := by
        dsimp only [x]
        rw [add_pow_natCard K L, haq, algebraMap_pow_natCard K L]
      have hxN : x ^ (q + 1) = algebraMap K L (N + γ * u + γ ^ 2 * u ^ 2) := by
        rw [pow_succ, hxq]
        dsimp only [x]
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow]
        refine eq_of_add_eq_two_mul
          (a * algebraMap K L γ * algebraMap K L u +
            algebraMap K L γ * algebraMap K L u +
            (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) ?_
        calc (a + 1 + algebraMap K L γ * algebraMap K L u) *
                (a + algebraMap K L γ * algebraMap K L u) +
              (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2)
            = (a ^ 2 + a + algebraMap K L N) +
                2 * (a * algebraMap K L γ * algebraMap K L u +
                  algebraMap K L γ * algebraMap K L u +
                  (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) := by ring
          _ = 0 + 2 * _ := by rw [ha_quad]
          _ = _ := zero_add _
      have hxN0 : x ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx0
      have htr_val : algebraMap K L (Algebra.trace K L (x + x ^ 2 + x ^ (2 * q - 1))) =
          algebraMap K L u := by
        rw [map_add (Algebra.trace K L), map_add (Algebra.trace K L),
          map_add (algebraMap K L), map_add (algebraMap K L),
          algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg x,
          algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ 2),
          trace_inversive_term_of_finrank_two K L hdeg hx0]
        have hxt : x + x ^ q = 1 := by
          dsimp only [x]
          rw [hxq]
          exact eq_of_add_eq_two_mul (a + algebraMap K L (γ * u) + 1) (by ring)
        have hx2_tr : x ^ 2 + (x ^ 2) ^ q = 1 := by
          have h1 : (x ^ 2) ^ q = (x ^ q) ^ 2 := by rw [← pow_mul, mul_comm 2, pow_mul]
          rw [h1]
          have hsq1 : (x + x ^ q) ^ 2 = 1 := by rw [hxt, one_pow]
          exact eq_of_add_eq_two_mul (x ^ 2 + x * x ^ q + (x ^ q) ^ 2) (by rw [← hsq1]; ring)
        rw [hxt, hx2_tr, hxN, CharTwo.add_self_eq_zero, zero_add, one_mul, one_pow]
        have hc_map : algebraMap K L
            (γ ^ 2 * u ^ 3 + γ * (1 + γ) * u ^ 2 + (N + γ) * u + (N + 1)) = 0 := by
          rw [hcu, map_zero]
        rw [div_eq_iff (hxN ▸ hxN0)]
        simp only [map_add, map_mul, map_pow, map_one] at hc_map ⊢
        refine eq_of_add_eq_two_mul 0 ?_
        calc 1 + (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) +
              algebraMap K L u *
                (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                  (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2)
            = (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 3 +
                algebraMap K L γ * (1 + algebraMap K L γ) * (algebraMap K L u) ^ 2 +
                (algebraMap K L N + algebraMap K L γ) * algebraMap K L u +
                (algebraMap K L N + 1) := by ring
          _ = 0 := hc_map
          _ = 2 * 0 := by ring
      have hev_f : f.eval x = x + algebraMap K L (γ * u) := by
        have h1 : f.eval x =
            x + algebraMap K L γ *
              algebraMap K L (Algebra.trace K L (x + x ^ 2 + x ^ (2 * q - 1))) := by
          simp [f, eval_relTracePoly]
        rw [h1, htr_val, map_mul]
      rw [hev_f]
      dsimp only [x]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hfeq : f.eval (a + algebraMap K L (γ * u₁)) = f.eval (a + algebraMap K L (γ * u₂)) := by
      rw [hev_root u₁ hc₁, hev_root u₂ hc₂]
    have hx_eq := hf hfeq
    apply hu_ne
    apply mul_left_cancel₀ hγ_not.1
    apply (algebraMap K L).injective
    have h1 := congrArg (a + ·) hx_eq
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h1
    simpa [map_mul] using h1
  · rintro (rfl | rfl)
    · simp
    · simpa [f, q] using lemma2_2 K L hdeg

/-- **Theorem 3.3 (`\label{T33}`)**: let $L / K$ be a quadratic extension of finite fields in
characteristic $2$ with $q = |K| = 2^m$, $m$ odd, and $\gamma \in K$. Then
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2} + X^{2q-1}) \in L[X]$$
is a permutation polynomial over $L$ if and only if $\gamma \in \{0, 1\}$. -/
theorem theorem3_3
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    [Algebra (ZMod 2) K]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hm : Odd m) (hq : Nat.card K = 2 ^ m)
    (γ : K) :
    (X + C (algebraMap K L γ) *
      relTracePoly K L
        (X + X ^ 3 + X ^ (Nat.card K + 2) + X ^ (2 * Nat.card K - 1))).IsPermutation ↔
      γ = 0 ∨ γ = 1 := by
  let _ := Fintype.ofFinite K
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let q := Nat.card K
  let f : L[X] :=
    X + C (algebraMap K L γ) * relTracePoly K L (X + X ^ 3 + X ^ (q + 2) + X ^ (2 * q - 1))
  have hq_pos : 0 < q := Finite.card_pos
  refine ⟨?_, ?_⟩
  · intro hf
    rw [Polynomial.isPermutation_iff_injective] at hf
    by_contra hγ_not
    push Not at hγ_not
    obtain ⟨N, u₁, u₂, hu_ne, hN_tr, hc₁, hc₂⟩ :=
      exists_distinct_cubic_roots_of_odd K hm hq hγ_not.1 hγ_not.2
    obtain ⟨a, ha_quad⟩ := exists_root_quadratic_in_quadratic_ext K L hdeg 1 N
    rw [map_one, one_mul] at ha_quad
    have ha_not_K : ¬ ∃ r : K, r ^ 2 + 1 * r + N = 0 :=
      not_exists_root_quadratic_of_trace_eq_one K one_ne_zero (by simpa using hN_tr)
    have ha_not_range : a ∉ Set.range (algebraMap K L) := by
      rintro ⟨r, rfl⟩
      apply ha_not_K
      refine ⟨r, ?_⟩
      apply (algebraMap K L).injective
      simpa using ha_quad
    have haq : a ^ q = a + 1 := by
      have h1 : a ^ q ≠ a := fun hq_eq ↦
        ha_not_range ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hq_eq)
      have hquad_q : (a ^ q) ^ 2 + a ^ q + algebraMap K L N = 0 := by
        have h := congrArg (· ^ q) ha_quad
        rw [add_pow_natCard K L, add_pow_natCard K L, zero_pow hq_pos.ne',
          algebraMap_pow_natCard K L N, ← pow_mul, mul_comm 2, pow_mul] at h
        exact h
      have hdiff : (a ^ q + a) * (a ^ q + a + 1) = 0 := by
        have h0 : (a ^ q) ^ 2 + a ^ q + algebraMap K L N + (a ^ 2 + a + algebraMap K L N) = 0 := by
          rw [hquad_q, ha_quad, add_zero]
        exact eq_of_add_eq_two_mul
          (a ^ 2 + (a ^ q) ^ 2 + a * a ^ q + a + a ^ q + algebraMap K L N) (by rw [← h0]; ring)
      rcases mul_eq_zero.mp hdiff with h0 | h1'
      · exact False.elim (h1 (CharTwo.add_eq_zero.mp h0))
      · refine eq_of_add_eq_two_mul 0 ?_
        calc a ^ q + (a + 1) = a ^ q + a + 1 := by ring
          _ = 0 := h1'
          _ = 2 * 0 := by ring
    have hev_root : ∀ u : K,
        γ ^ 2 * u ^ 3 + γ * (1 + γ) * u ^ 2 + (N + γ) * u + (N + 1) = 0 →
        f.eval (a + algebraMap K L (γ * u)) = a := by
      intro u hcu
      set x : L := a + algebraMap K L (γ * u)
      have hx0 : x ≠ 0 := by
        intro hx
        apply ha_not_range
        refine ⟨γ * u, ?_⟩
        have h := congrArg (· + a) hx
        dsimp only [x] at h
        rw [zero_add, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
        exact h
      have hxq : x ^ q = a + 1 + algebraMap K L (γ * u) := by
        dsimp only [x]
        rw [add_pow_natCard K L, haq, algebraMap_pow_natCard K L]
      have hxN : x ^ (q + 1) = algebraMap K L (N + γ * u + γ ^ 2 * u ^ 2) := by
        rw [pow_succ, hxq]
        dsimp only [x]
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow]
        refine eq_of_add_eq_two_mul
          (a * algebraMap K L γ * algebraMap K L u +
            algebraMap K L γ * algebraMap K L u +
            (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) ?_
        calc (a + 1 + algebraMap K L γ * algebraMap K L u) *
                (a + algebraMap K L γ * algebraMap K L u) +
              (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2)
            = (a ^ 2 + a + algebraMap K L N) +
                2 * (a * algebraMap K L γ * algebraMap K L u +
                  algebraMap K L γ * algebraMap K L u +
                  (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) := by ring
          _ = 0 + 2 * _ := by rw [ha_quad]
          _ = _ := zero_add _
      have hxN0 : x ^ (q + 1) ≠ 0 := pow_ne_zero (q + 1) hx0
      have hxt : x + x ^ q = 1 := by
        dsimp only [x]
        rw [hxq]
        exact eq_of_add_eq_two_mul (a + algebraMap K L (γ * u) + 1) (by ring)
      have htr_val : algebraMap K L
          (Algebra.trace K L (x + x ^ 3 + x ^ (q + 2) + x ^ (2 * q - 1))) =
          algebraMap K L u := by
        rw [map_add (Algebra.trace K L), map_add (Algebra.trace K L),
          map_add (Algebra.trace K L),
          map_add (algebraMap K L), map_add (algebraMap K L), map_add (algebraMap K L),
          algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg x,
          algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ 3),
          algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg (x ^ (q + 2)),
          trace_inversive_term_of_finrank_two K L hdeg hx0]
        have h3q : (x ^ 3) ^ q = (x ^ q) ^ 3 := by rw [← pow_mul, mul_comm 3, pow_mul]
        have hq2q : (x ^ (q + 2)) ^ q = x * (x ^ q) ^ 2 := by
          rw [pow_add, mul_pow, quadratic_ext_sq_pow_natCard K L hdeg x,
            ← pow_mul, mul_comm 2, pow_mul]
        have hxq2_val : x ^ (q + 2) = x ^ q * x ^ 2 := by rw [pow_add]
        rw [h3q, hq2q, hxq2_val]
        have hsum3 :
            (x + x ^ q) + (x ^ 3 + (x ^ q) ^ 3) + (x ^ q * x ^ 2 + x * (x ^ q) ^ 2) = 0 := by
          have hid : (x + x ^ q) + (x ^ 3 + (x ^ q) ^ 3) + (x ^ q * x ^ 2 + x * (x ^ q) ^ 2) =
              (x + x ^ q) ^ 3 + (x + x ^ q) :=
            eq_of_add_eq_two_mul
              (x ^ 3 + (x ^ q) ^ 3 + x ^ 2 * x ^ q * 2 + x * (x ^ q) ^ 2 * 2 + x + x ^ q)
              (by ring)
          rw [hid, hxt, one_pow, CharTwo.add_self_eq_zero]
        rw [hsum3, zero_add, hxt, one_pow, one_mul, hxN]
        have hc_map : algebraMap K L
            (γ ^ 2 * u ^ 3 + γ * (1 + γ) * u ^ 2 + (N + γ) * u + (N + 1)) = 0 := by
          rw [hcu, map_zero]
        rw [div_eq_iff (hxN ▸ hxN0)]
        simp only [map_add, map_mul, map_pow, map_one] at hc_map ⊢
        refine eq_of_add_eq_two_mul 0 ?_
        calc 1 + (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2) +
              algebraMap K L u *
                (algebraMap K L N + algebraMap K L γ * algebraMap K L u +
                  (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 2)
            = (algebraMap K L γ) ^ 2 * (algebraMap K L u) ^ 3 +
                algebraMap K L γ * (1 + algebraMap K L γ) * (algebraMap K L u) ^ 2 +
                (algebraMap K L N + algebraMap K L γ) * algebraMap K L u +
                (algebraMap K L N + 1) := by ring
          _ = 0 := hc_map
          _ = 2 * 0 := by ring
      have hev_f : f.eval x = x + algebraMap K L (γ * u) := by
        have h1 : f.eval x =
            x + algebraMap K L γ *
              algebraMap K L (Algebra.trace K L (x + x ^ 3 + x ^ (q + 2) + x ^ (2 * q - 1))) := by
          simp [f, eval_relTracePoly]
        rw [h1, htr_val, map_mul]
      rw [hev_f]
      dsimp only [x]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hfeq : f.eval (a + algebraMap K L (γ * u₁)) = f.eval (a + algebraMap K L (γ * u₂)) := by
      rw [hev_root u₁ hc₁, hev_root u₂ hc₂]
    have hx_eq := hf hfeq
    apply hu_ne
    apply mul_left_cancel₀ hγ_not.1
    apply (algebraMap K L).injective
    have h1 := congrArg (a + ·) hx_eq
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h1
    simpa [map_mul] using h1
  · rintro (rfl | rfl)
    · simp
    · simpa [f, q] using lemma2_3 K L hdeg

end Theorem32And33

end Papers.arxiv_2608_10776
