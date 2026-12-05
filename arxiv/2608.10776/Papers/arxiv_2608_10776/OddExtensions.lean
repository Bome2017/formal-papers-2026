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

public import Papers.arxiv_2608_10776.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Permutation Polynomials over Odd-Degree and General Extensions (Theorems 3.4 & 3.5)

This module formalizes Theorems 3.4 and 3.5 (`\label{T34}`, `\label{T35}`) from Section 4 together
with Lemmas 2.4 and 2.5 (`\label{L24}`, `\label{L25}`) from Section 2 of *Permutation polynomials
from the trace functions* (`arXiv:2608.10776`):

1. **Theorem 3.4 (`\label{T34}`) and Lemma 2.4 (`\label{L24}`)**: for odd $n = [L : K]$ and
   $q = |K| = 2^m$, $f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$ permutes $L$ if and
   only if $\gamma \in K \setminus \{1\}$, with compositional inverse
   $f^{-1}(X) = X + \frac{\gamma}{\gamma+1}\mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$.
2. **Theorem 3.5 (`\label{T35}`) and Lemma 2.5 (`\label{L25}`)**: for $q = 2^m$ with $m > 1$,
   $f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ permutes $L$ if and only if
   $\gamma \in K$, and $f$ is an involution (`IsCompInverseMod L f f`). We also prove the sharp
   characterization valid for all $m \ge 1$ (`theorem3_5_sharp`) and an explicit counterexample at
   $q = 2$, $n = 4$ (`theorem3_5_counterexample_gf16` on `GaloisField 2 4`) showing why $m > 1$
   is required for the converse.

## Main declarations

* `Papers.«arxiv-2608.10776».theorem3_4_compInverse`: compositional inverse formula for
  $X + \gamma \mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$ (`\label{T34}`).
* `Papers.«arxiv-2608.10776».theorem3_4`: characterization of
  $X + \gamma \mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$ over odd-degree extensions (`\label{T34}`).
* `Papers.«arxiv-2608.10776».lemma2_4`: permutation property of
  $\gamma X + \mathrm{Tr}_{L/K}(X^{(q^2+q)/2})$ for $\gamma \in K \setminus \{0, 1\}$
  (`\label{L24}`).
* `Papers.«arxiv-2608.10776».lemma2_5`: permutation property of
  $X + \gamma \mathrm{Tr}_{L/K}(X^3 - X^{q+2})$ for $\gamma \in K^\times$ (`\label{L25}`).
* `Papers.«arxiv-2608.10776».theorem3_5_involution`: involution property of
  $X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ for $\gamma \in K$ (`\label{T35}`).
* `Papers.«arxiv-2608.10776».theorem3_5`: characterization of
  $X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ for $m > 1$ (`\label{T35}`).
* `Papers.«arxiv-2608.10776».theorem3_5_sharp` and `theorem3_5_counterexample_gf16`: exact
  characterization valid for all $m \ge 1$ and witness on $\mathbb{F}_{16} / \mathbb{F}_2$.

## Source correspondence

* `PPs_Trace.tex`, Section 2 (lines 199–216) and Section 4 (lines
  458–556; Theorems 4.1 and 4.2).

## Formalization notes

* Theorem 4.2 (`theorem3_5`, line 515) states the converse for all positive integers $m \ge 1$;
  at $m = 1$ ($q = 2$) and $4 \mid n$, any $\gamma \in \mathbb{F}_{2^n} \setminus \mathbb{F}_2$
  with $\mathrm{Tr}_{\mathbb{F}_{2^n}/\mathbb{F}_2}(\gamma^3 + \gamma^4) = 0$ also yields an
  involution (`theorem3_5_sharp`, `theorem3_5_counterexample_gf16`).
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section OddExtensionHelpers

private lemma eq_of_add_eq_two_mul {R : Type*} [Ring R] [CharP R 2] {a b : R} (c : R)
    (h : a + b = 2 * c) : a = b :=
  CharTwo.add_eq_zero.mp (by rw [h, CharTwo.two_eq_zero, zero_mul])

private lemma add_pow_natCard
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] (a b : L) :
    (a + b) ^ Nat.card K = a ^ Nat.card K + b ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom K L) a b

private lemma add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) (k : ℕ) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_pow_two, ← pow_mul, ← pow_mul]
    exact eq_of_add_eq_two_mul
      ((a ^ (2 ^ k)) ^ 2 + a ^ (2 ^ k) * b ^ (2 ^ k) + (b ^ (2 ^ k)) ^ 2) (by ring)

private lemma trace_algebraMap_mul_left
    (K L : Type*) [Field K] [Field L] [Algebra K L] (c : K) (y : L) :
    Algebra.trace K L (algebraMap K L c * y) = c * Algebra.trace K L y := by
  have hsmul : algebraMap K L c * y = c • y := (Algebra.smul_def c y).symm
  rw [hsmul, map_smul, smul_eq_mul]

private lemma trace_algebraMap_of_odd
    (K L : Type*) [Field K] [Field L] [Algebra K L] [CharP K 2]
    (hodd : Odd (Module.finrank K L)) (c : K) :
    Algebra.trace K L (algebraMap K L c) = c := by
  rw [trace_algebraMap_eq]
  rcases hodd with ⟨k, hk⟩
  rw [hk, add_nsmul, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, nsmul_zero, zero_add,
    one_nsmul]

private lemma trace_algebraMap_of_even
    (K L : Type*) [Field K] [Field L] [Algebra K L] [CharP K 2]
    (heven : Even (Module.finrank K L)) (c : K) :
    Algebra.trace K L (algebraMap K L c) = 0 := by
  rw [trace_algebraMap_eq]
  rcases heven with ⟨k, hk⟩
  rw [hk, add_nsmul, CharTwo.add_self_eq_zero]

private lemma natCard_eq_two_pow_finrank
    (K : Type*) [Field K] [Finite K] [CharP K 2] :
    ∃ m : ℕ, 0 < m ∧ Nat.card K = 2 ^ m := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  refine ⟨Module.finrank (ZMod 2) K, Module.finrank_pos, ?_⟩
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  simpa [Nat.card_zmod] using hcard

private lemma pow_natCard_finrank_eq_self
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] (y : L) :
    y ^ (Nat.card K ^ Module.finrank K L) = y := by
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := L)]
  let _ := Fintype.ofFinite L
  simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card y

end OddExtensionHelpers

section Theorem34AndLemma24

private lemma trace_half_q_shift
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hodd : Odd (Module.finrank K L)) (x : L) (b : K) :
    Algebra.trace K L ((x + algebraMap K L b) ^ ((Nat.card K + Nat.card K ^ 2) / 2)) =
      Algebra.trace K L (x ^ ((Nat.card K + Nat.card K ^ 2) / 2)) + b := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  obtain ⟨m, hm_pos, hq⟩ := natCard_eq_two_pow_finrank K
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let q := Nat.card K
  set c : L := algebraMap K L b
  have hcq : c ^ q = c := algebraMap_pow_natCard K L b
  have hs : (q + q ^ 2) / 2 = 2 ^ k + 2 ^ (2 * k + 1) := by
    have hq_val : q = 2 ^ (k + 1) := hq
    rw [hq_val]
    have h1 : 2 ^ (k + 1) + (2 ^ (k + 1)) ^ 2 = 2 * (2 ^ k + 2 ^ (2 * k + 1)) := by
      have ha : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hb : (2 ^ (k + 1)) ^ 2 = 2 * 2 ^ (2 * k + 1) := by
        rw [← pow_mul]
        have he : (k + 1) * 2 = (2 * k + 1) + 1 := by ring
        rw [he, pow_succ']
      omega
    omega
  set r : L := c ^ (2 ^ k)
  have hr2 : r ^ 2 = c := by
    dsimp only [r]
    rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hq]
    exact hcq
  have hrq : r ^ q = r := by
    dsimp only [r]
    rw [← pow_mul, mul_comm, pow_mul, hcq]
  have hc_hi : c ^ (2 ^ (2 * k + 1)) = r := by
    have he : 2 ^ (2 * k + 1) = 2 ^ (k + 1) * 2 ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [he, ← hq, pow_mul, hcq]
  have hpow_expand :
      (x + c) ^ ((q + q ^ 2) / 2) =
        x ^ ((q + q ^ 2) / 2) +
          (r * x ^ (2 ^ k) + (r * x ^ (2 ^ k)) ^ q) + c := by
    rw [hs, pow_add, add_pow_two_pow x c k, add_pow_two_pow x c (2 * k + 1), hc_hi]
    change (x ^ (2 ^ k) + r) * (x ^ (2 ^ (2 * k + 1)) + r) =
      x ^ (2 ^ k + 2 ^ (2 * k + 1)) + (r * x ^ (2 ^ k) + (r * x ^ (2 ^ k)) ^ q) + c
    have hcross : (r * x ^ (2 ^ k)) ^ q = r * x ^ (2 ^ (2 * k + 1)) := by
      rw [mul_pow, hrq, ← pow_mul]
      exact congrArg (fun e ↦ r * x ^ e)
        (by rw [hq, ← pow_add]; congr 1; omega : 2 ^ k * Nat.card K = 2 ^ (2 * k + 1))
    rw [hcross, pow_add x (2 ^ k) (2 ^ (2 * k + 1))]
    calc (x ^ (2 ^ k) + r) * (x ^ (2 ^ (2 * k + 1)) + r)
        = (x ^ (2 ^ k) * x ^ (2 ^ (2 * k + 1)) + (r * x ^ (2 ^ k) + r * x ^ (2 ^ (2 * k + 1)))) +
            r ^ 2 := by ring
      _ = x ^ (2 ^ k) * x ^ (2 ^ (2 * k + 1)) +
            (r * x ^ (2 ^ k) + r * x ^ (2 ^ (2 * k + 1))) + c := by rw [hr2]
  change Algebra.trace K L ((x + c) ^ ((q + q ^ 2) / 2)) =
    Algebra.trace K L (x ^ ((q + q ^ 2) / 2)) + b
  rw [hpow_expand, map_add, map_add, map_add,
    trace_pow_natCard K L (r * x ^ (2 ^ k)),
    CharTwo.add_self_eq_zero, add_zero,
    trace_algebraMap_of_odd K L hodd b]

/-- Compositional inverse formula from **Theorem 3.4 (`\label{T34}`)**: for odd $n = [L : K]$
and $\gamma \in K \setminus \{1\}$, the compositional inverse of
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$ is
$g(X) = X + \frac{\gamma}{\gamma+1}\mathrm{Tr}_{L/K}(X^{(q+q^2)/2})$. -/
theorem theorem3_4_compInverse
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hodd : Odd (Module.finrank K L)) {γ : K} (hγ1 : γ ≠ 1) :
    IsCompInverseMod L
      (X + C (algebraMap K L γ) *
        relTracePoly K L (X ^ ((Nat.card K + Nat.card K ^ 2) / 2)))
      (X + C (algebraMap K L (γ / (γ + 1))) *
        relTracePoly K L (X ^ ((Nat.card K + Nat.card K ^ 2) / 2))) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let s := (Nat.card K + Nat.card K ^ 2) / 2
  let f : L[X] := X + C (algebraMap K L γ) * relTracePoly K L (X ^ s)
  let g : L[X] := X + C (algebraMap K L (γ / (γ + 1))) * relTracePoly K L (X ^ s)
  have hγ1_ne : γ + 1 ≠ 0 := fun hz ↦ hγ1 (CharTwo.add_eq_zero.mp hz)
  refine isCompInverseMod_of_left_inv L fun x ↦ ?_
  set u : K := Algebra.trace K L (x ^ s)
  have hfx : f.eval x = x + algebraMap K L (γ * u) := by
    simp [f, eval_relTracePoly, u]
  have htr : Algebra.trace K L ((f.eval x) ^ s) = u + γ * u := by
    rw [hfx]
    exact trace_half_q_shift K L hodd x (γ * u)
  have hcoeff : (γ / (γ + 1)) * (u + γ * u) = γ * u := by
    field_simp [hγ1_ne]
    ring
  have hgx : g.eval (f.eval x) = f.eval x + algebraMap K L ((γ / (γ + 1)) * (u + γ * u)) := by
    simp [g, eval_relTracePoly, htr]
  rw [hgx, hcoeff, hfx, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Theorem 3.4 (`\label{T34}`)**: let $L / K$ be a finite field extension of odd degree
$n = [L : K]$ in characteristic $2$ with $q = |K| = 2^m$, and let $\gamma \in L$. Then
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}\!\left(X^{\frac{q+q^2}{2}}\right) \in L[X]$$
is a permutation polynomial over $L$ if and only if $\gamma \in K \setminus \{1\}$ (that is,
$\gamma \in \mathrm{range}(\mathrm{algebraMap}\,K\,L)$ and $\gamma \neq 1$). -/
theorem theorem3_4
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hodd : Odd (Module.finrank K L)) (γ : L) :
    (X + C γ * relTracePoly K L (X ^ ((Nat.card K + Nat.card K ^ 2) / 2))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) ∧ γ ≠ 1 := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  obtain ⟨m, hm_pos, hq⟩ := natCard_eq_two_pow_finrank K
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let q := Nat.card K
  let s := (q + q ^ 2) / 2
  let f : L[X] := X + C γ * relTracePoly K L (X ^ s)
  refine ⟨?_, ?_⟩
  · intro hf
    rw [Polynomial.isPermutation_iff_injective] at hf
    have hγ1 : γ ≠ 1 := by
      intro h1
      subst h1
      have hf0 : f.eval 0 = 0 := by
        have hs0 : s ≠ 0 := by
          have : 0 < q := Finite.card_pos
          omega
        simp [f, eval_relTracePoly, zero_pow hs0]
      have hf1 : f.eval 1 = 0 := by
        have htr1 : Algebra.trace K L (1 : L) = 1 := by
          simpa using trace_algebraMap_of_odd K L hodd (1 : K)
        simp [f, eval_relTracePoly, htr1, CharTwo.add_self_eq_zero]
      exact zero_ne_one (hf (hf0.trans hf1.symm))
    refine ⟨?_, hγ1⟩
    by_contra hγ_not_mem
    have hγq_ne : γ ^ q ≠ γ := fun hq_eq ↦
      hγ_not_mem ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hq_eq)
    set c₀ : K := Algebra.trace K L (γ ^ s)
    by_cases hc₀ : c₀ = 1
    · have hγ0 : γ ≠ 0 := by
        rintro rfl
        exact hγ_not_mem ⟨0, map_zero _⟩
      have hfγ : f.eval γ = 0 := by
        have h1 : f.eval γ = γ + γ * algebraMap K L c₀ := by
          simp [f, eval_relTracePoly, c₀]
        rw [h1, hc₀, map_one, mul_one, CharTwo.add_self_eq_zero]
      have hf0 : f.eval 0 = 0 := by
        have hs0 : s ≠ 0 := by
          have : 0 < q := Finite.card_pos
          omega
        simp [f, eval_relTracePoly, zero_pow hs0]
      exact hγ0 (hf (hfγ.trans hf0.symm))
    · have hs : s = 2 ^ k + 2 ^ (2 * k + 1) := by
        have hq_val : q = 2 ^ (k + 1) := hq
        change (q + q ^ 2) / 2 = 2 ^ k + 2 ^ (2 * k + 1)
        rw [hq_val]
        have h1 : 2 ^ (k + 1) + (2 ^ (k + 1)) ^ 2 = 2 * (2 ^ k + 2 ^ (2 * k + 1)) := by
          have ha : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hb : (2 ^ (k + 1)) ^ 2 = 2 * 2 ^ (2 * k + 1) := by
            rw [← pow_mul]
            have he : (k + 1) * 2 = (2 * k + 1) + 1 := by ring
            rw [he, pow_succ']
          omega
        omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := L)).ne'
      set δ : L := γ ^ (2 ^ k)
      have hδ_not_mem : δ ∉ Set.range (algebraMap K L) := by
        intro hmem
        have hδq : δ ^ q = δ := (mem_range_algebraMap_iff_pow_natCard_eq K L).mp hmem
        have hsq : δ ^ 2 = γ ^ q := by
          dsimp only [δ]
          rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hq]
        have hsqq := congrArg (· ^ 2) hδq
        rw [← pow_mul, mul_comm q 2, pow_mul, hsq] at hsqq
        have hiter_γ : ∀ t : ℕ, γ ^ (q ^ (t + 1)) = γ ^ q := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, pow_mul, ih, hsqq]
        have hγ_fin := hiter_γ r
        rw [← Nat.succ_eq_add_one, ← hr] at hγ_fin
        change γ ^ (Nat.card K ^ Module.finrank K L) = γ ^ q at hγ_fin
        rw [pow_natCard_finrank_eq_self K L γ] at hγ_fin
        exact hγq_ne hγ_fin.symm
      have hδ_diff : δ ^ (q ^ r) + δ ^ q ≠ 0 := by
        intro hz
        have heq1 : δ ^ (q ^ r) = δ ^ q := CharTwo.add_eq_zero.mp hz
        have heq2 := congrArg (· ^ q) heq1
        rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hr,
          pow_natCard_finrank_eq_self K L δ, ← pow_mul, ← sq] at heq2
        have hiter : ∀ t : ℕ, δ ^ (q ^ (2 * t + 1)) = δ ^ q := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have he : q ^ (2 * (t + 1) + 1) = q ^ (2 * t + 1) * q ^ 2 := by
              rw [← pow_add]
              congr 1
            rw [he, pow_mul, ih, ← pow_mul, mul_comm q (q ^ 2), pow_mul, ← heq2]
        rcases hodd with ⟨t, ht⟩
        have hodd_pow := hiter t
        rw [← ht] at hodd_pow
        change δ ^ (Nat.card K ^ Module.finrank K L) = δ ^ q at hodd_pow
        rw [pow_natCard_finrank_eq_self K L δ] at hodd_pow
        exact hδ_not_mem ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hodd_pow.symm)
      obtain ⟨w, hw⟩ := trace_surjective_fin K L 1
      set z : L := (w / (δ ^ (q ^ r) + δ ^ q)) ^ (q ^ r)
      set a : L := z ^ 2
      have ha_pow : a ^ (2 ^ k) = w / (δ ^ (q ^ r) + δ ^ q) := by
        dsimp only [a, z]
        rw [← pow_mul, ← pow_succ', ← Nat.succ_eq_add_one, ← hq,
          ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hr]
        exact pow_natCard_finrank_eq_self K L _
      have hd_one :
          Algebra.trace K L (δ * a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * a ^ (2 ^ k)) =
            1 := by
        have ha_hi : a ^ (2 ^ (2 * k + 1)) = (a ^ (2 ^ k)) ^ q := by
          calc a ^ (2 ^ (2 * k + 1))
              = a ^ (2 ^ k * Nat.card K) :=
                congrArg (a ^ ·)
                  (by rw [hq, ← pow_add]; congr 1; omega : 2 ^ (2 * k + 1) = 2 ^ k * Nat.card K)
            _ = (a ^ (2 ^ k)) ^ q := pow_mul a (2 ^ k) q
        have hγ_hi : γ ^ (2 ^ (2 * k + 1)) = δ ^ q := by
          dsimp only [δ]
          rw [← pow_mul]
          exact congrArg (γ ^ ·)
            (by rw [hq, ← pow_add]; congr 1; omega : 2 ^ (2 * k + 1) = 2 ^ k * Nat.card K)
        rw [ha_hi, hγ_hi]
        have htr_shift :
            Algebra.trace K L (δ * (a ^ (2 ^ k)) ^ q) =
              Algebra.trace K L (δ ^ (q ^ r) * a ^ (2 ^ k)) := by
          have hq_eq : (δ ^ (q ^ r) * a ^ (2 ^ k)) ^ q = δ * (a ^ (2 ^ k)) ^ q := by
            rw [mul_pow, ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hr,
              pow_natCard_finrank_eq_self K L δ]
          rw [← hq_eq, trace_pow_natCard K L]
        rw [map_add, htr_shift, ← map_add, ← add_mul, ha_pow,
          mul_div_cancel₀ _ hδ_diff, hw]
      have hc₀1_ne : c₀ + 1 ≠ 0 := fun hz ↦ hc₀ (CharTwo.add_eq_zero.mp hz)
      set v : K := (c₀ + 1)⁻¹
      set u : K := v ^ 2
      have hu_ne : u ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc₀1_ne)
      have hu_pow : u ^ (2 ^ k) = v := by
        dsimp only [u]
        rw [← pow_mul, ← pow_succ', ← Nat.succ_eq_add_one, ← hq]
        let _ := Fintype.ofFinite K
        simpa [q, Nat.card_eq_fintype_card] using FiniteField.pow_card v
      have hu_rel : v + u * c₀ = u := by
        dsimp only [u, v]
        field_simp [hc₀1_ne]
        exact eq_of_add_eq_two_mul (1 + c₀) (by ring)
      set c : L := algebraMap K L u
      have hcq : c ^ q = c := algebraMap_pow_natCard K L u
      set cr : L := c ^ (2 ^ k)
      have hcr_val : cr = algebraMap K L v := by
        dsimp only [cr, c]
        rw [← map_pow, hu_pow]
      have hcr2 : cr ^ 2 = c := by
        dsimp only [cr]
        rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hq]
        exact hcq
      have hc_hi : c ^ (2 ^ (2 * k + 1)) = cr := by
        have he : 2 ^ (2 * k + 1) = 2 ^ (k + 1) * 2 ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [he, ← hq, pow_mul, hcq]
      have hγ_hi : γ ^ (2 ^ (2 * k + 1)) = δ ^ q := by
        dsimp only [δ]
        rw [← pow_mul]
        congr 1
        have he : 2 ^ (2 * k + 1) = 2 ^ k * Nat.card K := by
          rw [hq, ← pow_add]
          congr 1
          omega
        exact he
      have hpow_expand :
          (a + γ * c) ^ s =
            a ^ s +
              cr * (δ * a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * a ^ (2 ^ k)) +
              c * γ ^ s := by
        rw [hs, pow_add, add_pow_two_pow a (γ * c) k, add_pow_two_pow a (γ * c) (2 * k + 1),
          mul_pow, mul_pow, hc_hi]
        change (a ^ (2 ^ k) + δ * cr) * (a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * cr) =
          a ^ (2 ^ k + 2 ^ (2 * k + 1)) +
            cr * (δ * a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * a ^ (2 ^ k)) +
            c * γ ^ (2 ^ k + 2 ^ (2 * k + 1))
        rw [pow_add a (2 ^ k) (2 ^ (2 * k + 1)), pow_add γ (2 ^ k) (2 ^ (2 * k + 1))]
        calc (a ^ (2 ^ k) + δ * cr) * (a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * cr)
            = a ^ (2 ^ k) * a ^ (2 ^ (2 * k + 1)) +
                cr * (δ * a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * a ^ (2 ^ k)) +
                cr ^ 2 * (δ * γ ^ (2 ^ (2 * k + 1))) := by ring
          _ = a ^ (2 ^ k) * a ^ (2 ^ (2 * k + 1)) +
                cr * (δ * a ^ (2 ^ (2 * k + 1)) + γ ^ (2 ^ (2 * k + 1)) * a ^ (2 ^ k)) +
                c * (γ ^ (2 ^ k) * γ ^ (2 ^ (2 * k + 1))) := by rw [hcr2]
      have htr_shift :
          Algebra.trace K L ((a + γ * c) ^ s) = Algebra.trace K L (a ^ s) + u := by
        rw [hpow_expand, map_add, map_add, hcr_val,
          trace_algebraMap_mul_left K L v, hd_one, mul_one,
          trace_algebraMap_mul_left K L u]
        change Algebra.trace K L (a ^ s) + v + u * c₀ = Algebra.trace K L (a ^ s) + u
        rw [add_assoc, hu_rel]
      have hfeq : f.eval (a + γ * c) = f.eval a := by
        have h1 : f.eval (a + γ * c) =
            (a + γ * c) + γ * algebraMap K L (Algebra.trace K L ((a + γ * c) ^ s)) := by
          simp [f, eval_relTracePoly]
        have h2 : f.eval a = a + γ * algebraMap K L (Algebra.trace K L (a ^ s)) := by
          simp [f, eval_relTracePoly]
        rw [h1, h2, htr_shift, map_add, mul_add]
        dsimp only [c]
        calc a + γ * algebraMap K L u +
              (γ * algebraMap K L (Algebra.trace K L (a ^ s)) + γ * algebraMap K L u)
            = a + γ * algebraMap K L (Algebra.trace K L (a ^ s)) +
                (γ * algebraMap K L u + γ * algebraMap K L u) := by ring
          _ = a + γ * algebraMap K L (Algebra.trace K L (a ^ s)) := by
              rw [CharTwo.add_self_eq_zero, add_zero]
      have hx_eq := hf hfeq
      have hγc : γ * c = 0 := add_left_cancel (hx_eq.trans (add_zero a).symm)
      have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_not_mem ⟨0, by simp [h0]⟩
      have hc0 : c = 0 := (mul_eq_zero.mp hγc).resolve_left hγ0
      exact hu_ne ((FaithfulSMul.algebraMap_injective K L) (hc0.trans (map_zero _).symm))
  · rintro ⟨⟨c, rfl⟩, hc1⟩
    have hc1' : c ≠ 1 := fun h1 ↦ hc1 (by simp [h1])
    exact (theorem3_4_compInverse K L hodd hc1').isPermutation_left

/-- **Lemma 2.4 (`\label{L24}`, Li–Qu–Chen–Li, Theorem 3.5)**: for an odd-degree extension
$L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in K \setminus \{0, 1\}$,
$$f(X) = \gamma X + \mathrm{Tr}_{L/K}\!\left(X^{\frac{q^2+q}{2}}\right) \in L[X]$$
is a permutation polynomial over $L$. -/
theorem lemma2_4
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hodd : Odd (Module.finrank K L)) {γ : K} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    (C (algebraMap K L γ) * X +
      relTracePoly K L (X ^ ((Nat.card K ^ 2 + Nat.card K) / 2))).IsPermutation := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hγinv1 : γ⁻¹ ≠ 1 := fun h ↦ hγ1 (inv_eq_one.mp h)
  have hperm1 := (theorem3_4 K L hodd (algebraMap K L γ⁻¹)).mpr ⟨⟨γ⁻¹, rfl⟩, fun h ↦
    hγinv1 ((FaithfulSMul.algebraMap_injective K L) (h.trans (map_one _).symm))⟩
  have hunit : IsUnit (algebraMap K L γ) :=
    (Ne.isUnit hγ0).map (algebraMap K L)
  have hperm2 := (hunit.isPermutation_C_mul_X).comp hperm1
  have hcomm : (Nat.card K ^ 2 + Nat.card K) / 2 = (Nat.card K + Nat.card K ^ 2) / 2 := by
    ring_nf
  have hpoly :
      (C (algebraMap K L γ) * X).comp
          (X + C (algebraMap K L γ⁻¹) *
            relTracePoly K L (X ^ ((Nat.card K + Nat.card K ^ 2) / 2))) =
        C (algebraMap K L γ) * X +
          relTracePoly K L (X ^ ((Nat.card K ^ 2 + Nat.card K) / 2)) := by
    rw [hcomm, mul_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul, ← map_mul,
      mul_inv_cancel₀ hγ0, map_one, map_one, one_mul]
  rwa [hpoly] at hperm2

end Theorem34AndLemma24

section Theorem35AndLemma25

private lemma trace_cubic_plus_q_add_two_shift
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (a : L) (c : K) :
    Algebra.trace K L
      ((a + algebraMap K L c) ^ 3 + (a + algebraMap K L c) ^ (Nat.card K + 2)) =
      Algebra.trace K L (a ^ 3 + a ^ (Nat.card K + 2)) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let q := Nat.card K
  set d : L := algebraMap K L c
  have hdq : d ^ q = d := algebraMap_pow_natCard K L c
  have hadq : (a + d) ^ q = a ^ q + d := by
    rw [add_pow_natCard K L, hdq]
  have hid :
      (a + d) ^ 3 + (a + d) ^ (q + 2) =
        (a ^ 3 + a ^ (q + 2)) + d ^ 2 * (a ^ q + a) := by
    rw [pow_add (a + d) q 2, hadq, pow_add a q 2]
    refine eq_of_add_eq_two_mul
      (a ^ 3 + a ^ q * a ^ 2 + 2 * a ^ 2 * d + 3 * a * d ^ 2 +
        d ^ 3 + a ^ q * a * d + a ^ q * d ^ 2) ?_
    ring
  change Algebra.trace K L ((a + d) ^ 3 + (a + d) ^ (q + 2)) =
    Algebra.trace K L (a ^ 3 + a ^ (q + 2))
  rw [hid, map_add]
  have hd2 : d ^ 2 = algebraMap K L (c ^ 2) := (map_pow (algebraMap K L) c 2).symm
  rw [hd2, trace_algebraMap_mul_left K L (c ^ 2), map_add (Algebra.trace K L) (a ^ q) a,
    show Algebra.trace K L (a ^ q) = Algebra.trace K L a from trace_pow_natCard K L a,
    CharTwo.add_self_eq_zero, mul_zero, add_zero]

/-- **Lemma 2.5 (`\label{L25}`, Zha–Hu–Zhang, Corollary 1)**: for any finite field extension
$L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in K^\times$,
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 - X^{q+2}) \in L[X]$$
is a permutation polynomial over $L$. -/
theorem lemma2_5
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {γ : K} (_hγ : γ ≠ 0) :
    (X + C (algebraMap K L γ) *
      relTracePoly K L (X ^ 3 - X ^ (Nat.card K + 2))).IsPermutation := by
  let q := Nat.card K
  let f : L[X] := X + C (algebraMap K L γ) * relTracePoly K L (X ^ 3 - X ^ (q + 2))
  have hsub : ∀ y : L, y ^ 3 - y ^ (q + 2) = y ^ 3 + y ^ (q + 2) := fun y ↦ by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  have hinv : ∀ x : L, f.eval (f.eval x) = x := by
    intro x
    set u : K := Algebra.trace K L (x ^ 3 + x ^ (q + 2))
    have hev1 : f.eval x = x + algebraMap K L (γ * u) := by
      simp [f, eval_relTracePoly, hsub x, u]
    have htr2 : Algebra.trace K L ((f.eval x) ^ 3 + (f.eval x) ^ (q + 2)) = u := by
      rw [hev1]
      exact trace_cubic_plus_q_add_two_shift K L x (γ * u)
    have hev2 : f.eval (f.eval x) = f.eval x + algebraMap K L (γ * u) := by
      have h : ∀ y : L, f.eval y =
          y + algebraMap K L (γ * Algebra.trace K L (y ^ 3 - y ^ (q + 2))) := fun y ↦ by
        simp [f, eval_relTracePoly]
      rw [h (f.eval x), hsub (f.eval x), htr2]
    rw [hev2, hev1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [Polynomial.isPermutation_iff]
  exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ f.eval x, hinv, hinv⟩

/-- Involution property from **Theorem 3.5 (`\label{T35}`)**: for any $m \ge 1$ and any
$\gamma \in K$, $f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ satisfies
$f \circ f \equiv X \pmod{X^{|L|} - X}$. -/
theorem theorem3_5_involution
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (γ : K) :
    IsCompInverseMod L
      (X + C (algebraMap K L γ) * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2)))
      (X + C (algebraMap K L γ) * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))) := by
  let q := Nat.card K
  let f : L[X] := X + C (algebraMap K L γ) * relTracePoly K L (X ^ 3 + X ^ (q + 2))
  refine isCompInverseMod_of_left_inv L fun x ↦ ?_
  set u : K := Algebra.trace K L (x ^ 3 + x ^ (q + 2))
  have hev1 : f.eval x = x + algebraMap K L (γ * u) := by
    simp [f, eval_relTracePoly, u]
  have htr2 : Algebra.trace K L ((f.eval x) ^ 3 + (f.eval x) ^ (q + 2)) = u := by
    rw [hev1]
    exact trace_cubic_plus_q_add_two_shift K L x (γ * u)
  have hev2 : f.eval (f.eval x) = f.eval x + algebraMap K L (γ * u) := by
    have h : ∀ y : L, f.eval y =
        y + algebraMap K L (γ * Algebra.trace K L (y ^ 3 + y ^ (q + 2))) := fun y ↦ by
      simp [f, eval_relTracePoly]
    rw [h (f.eval x), htr2]
  rw [hev2, hev1, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Theorem 3.5 (`\label{T35}`)**: let $L / K$ be a finite field extension in characteristic $2$
with $q = |K| = 2^m$, $m > 1$, and $\gamma \in L$. Then
$$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2}) \in L[X]$$
is a permutation polynomial over $L$ if and only if $\gamma \in K$ (and when $\gamma \in K$,
$f$ is an involution by `theorem3_5_involution`). -/
theorem theorem3_5
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {m : ℕ} (hm : 1 < m) (hq : Nat.card K = 2 ^ m) (γ : L) :
    (X + C γ * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) := by
  classical
  let _ := Fintype.ofFinite K
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let q := Nat.card K
  let f : L[X] := X + C γ * relTracePoly K L (X ^ 3 + X ^ (q + 2))
  refine ⟨?_, ?_⟩
  · intro hf
    have hinj : Function.Injective (fun x : L ↦ f.eval x) :=
      (Polynomial.isPermutation_iff_injective).mp hf
    have hsurj : Function.Surjective (fun x : L ↦ f.eval x) :=
      (Polynomial.isPermutation_iff).mp hf |>.2
    by_contra hγ_not_mem
    have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_not_mem ⟨0, by simp [h0]⟩
    have hγq_ne : γ ^ q ≠ γ := fun hq_eq ↦
      hγ_not_mem ((mem_range_algebraMap_iff_pow_natCard_eq K L).mpr hq_eq)
    have hexpand : ∀ (a : L) (u : K),
        Algebra.trace K L
          ((a + γ * algebraMap K L u) ^ 3 + (a + γ * algebraMap K L u) ^ (q + 2)) =
          Algebra.trace K L (a ^ 3 + a ^ (q + 2)) +
            u * Algebra.trace K L ((γ + γ ^ q) * a ^ 2) +
            u ^ 2 * Algebra.trace K L (γ ^ 2 * (a + a ^ q)) +
            u ^ 3 * Algebra.trace K L (γ ^ 3 + γ ^ (q + 2)) := by
      intro a u
      set c : L := algebraMap K L u
      have hcq : c ^ q = c := algebraMap_pow_natCard K L u
      have hadq : (a + γ * c) ^ q = a ^ q + γ ^ q * c := by
        rw [add_pow_natCard K L, mul_pow, hcq]
      have hpoly :
          (a + γ * c) ^ 3 + (a + γ * c) ^ (q + 2) =
            (a ^ 3 + a ^ (q + 2)) +
              c * ((γ + γ ^ q) * a ^ 2) +
              c ^ 2 * (γ ^ 2 * (a + a ^ q)) +
              c ^ 3 * (γ ^ 3 + γ ^ (q + 2)) := by
        rw [pow_add (a + γ * c) q 2, hadq, pow_add a q 2, pow_add γ q 2]
        refine eq_of_add_eq_two_mul
          (a ^ 3 + 2 * a ^ 2 * γ * c + 2 * a * γ ^ 2 * c ^ 2 + γ ^ 3 * c ^ 3 +
            a ^ q * a ^ 2 + a ^ q * a * γ * c + a ^ q * γ ^ 2 * c ^ 2 +
            γ ^ q * c * a ^ 2 + a * γ * γ ^ q * c ^ 2 + γ ^ q * γ ^ 2 * c ^ 3) ?_
        ring
      change Algebra.trace K L ((a + γ * c) ^ 3 + (a + γ * c) ^ (q + 2)) = _
      rw [hpoly, map_add, map_add, map_add]
      have hc1 : Algebra.trace K L (c * ((γ + γ ^ q) * a ^ 2)) =
          u * Algebra.trace K L ((γ + γ ^ q) * a ^ 2) :=
        trace_algebraMap_mul_left K L u _
      have hc2 : Algebra.trace K L (c ^ 2 * (γ ^ 2 * (a + a ^ q))) =
          u ^ 2 * Algebra.trace K L (γ ^ 2 * (a + a ^ q)) := by
        have h : c ^ 2 = algebraMap K L (u ^ 2) := (map_pow (algebraMap K L) u 2).symm
        rw [h, trace_algebraMap_mul_left K L (u ^ 2)]
      have hc3 : Algebra.trace K L (c ^ 3 * (γ ^ 3 + γ ^ (q + 2))) =
          u ^ 3 * Algebra.trace K L (γ ^ 3 + γ ^ (q + 2)) := by
        have h : c ^ 3 = algebraMap K L (u ^ 3) := (map_pow (algebraMap K L) u 3).symm
        rw [h, trace_algebraMap_mul_left K L (u ^ 3)]
      rw [hc1, hc2, hc3]
    set C₀ : K := Algebra.trace K L (γ ^ 3 + γ ^ (q + 2))
    by_cases hC₀ : C₀ = 0
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := L)).ne'
      have hγ2_diff : γ ^ 2 + (γ ^ 2) ^ (q ^ r) ≠ 0 := by
        intro hz
        have heq1 : (γ ^ 2) ^ (q ^ r) = γ ^ 2 := (CharTwo.add_eq_zero.mp hz).symm
        have heq2 := congrArg (· ^ q) heq1
        rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hr,
          pow_natCard_finrank_eq_self K L (γ ^ 2), ← pow_mul, mul_comm 2 q, pow_mul] at heq2
        have hsq_eq : (γ ^ q + γ) ^ 2 = 0 := by
          rw [add_pow_two, heq2]
          exact eq_of_add_eq_two_mul ((γ ^ q) ^ 2 + γ ^ q * γ) (by ring)
        exact hγq_ne (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsq_eq))
      obtain ⟨w, hw⟩ := trace_surjective_fin K L 1
      set a₀ : L := w / (γ ^ 2 + (γ ^ 2) ^ (q ^ r))
      have hB₂_a₀ : Algebra.trace K L (γ ^ 2 * (a₀ + a₀ ^ q)) = 1 := by
        have htr_shift :
            Algebra.trace K L (γ ^ 2 * a₀ ^ q) =
              Algebra.trace K L ((γ ^ 2) ^ (q ^ r) * a₀) := by
          have hq_eq : ((γ ^ 2) ^ (q ^ r) * a₀) ^ q = γ ^ 2 * a₀ ^ q := by
            rw [mul_pow, ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hr,
              pow_natCard_finrank_eq_self K L (γ ^ 2)]
          rw [← hq_eq, trace_pow_natCard K L]
        rw [mul_add, map_add, htr_shift, ← map_add, ← add_mul,
          mul_div_cancel₀ _ hγ2_diff, hw]
      have hK_gt_two : 2 < Fintype.card K := by
        rw [← Nat.card_eq_fintype_card, hq]
        exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hm)
      have hex_lam : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 := by
        have hsub : ({(0 : K), (1 : K)} : Finset K).card ≤ 2 := Finset.card_le_two
        have hlt : ({(0 : K), (1 : K)} : Finset K).card < (Finset.univ : Finset K).card :=
          lt_of_le_of_lt hsub hK_gt_two
        obtain ⟨lam, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨lam, hnot.1, hnot.2⟩
      obtain ⟨lam, hlam0, hlam1⟩ := hex_lam
      have hlam2_ne : lam ^ 2 ≠ 1 := by
        intro h1
        have hsq : (lam + 1) ^ 2 = 0 := by
          rw [add_pow_two, h1, one_pow]
          exact eq_of_add_eq_two_mul (1 + lam) (by ring)
        exact hlam1 (CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hsq))
      obtain ⟨a, hB₂_ne, hB₁_ne⟩ :
          ∃ a : L,
            Algebra.trace K L (γ ^ 2 * (a + a ^ q)) ≠ 0 ∧
            Algebra.trace K L ((γ + γ ^ q) * a ^ 2) ≠ 1 := by
        by_cases hB₁0 : Algebra.trace K L ((γ + γ ^ q) * a₀ ^ 2) = 1
        · refine ⟨algebraMap K L lam * a₀, ?_, ?_⟩
          · have hq_lam : (algebraMap K L lam * a₀) ^ q = algebraMap K L lam * a₀ ^ q := by
              rw [mul_pow, algebraMap_pow_natCard K L lam]
            have hfac :
                γ ^ 2 * (algebraMap K L lam * a₀ + (algebraMap K L lam * a₀) ^ q) =
                  algebraMap K L lam * (γ ^ 2 * (a₀ + a₀ ^ q)) := by
              rw [hq_lam]
              ring
            rw [hfac, trace_algebraMap_mul_left K L lam, hB₂_a₀, mul_one]
            exact hlam0
          · have hfac :
                (γ + γ ^ q) * (algebraMap K L lam * a₀) ^ 2 =
                  algebraMap K L (lam ^ 2) * ((γ + γ ^ q) * a₀ ^ 2) := by
              rw [mul_pow, map_pow]
              ring
            rw [hfac, trace_algebraMap_mul_left K L (lam ^ 2), hB₁0, mul_one]
            exact hlam2_ne
        · exact ⟨a₀, by rw [hB₂_a₀]; exact one_ne_zero, hB₁0⟩
      obtain ⟨x₁, hx₁⟩ := hsurj a
      dsimp only at hx₁
      set u₁ : K := Algebra.trace K L (x₁ ^ 3 + x₁ ^ (q + 2))
      have hx₁_eq : x₁ = a + γ * algebraMap K L u₁ := by
        have hev : f.eval x₁ = x₁ + γ * algebraMap K L u₁ := by
          simp [f, eval_relTracePoly, u₁]
        rw [hev] at hx₁
        calc x₁ = (x₁ + γ * algebraMap K L u₁) + γ * algebraMap K L u₁ := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = a + γ * algebraMap K L u₁ := by rw [hx₁]
      set B₂ : K := Algebra.trace K L (γ ^ 2 * (a + a ^ q))
      set t : K := Algebra.trace K L ((γ + γ ^ q) * a ^ 2) + 1
      set A₀ : K := Algebra.trace K L (a ^ 3 + a ^ (q + 2))
      have ht_ne : t ≠ 0 := fun hz ↦ hB₁_ne (CharTwo.add_eq_zero.mp hz)
      have hquad1 : B₂ * u₁ ^ 2 + t * u₁ + A₀ = 0 := by
        have htr_x₁ :
            Algebra.trace K L (x₁ ^ 3 + x₁ ^ (q + 2)) =
              A₀ + u₁ * Algebra.trace K L ((γ + γ ^ q) * a ^ 2) + u₁ ^ 2 * B₂ + u₁ ^ 3 * C₀ := by
          rw [hx₁_eq]
          exact hexpand a u₁
        change u₁ = _ at htr_x₁
        rw [hC₀, mul_zero, add_zero] at htr_x₁
        have hsum : B₂ * u₁ ^ 2 + t * u₁ + A₀ = u₁ + u₁ := by
          calc B₂ * u₁ ^ 2 + t * u₁ + A₀
              = (A₀ + u₁ * Algebra.trace K L ((γ + γ ^ q) * a ^ 2) + u₁ ^ 2 * B₂) + u₁ := by
                dsimp only [t]
                ring
            _ = u₁ + u₁ := by rw [← htr_x₁]
        exact hsum.trans (CharTwo.add_self_eq_zero u₁)
      set u₂ : K := u₁ + t / B₂
      have hu₁₂ : u₁ ≠ u₂ := by
        intro heq
        have hzero : t / B₂ = 0 := add_left_cancel (heq.symm.trans (add_zero u₁).symm)
        exact div_ne_zero ht_ne hB₂_ne hzero
      have hquad2 : B₂ * u₂ ^ 2 + t * u₂ + A₀ = 0 := by
        dsimp only [u₂]
        have hexp2 :
            B₂ * (u₁ + t / B₂) ^ 2 + t * (u₁ + t / B₂) + A₀ =
              (B₂ * u₁ ^ 2 + t * u₁ + A₀) + (B₂ * (t / B₂) ^ 2 + t * (t / B₂)) := by
          rw [add_pow_two]
          exact eq_of_add_eq_two_mul
            (B₂ * u₁ ^ 2 + t * u₁ + A₀ + B₂ * (t / B₂) ^ 2 + t * (t / B₂) + B₂ * u₁ * (t / B₂))
            (by ring)
        rw [hexp2, hquad1, zero_add]
        have hdiv : B₂ * (t / B₂) ^ 2 + t * (t / B₂) = t ^ 2 / B₂ + t ^ 2 / B₂ := by
          rw [sq t, mul_div_assoc]
          congr 1
          field_simp [hB₂_ne]
        rw [hdiv, CharTwo.add_self_eq_zero]
      set x₂ : L := a + γ * algebraMap K L u₂
      have htr_x₂ : Algebra.trace K L (x₂ ^ 3 + x₂ ^ (q + 2)) = u₂ := by
        dsimp only [x₂]
        rw [hexpand a u₂, hC₀, mul_zero, add_zero]
        apply CharTwo.add_eq_zero.mp
        calc A₀ + u₂ * Algebra.trace K L ((γ + γ ^ q) * a ^ 2) + u₂ ^ 2 * B₂ + u₂
            = B₂ * u₂ ^ 2 + t * u₂ + A₀ := by
              dsimp only [t]
              ring
          _ = 0 := hquad2
      have hfx₂ : f.eval x₂ = a := by
        have hev : f.eval x₂ = x₂ + γ * algebraMap K L u₂ := by
          simp [f, eval_relTracePoly, htr_x₂]
        rw [hev]
        dsimp only [x₂]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hx₁₂ : x₁ = x₂ := hinj (hx₁.trans hfx₂.symm)
      rw [hx₁_eq] at hx₁₂
      dsimp only [x₂] at hx₁₂
      have hγc : γ * algebraMap K L u₁ = γ * algebraMap K L u₂ := add_left_cancel hx₁₂
      have hc_eq : algebraMap K L u₁ = algebraMap K L u₂ := mul_left_cancel₀ hγ0 hγc
      exact hu₁₂ (FaithfulSMul.algebraMap_injective K L hc_eq)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      set u₀ : K := (C₀⁻¹) ^ (2 ^ k)
      have hu₀_ne : u₀ ≠ 0 := pow_ne_zero _ (inv_ne_zero hC₀)
      have hu₀2 : u₀ ^ 2 = C₀⁻¹ := by
        dsimp only [u₀]
        rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ', ← hq]
        simpa [q, Nat.card_eq_fintype_card] using FiniteField.pow_card C₀⁻¹
      have hu₀_cub : u₀ ^ 3 * C₀ = u₀ := by
        calc u₀ ^ 3 * C₀ = u₀ * (u₀ ^ 2 * C₀) := by ring
          _ = u₀ * (C₀⁻¹ * C₀) := by rw [hu₀2]
          _ = u₀ := by rw [inv_mul_cancel₀ hC₀, mul_one]
      have htr_u₀ :
          Algebra.trace K L ((γ * algebraMap K L u₀) ^ 3 + (γ * algebraMap K L u₀) ^ (q + 2)) =
            u₀ := by
        have h0 := hexpand 0 u₀
        have hq_ne : q ≠ 0 := (Finite.card_pos (α := K)).ne'
        have hq2_ne : q + 2 ≠ 0 := by omega
        simp only [zero_add, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
          zero_pow hq2_ne, zero_pow hq_ne, mul_zero, add_zero, map_zero] at h0
        rw [h0]
        exact hu₀_cub
      have hfu₀ : f.eval (γ * algebraMap K L u₀) = 0 := by
        have hev : f.eval (γ * algebraMap K L u₀) =
            γ * algebraMap K L u₀ + γ * algebraMap K L u₀ := by
          simp [f, eval_relTracePoly, htr_u₀]
        rw [hev, CharTwo.add_self_eq_zero]
      have hf0 : f.eval 0 = 0 := by
        have hq2_ne : q + 2 ≠ 0 := by omega
        simp [f, eval_relTracePoly, zero_pow hq2_ne]
      have hγc0 : γ * algebraMap K L u₀ = 0 := hinj (hfu₀.trans hf0.symm)
      have hc0 : algebraMap K L u₀ = 0 := (mul_eq_zero.mp hγc0).resolve_left hγ0
      exact hu₀_ne (FaithfulSMul.algebraMap_injective K L (hc0.trans (map_zero _).symm))
  · rintro ⟨c, rfl⟩
    exact (theorem3_5_involution K L c).isPermutation_left

/-- Sharp characterization of $f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ valid
for **all** $m \ge 1$ ($q = |K| = 2^m$): when $q = 2$ ($m = 1$), elements
$\gamma \in L \setminus K$ satisfying $\gamma^4 = \gamma$ (i.e. $\gamma \in \mathbb{F}_4$) and
$\mathrm{Tr}_{L/\mathbb{F}_2}(\gamma^3 + \gamma^4) = 0$ also produce permutation
polynomials (in fact involutions). -/
theorem theorem3_5_sharp
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (γ : L) :
    (X + C γ * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) ∨
        (Nat.card K = 2 ∧ γ ^ 4 = γ ∧ Algebra.trace K L (γ ^ 3 + γ ^ 4) = 0) := by
  classical
  let _ := Fintype.ofFinite K
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  obtain ⟨m, hm_pos, hq⟩ := natCard_eq_two_pow_finrank K
  by_cases hm1 : m = 1
  · subst hm1
    have hq2 : Nat.card K = 2 := by simpa using hq
    let f : L[X] := X + C γ * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))
    have hexp_q2 : ∀ (a : L) (u : K),
        Algebra.trace K L
          ((a + γ * algebraMap K L u) ^ 3 + (a + γ * algebraMap K L u) ^ 4) =
          Algebra.trace K L (a ^ 3 + a ^ 4) +
            u * (Algebra.trace K L (γ ^ 3 + γ ^ 4) +
              Algebra.trace K L ((γ + γ ^ 4) * a ^ 2)) := by
      intro a u
      set c : L := algebraMap K L u
      have hcq : c ^ 2 = c := by
        have h := algebraMap_pow_natCard K L u
        rwa [hq2] at h
      have hc4 : c ^ 4 = c := by
        calc c ^ 4 = (c ^ 2) ^ 2 := by ring
          _ = c := by rw [hcq, hcq]
      have hc3 : c ^ 3 = c := by
        calc c ^ 3 = c ^ 2 * c := by ring
          _ = c * c := by rw [hcq]
          _ = c := by rw [← sq, hcq]
      have hid :
          (a + γ * c) ^ 3 + (a + γ * c) ^ 4 =
            (a ^ 3 + a ^ 4) + c * (γ ^ 3 + γ ^ 4) + c * ((γ + γ ^ 4) * a ^ 2) +
              (γ ^ 2 * a * c + (γ ^ 2 * a * c) ^ 2) := by
        have h4 : (a + γ * c) ^ 4 = a ^ 4 + γ ^ 4 * c ^ 4 := by
          have h := add_pow_two_pow a (γ * c) 2
          norm_num at h
          rw [h, mul_pow]
        rw [h4, hc4]
        refine eq_of_add_eq_two_mul
          (a ^ 3 + a ^ 4 + 2 * a ^ 2 * γ * c + 2 * a * γ ^ 2 * c +
            γ ^ 3 * c + γ ^ 4 * c + γ ^ 4 * a ^ 2 * c) ?_
        calc (a + γ * c) ^ 3 + (a ^ 4 + γ ^ 4 * c) +
              ((a ^ 3 + a ^ 4) + c * (γ ^ 3 + γ ^ 4) + c * ((γ + γ ^ 4) * a ^ 2) +
                (γ ^ 2 * a * c + (γ ^ 2 * a * c) ^ 2))
            = 2 * a ^ 3 + 2 * a ^ 4 + 4 * a ^ 2 * γ * c +
                3 * a * γ ^ 2 * c ^ 2 + a * γ ^ 2 * c +
                γ ^ 3 * c ^ 3 + γ ^ 3 * c + 2 * γ ^ 4 * c +
                2 * γ ^ 4 * a ^ 2 * c + γ ^ 4 * a ^ 2 * c ^ 2 - γ ^ 4 * a ^ 2 * c := by ring
          _ = 2 * a ^ 3 + 2 * a ^ 4 + 4 * a ^ 2 * γ * c +
                3 * a * γ ^ 2 * c + a * γ ^ 2 * c +
                γ ^ 3 * c + γ ^ 3 * c + 2 * γ ^ 4 * c +
                2 * γ ^ 4 * a ^ 2 * c + γ ^ 4 * a ^ 2 * c - γ ^ 4 * a ^ 2 * c := by
              rw [hcq, hc3]
          _ = 2 * (a ^ 3 + a ^ 4 + 2 * a ^ 2 * γ * c + 2 * a * γ ^ 2 * c +
                γ ^ 3 * c + γ ^ 4 * c + γ ^ 4 * a ^ 2 * c) := by ring
      change Algebra.trace K L ((a + γ * c) ^ 3 + (a + γ * c) ^ 4) = _
      rw [hid, map_add, map_add, map_add]
      have htr_frob : Algebra.trace K L (γ ^ 2 * a * c + (γ ^ 2 * a * c) ^ 2) = 0 := by
        rw [map_add]
        have hs : Algebra.trace K L ((γ ^ 2 * a * c) ^ 2) =
            Algebra.trace K L (γ ^ 2 * a * c) := by
          have h := trace_pow_natCard K L (γ ^ 2 * a * c)
          rwa [hq2] at h
        rw [hs, CharTwo.add_self_eq_zero]
      rw [htr_frob, add_zero, trace_algebraMap_mul_left K L u,
        trace_algebraMap_mul_left K L u]
      ring
    have h4 : Nat.card K + 2 = 4 := by omega
    refine ⟨?_, ?_⟩
    · intro hf
      by_cases hmem : γ ∈ Set.range (algebraMap K L)
      · exact Or.inl hmem
      · right
        have hinj : Function.Injective (fun x : L ↦ f.eval x) :=
          (Polynomial.isPermutation_iff_injective).mp hf
        have hγ0 : γ ≠ 0 := fun h0 ↦ hmem ⟨0, by simp [h0]⟩
        have hγ4 : γ ^ 4 = γ := by
          by_contra hγ4_ne
          have hdiff : γ + γ ^ 4 ≠ 0 := fun hz ↦ hγ4_ne (CharTwo.add_eq_zero.mp hz).symm
          obtain ⟨w, hw⟩ := trace_surjective_fin K L (1 + Algebra.trace K L (γ ^ 3 + γ ^ 4))
          obtain ⟨n, hn_pos, hcardL⟩ := natCard_eq_two_pow_finrank L
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
          set z : L := w / (γ + γ ^ 4)
          set a : L := z ^ (2 ^ r)
          have ha2 : a ^ 2 = z := by
            dsimp only [a]
            rw [← pow_mul, mul_comm (2 ^ r) 2, ← pow_succ', ← Nat.succ_eq_add_one,
              ← hr, ← hcardL]
            let _ := Fintype.ofFinite L
            simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card z
          have hD : Algebra.trace K L (γ ^ 3 + γ ^ 4) +
              Algebra.trace K L ((γ + γ ^ 4) * a ^ 2) = 1 := by
            rw [ha2]
            dsimp only [z]
            rw [mul_div_cancel₀ _ hdiff, hw, add_comm, add_assoc,
              CharTwo.add_self_eq_zero, add_zero]
          have htr1 :
              Algebra.trace K L ((a + γ * algebraMap K L 1) ^ 3 +
                (a + γ * algebraMap K L 1) ^ 4) =
                Algebra.trace K L (a ^ 3 + a ^ 4) + 1 := by
            rw [hexp_q2 a 1, one_mul, hD]
          have hfeq : f.eval (a + γ) = f.eval a := by
            have hev1 : f.eval (a + γ) =
                (a + γ) + γ * algebraMap K L (Algebra.trace K L (a ^ 3 + a ^ 4) + 1) := by
              have h1 : f.eval (a + γ) =
                  (a + γ) + γ * algebraMap K L
                    (Algebra.trace K L ((a + γ) ^ 3 + (a + γ) ^ 4)) := by
                simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4]
              rw [h1]
              exact congrArg (fun z ↦ a + γ + γ * algebraMap K L z) (by simpa using htr1)
            have hev2 : f.eval a = a + γ * algebraMap K L (Algebra.trace K L (a ^ 3 + a ^ 4)) := by
              simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4]
            rw [hev1, hev2, map_add, map_one, mul_add, mul_one]
            calc a + γ + (γ * algebraMap K L (Algebra.trace K L (a ^ 3 + a ^ 4)) + γ)
                = a + γ * algebraMap K L (Algebra.trace K L (a ^ 3 + a ^ 4)) + (γ + γ) := by ring
              _ = a + γ * algebraMap K L (Algebra.trace K L (a ^ 3 + a ^ 4)) := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
          exact hγ0 (add_left_cancel ((hinj hfeq).trans (add_zero a).symm))
        refine ⟨hq2, hγ4, ?_⟩
        by_contra hC₀
        have hcard2 : Fintype.card K = 2 := by
          rw [← Nat.card_eq_fintype_card, hq2]
        have htr1 : Algebra.trace K L (γ ^ 3 + γ ^ 4) = 1 := by
          have htwo : ∀ z : K, z = 0 ∨ z = 1 := by
            intro z
            have hmem2 : z ∈ ({(0 : K), (1 : K)} : Finset K) := by
              have heq : ({(0 : K), (1 : K)} : Finset K) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [hcard2])
              rw [heq]
              exact Finset.mem_univ z
            simpa using hmem2
          exact (htwo _).resolve_left hC₀
        have hfγ : f.eval γ = 0 := by
          have hev : f.eval γ = γ + γ * algebraMap K L (Algebra.trace K L (γ ^ 3 + γ ^ 4)) := by
            simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4]
          rw [hev, htr1, map_one, mul_one, CharTwo.add_self_eq_zero]
        have hf0 : f.eval 0 = 0 := by
          simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4]
          simp
        exact hγ0 (hinj (hfγ.trans hf0.symm))
    · rintro (⟨c, rfl⟩ | ⟨_, hγ4, hC₀⟩)
      · exact (theorem3_5_involution K L c).isPermutation_left
      · have hinv : ∀ x : L, f.eval (f.eval x) = x := by
          intro x
          set u : K := Algebra.trace K L (x ^ 3 + x ^ 4)
          have hev1 : f.eval x = x + γ * algebraMap K L u := by
            simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4, u]
          have hγ4_zero : γ + γ ^ 4 = 0 := CharTwo.add_eq_zero.mpr hγ4.symm
          have htr2 :
              Algebra.trace K L ((x + γ * algebraMap K L u) ^ 3 +
                (x + γ * algebraMap K L u) ^ 4) = u := by
            rw [hexp_q2 x u, hγ4_zero, zero_mul, map_zero, add_zero, hC₀, mul_zero, add_zero]
          have hev2 : f.eval (f.eval x) = f.eval x + γ * algebraMap K L u := by
            have h : ∀ y : L, f.eval y =
                y + γ * algebraMap K L (Algebra.trace K L (y ^ 3 + y ^ 4)) := fun y ↦ by
              simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly, eval_pow, h4]
            rw [h (f.eval x), hev1, htr2]
          rw [hev2, hev1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [Polynomial.isPermutation_iff]
        exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ f.eval x, hinv, hinv⟩
  · have hm_gt1 : 1 < m := by omega
    rw [theorem3_5 K L hm_gt1 hq γ]
    refine ⟨Or.inl, ?_⟩
    rintro (hmem | ⟨hq2, _, _⟩)
    · exact hmem
    · rw [hq] at hq2
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_gt1
      omega

/-- Concrete counterexample on $K = \mathbb{F}_2$ (`ZMod 2`) and $L = \mathbb{F}_{16}$
(`GaloisField 2 4`) showing that the $m > 1$ hypothesis in `theorem3_5` (`\label{T35}`) is
necessary: any root $\gamma \in \mathbb{F}_{16}$ of $X^2 + X + 1 = 0$ lies outside
$\mathbb{F}_2$, satisfies $\gamma^4 = \gamma$ and $\gamma^3 = 1$, and has
$\mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(\gamma^3 + \gamma^4) = 0$, so
$X + \gamma \mathrm{Tr}_{\mathbb{F}_{16}/\mathbb{F}_2}(X^3 + X^4)$
is a permutation polynomial over $\mathbb{F}_{16}$. -/
theorem theorem3_5_counterexample_gf16 :
    ∃ γ : GaloisField 2 4,
      γ ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 4)) ∧
      (X + C γ * relTracePoly (ZMod 2) (GaloisField 2 4)
        (X ^ 3 + X ^ (Nat.card (ZMod 2) + 2))).IsPermutation := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite (GaloisField 2 4)
  have hcard16 : Nat.card (GaloisField 2 4) = 16 := by
    simpa using GaloisField.card 2 4 (by decide)
  have hfcard16 : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card, hcard16]
    norm_num
  let p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hp_ne : p ≠ 0 := by
    intro h0
    have h := congrArg (eval 0) h0
    simp [p] at h
  have hbig_ne : (X ^ (2 ^ 4) - X : (ZMod 2)[X]) ≠ 0 :=
    X_pow_sub_X_ne_zero (by decide : 1 < 2 ^ 4)
  have hdvd : p ∣ (X ^ (2 ^ 4) - X : (ZMod 2)[X]) := by
    refine ⟨X ^ 14 + X ^ 13 + X ^ 11 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2 + X, ?_⟩
    rw [sub_eq_add_neg, CharTwo.neg_eq]
    have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [h16]
    exact eq_of_add_eq_two_mul
      (X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 +
        X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X)
      (by ring)
  have hsplits : (p.map (algebraMap (ZMod 2) (GaloisField 2 4))).Splits := by
    have hspZ :
        ((X ^ (2 ^ 4) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 4))).Splits := by
      rw [← hfcard16]
      exact FiniteField.splits_X_pow_card_sub_X 2
    have hdvdE :
        (p.map (algebraMap (ZMod 2) (GaloisField 2 4))) ∣
          ((X ^ (2 ^ 4) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 4))) :=
      Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 4)) hdvd
    exact hspZ.of_dvd (Polynomial.map_ne_zero hbig_ne) hdvdE
  obtain ⟨γ, hγ_root⟩ := hsplits.exists_eval_eq_zero (by
    rw [degree_eq_natDegree (Polynomial.map_ne_zero hp_ne),
      natDegree_map_eq_of_injective (algebraMap (ZMod 2) (GaloisField 2 4)).injective]
    have hnat : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    rw [hnat]
    decide)
  have hγ_eq : γ ^ 2 + γ + 1 = 0 := by
    simpa [p] using hγ_root
  have hγ2 : γ ^ 2 = γ + 1 := by
    have h1 : γ ^ 2 + (γ + 1) = 0 := by
      calc γ ^ 2 + (γ + 1) = γ ^ 2 + γ + 1 := by ring
        _ = 0 := hγ_eq
    exact CharTwo.add_eq_zero.mp h1
  have hγ3 : γ ^ 3 = 1 := by
    calc γ ^ 3 = γ * γ ^ 2 := by ring
      _ = γ * (γ + 1) := by rw [hγ2]
      _ = γ ^ 2 + γ := by ring
      _ = (γ + 1) + γ := by rw [hγ2]
      _ = 1 + (γ + γ) := by ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hγ4 : γ ^ 4 = γ := by
    calc γ ^ 4 = γ ^ 3 * γ := by ring
      _ = 1 * γ := by rw [hγ3]
      _ = γ := one_mul γ
  refine ⟨γ, ?_, ?_⟩
  · rintro ⟨c, rfl⟩
    have hc_root : c ^ 2 + c + 1 = 0 := by
      apply (algebraMap (ZMod 2) (GaloisField 2 4)).injective
      simpa only [map_add, map_pow, map_one, map_zero] using hγ_eq
    fin_cases c
    · change (0 : ZMod 2) ^ 2 + 0 + 1 = 0 at hc_root
      norm_num at hc_root
    · change (1 : ZMod 2) ^ 2 + 1 + 1 = 0 at hc_root
      rw [one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hc_root
      exact one_ne_zero hc_root
  · rw [theorem3_5_sharp (ZMod 2) (GaloisField 2 4) γ]
    right
    refine ⟨Nat.card_zmod 2, hγ4, ?_⟩
    rw [hγ3, hγ4]
    have hfin : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := by
      have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 4)
      rw [hcard16, Nat.card_zmod] at h
      exact Nat.pow_right_injective (by omega) h.symm
    have hγ8 : γ ^ 8 = γ ^ 2 := by
      calc γ ^ 8 = (γ ^ 4) ^ 2 := by ring
        _ = γ ^ 2 := by rw [hγ4]
    have htrγ : Algebra.trace (ZMod 2) (GaloisField 2 4) γ = 0 := by
      apply (algebraMap (ZMod 2) (GaloisField 2 4)).injective
      rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_zmod]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
      rw [hγ4, hγ8]
      exact eq_of_add_eq_two_mul (γ + γ ^ 2) (by ring)
    rw [map_add, htrγ, add_zero]
    simpa using trace_algebraMap_of_even (ZMod 2) (GaloisField 2 4) ⟨2, by omega⟩ (1 : ZMod 2)

end Theorem35AndLemma25

end Papers.arxiv_2608_10776
