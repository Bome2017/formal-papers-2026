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

/-!
# Permutation Polynomials of the Form
$X + \gamma \mathrm{Tr}(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}(X))$

This module formalizes Theorem 3.6 (`\label{T36}`) and Remark 4.1 (`\label{L26}`–`\label{L29}`)
from *Permutation polynomials from the trace functions* (`arXiv:2608.10776`, Sections 2 and 4):

1. **Theorem 3.6 (`\label{T36}`)**: for any finite field extension $L / K$ in characteristic $2$
   with $q = |K| = 2^m$, $c_1, c_2 \in K$, and $\gamma \in L$,
   $f(X) = X + \gamma \mathrm{Tr}_{L/K}(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X))$
   is a permutation polynomial over $L$ if and only if either $\mathrm{Tr}_{L/K}(\gamma) = 0$,
   or $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ and $m$ is odd.
2. **Remark 4.1 (Lemmas 2.6–2.9, `\label{L26}`–`\label{L29}`)**: specializations of Theorem 3.6
   to quadratic extensions $[L : K] = 2$ for $(c_1, c_2) \in \{(0, 0), (1, 1), (1, 0), (0, 1)\}$.

## Main declarations

* `Papers.«arxiv-2608.10776».theorem3_6`: full characterization for arbitrary $n = [L : K]$
  (`\label{T36}`).
* `Papers.«arxiv-2608.10776».lemma2_6`: specialization at $n = 2$, $(c_1, c_2) = (0, 0)$
  (`\label{L26}`).
* `Papers.«arxiv-2608.10776».lemma2_7`: specialization at $n = 2$, $(c_1, c_2) = (1, 1)$
  (`\label{L27}`).
* `Papers.«arxiv-2608.10776».lemma2_8`: specialization at $n = 2$, $(c_1, c_2) = (1, 0)$
  (`\label{L28}`).
* `Papers.«arxiv-2608.10776».lemma2_9`: specialization at $n = 2$, $(c_1, c_2) = (0, 1)$
  (`\label{L29}`).

## Source correspondence

* `PPs_Trace.tex`, Section 2 (lines 217–240) and Section 4 (lines
  558–613; Theorem 4.3 and Remark 4.4).
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section TraceCubicHelpers

private lemma eq_of_add_eq_two_mul {R : Type*} [Ring R] [CharP R 2] {a b : R} (c : R)
    (h : a + b = 2 * c) : a = b :=
  CharTwo.add_eq_zero.mp (by rw [h, CharTwo.two_eq_zero, zero_mul])

private lemma trace_pow_two_eq
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (y : L) :
    Algebra.trace K L (y ^ 2) = (Algebra.trace K L y) ^ 2 := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L (y ^ 2), map_pow,
    FiniteField.algebraMap_trace_eq_sum_pow K L y]
  have hterm : ∀ i : ℕ, (y ^ 2) ^ (Nat.card K ^ i) = (y ^ (Nat.card K ^ i)) ^ 2 := fun i ↦ by
    rw [← pow_mul, mul_comm 2, pow_mul]
  simp_rw [hterm]
  induction (Finset.range (Module.finrank K L)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two, ih]
    exact eq_of_add_eq_two_mul
      ((y ^ (Nat.card K ^ a)) ^ 2 +
        (y ^ (Nat.card K ^ a)) * ∑ x ∈ s, y ^ (Nat.card K ^ x) +
        (∑ x ∈ s, y ^ (Nat.card K ^ x)) ^ 2) (by ring)

private lemma trace_algebraMap_mul_left
    (K L : Type*) [Field K] [Field L] [Algebra K L] (c : K) (y : L) :
    Algebra.trace K L (algebraMap K L c * y) = c * Algebra.trace K L y := by
  have hsmul : algebraMap K L c * y = c • y := (Algebra.smul_def c y).symm
  rw [hsmul, map_smul, smul_eq_mul]

private lemma trace_algebraMap_mul_right
    (K L : Type*) [Field K] [Field L] [Algebra K L] (y : L) (c : K) :
    Algebra.trace K L (y * algebraMap K L c) = Algebra.trace K L y * c := by
  rw [mul_comm, trace_algebraMap_mul_left, mul_comm]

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

private lemma algebraMap_trace_eq_add_pow_of_finrank_two
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (hdeg : Module.finrank K L = 2) (y : L) :
    algebraMap K L (Algebra.trace K L y) = y + y ^ Nat.card K := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L y, hdeg, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, pow_one]

end TraceCubicHelpers

section Theorem36AndRemark41

/-- **Theorem 3.6 (`\label{T36}`)**: let $L / K$ be a finite field extension in characteristic $2$
with $q = |K| = 2^m$, $c_1, c_2 \in K$, and $\gamma \in L$. Then
$$f(X) = X + \gamma
  \mathrm{Tr}_{L/K}\!\left(c_1 X + c_2 X^2 + X^2 \mathrm{Tr}_{L/K}(X)\right) \in L[X]$$
is a permutation polynomial over $L$ if and only if either
1. $\mathrm{Tr}_{L/K}(\gamma) = 0$, or
2. $\mathrm{Tr}_{L/K}(\gamma)(c_1 + c_2^2) = 1$ and $m$ is odd. -/
theorem theorem3_6
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    {m : ℕ} (hq : Nat.card K = 2 ^ m) (c₁ c₂ : K) (γ : L) :
    (X + C γ * relTracePoly K L
      (C (algebraMap K L c₁) * X + C (algebraMap K L c₂) * X ^ 2 +
        X ^ 2 * relTracePoly K L X)).IsPermutation ↔
      Algebra.trace K L γ = 0 ∨
        (Algebra.trace K L γ * (c₁ + c₂ ^ 2) = 1 ∧ Odd m) := by
  let _ := Fintype.ofFinite K
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  let H : L[X] :=
    C (algebraMap K L c₁) * X + C (algebraMap K L c₂) * X ^ 2 + X ^ 2 * relTracePoly K L X
  let f : L[X] := X + C γ * relTracePoly K L H
  have hH_eval : ∀ x : L,
      Algebra.trace K L (H.eval x) =
        c₁ * Algebra.trace K L x + c₂ * (Algebra.trace K L x) ^ 2 + (Algebra.trace K L x) ^ 3 := by
    intro x
    have hev : H.eval x =
        algebraMap K L c₁ * x + algebraMap K L c₂ * x ^ 2 +
          x ^ 2 * algebraMap K L (Algebra.trace K L x) := by
      simp [H, eval_relTracePoly]
    rw [hev, map_add, map_add, trace_algebraMap_mul_left K L c₁,
      trace_algebraMap_mul_left K L c₂, trace_algebraMap_mul_right K L (x ^ 2),
      trace_pow_two_eq K L x]
    ring
  set Tγ : K := Algebra.trace K L γ
  have hshift_eq : ∀ (a : L) (u : K),
      Algebra.trace K L (H.eval (a + γ * algebraMap K L u)) =
        Tγ ^ 3 * u ^ 3 + (c₂ + Algebra.trace K L a) * Tγ ^ 2 * u ^ 2 +
          (c₁ * Tγ + Tγ * (Algebra.trace K L a) ^ 2) * u +
          (c₁ * Algebra.trace K L a + c₂ * (Algebra.trace K L a) ^ 2 +
            (Algebra.trace K L a) ^ 3) := by
    intro a u
    rw [hH_eval]
    have htr_x : Algebra.trace K L (a + γ * algebraMap K L u) =
        Algebra.trace K L a + Tγ * u := by
      rw [map_add, trace_algebraMap_mul_right K L γ u]
    rw [htr_x]
    set Ta : K := Algebra.trace K L a
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    calc c₁ * (Ta + Tγ * u) + c₂ * (Ta + Tγ * u) ^ 2 + (Ta + Tγ * u) ^ 3
        = Tγ ^ 3 * u ^ 3 + (c₂ + Ta) * Tγ ^ 2 * u ^ 2 +
            (c₁ * Tγ + Tγ * Ta ^ 2) * u +
            (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3) +
            2 * (c₂ * Ta * Tγ * u + Ta ^ 2 * Tγ * u + Ta * Tγ ^ 2 * u ^ 2) := by ring
      _ = Tγ ^ 3 * u ^ 3 + (c₂ + Ta) * Tγ ^ 2 * u ^ 2 +
            (c₁ * Tγ + Tγ * Ta ^ 2) * u +
            (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3) := by
          rw [h2, zero_mul, add_zero]
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hT0 : Tγ = 0 := by simp [Tγ]
    simp [hT0, Polynomial.isPermutation_X]
  by_cases hTγ : Tγ = 0
  · refine ⟨fun _ ↦ Or.inl hTγ, fun _ ↦ ?_⟩
    have hinv : ∀ x : L, f.eval (f.eval x) = x := by
      intro x
      set u : K := Algebra.trace K L (H.eval x)
      have hev1 : f.eval x = x + γ * algebraMap K L u := by
        simp [f, eval_relTracePoly, u]
      have htr2 : Algebra.trace K L (H.eval (x + γ * algebraMap K L u)) = u := by
        rw [hshift_eq x u, hTγ]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, zero_add]
        exact (hH_eval x).symm
      have hev2 : f.eval (f.eval x) = f.eval x + γ * algebraMap K L u := by
        have h : f.eval (f.eval x) =
            f.eval x + γ * algebraMap K L (Algebra.trace K L (H.eval (f.eval x))) := by
          simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly]
        rw [h, hev1, htr2]
      rw [hev2, hev1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [Polynomial.isPermutation_iff]
    exact Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ f.eval x, hinv, hinv⟩
  · -- Case Tγ ≠ 0
    have hchange : ∀ (a : L) (y : K),
        let u := (y + c₂ + Algebra.trace K L a) / Tγ
        (Algebra.trace K L (H.eval (a + γ * algebraMap K L u)) = u ↔
          y ^ 3 + (c₁ + c₂ ^ 2 + Tγ⁻¹) * y +
            (c₁ * c₂ + (c₂ + Algebra.trace K L a) / Tγ) = 0) := by
      intro a y
      dsimp only
      set Ta : K := Algebra.trace K L a
      set u : K := (y + c₂ + Ta) / Tγ
      rw [hshift_eq a u, ← CharTwo.add_eq_zero]
      have hprod :
          (Tγ ^ 3 * u ^ 3 + (c₂ + Ta) * Tγ ^ 2 * u ^ 2 + (c₁ * Tγ + Tγ * Ta ^ 2) * u +
              (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3)) + u =
            y ^ 3 + (c₁ + c₂ ^ 2 + Tγ⁻¹) * y + (c₁ * c₂ + (c₂ + Ta) / Tγ) := by
        apply mul_left_cancel₀ hTγ
        have hTu : Tγ * u = y + c₂ + Ta := mul_div_cancel₀ _ hTγ
        have h1 :
            Tγ * ((Tγ ^ 3 * u ^ 3 + (c₂ + Ta) * Tγ ^ 2 * u ^ 2 +
              (c₁ * Tγ + Tγ * Ta ^ 2) * u + (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3)) + u) =
              Tγ * (y + c₂ + Ta) ^ 3 + Tγ * (c₂ + Ta) * (y + c₂ + Ta) ^ 2 +
                Tγ * (c₁ + Ta ^ 2) * (y + c₂ + Ta) +
                Tγ * (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3) + (y + c₂ + Ta) := by
          calc Tγ * ((Tγ ^ 3 * u ^ 3 + (c₂ + Ta) * Tγ ^ 2 * u ^ 2 +
                (c₁ * Tγ + Tγ * Ta ^ 2) * u + (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3)) + u)
              = Tγ * (Tγ * u) ^ 3 + Tγ * (c₂ + Ta) * (Tγ * u) ^ 2 +
                  Tγ * (c₁ + Ta ^ 2) * (Tγ * u) +
                  Tγ * (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3) + (Tγ * u) := by ring
            _ = Tγ * (y + c₂ + Ta) ^ 3 + Tγ * (c₂ + Ta) * (y + c₂ + Ta) ^ 2 +
                  Tγ * (c₁ + Ta ^ 2) * (y + c₂ + Ta) +
                  Tγ * (c₁ * Ta + c₂ * Ta ^ 2 + Ta ^ 3) + (y + c₂ + Ta) := by rw [hTu]
        have h2 :
            Tγ * (y ^ 3 + (c₁ + c₂ ^ 2 + Tγ⁻¹) * y + (c₁ * c₂ + (c₂ + Ta) / Tγ)) =
              Tγ * y ^ 3 + Tγ * (c₁ + c₂ ^ 2) * y + y + Tγ * (c₁ * c₂) + (c₂ + Ta) := by
          calc Tγ * (y ^ 3 + (c₁ + c₂ ^ 2 + Tγ⁻¹) * y + (c₁ * c₂ + (c₂ + Ta) / Tγ))
              = Tγ * y ^ 3 + Tγ * (c₁ + c₂ ^ 2) * y + (Tγ * Tγ⁻¹) * y +
                  Tγ * (c₁ * c₂) + (Tγ * ((c₂ + Ta) / Tγ)) := by ring
            _ = Tγ * y ^ 3 + Tγ * (c₁ + c₂ ^ 2) * y + y + Tγ * (c₁ * c₂) + (c₂ + Ta) := by
                rw [mul_inv_cancel₀ hTγ, one_mul, mul_div_cancel₀ _ hTγ]
        rw [h1, h2]
        refine eq_of_add_eq_two_mul
          (Tγ * y ^ 3 + 2 * Tγ * y ^ 2 * c₂ + 2 * Tγ * y ^ 2 * Ta +
            3 * Tγ * y * c₂ ^ 2 + 3 * Tγ * y * Ta ^ 2 + 5 * Tγ * y * c₂ * Ta +
            Tγ * y * c₁ + Tγ * c₂ ^ 3 + 3 * Tγ * c₂ ^ 2 * Ta +
            4 * Tγ * c₂ * Ta ^ 2 + 2 * Tγ * Ta ^ 3 + Tγ * c₁ * c₂ + Tγ * c₁ * Ta +
            y + c₂ + Ta) ?_
        ring
      rw [hprod]
    by_cases hcond : Tγ * (c₁ + c₂ ^ 2) = 1
    · have hα0 : c₁ + c₂ ^ 2 + Tγ⁻¹ = 0 := by
        rw [CharTwo.add_eq_zero]
        exact eq_inv_of_mul_eq_one_right hcond
      by_cases hm : Odd m
      · refine ⟨fun _ ↦ Or.inr ⟨hcond, hm⟩, fun _ ↦ ?_⟩
        rw [Polynomial.isPermutation_iff_injective]
        intro x₁ x₂ hfeq
        set a : L := f.eval x₁
        have hx₁_a : f.eval x₁ = a := rfl
        have hx₂_a : f.eval x₂ = a := hfeq.symm
        set u₁ : K := Algebra.trace K L (H.eval x₁)
        set u₂ : K := Algebra.trace K L (H.eval x₂)
        have hx₁_rep : x₁ = a + γ * algebraMap K L u₁ := by
          have hev : f.eval x₁ = x₁ + γ * algebraMap K L u₁ := by
            simp [f, eval_relTracePoly, u₁]
          rw [hev] at hx₁_a
          calc x₁ = (x₁ + γ * algebraMap K L u₁) + γ * algebraMap K L u₁ := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = a + γ * algebraMap K L u₁ := by rw [hx₁_a]
        have hx₂_rep : x₂ = a + γ * algebraMap K L u₂ := by
          have hev : f.eval x₂ = x₂ + γ * algebraMap K L u₂ := by
            simp [f, eval_relTracePoly, u₂]
          rw [hev] at hx₂_a
          calc x₂ = (x₂ + γ * algebraMap K L u₂) + γ * algebraMap K L u₂ := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = a + γ * algebraMap K L u₂ := by rw [hx₂_a]
        set Ta : K := Algebra.trace K L a
        set y₁ : K := Tγ * u₁ + c₂ + Ta
        set y₂ : K := Tγ * u₂ + c₂ + Ta
        have hu₁_y₁ : (y₁ + c₂ + Ta) / Tγ = u₁ := by
          have hnum : y₁ + c₂ + Ta = Tγ * u₁ := by
            dsimp only [y₁]
            exact eq_of_add_eq_two_mul (Tγ * u₁ + c₂ + Ta) (by ring)
          rw [hnum, mul_div_cancel_left₀ _ hTγ]
        have hu₂_y₂ : (y₂ + c₂ + Ta) / Tγ = u₂ := by
          have hnum : y₂ + c₂ + Ta = Tγ * u₂ := by
            dsimp only [y₂]
            exact eq_of_add_eq_two_mul (Tγ * u₂ + c₂ + Ta) (by ring)
          rw [hnum, mul_div_cancel_left₀ _ hTγ]
        have hy₁_eq : y₁ ^ 3 + (c₁ * c₂ + (c₂ + Ta) / Tγ) = 0 := by
          have h := (hchange a y₁).mp (by
            change Algebra.trace K L (H.eval (a + γ * algebraMap K L ((y₁ + c₂ + Ta) / Tγ))) =
              (y₁ + c₂ + Ta) / Tγ
            rw [hu₁_y₁, ← hx₁_rep])
          rwa [hα0, zero_mul, add_zero] at h
        have hy₂_eq : y₂ ^ 3 + (c₁ * c₂ + (c₂ + Ta) / Tγ) = 0 := by
          have h := (hchange a y₂).mp (by
            change Algebra.trace K L (H.eval (a + γ * algebraMap K L ((y₂ + c₂ + Ta) / Tγ))) =
              (y₂ + c₂ + Ta) / Tγ
            rw [hu₂_y₂, ← hx₂_rep])
          rwa [hα0, zero_mul, add_zero] at h
        have hy_cub : y₁ ^ 3 = y₂ ^ 3 :=
          (CharTwo.add_eq_zero.mp hy₁_eq).trans (CharTwo.add_eq_zero.mp hy₂_eq).symm
        have hcoprime : Nat.Coprime 3 (Nat.card K - 1) := by
          rw [hq]
          rcases hm with ⟨k, rfl⟩
          clear hq
          have hmod : (2 ^ (2 * k + 1) - 1) % 3 = 1 := by
            induction k with
            | zero => decide
            | succ k ih =>
              have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
              have hge : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
              have hsplit :
                  2 ^ (2 * (k + 1) + 1) - 1 = 3 * 2 ^ (2 * k + 1) + (2 ^ (2 * k + 1) - 1) := by
                omega
              rw [hsplit, Nat.mul_add_mod, ih (Or.inr ⟨hcond, odd_two_mul_add_one k⟩)]
          have hnot3 : ¬ (3 ∣ 2 ^ (2 * k + 1) - 1) := fun hd ↦ by omega
          exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hnot3
        have hcube_inj : Function.Injective (fun y : K ↦ y ^ 3) := by
          have hp : (X ^ 3 : K[X]).IsPermutation :=
            (FiniteField.isPermutation_X_pow_iff (by decide : 0 < 3)).mpr hcoprime
          simpa using (Polynomial.isPermutation_iff_injective).mp hp
        have hy_eq : y₁ = y₂ := hcube_inj hy_cub
        have hu_eq : u₁ = u₂ := by
          rw [← hu₁_y₁, ← hu₂_y₂, hy_eq]
        rw [hx₁_rep, hx₂_rep, hu_eq]
      · refine ⟨fun hf ↦ ?_, fun h ↦ by
          rcases h with h0 | ⟨_, hodd⟩
          · exact absurd h0 hTγ
          · exact absurd hodd hm⟩
        exfalso
        have hinj : Function.Injective (fun x : L ↦ f.eval x) :=
          (Polynomial.isPermutation_iff_injective).mp hf
        have hm_pos : 0 < m := by
          obtain ⟨m', hm'_pos, hq'⟩ := natCard_eq_two_pow_finrank K
          rw [hq] at hq'
          have := Nat.pow_right_injective (by omega) hq'
          omega
        have hm_ge2 : 2 ≤ m := by
          have : m ≠ 1 := fun h1 ↦ hm (h1 ▸ odd_one)
          omega
        have hdvd3 : 3 ∣ Nat.card K - 1 := by
          rw [hq]
          have hm_even : Even m := Nat.not_odd_iff_even.mp hm
          rcases hm_even with ⟨k, hk⟩
          have hk_ne : k ≠ 0 := by omega
          rw [hk]
          clear hm_ge2 hk
          induction k with
          | zero => exact absurd rfl hk_ne
          | succ k ih =>
            rcases eq_or_ne k 0 with rfl | hk0
            · decide
            · obtain ⟨d, hd⟩ := ih hk0
              have hge : 1 ≤ 2 ^ (k + k) := Nat.one_le_two_pow
              have hpow : 2 ^ (k + 1 + (k + 1)) = 4 * 2 ^ (k + k) := by ring
              refine ⟨4 * d + 1, ?_⟩
              rw [hpow]
              omega
        have hnot_perm3 : ¬ (X ^ 3 : K[X]).IsPermutation := by
          rw [FiniteField.isPermutation_X_pow_iff (by decide : 0 < 3)]
          intro hcop
          exact Nat.Prime.not_dvd_one (by decide : Nat.Prime 3)
            ((Nat.dvd_gcd_iff.mpr ⟨dvd_rfl, hdvd3⟩).trans (by rw [hcop]))
        have hnot_inj3 : ¬ Function.Injective (fun y : K ↦ y ^ 3) := by
          intro hinj3
          apply hnot_perm3
          rw [Polynomial.isPermutation_iff_injective]
          simpa using hinj3
        obtain ⟨y₁, y₂, hcub_eq, hy_ne⟩ := Function.not_injective_iff.mp hnot_inj3
        have hy₂_ne0 : y₂ ≠ 0 := by
          rintro rfl
          rw [zero_pow (by positivity)] at hcub_eq
          exact hy_ne (eq_zero_of_pow_eq_zero hcub_eq)
        set w : K := y₁ / y₂
        have hw1 : w ≠ 1 := fun h ↦ hy_ne ((div_eq_one_iff_eq hy₂_ne0).mp h)
        have hwcub : w ^ 3 = 1 := by
          dsimp only [w]
          rw [div_pow, hcub_eq, div_self (pow_ne_zero 3 hy₂_ne0)]
        obtain ⟨a, ha⟩ := trace_surjective_fin K L (c₂ + Tγ * (c₁ * c₂ + 1))
        have hconst : c₁ * c₂ + (c₂ + Algebra.trace K L a) / Tγ = 1 := by
          rw [ha]
          field_simp [hTγ]
          exact eq_of_add_eq_two_mul (c₁ * c₂ * Tγ + c₂ + Tγ) (by ring)
        set u₁ : K := (1 + c₂ + Algebra.trace K L a) / Tγ
        set u₂ : K := (w + c₂ + Algebra.trace K L a) / Tγ
        have hroot1 : Algebra.trace K L (H.eval (a + γ * algebraMap K L u₁)) = u₁ := by
          have hc1 := hchange a 1
          dsimp only at hc1
          rw [hc1, hα0, zero_mul, add_zero, hconst, one_pow, CharTwo.add_self_eq_zero]
        have hrootw : Algebra.trace K L (H.eval (a + γ * algebraMap K L u₂)) = u₂ := by
          have hcw := hchange a w
          dsimp only at hcw
          rw [hcw, hα0, zero_mul, add_zero, hconst, hwcub, CharTwo.add_self_eq_zero]
        have hu_ne : u₁ ≠ u₂ := by
          intro heq
          have h1 := congrArg (· * Tγ) heq
          dsimp only [u₁, u₂] at h1
          rw [div_mul_cancel₀ _ hTγ, div_mul_cancel₀ _ hTγ] at h1
          exact hw1 (add_right_cancel (add_right_cancel h1)).symm
        have hfeq : f.eval (a + γ * algebraMap K L u₁) = f.eval (a + γ * algebraMap K L u₂) := by
          have h1 : f.eval (a + γ * algebraMap K L u₁) = a := by
            have hev : f.eval (a + γ * algebraMap K L u₁) =
                (a + γ * algebraMap K L u₁) + γ * algebraMap K L u₁ := by
              simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly]
              rw [hroot1]
            rw [hev, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          have h2 : f.eval (a + γ * algebraMap K L u₂) = a := by
            have hev : f.eval (a + γ * algebraMap K L u₂) =
                (a + γ * algebraMap K L u₂) + γ * algebraMap K L u₂ := by
              simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly]
              rw [hrootw]
            rw [hev, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rw [h1, h2]
        have hx_eq := hinj hfeq
        have hc_eq := mul_left_cancel₀ hγ0 (add_left_cancel hx_eq)
        exact hu_ne (FaithfulSMul.algebraMap_injective K L hc_eq)
    · -- Case Tγ * (c₁ + c₂^2) ≠ 1
      refine ⟨fun hf ↦ ?_, fun h ↦ by
        rcases h with h0 | ⟨hc, _⟩
        · exact absurd h0 hTγ
        · exact absurd hc hcond⟩
      exfalso
      have hinj : Function.Injective (fun x : L ↦ f.eval x) :=
        (Polynomial.isPermutation_iff_injective).mp hf
      set α : K := c₁ + c₂ ^ 2 + Tγ⁻¹
      have hα_ne : α ≠ 0 := by
        intro h0
        apply hcond
        have heq : c₁ + c₂ ^ 2 = Tγ⁻¹ := CharTwo.add_eq_zero.mp h0
        rw [heq, mul_inv_cancel₀ hTγ]
      obtain ⟨a, ha⟩ := trace_surjective_fin K L (c₂ * (c₁ * Tγ + 1))
      have hconst0 : c₁ * c₂ + (c₂ + Algebra.trace K L a) / Tγ = 0 := by
        rw [ha]
        field_simp [hTγ]
        exact eq_of_add_eq_two_mul (c₁ * c₂ * Tγ + c₂) (by ring)
      obtain ⟨m', hm'_pos, hq'⟩ := natCard_eq_two_pow_finrank K
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'_pos.ne'
      set r : K := α ^ (2 ^ k)
      have hr_ne : r ≠ 0 := pow_ne_zero _ hα_ne
      have hr2 : r ^ 2 = α := by
        dsimp only [r]
        rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ', ← hq']
        simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card α
      set u₁ : K := (0 + c₂ + Algebra.trace K L a) / Tγ
      set u₂ : K := (r + c₂ + Algebra.trace K L a) / Tγ
      have hroot0 : Algebra.trace K L (H.eval (a + γ * algebraMap K L u₁)) = u₁ := by
        have hc0 := hchange a 0
        dsimp only at hc0
        rw [hc0, hconst0]
        ring
      have hrootr : Algebra.trace K L (H.eval (a + γ * algebraMap K L u₂)) = u₂ := by
        have hcr := hchange a r
        dsimp only at hcr
        rw [hcr, hconst0, add_zero]
        calc r ^ 3 + α * r = r * (r ^ 2 + α) := by ring
          _ = r * (α + α) := by rw [hr2]
          _ = 0 := by rw [CharTwo.add_self_eq_zero, mul_zero]
      have hu_ne : u₁ ≠ u₂ := by
        intro heq
        have h1 := congrArg (· * Tγ) heq
        dsimp only [u₁, u₂] at h1
        rw [div_mul_cancel₀ _ hTγ, div_mul_cancel₀ _ hTγ] at h1
        exact hr_ne (add_right_cancel (add_right_cancel h1)).symm
      have hfeq : f.eval (a + γ * algebraMap K L u₁) = f.eval (a + γ * algebraMap K L u₂) := by
        have h1 : f.eval (a + γ * algebraMap K L u₁) = a := by
          have hev : f.eval (a + γ * algebraMap K L u₁) =
              (a + γ * algebraMap K L u₁) + γ * algebraMap K L u₁ := by
            simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly]
            rw [hroot0]
          rw [hev, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        have h2 : f.eval (a + γ * algebraMap K L u₂) = a := by
          have hev : f.eval (a + γ * algebraMap K L u₂) =
              (a + γ * algebraMap K L u₂) + γ * algebraMap K L u₂ := by
            simp only [f, eval_add, eval_X, eval_mul, eval_C, eval_relTracePoly]
            rw [hrootr]
          rw [hev, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [h1, h2]
      have hx_eq := hinj hfeq
      have hc_eq := mul_left_cancel₀ hγ0 (add_left_cancel hx_eq)
      exact hu_ne (FaithfulSMul.algebraMap_injective K L hc_eq)

private lemma trace_eq_zero_iff_mem_range_of_finrank_two
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) (γ : L) :
    Algebra.trace K L γ = 0 ↔ γ ∈ Set.range (algebraMap K L) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  refine ⟨fun hT ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ trace_algebraMap_of_even K L ⟨1, by omega⟩ c⟩
  rw [mem_range_algebraMap_iff_pow_natCard_eq K L]
  have h0 : algebraMap K L (Algebra.trace K L γ) = 0 := by rw [hT, map_zero]
  rw [algebraMap_trace_eq_add_pow_of_finrank_two K L hdeg] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

private lemma trace_add_sq_eq_zero_iff_of_char_two
    (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (γ : L) :
    Algebra.trace K L (γ + γ ^ 2) = 0 ↔
      Algebra.trace K L γ = 0 ∨ Algebra.trace K L γ = 1 := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  rw [map_add, trace_pow_two_eq K L γ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hfac : Algebra.trace K L γ * (Algebra.trace K L γ + 1) = 0 := by
      calc Algebra.trace K L γ * (Algebra.trace K L γ + 1)
          = Algebra.trace K L γ + (Algebra.trace K L γ) ^ 2 := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (CharTwo.add_eq_zero.mp h1)
  · rcases h with h0 | h1
    · simp [h0]
    · simp [h1, CharTwo.add_self_eq_zero]

/-- **Lemma 2.6 (`\label{L26}`, Remark 4.1, Jiang–Yuan–Li–Qu, Theorem 3.1)**: for a quadratic
extension $L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$,
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^3 + X^{q+2})$ permutes $L$ if and only if
$\gamma \in K$. -/
theorem lemma2_6
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hq : Nat.card K = 2 ^ m) (γ : L) :
    (X + C γ * relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hpoly :
      relTracePoly K L
        (C (algebraMap K L (0 : K)) * X + C (algebraMap K L (0 : K)) * X ^ 2 +
          X ^ 2 * relTracePoly K L X) =
        relTracePoly K L (X ^ 3 + X ^ (Nat.card K + 2)) := by
    simp only [map_zero, zero_mul, zero_add]
    rw [relTracePoly_def K L X, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, pow_one, mul_add]
    congr 1
    rw [← pow_add]
    ring
  rw [← hpoly, theorem3_6 K L hq 0 0 γ]
  simp only [zero_pow (by positivity : 2 ≠ 0), add_zero, mul_zero, zero_ne_one, false_and, or_false]
  exact trace_eq_zero_iff_mem_range_of_finrank_two K L hdeg γ

/-- **Lemma 2.7 (`\label{L27}`, Remark 4.1, Jiang–Yuan–Li–Qu, Theorem 3.3)**: for a quadratic
extension $L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$,
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^2 + X^3 + X^{q+2})$ permutes $L$ if and only if
$\gamma \in K$. -/
theorem lemma2_7
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hq : Nat.card K = 2 ^ m) (γ : L) :
    (X + C γ * relTracePoly K L (X + X ^ 2 + X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      γ ∈ Set.range (algebraMap K L) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hpoly :
      relTracePoly K L
        (C (algebraMap K L (1 : K)) * X + C (algebraMap K L (1 : K)) * X ^ 2 +
          X ^ 2 * relTracePoly K L X) =
        relTracePoly K L (X + X ^ 2 + X ^ 3 + X ^ (Nat.card K + 2)) := by
    simp only [map_one, one_mul]
    rw [relTracePoly_def K L X, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, pow_one, mul_add]
    congr 1
    rw [← pow_add]
    ring
  rw [← hpoly, theorem3_6 K L hq 1 1 γ]
  have h12 : (1 : K) + 1 ^ 2 = 0 := by
    rw [one_pow, CharTwo.add_self_eq_zero]
  simp only [h12, mul_zero, zero_ne_one, false_and, or_false]
  exact trace_eq_zero_iff_mem_range_of_finrank_two K L hdeg γ

/-- **Lemma 2.8 (`\label{L28}`, Remark 4.1, Jiang–Yuan–Li–Qu, Theorem 3.5)**: for a quadratic
extension $L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$,
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X + X^3 + X^{q+2})$ permutes $L$ if and only if
$\gamma \in K$ when $m$ is even, and $\mathrm{Tr}_{L/K}(\gamma + \gamma^2) = 0$ when $m$
is odd. -/
theorem lemma2_8
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hq : Nat.card K = 2 ^ m) (γ : L) :
    (X + C γ * relTracePoly K L (X + X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      (Even m → γ ∈ Set.range (algebraMap K L)) ∧
        (Odd m → Algebra.trace K L (γ + γ ^ 2) = 0) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hpoly :
      relTracePoly K L
        (C (algebraMap K L (1 : K)) * X + C (algebraMap K L (0 : K)) * X ^ 2 +
          X ^ 2 * relTracePoly K L X) =
        relTracePoly K L (X + X ^ 3 + X ^ (Nat.card K + 2)) := by
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero]
    rw [relTracePoly_def K L X, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, pow_one, mul_add]
    congr 1
    rw [← pow_add]
    ring
  rw [← hpoly, theorem3_6 K L hq 1 0 γ]
  simp only [zero_pow (by positivity : 2 ≠ 0), add_zero, mul_one]
  have htr_iff := trace_add_sq_eq_zero_iff_of_char_two K L γ
  have hmem_iff := trace_eq_zero_iff_mem_range_of_finrank_two K L hdeg γ
  by_cases hm : Odd m
  · have hnot_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp [hm, hnot_even, htr_iff.symm]
  · have heven : Even m := Nat.not_odd_iff_even.mp hm
    simp [hm, heven, hmem_iff.symm]

/-- **Lemma 2.9 (`\label{L29}`, Remark 4.1, Jiang–Yuan–Li–Qu, Theorem 3.6)**: for a quadratic
extension $L / K$ in characteristic $2$ with $q = |K| = 2^m$ and $\gamma \in L$,
$f(X) = X + \gamma \mathrm{Tr}_{L/K}(X^2 + X^3 + X^{q+2})$ permutes $L$ if and only if
$\gamma \in K$ when $m$ is even, and $\mathrm{Tr}_{L/K}(\gamma + \gamma^2) = 0$ when $m$
is odd. -/
theorem lemma2_9
    (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hdeg : Module.finrank K L = 2) {m : ℕ} (hq : Nat.card K = 2 ^ m) (γ : L) :
    (X + C γ * relTracePoly K L (X ^ 2 + X ^ 3 + X ^ (Nat.card K + 2))).IsPermutation ↔
      (Even m → γ ∈ Set.range (algebraMap K L)) ∧
        (Odd m → Algebra.trace K L (γ + γ ^ 2) = 0) := by
  have : CharP K 2 := (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance
  have hpoly :
      relTracePoly K L
        (C (algebraMap K L (0 : K)) * X + C (algebraMap K L (1 : K)) * X ^ 2 +
          X ^ 2 * relTracePoly K L X) =
        relTracePoly K L (X ^ 2 + X ^ 3 + X ^ (Nat.card K + 2)) := by
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    rw [relTracePoly_def K L X, hdeg, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one, pow_one, mul_add]
    congr 1
    rw [← pow_add]
    ring
  rw [← hpoly, theorem3_6 K L hq 0 1 γ]
  simp only [zero_add, one_pow, mul_one]
  have htr_iff := trace_add_sq_eq_zero_iff_of_char_two K L γ
  have hmem_iff := trace_eq_zero_iff_mem_range_of_finrank_two K L hdeg γ
  by_cases hm : Odd m
  · have hnot_even : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp [hm, hnot_even, htr_iff.symm]
  · have heven : Even m := Nat.not_odd_iff_even.mp hm
    simp [hm, heven, hmem_iff.symm]

end Theorem36AndRemark41

end Papers.arxiv_2608_10776
