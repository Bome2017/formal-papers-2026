module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.TransferAndParseval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Explicit Bézout Identities and Uniform CRT Remainder-Matrix Bounds

This module proves the algebraic Chinese Remainder Theorem (CRT) idempotent construction and
uniform remainder-matrix Frobenius norm bounds for separated monic complex polynomial factorizations
used in Appendix G of Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `monic_prod_X_sub_C_multiset`, `natDegree_prod_X_sub_C_multiset`: monicity and degree of a
  product of linear factors over a multiset of complex roots.
- `exists_crt_idempotents_and_rem_bound`: given a finite multiset partition `S : ι → Multiset ℂ`
  of total degree `2 ≤ d ≤ n` with all roots in `‖μ‖ ≤ M` and distinct-group roots separated by
  `2 * θ > 0`, constructs CRT idempotents `ψ_j` with `∑_j ψ_j = 1`, `p ∣ ψ_j * P_j`, and a uniform
  Frobenius norm bound on each remainder coefficient matrix `R_j` depending only on `n, M, θ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`), Appendix G
(`\label{app:boundary}`, CRT idempotents and uniform remainder-matrix coefficient bounds).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators

/-! ### 1. Polynomial `ℓ₁`-Norm, Remainder Bounds, and Explicit Separated Bézout Identities -/

section PolyL1AndBezout

private def polyL1Norm (f : Polynomial ℂ) : ℝ :=
  f.sum fun _ a ↦ ‖a‖

private lemma polyL1Norm_eq_sum_support (f : Polynomial ℂ) :
    polyL1Norm f = ∑ i ∈ f.support, ‖f.coeff i‖ :=
  Polynomial.sum_def f fun _ a ↦ ‖a‖

private lemma polyL1Norm_nonneg (f : Polynomial ℂ) : 0 ≤ polyL1Norm f := by
  rw [polyL1Norm_eq_sum_support]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by
  simp [polyL1Norm_eq_sum_support]

private lemma polyL1Norm_eq_sum_range {f : Polynomial ℂ} {N : ℕ}
    (hN : ∀ i, N ≤ i → f.coeff i = 0) :
    polyL1Norm f = ∑ i ∈ Finset.range N, ‖f.coeff i‖ := by
  rw [polyL1Norm_eq_sum_support]
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
  · rw [Finset.mem_range]
    by_contra hge
    exact Polynomial.mem_support_iff.mp hi (hN i (not_lt.mp hge))
  · simp [Polynomial.notMem_support_iff.mp hi]

private lemma polyL1Norm_one : polyL1Norm 1 = 1 := by
  rw [polyL1Norm_eq_sum_range (N := 1) fun i hi ↦ by
    rw [Polynomial.coeff_one]; split_ifs with h
    · omega
    · rfl]
  simp

private lemma polyL1Norm_eq_sum_range_natDegree (f : Polynomial ℂ) :
    polyL1Norm f = ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖ :=
  polyL1Norm_eq_sum_range fun _ hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)

private lemma coeff_norm_le_polyL1Norm (f : Polynomial ℂ) (k : ℕ) :
    ‖f.coeff k‖ ≤ polyL1Norm f := by
  by_cases hk : k ∈ f.support
  · rw [polyL1Norm_eq_sum_support]
    exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk
  · rw [Polynomial.notMem_support_iff.mp hk, norm_zero]
    exact polyL1Norm_nonneg f

private lemma polyL1Norm_add_le (f g : Polynomial ℂ) :
    polyL1Norm (f + g) ≤ polyL1Norm f + polyL1Norm g := by
  let N := max f.natDegree g.natDegree + 1
  have hf : ∀ i, N ≤ i → f.coeff i = 0 := fun _ hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hg : ∀ i, N ≤ i → g.coeff i = 0 := fun _ hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hfg : ∀ i, N ≤ i → (f + g).coeff i = 0 := fun i hi ↦ by
    rw [Polynomial.coeff_add, hf i hi, hg i hi, add_zero]
  rw [polyL1Norm_eq_sum_range hfg, polyL1Norm_eq_sum_range hf, polyL1Norm_eq_sum_range hg,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [Polynomial.coeff_add]
    exact norm_add_le _ _

private lemma polyL1Norm_neg (f : Polynomial ℂ) : polyL1Norm (-f) = polyL1Norm f := by
  rw [polyL1Norm_eq_sum_support, polyL1Norm_eq_sum_support, Polynomial.support_neg]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_neg, norm_neg]

private lemma polyL1Norm_sub_le (f g : Polynomial ℂ) :
    polyL1Norm (f - g) ≤ polyL1Norm f + polyL1Norm g := by
  rw [sub_eq_add_neg]
  exact (polyL1Norm_add_le f (-g)).trans_eq (by rw [polyL1Norm_neg])

private lemma polyL1Norm_sum_le {α : Type*} (s : Finset α) (F : α → Polynomial ℂ) :
    polyL1Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, polyL1Norm (F i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [polyL1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma coeff_monomial_mul_eq (k : ℕ) (c : ℂ) (g : Polynomial ℂ) (i : ℕ) :
    (Polynomial.monomial k c * g).coeff i = if k ≤ i then c * g.coeff (i - k) else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma polyL1Norm_monomial_mul (k : ℕ) (c : ℂ) (g : Polynomial ℂ) :
    polyL1Norm (Polynomial.monomial k c * g) = ‖c‖ * polyL1Norm g := by
  let N := k + g.natDegree + 1
  have hg : ∀ i, g.natDegree + 1 ≤ i → g.coeff i = 0 := fun _ hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmg : ∀ i, N ≤ i → (Polynomial.monomial k c * g).coeff i = 0 := fun i hi ↦ by
    rw [coeff_monomial_mul_eq]
    split_ifs with hki
    · rw [hg (i - k) (by omega), mul_zero]
    · rfl
  rw [polyL1Norm_eq_sum_range hmg, polyL1Norm_eq_sum_range_natDegree g, Finset.mul_sum]
  have hsplit : Finset.range N = Finset.range k ∪ Finset.Ico k N := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    have := Finset.mem_range.mp hi1; have := (Finset.mem_Ico.mp hi2).1; omega)]
  have hzero : ∑ i ∈ Finset.range k, ‖(Polynomial.monomial k c * g).coeff i‖ = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_monomial_mul_eq, ite_eq_right_iff.mpr (fun h ↦ by
        have := Finset.mem_range.mp hi; omega), norm_zero]
  rw [hzero, zero_add]
  refine Finset.sum_nbij (fun i ↦ i - k) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range]; have := Finset.mem_Ico.mp hi; omega
  · dsimp only at heq
    have h1 := (Finset.mem_Ico.mp hi₁).1
    have h2 := (Finset.mem_Ico.mp hi₂).1
    omega
  · have hj' := Finset.mem_range.mp hj
    refine ⟨j + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
  · have hk : k ≤ i := (Finset.mem_Ico.mp hi).1
    rw [coeff_monomial_mul_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), norm_mul]

private lemma polyL1Norm_C_mul (c : ℂ) (g : Polynomial ℂ) :
    polyL1Norm (Polynomial.C c * g) = ‖c‖ * polyL1Norm g := by
  rw [← Polynomial.monomial_zero_left]
  exact polyL1Norm_monomial_mul 0 c g

private lemma polyL1Norm_X_pow_mul (k : ℕ) (g : Polynomial ℂ) :
    polyL1Norm (Polynomial.X ^ k * g) = polyL1Norm g := by
  have h : Polynomial.X ^ k = Polynomial.monomial k (1 : ℂ) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [h, polyL1Norm_monomial_mul, norm_one, one_mul]

private lemma polyL1Norm_mul_le (f g : Polynomial ℂ) :
    polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  have hdecomp : f * g = ∑ i ∈ f.support, Polynomial.monomial i (f.coeff i) * g := by
    conv_lhs => rw [f.as_sum_support, Finset.sum_mul]
  rw [hdecomp, polyL1Norm_eq_sum_support f, Finset.sum_mul]
  refine (polyL1Norm_sum_le f.support _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ (polyL1Norm_monomial_mul i (f.coeff i) g).le

private lemma polyL1Norm_modByMonic_le_aux (B : Polynomial ℂ) (hB : B.Monic) :
    ∀ (D : ℕ) (f : Polynomial ℂ), f.natDegree ≤ D →
      polyL1Norm (f %ₘ B) ≤ polyL1Norm f * (1 + polyL1Norm B) ^ (D + 1) := by
  intro D
  induction D with
  | zero =>
    intro f hf
    by_cases hB0 : B.natDegree = 0
    · have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB hB0
      rw [hB1, Polynomial.modByMonic_one, polyL1Norm_zero]
      exact mul_nonneg (polyL1Norm_nonneg f) (pow_nonneg (by linarith [polyL1Norm_nonneg 1]) _)
    · have hlt : f.degree < B.degree := by
        by_cases hf0 : f = 0
        · rw [hf0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hB.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hB.ne_zero]
          exact WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hf (Nat.pos_of_ne_zero hB0))
      rw [(Polynomial.modByMonic_eq_self_iff hB).mpr hlt, pow_one]
      have h1 : (1 : ℝ) ≤ 1 + polyL1Norm B := by linarith [polyL1Norm_nonneg B]
      exact le_mul_of_one_le_right (polyL1Norm_nonneg f) h1
  | succ D ih =>
    intro f hf
    by_cases hB0 : B.natDegree = 0
    · have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB hB0
      rw [hB1, Polynomial.modByMonic_one, polyL1Norm_zero]
      exact mul_nonneg (polyL1Norm_nonneg f) (pow_nonneg (by linarith [polyL1Norm_nonneg 1]) _)
    · by_cases hlt : f.natDegree < B.natDegree
      · have hdeg : f.degree < B.degree := by
          by_cases hf0 : f = 0
          · rw [hf0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hB.ne_zero]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hB.ne_zero]
            exact WithBot.coe_lt_coe.mpr hlt
        rw [(Polynomial.modByMonic_eq_self_iff hB).mpr hdeg]
        have h1 : (1 : ℝ) ≤ (1 + polyL1Norm B) ^ (D + 2) :=
          one_le_pow₀ (by linarith [polyL1Norm_nonneg B])
        exact le_mul_of_one_le_right (polyL1Norm_nonneg f) h1
      · push Not at hlt
        by_cases hleD : f.natDegree ≤ D
        · have h1 : (1 : ℝ) ≤ 1 + polyL1Norm B := by linarith [polyL1Norm_nonneg B]
          have hpow : (1 + polyL1Norm B) ^ (D + 1) ≤ (1 + polyL1Norm B) ^ (D + 2) :=
            pow_le_pow_right₀ h1 (Nat.le_succ _)
          exact (ih f hleD).trans (mul_le_mul_of_nonneg_left hpow (polyL1Norm_nonneg f))
        · have hfD : f.natDegree = D + 1 := by omega
          let h : Polynomial ℂ :=
            Polynomial.monomial (f.natDegree - B.natDegree) f.leadingCoeff * B
          let g : Polynomial ℂ := f - h
          have hmod_eq : g %ₘ B = f %ₘ B := by
            have hsub := Polynomial.sub_modByMonic f h B
            have hh0 : h %ₘ B = 0 :=
              (Polynomial.modByMonic_eq_zero_iff_dvd hB).mpr (dvd_mul_left B _)
            rw [show g = f - h from rfl, hsub, hh0, sub_zero]
          have hg_deg : g.natDegree ≤ D := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            rw [Polynomial.coeff_sub]
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
            · rw [show D.succ = f.natDegree from hfD.symm, Polynomial.coeff_natDegree]
              dsimp only [h]
              rw [coeff_monomial_mul_eq, ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne),
                show f.natDegree - (f.natDegree - B.natDegree) = B.natDegree by omega,
                Polynomial.coeff_natDegree, hB.leadingCoeff, mul_one, sub_self]
            · have hf_k : f.coeff k = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hh_k : h.coeff k = 0 := by
                dsimp only [h]
                rw [coeff_monomial_mul_eq, ite_eq_left_iff.mpr (fun hne ↦ absurd (by omega) hne)]
                have hB_k : B.coeff (k - (f.natDegree - B.natDegree)) = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [hB_k, mul_zero]
              rw [hf_k, hh_k, sub_zero]
          have hg_norm : polyL1Norm g ≤ polyL1Norm f * (1 + polyL1Norm B) := by
            calc polyL1Norm g
                ≤ polyL1Norm f + polyL1Norm h := polyL1Norm_sub_le f h
              _ = polyL1Norm f + ‖f.leadingCoeff‖ * polyL1Norm B := by
                  rw [polyL1Norm_monomial_mul]
              _ ≤ polyL1Norm f + polyL1Norm f * polyL1Norm B := by
                  have hlc : ‖f.leadingCoeff‖ ≤ polyL1Norm f := by
                    rw [Polynomial.leadingCoeff]
                    exact coeff_norm_le_polyL1Norm f f.natDegree
                  exact add_le_add le_rfl
                    (mul_le_mul_of_nonneg_right hlc (polyL1Norm_nonneg B))
              _ = polyL1Norm f * (1 + polyL1Norm B) := by ring
          rw [← hmod_eq]
          calc polyL1Norm (g %ₘ B)
              ≤ polyL1Norm g * (1 + polyL1Norm B) ^ (D + 1) := ih g hg_deg
            _ ≤ (polyL1Norm f * (1 + polyL1Norm B)) * (1 + polyL1Norm B) ^ (D + 1) :=
                mul_le_mul_of_nonneg_right hg_norm
                  (pow_nonneg (by linarith [polyL1Norm_nonneg B]) _)
            _ = polyL1Norm f * (1 + polyL1Norm B) ^ (D + 2) := by
                rw [mul_assoc, ← pow_succ']

private lemma polyL1Norm_modByMonic_le {f B : Polynomial ℂ} (hB : B.Monic) :
    polyL1Norm (f %ₘ B) ≤ polyL1Norm f * (1 + polyL1Norm B) ^ (f.natDegree + 1) :=
  polyL1Norm_modByMonic_le_aux B hB f.natDegree f le_rfl

/-- A product of monic linear factors over any multiset of complex numbers is monic. -/
lemma monic_prod_X_sub_C_multiset (S : Multiset ℂ) :
    (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.Monic := by
  induction S using Multiset.induction with
  | empty => simp [Polynomial.monic_one]
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

/-- A product of monic linear factors over a multiset `S` has degree `S.card`. -/
lemma natDegree_prod_X_sub_C_multiset (S : Multiset ℂ) :
    (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.natDegree = S.card := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      (Polynomial.monic_X_sub_C a).natDegree_mul (monic_prod_X_sub_C_multiset S),
      Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma polyL1Norm_prod_X_sub_C_le (S : Multiset ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ μ ∈ S, ‖μ‖ ≤ M) :
    polyL1Norm (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod ≤ (1 + M) ^ S.card := by
  induction S using Multiset.induction with
  | empty => simp [polyL1Norm_one]
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have hX : polyL1Norm (Polynomial.X - Polynomial.C a) ≤ 1 + M := by
      have ha : ‖a‖ ≤ M := hS a (Multiset.mem_cons_self a S)
      calc polyL1Norm (Polynomial.X - Polynomial.C a)
          ≤ polyL1Norm Polynomial.X + polyL1Norm (Polynomial.C a) := polyL1Norm_sub_le _ _
        _ = 1 + ‖a‖ := by
            have h1 : polyL1Norm (Polynomial.X : Polynomial ℂ) = 1 := by
              have := polyL1Norm_X_pow_mul 1 (1 : Polynomial ℂ)
              simpa [polyL1Norm_one] using this
            have h2 : polyL1Norm (Polynomial.C a) = ‖a‖ := by
              have := polyL1Norm_C_mul a (1 : Polynomial ℂ)
              simpa [polyL1Norm_one] using this
            rw [h1, h2]
        _ ≤ 1 + M := by linarith
    have ih' := ih fun μ hμ ↦ hS μ (Multiset.mem_cons_of_mem hμ)
    exact (polyL1Norm_mul_le _ _).trans (mul_le_mul hX ih' (polyL1Norm_nonneg _) (by linarith))

private lemma eval_prod_X_sub_C_norm_ge_bez (S : Multiset ℂ) {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ μ ∈ S, δ ≤ ‖z - μ‖) :
    δ ^ S.card ≤ ‖(S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod.eval z‖ := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hS a (Multiset.mem_cons_self a S))
      (ih fun μ hμ ↦ hS μ (Multiset.mem_cons_of_mem hμ)) (pow_nonneg hδ _) (norm_nonneg _)

/-- Explicit uniform Bézout identity for two monic complex polynomials whose roots lie in `‖μ‖ ≤ M`
and are mutually separated by at least `2 * θ > 0`. -/
private lemma exists_bezout_polyL1Norm_le (n : ℕ) {M θ : ℝ} (hM : 0 ≤ M) (hθ : 0 < θ)
    (S T : Multiset ℂ) (hT_card : T.card ≤ n)
    (hS_M : ∀ μ ∈ S, ‖μ‖ ≤ M) (hT_M : ∀ ν ∈ T, ‖ν‖ ≤ M)
    (hsep : ∀ μ ∈ S, ∀ ν ∈ T, 2 * θ ≤ ‖μ - ν‖) :
    let δ₂ : ℝ := min 1 (2 * θ)
    let Cstep : ℝ :=
      max 1 (δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n)) * (1 + (1 + M) ^ n) ^ (2 * n + 1))
    let P := (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod
    let Q := (T.map (fun ν ↦ Polynomial.X - Polynomial.C ν)).prod
    ∃ U V : Polynomial ℂ, U * P + V * Q = 1 ∧ U.natDegree ≤ n ∧
      polyL1Norm U ≤ Cstep ^ S.card := by
  intro δ₂ Cstep
  have hδ₂_pos : 0 < δ₂ := lt_min one_pos (by positivity)
  have hδ₂_le1 : δ₂ ≤ 1 := min_le_left 1 _
  have hδ₂_le2θ : δ₂ ≤ 2 * θ := min_le_right 1 _
  have hCstep_ge1 : 1 ≤ Cstep := le_max_left 1 _
  let Q := (T.map (fun ν ↦ Polynomial.X - Polynomial.C ν)).prod
  have hQ_monic : Q.Monic := monic_prod_X_sub_C_multiset T
  have hQ_deg : Q.natDegree = T.card := natDegree_prod_X_sub_C_multiset T
  have hQ_norm : polyL1Norm Q ≤ (1 + M) ^ n :=
    (polyL1Norm_prod_X_sub_C_le T hM hT_M).trans (pow_le_pow_right₀ (by linarith) hT_card)
  induction S using Multiset.induction with
  | empty =>
    refine ⟨1, 0, by simp, by simp, by simp [polyL1Norm_one]⟩
  | cons a S ih =>
    have ha_M : ‖a‖ ≤ M := hS_M a (Multiset.mem_cons_self a S)
    have hS'_M : ∀ μ ∈ S, ‖μ‖ ≤ M := fun μ hμ ↦ hS_M μ (Multiset.mem_cons_of_mem hμ)
    have hsep' : ∀ μ ∈ S, ∀ ν ∈ T, 2 * θ ≤ ‖μ - ν‖ := fun μ hμ ν hν ↦
      hsep μ (Multiset.mem_cons_of_mem hμ) ν hν
    obtain ⟨U', V', hbez', hU'_deg, hU'_norm⟩ := ih hS'_M hsep'
    let P' := (S.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod
    have hP_eq : ((a ::ₘ S).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod =
        (Polynomial.X - Polynomial.C a) * P' := by
      rw [Multiset.map_cons, Multiset.prod_cons]
    have hQa_ge : δ₂ ^ n ≤ ‖Q.eval a‖ := by
      have h1 : δ₂ ^ T.card ≤ ‖Q.eval a‖ :=
        eval_prod_X_sub_C_norm_ge_bez T hδ₂_pos.le fun ν hν ↦
          hδ₂_le2θ.trans (hsep a (Multiset.mem_cons_self a S) ν hν)
      exact (pow_le_pow_of_le_one hδ₂_pos.le hδ₂_le1 hT_card).trans h1
    have hQa_ne : Q.eval a ≠ 0 := norm_pos_iff.mp ((pow_pos hδ₂_pos n).trans_le hQa_ge)
    let W : Polynomial ℂ :=
      ∑ k ∈ Finset.range Q.natDegree, Polynomial.C (phiCoeff Q k a) * Polynomial.X ^ k
    have hW_id : (Polynomial.C a - Polynomial.X) * W = Polynomial.C (Q.eval a) - Q :=
      C_sub_X_mul_sum_phiCoeff Q a
    let u₁ : Polynomial ℂ := Polynomial.C (-(Q.eval a)⁻¹) * W
    let v₁ : Polynomial ℂ := Polynomial.C (Q.eval a)⁻¹
    have hbez1 : u₁ * (Polynomial.X - Polynomial.C a) + v₁ * Q = 1 := by
      have h1 : Polynomial.C (Q.eval a)⁻¹ * ((Polynomial.C a - Polynomial.X) * W) =
          Polynomial.C (Q.eval a)⁻¹ * (Polynomial.C (Q.eval a) - Q) :=
        congrArg (Polynomial.C (Q.eval a)⁻¹ * ·) hW_id
      have h2 : Polynomial.C (Q.eval a)⁻¹ * (Polynomial.C (Q.eval a) - Q) = 1 - v₁ * Q := by
        rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hQa_ne, map_one]
      have h3 : u₁ * (Polynomial.X - Polynomial.C a) =
          Polynomial.C (Q.eval a)⁻¹ * ((Polynomial.C a - Polynomial.X) * W) := by
        dsimp only [u₁]
        rw [map_neg]
        ring
      rw [h3, h1, h2]
      ring
    have hW_deg : W.natDegree ≤ n := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun k hk ↦ ?_
      have hk_lt : k < Q.natDegree := Finset.mem_range.mp hk
      have hdeg1 : (Polynomial.C (phiCoeff Q k a) * Polynomial.X ^ k).natDegree ≤ k :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact hdeg1.trans (by omega)
    have hu₁_deg : u₁.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hW_deg
    have hphi_bd : ∀ k ∈ Finset.range Q.natDegree, ‖phiCoeff Q k a‖ ≤ (1 + M) ^ (2 * n) := by
      intro k _
      rw [phiCoeff_def]
      calc ‖∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), Q.coeff j * a ^ (j - 1 - k)‖
          ≤ ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j‖ * ‖a‖ ^ (j - 1 - k) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j‖ * (1 + M) ^ n := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < Q.natDegree + 1 := (Finset.mem_Ico.mp hj).2
            have ha1 : ‖a‖ ≤ 1 + M := by linarith
            have hpow : ‖a‖ ^ (j - 1 - k) ≤ (1 + M) ^ n :=
              (pow_le_pow_left₀ (norm_nonneg a) ha1 _).trans
                (pow_le_pow_right₀ (by linarith) (by omega))
            exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ = (∑ j ∈ Finset.Ico (k + 1) (Q.natDegree + 1), ‖Q.coeff j‖) * (1 + M) ^ n :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ polyL1Norm Q * (1 + M) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) n)
            rw [polyL1Norm_eq_sum_range_natDegree Q]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ (1 + M) ^ n * (1 + M) ^ n :=
            mul_le_mul_of_nonneg_right hQ_norm (pow_nonneg (by linarith) n)
        _ = (1 + M) ^ (2 * n) := by rw [← pow_add, two_mul]
    have hW_norm : polyL1Norm W ≤ (n : ℝ) * (1 + M) ^ (2 * n) := by
      refine (polyL1Norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range Q.natDegree,
              polyL1Norm (Polynomial.C (phiCoeff Q k a) * Polynomial.X ^ k)
          = ∑ k ∈ Finset.range Q.natDegree, ‖phiCoeff Q k a‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [polyL1Norm_C_mul, show Polynomial.X ^ k = Polynomial.X ^ k * (1 : Polynomial ℂ)
              from (mul_one _).symm, polyL1Norm_X_pow_mul, polyL1Norm_one, mul_one]
        _ ≤ ∑ _k ∈ Finset.range Q.natDegree, (1 + M) ^ (2 * n) :=
            Finset.sum_le_sum fun k hk ↦ hphi_bd k hk
        _ = (Q.natDegree : ℝ) * (1 + M) ^ (2 * n) := by simp
        _ ≤ (n : ℝ) * (1 + M) ^ (2 * n) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
            exact_mod_cast (hQ_deg ▸ hT_card)
    have hu₁_norm : polyL1Norm u₁ ≤ δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n)) := by
      rw [polyL1Norm_C_mul, norm_neg, norm_inv]
      have hinv : ‖Q.eval a‖⁻¹ ≤ δ₂⁻¹ ^ n := by
        rw [inv_pow]
        exact inv_anti₀ (pow_pos hδ₂_pos n) hQa_ge
      exact mul_le_mul hinv hW_norm (polyL1Norm_nonneg W)
        (pow_nonneg (inv_nonneg.mpr hδ₂_pos.le) n)
    let Uraw : Polynomial ℂ := u₁ * U'
    let U : Polynomial ℂ := Uraw %ₘ Q
    let V : Polynomial ℂ := u₁ * (Polynomial.X - Polynomial.C a) * V' + v₁ +
      (Uraw /ₘ Q) * ((Polynomial.X - Polynomial.C a) * P')
    refine ⟨U, V, ?_, ?_, ?_⟩
    · rw [hP_eq]
      have hdiv := Polynomial.modByMonic_add_div Uraw Q
      calc U * ((Polynomial.X - Polynomial.C a) * P') + V * Q
          = (U + Q * (Uraw /ₘ Q)) * ((Polynomial.X - Polynomial.C a) * P') +
              (u₁ * (Polynomial.X - Polynomial.C a) * V' + v₁) * Q := by
            dsimp only [V]; ring
        _ = (u₁ * U') * ((Polynomial.X - Polynomial.C a) * P') +
              (u₁ * (Polynomial.X - Polynomial.C a) * V' + v₁) * Q := by
            rw [hdiv]
        _ = u₁ * (Polynomial.X - Polynomial.C a) * (U' * P' + V' * Q) + v₁ * Q := by ring
        _ = u₁ * (Polynomial.X - Polynomial.C a) * 1 + v₁ * Q := by rw [hbez']
        _ = 1 := by rw [mul_one]; exact hbez1
    · by_cases hQ1 : Q = 1
      · simp [U, hQ1]
      · exact (Polynomial.natDegree_modByMonic_lt Uraw hQ_monic hQ1).le.trans (hQ_deg ▸ hT_card)
    · have hUraw_deg : Uraw.natDegree ≤ 2 * n :=
        (Polynomial.natDegree_mul_le).trans (by omega)
      have hUraw_norm : polyL1Norm Uraw ≤
          (δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n))) * Cstep ^ S.card :=
        (polyL1Norm_mul_le u₁ U').trans (mul_le_mul hu₁_norm hU'_norm (polyL1Norm_nonneg U')
          (by positivity))
      have hpow_bd : (1 + polyL1Norm Q) ^ (Uraw.natDegree + 1) ≤
          (1 + (1 + M) ^ n) ^ (2 * n + 1) :=
        (pow_le_pow_left₀ (by linarith [polyL1Norm_nonneg Q]) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [pow_nonneg (show 0 ≤ 1 + M by linarith) n]) (by omega))
      rw [Multiset.card_cons, pow_succ']
      calc polyL1Norm U
          ≤ polyL1Norm Uraw * (1 + polyL1Norm Q) ^ (Uraw.natDegree + 1) :=
            polyL1Norm_modByMonic_le hQ_monic
        _ ≤ ((δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n))) * Cstep ^ S.card) *
              (1 + (1 + M) ^ n) ^ (2 * n + 1) :=
            mul_le_mul hUraw_norm hpow_bd
              (pow_nonneg (by linarith [polyL1Norm_nonneg Q]) _) (by positivity)
        _ = (δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n)) * (1 + (1 + M) ^ n) ^ (2 * n + 1)) *
              Cstep ^ S.card := by ring
        _ ≤ Cstep * Cstep ^ S.card :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg (by linarith) _)

end PolyL1AndBezout

/-! ### 2. CRT Idempotents and Uniform Remainder-Matrix Frobenius Bound -/

section CRTRemainderBounds

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hx) (hf x hx)

private lemma frobeniusNormC_le_sum_entries {a b : Type*} [Fintype a] [Fintype b]
    (R : Matrix a b ℂ) :
    frobeniusNormC R ≤ ∑ i : a, ∑ j : b, ‖R i j‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  rw [frobeniusNormC_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact sum_sq_le_sq_sum Finset.univ (fun p : a × b ↦ ‖R p.1 p.2‖) fun _ _ ↦ norm_nonneg _

private lemma prod_finset_linear_eq_sum {ι : Type*} (s : Finset ι) (S : ι → Multiset ℂ) :
    ∏ j ∈ s, ((S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod =
      ((∑ j ∈ s, S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih]

private lemma natDegree_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    {d : ℕ} (hd : 0 < d) (hf : ∀ j ∈ s, (f j).natDegree < d) :
    (∑ j ∈ s, f j).natDegree < d := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Algebraic CRT decomposition with uniform remainder-matrix Frobenius bound for any separated
multiset partition `S : ι → Multiset ℂ` of a monic polynomial `p` of degree `2 ≤ d ≤ n`. -/
theorem exists_crt_idempotents_and_rem_bound {ι : Type*} [Fintype ι]
    (n d : ℕ) {M θ : ℝ} (hM : 0 ≤ M) (hθ : 0 < θ)
    (S : ι → Multiset ℂ) (p : Polynomial ℂ)
    (hd_eq : ∑ j : ι, (S j).card = d) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    (hp_eq : ∏ j : ι, ((S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod = p)
    (hS_M : ∀ j : ι, ∀ μ ∈ S j, ‖μ‖ ≤ M)
    (hsep : ∀ j₁ j₂ : ι, j₁ ≠ j₂ → ∀ μ ∈ S j₁, ∀ ν ∈ S j₂, 2 * θ ≤ ‖μ - ν‖) :
    let P : ι → Polynomial ℂ := fun j ↦ ((S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod
    let δ₂ : ℝ := min 1 (2 * θ)
    let Cstep : ℝ :=
      max 1 (δ₂⁻¹ ^ n * ((n : ℝ) * (1 + M) ^ (2 * n)) * (1 + (1 + M) ^ n) ^ (2 * n + 1))
    let Cψ : ℝ := Cstep ^ n * (1 + (1 + M) ^ n) ^ (n + 1) * (1 + M) ^ n
    let CR : ℝ := (n : ℝ) * (Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1))
    ∃ ψ : ι → Polynomial ℂ,
      (∑ j : ι, ψ j = 1) ∧
      (∀ j : ι, p ∣ ψ j * P j) ∧
      (∀ j : ι,
        frobeniusNormC
          (Matrix.of fun (k : Fin (P j).natDegree) (i : Fin d) ↦
            ((Polynomial.X ^ k.1 * ψ j) %ₘ p).coeff i.1) ≤ CR) := by
  classical
  intro P δ₂ Cstep Cψ CR
  have hP_monic : ∀ j : ι, (P j).Monic := fun j ↦ monic_prod_X_sub_C_multiset (S j)
  have hP_deg : ∀ j : ι, (P j).natDegree = (S j).card := fun j ↦
    natDegree_prod_X_sub_C_multiset (S j)
  have hp_monic : p.Monic := by
    rw [← hp_eq]
    exact Polynomial.monic_prod_of_monic Finset.univ P fun j _ ↦ hP_monic j
  have hp_deg : p.natDegree = d := by
    rw [← hp_eq, Polynomial.natDegree_prod_of_monic Finset.univ P fun j _ ↦ hP_monic j, ← hd_eq]
    exact Finset.sum_congr rfl fun j _ ↦ hP_deg j
  have hp_sum_S : p = ((∑ j : ι, S j).map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod :=
    hp_eq.symm.trans (prod_finset_linear_eq_sum Finset.univ S)
  have hp_norm : polyL1Norm p ≤ (1 + M) ^ n := by
    rw [hp_sum_S]
    have hcard : (∑ j : ι, S j).card = d := by rw [Multiset.card_sum, hd_eq]
    have hmem : ∀ μ ∈ ∑ j : ι, S j, ‖μ‖ ≤ M := fun μ hμ ↦ by
      obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hμ
      exact hS_M j μ hj
    exact (polyL1Norm_prod_X_sub_C_le _ hM hmem).trans
      (by rw [hcard]; exact pow_le_pow_right₀ (by linarith) hdn)
  have hCstep_ge1 : 1 ≤ Cstep := le_max_left 1 _
  have hbez_all : ∀ j : ι,
      ∃ (Uj Vj : Polynomial ℂ),
        Uj * (∏ l ∈ Finset.univ.erase j, P l) + Vj * P j = 1 ∧
        Uj.natDegree ≤ n ∧ polyL1Norm Uj ≤ Cstep ^ n := by
    intro j
    let Tj : Multiset ℂ := ∑ l ∈ Finset.univ.erase j, S l
    have hQj_eq : ∏ l ∈ Finset.univ.erase j, P l =
        (Tj.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod :=
      prod_finset_linear_eq_sum (Finset.univ.erase j) S
    have hSj_card : (S j).card ≤ n :=
      (Finset.single_le_sum (f := fun l ↦ (S l).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans (by omega)
    have hTj_card : Tj.card ≤ n := by
      have hsum : Tj.card + (S j).card = d := by
        dsimp only [Tj]
        rw [Multiset.card_sum, Finset.sum_erase_add _ (fun l ↦ (S l).card) (Finset.mem_univ j),
          hd_eq]
      omega
    have hTj_M : ∀ μ ∈ Tj, ‖μ‖ ≤ M := fun μ hμ ↦ by
      obtain ⟨l, _, hl⟩ := Multiset.mem_sum.mp hμ
      exact hS_M l μ hl
    have hsep_j : ∀ μ ∈ Tj, ∀ ν ∈ S j, 2 * θ ≤ ‖μ - ν‖ := fun μ hμ ν hν ↦ by
      obtain ⟨l, hl_mem, hl⟩ := Multiset.mem_sum.mp hμ
      exact hsep l j (Finset.ne_of_mem_erase hl_mem) μ hl ν hν
    obtain ⟨Uj, Vj, hbez, hdeg, hnorm⟩ :=
      exists_bezout_polyL1Norm_le n hM hθ Tj (S j) hSj_card hTj_M (hS_M j) hsep_j
    rw [← hQj_eq] at hbez
    exact ⟨Uj, Vj, hbez, hdeg, hnorm.trans (pow_le_pow_right₀ hCstep_ge1 hTj_card)⟩
  choose U V hbez hU_deg hU_norm using hbez_all
  let Q : ι → Polynomial ℂ := fun j ↦ ∏ l ∈ Finset.univ.erase j, P l
  let u : ι → Polynomial ℂ := fun j ↦ U j %ₘ P j
  let ψ : ι → Polynomial ℂ := fun j ↦ u j * Q j
  have hPQ : ∀ j : ι, Q j * P j = p := fun j ↦
    (Finset.prod_erase_mul Finset.univ P (Finset.mem_univ j)).trans hp_eq
  have hQ_monic : ∀ j : ι, (Q j).Monic := fun j ↦
    Polynomial.monic_prod_of_monic _ P fun l _ ↦ hP_monic l
  have hQ_deg : ∀ j : ι, (Q j).natDegree + (P j).natDegree = d := fun j ↦ by
    rw [← (hQ_monic j).natDegree_mul (hP_monic j), hPQ j, hp_deg]
  have hψ_deg : ∀ j : ι, (ψ j).natDegree < d := fun j ↦ by
    by_cases hP1 : P j = 1
    · have hu0 : u j = 0 := by simp [u, hP1]
      have hψ0 : ψ j = 0 := by simp [ψ, hu0]
      rw [hψ0, Polynomial.natDegree_zero]; omega
    · have hu_lt : (u j).natDegree < (P j).natDegree :=
        Polynomial.natDegree_modByMonic_lt (U j) (hP_monic j) hP1
      have hQd := hQ_deg j
      exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  have hdvd_self : ∀ j : ι, P j ∣ (ψ j - 1) := fun j ↦ by
    have hdiv := Polynomial.modByMonic_add_div (U j) (P j)
    refine ⟨-(V j + (U j /ₘ P j) * Q j), ?_⟩
    have hsub : ψ j - 1 = (U j * Q j - 1) - P j * (U j /ₘ P j) * Q j := by
      dsimp only [ψ, u]
      have hu_eq : U j %ₘ P j = U j - P j * (U j /ₘ P j) := eq_sub_of_add_eq hdiv
      rw [hu_eq]; ring
    have h1 : U j * Q j - 1 = -(V j * P j) := by
      have := hbez j; exact eq_neg_of_add_eq_zero_left (by linear_combination this)
    rw [hsub, h1]; ring
  have hdvd_other : ∀ {j l : ι}, l ≠ j → P l ∣ ψ j := fun {j l} hlj ↦
    dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)) _
  have hcop : ((Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun IsCoprime P) := by
    intro l₁ _ l₂ _ hne
    change IsCoprime (P l₁) (P l₂)
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l₁⟩)
    refine ⟨U l₂ * r, V l₂, ?_⟩
    calc U l₂ * r * P l₁ + V l₂ * P l₂
        = U l₂ * (P l₁ * r) + V l₂ * P l₂ := by ring
      _ = U l₂ * Q l₂ + V l₂ * P l₂ := by rw [← hr]
      _ = 1 := hbez l₂
  have hsum_dvd : p ∣ (∑ j : ι, ψ j - 1) := by
    rw [← hp_eq]
    refine Finset.prod_dvd_of_coprime hcop fun l _ ↦ ?_
    have hsplit : ∑ j : ι, ψ j - 1 = (ψ l - 1) + ∑ j ∈ Finset.univ.erase l, ψ j := by
      rw [← Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ l)]; ring
    rw [hsplit]
    exact dvd_add (hdvd_self l)
      (Finset.dvd_sum fun j hj ↦ hdvd_other (Finset.ne_of_mem_erase hj).symm)
  have hsum_eq_one : ∑ j : ι, ψ j = 1 := by
    by_contra hne
    have hsub_ne : ∑ j : ι, ψ j - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd hsum_dvd hsub_ne
    have hdeg_sum : (∑ j : ι, ψ j).natDegree < d :=
      natDegree_sum_lt_of_forall_lt Finset.univ ψ (by omega) fun j _ ↦ hψ_deg j
    have hdeg_sub : (∑ j : ι, ψ j - 1).natDegree < d :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg_sum (by simp; omega))
    omega
  refine ⟨ψ, hsum_eq_one, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine ⟨u j, ?_⟩
    dsimp only [ψ]
    rw [mul_assoc, hPQ j, mul_comm]
  · let Rj : Matrix (Fin (P j).natDegree) (Fin d) ℂ :=
      Matrix.of fun k i ↦ ((Polynomial.X ^ k.1 * ψ j) %ₘ p).coeff i.1
    change frobeniusNormC Rj ≤ CR
    have hSj_le_d : (S j).card ≤ d :=
      (Finset.single_le_sum (f := fun l ↦ (S l).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans_eq hd_eq
    have hPj_norm : polyL1Norm (P j) ≤ (1 + M) ^ n :=
      (polyL1Norm_prod_X_sub_C_le (S j) hM (hS_M j)).trans
        (pow_le_pow_right₀ (by linarith) (hSj_le_d.trans hdn))
    have hQj_norm : polyL1Norm (Q j) ≤ (1 + M) ^ n := by
      let Tj : Multiset ℂ := ∑ l ∈ Finset.univ.erase j, S l
      have hQj_eq : Q j = (Tj.map (fun μ ↦ Polynomial.X - Polynomial.C μ)).prod :=
        prod_finset_linear_eq_sum (Finset.univ.erase j) S
      have hTj_card : Tj.card ≤ n := by
        have hsum : Tj.card + (S j).card = d := by
          dsimp only [Tj]
          rw [Multiset.card_sum, Finset.sum_erase_add _ (fun l ↦ (S l).card) (Finset.mem_univ j),
            hd_eq]
        omega
      rw [hQj_eq]
      exact (polyL1Norm_prod_X_sub_C_le Tj hM fun μ hμ ↦ by
        obtain ⟨l, _, hl⟩ := Multiset.mem_sum.mp hμ; exact hS_M l μ hl).trans
        (pow_le_pow_right₀ (by linarith) hTj_card)
    have hu_norm : polyL1Norm (u j) ≤ Cstep ^ n * (1 + (1 + M) ^ n) ^ (n + 1) := by
      have hpow : (1 + polyL1Norm (P j)) ^ ((U j).natDegree + 1) ≤ (1 + (1 + M) ^ n) ^ (n + 1) :=
        (pow_le_pow_left₀ (by linarith [polyL1Norm_nonneg (P j)]) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [pow_nonneg (show 0 ≤ 1 + M by linarith) n])
            (Nat.add_le_add_right (hU_deg j) 1))
      exact (polyL1Norm_modByMonic_le (hP_monic j)).trans
        (mul_le_mul (hU_norm j) hpow (pow_nonneg (by linarith [polyL1Norm_nonneg (P j)]) _)
          (pow_nonneg (by linarith) n))
    have hψ_norm : polyL1Norm (ψ j) ≤ Cψ :=
      (polyL1Norm_mul_le (u j) (Q j)).trans
        (mul_le_mul hu_norm hQj_norm (polyL1Norm_nonneg (Q j)) (by positivity))
    have hrow_bd : ∀ k : Fin (P j).natDegree,
        ∑ i : Fin d, ‖Rj k i‖ ≤ Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1) := fun k ↦ by
      let rem := (Polynomial.X ^ k.1 * ψ j) %ₘ p
      have hsum_le : ∑ i : Fin d, ‖Rj k i‖ ≤ polyL1Norm rem := by
        have hrem_deg : rem.natDegree < d := by
          have hp1 : p ≠ 1 := fun h1 ↦ by
            have := congrArg Polynomial.natDegree h1
            rw [hp_deg, Polynomial.natDegree_one] at this; omega
          rw [← hp_deg]
          exact Polynomial.natDegree_modByMonic_lt _ hp_monic hp1
        rw [polyL1Norm_eq_sum_range (N := d) fun i hi ↦
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hrem_deg hi),
          ← Fin.sum_univ_eq_sum_range]
        exact le_rfl
      have hdeg_prod : (Polynomial.X ^ k.1 * ψ j).natDegree ≤ 2 * n := by
        have hk_le : k.1 ≤ n := by have := hP_deg j; omega
        exact (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_X_pow]; have := hψ_deg j; omega)
      have hpow_p : (1 + polyL1Norm p) ^ ((Polynomial.X ^ k.1 * ψ j).natDegree + 1) ≤
          (1 + (1 + M) ^ n) ^ (2 * n + 1) :=
        (pow_le_pow_left₀ (by linarith [polyL1Norm_nonneg p]) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [pow_nonneg (show 0 ≤ 1 + M by linarith) n])
            (Nat.add_le_add_right hdeg_prod 1))
      calc ∑ i : Fin d, ‖Rj k i‖
          ≤ polyL1Norm rem := hsum_le
        _ ≤ polyL1Norm (Polynomial.X ^ k.1 * ψ j) *
              (1 + polyL1Norm p) ^ ((Polynomial.X ^ k.1 * ψ j).natDegree + 1) :=
            polyL1Norm_modByMonic_le hp_monic
        _ = polyL1Norm (ψ j) *
              (1 + polyL1Norm p) ^ ((Polynomial.X ^ k.1 * ψ j).natDegree + 1) := by
            rw [polyL1Norm_X_pow_mul]
        _ ≤ Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1) :=
            mul_le_mul hψ_norm hpow_p (pow_nonneg (by linarith [polyL1Norm_nonneg p]) _)
              (by positivity)
    calc frobeniusNormC Rj
        ≤ ∑ k : Fin (P j).natDegree, ∑ i : Fin d, ‖Rj k i‖ := frobeniusNormC_le_sum_entries Rj
      _ ≤ ∑ _k : Fin (P j).natDegree, Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1) :=
          Finset.sum_le_sum fun k _ ↦ hrow_bd k
      _ = ((P j).natDegree : ℝ) * (Cψ * (1 + (1 + M) ^ n) ^ (2 * n + 1)) := by simp
      _ ≤ CR := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show (P j).natDegree ≤ n by rw [hP_deg j]; omega)

end CRTRemainderBounds

end Papers.arxiv_2610_02187
