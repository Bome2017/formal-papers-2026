module

public import Papers.arxiv_2601_00135.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Semchankau's Wrapping Lemma

This module formalizes the paper-side arc-wrapper level-set approximation bridge and
Semchankau's wrapping lemma for dense families of sets with small additive convolution in
arbitrary finite additive abelian groups.

## Main declarations

- `Papers.arxiv_2601_00135.lem2_1_wrapper_approx`: paper-notation bridge from
  `AddChar.exists_arcWrapper_approx` to `paperSublevel`, `paperL1Norm`, and `paperHat`.
- `Papers.arxiv_2601_00135.thm3_1_semchankau_wrapping`: Semchankau's wrapping lemma for `s ≥ 3`
  dense subsets `A_1, ..., A_s ⊆ G` exhibiting fewer than `ε |G|^{s - 1}` representations of some
  `a ∈ G`.

## Source correspondence

- `DenseFermat.tex` (`arXiv:2601.00135`):
  - `\label{cor}` (Section 2.1): `lem2_1_wrapper_approx`.
  - `\label{sem}` (Section 3): `thm3_1_semchankau_wrapping`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_00135

universe u

/-- Arc-wrapper level-set approximation lemma on a nontrivial finite additive abelian group: for
any `f : G → ℝ`, `0 < τ < 1`, and `q > 2`, there exist `1 ≤ d ≤ 2 * q / τ ^ 2`, pairwise distinct
nontrivial characters `γ : Fin d → AddChar G ℂ`, a circle partition `P : Circle.ArcPartition τ`,
and an exceptional set `Z` with `(#Z : ℝ) ≤ Real.exp (-q) * (Fintype.card G : ℝ)` such that every
`paperSublevel f (ℓ₁ + δ) (ℓ₂ - δ)` (`0 ≤ ℓ₁ < ℓ₂`,
`δ = 20 * paperL1Norm (paperHat (fun x ↦ (f x : ℂ))) * τ`) is sandwiched by a `(τ, d)`-wrapper
outside `Z`. -/
theorem lem2_1_wrapper_approx
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (f : G → ℝ) {τ q : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hq : 2 < q) :
    ∃ (d : ℕ) (γ : Fin d → AddChar G ℂ) (P : Circle.ArcPartition τ) (Z : Finset G),
      1 ≤ d ∧ (d : ℝ) ≤ 2 * q / τ ^ 2 ∧
      Function.Injective γ ∧ (∀ j : Fin d, γ j ≠ 0) ∧
      (#Z : ℝ) ≤ Real.exp (-q) * (Fintype.card G : ℝ) ∧
      ∀ ⦃ℓ₁ ℓ₂ : ℝ⦄, 0 ≤ ℓ₁ → ℓ₁ < ℓ₂ →
        ∃ X : Finset (Fin d → Fin P.r),
          let V : Finset G := X.biUnion fun v ↦ AddChar.arcBohrCell γ (fun _ ↦ P) v
          let δ : ℝ := 20 * paperL1Norm (paperHat (fun x ↦ (f x : ℂ))) * τ
          AddChar.IsArcWrapper τ d V ∧
          paperSublevel f (ℓ₁ + δ) (ℓ₂ - δ) \ Z ⊆ V \ Z ∧
          V \ Z ⊆ paperSublevel f (ℓ₁ - δ) (ℓ₂ + δ) \ Z := by
  obtain ⟨d, γ, P, Z, hd1, hd_le, hγ_inj, hγ_ne, hZ_le, happrox⟩ :=
    AddChar.exists_arcWrapper_approx f hτ0 hτ1 hq
  refine ⟨d, γ, P, Z, hd1, hd_le, hγ_inj, hγ_ne, hZ_le, fun ℓ₁ ℓ₂ h1 h2 ↦ ?_⟩
  obtain ⟨X, hsub1, hsub2⟩ := happrox h1 h2
  have hspec : AddChar.spectralNorm (fun x ↦ (f x : ℂ)) =
      paperL1Norm (paperHat (fun x ↦ (f x : ℂ))) :=
    (paperL1Norm_paperHat_eq_spectralNorm _).symm
  have hsub_eq : ∀ a b : ℝ,
      {x ∈ Finset.univ \ Z | a ≤ f x ∧ f x ≤ b} = paperSublevel f a b \ Z := fun a b ↦ by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_paperSublevel_iff]
    tauto
  refine ⟨X, AddChar.isArcWrapper_biUnion hτ0 hτ1 (by omega) γ hγ_inj (fun _ ↦ P) X, ?_, ?_⟩
  · simpa only [hspec, hsub_eq] using hsub1
  · simpa only [hspec, hsub_eq] using hsub2

/-! ### Private Fourier, Bohr-Set, and Convolution Estimates -/

private lemma sum_norm_paperHat_sq_eq {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    ∑ γ : AddChar G ℂ, ‖paperHat f γ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ γ : AddChar G ℂ, ‖paperHat f γ‖ ^ 2 =
      (Fintype.card G : ℝ) ^ 2 * ∑ χ : AddChar G ℂ, ‖AddChar.fourierTransform f χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun χ ↦ ?_).symm
    rw [Equiv.neg_apply, paperHat_eq_card_mul_fourierTransform, neg_neg, norm_mul,
      Complex.norm_natCast, mul_pow]
  rw [hsum, ← AddChar.expect_norm_sq_eq_sum_fourierTransform, Fintype.expect_eq_sum_div_card]
  field_simp [hcard]

private lemma sum_norm_paperHat_indicator_sq_eq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) :
    ∑ γ : AddChar G ℂ, ‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖ ^ 2 =
      (Fintype.card G : ℝ) * (#S : ℝ) := by
  rw [sum_norm_paperHat_sq_eq]
  congr 1
  have hpt : ∀ x : G, ‖if x ∈ S then (1 : ℂ) else 0‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 :=
    fun x ↦ by split_ifs <;> simp
  simp [hpt]

private lemma norm_paperHat_indicator_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G) (γ : AddChar G ℂ) :
    ‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖ ≤ (#S : ℝ) := by
  rw [paperHat_indicator]
  calc ‖∑ x ∈ S, γ x‖ ≤ ∑ x ∈ S, ‖γ x‖ := norm_sum_le _ _
    _ = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ AddChar.norm_apply γ x
    _ = (#S : ℝ) := by simp

private lemma card_bohrFilter_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A0 : Finset G) {n : ℕ} (hn : 0 < n) :
    #(Finset.univ.filter fun γ : AddChar G ℂ ↦
      (Fintype.card G : ℝ) / Real.sqrt n <
        ‖paperHat (fun x : G ↦ if x ∈ A0 then (1 : ℂ) else 0) γ‖) ≤ n := by
  set Γ := Finset.univ.filter fun γ : AddChar G ℂ ↦
    (Fintype.card G : ℝ) / Real.sqrt n <
      ‖paperHat (fun x : G ↦ if x ∈ A0 then (1 : ℂ) else 0) γ‖
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : ∀ γ ∈ Γ, (Fintype.card G : ℝ) ^ 2 / (n : ℝ) ≤
      ‖paperHat (fun x : G ↦ if x ∈ A0 then (1 : ℂ) else 0) γ‖ ^ 2 := fun γ hγ ↦ by
    have hlt := (Finset.mem_filter.mp hγ).2
    have hsq_lt := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq_lt
    exact hsq_lt.le
  have hsum : (#Γ : ℝ) * ((Fintype.card G : ℝ) ^ 2 / (n : ℝ)) ≤ (Fintype.card G : ℝ) ^ 2 := by
    calc (#Γ : ℝ) * ((Fintype.card G : ℝ) ^ 2 / (n : ℝ))
        = ∑ _γ ∈ Γ, ((Fintype.card G : ℝ) ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Γ, ‖paperHat (fun x : G ↦ if x ∈ A0 then (1 : ℂ) else 0) γ‖ ^ 2 :=
          Finset.sum_le_sum hsq
      _ ≤ ∑ γ : AddChar G ℂ,
            ‖paperHat (fun x : G ↦ if x ∈ A0 then (1 : ℂ) else 0) γ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (Fintype.card G : ℝ) * (#A0 : ℝ) := sum_norm_paperHat_indicator_sq_eq A0
      _ ≤ (Fintype.card G : ℝ) * (Fintype.card G : ℝ) := by
          gcongr; exact_mod_cast Finset.card_le_univ A0
      _ = (Fintype.card G : ℝ) ^ 2 := (sq _).symm
  have hcast : (#Γ : ℝ) ≤ (n : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hn_pos] at hsum
    have hG2 : 0 < (Fintype.card G : ℝ) ^ 2 := sq_pos_of_pos hG_pos
    exact le_of_mul_le_mul_right (by linarith) hG2
  exact_mod_cast hcast

private lemma addChar_sum_eq_prod {G ι : Type*} [AddCommGroup G]
    (γ : AddChar G ℂ) (S : Finset ι) (v : ι → G) :
    γ (∑ i ∈ S, v i) = ∏ i ∈ S, γ (v i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma sum_prod_tuple_zero_eq_paperHat
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {s : ℕ} (g : Fin s → G → ℂ) :
    (∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
        ∏ i : Fin s, g i (v i)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ γ : AddChar G ℂ, ∏ i : Fin s, paperHat (g i) γ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth : ∀ y : G, ∑ γ : AddChar G ℂ, γ y =
      if y = 0 then (Fintype.card G : ℂ) else 0 := fun y ↦ by
    have hneg : ∑ γ : AddChar G ℂ, γ y = ∑ γ : AddChar G ℂ, star (γ y) * γ 0 := by
      refine (Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun γ ↦ ?_).symm
      rw [Equiv.neg_apply, AddChar.neg_apply, AddChar.map_neg_eq_inv,
        AddChar.inv_apply_eq_conj, RCLike.star_def, AddChar.map_zero_eq_one, mul_one]
    rw [hneg, AddChar.sum_char_star_mul_eq_ite]
  have hprod : ∑ γ : AddChar G ℂ, ∏ i : Fin s, paperHat (g i) γ =
      (Fintype.card G : ℂ) *
        ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
          ∏ i : Fin s, g i (v i) := by
    calc ∑ γ : AddChar G ℂ, ∏ i : Fin s, paperHat (g i) γ
        = ∑ γ : AddChar G ℂ, ∑ v : Fin s → G, ∏ i : Fin s, (g i (v i) * γ (v i)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simpa only [paperHat_apply] using
            (Fintype.prod_sum (fun (i : Fin s) (x : G) ↦ g i x * γ x))
      _ = ∑ v : Fin s → G, (∏ i : Fin s, g i (v i)) * ∑ γ : AddChar G ℂ, γ (∑ i : Fin s, v i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.prod_mul_distrib, addChar_sum_eq_prod]
      _ = ∑ v : Fin s → G,
            if ∑ i : Fin s, v i = 0 then (Fintype.card G : ℂ) * ∏ i : Fin s, g i (v i) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [horth (∑ i : Fin s, v i)]
          split_ifs <;> ring
      _ = (Fintype.card G : ℂ) *
            ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
              ∏ i : Fin s, g i (v i) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hprod, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private lemma sum_prod_paperHat_mul_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S₁ S₂ : Finset G) :
    ∑ γ : AddChar G ℂ,
        ‖paperHat (fun x : G ↦ if x ∈ S₁ then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ S₂ then (1 : ℂ) else 0) γ‖ ≤
      (Fintype.card G : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ))
    (fun γ ↦ ‖paperHat (fun x : G ↦ if x ∈ S₁ then (1 : ℂ) else 0) γ‖)
    (fun γ ↦ ‖paperHat (fun x : G ↦ if x ∈ S₂ then (1 : ℂ) else 0) γ‖)
  rw [sum_norm_paperHat_indicator_sq_eq S₁, sum_norm_paperHat_indicator_sq_eq S₂] at hcs
  have hle : ((Fintype.card G : ℝ) * (#S₁ : ℝ)) * ((Fintype.card G : ℝ) * (#S₂ : ℝ)) ≤
      ((Fintype.card G : ℝ) ^ 2) ^ 2 := by
    have h1 : (#S₁ : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Finset.card_le_univ S₁
    have h2 : (#S₂ : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Finset.card_le_univ S₂
    have hle1 : (Fintype.card G : ℝ) * (#S₁ : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
      rw [sq]; gcongr
    have hle2 : (Fintype.card G : ℝ) * (#S₂ : ℝ) ≤ (Fintype.card G : ℝ) ^ 2 := by
      rw [sq]; gcongr
    have hm := mul_le_mul hle1 hle2 (by positivity) (by positivity)
    rwa [← sq] at hm
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    two_ne_zero).mp (hcs.trans hle)

private lemma norm_sum_compl_prod_paperHat_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 3 ≤ s) (A : Fin s → Finset G) {n : ℕ}
    (Γ : Finset (AddChar G ℂ))
    (hΓ : ∀ γ ∉ Γ,
      ‖paperHat (fun x : G ↦ if x ∈ A ⟨0, by omega⟩ then (1 : ℂ) else 0) γ‖ ≤
        (Fintype.card G : ℝ) / Real.sqrt n)
    (g : Fin s → G → ℂ)
    (hg : ∀ i γ, ‖paperHat (g i) γ‖ ≤
      ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖) :
    (Fintype.card G : ℝ)⁻¹ *
        ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖ ≤
      (Fintype.card G : ℝ) ^ (s - 1) / Real.sqrt n := by
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let i2 : Fin s := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let S_rest : Finset (Fin s) := ((Finset.univ.erase i0).erase i1).erase i2
  have hS_card : #S_rest = s - 3 := by
    have hi0 : i0 ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
    have hi1 : i1 ∈ (Finset.univ : Finset (Fin s)).erase i0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    have hi2 : i2 ∈ ((Finset.univ : Finset (Fin s)).erase i0).erase i1 :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hi2, Finset.card_erase_of_mem hi1,
      Finset.card_erase_of_mem hi0, Finset.card_univ, Fintype.card_fin]
    omega
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖ ≤
      ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
        (‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖) := fun γ hγ ↦ by
    have hnot : γ ∉ Γ := (Finset.mem_sdiff.mp hγ).2
    have hsplit : ∀ h : Fin s → ℝ, ∏ i : Fin s, h i =
        h i0 * h i1 * h i2 * ∏ i ∈ S_rest, h i := fun h ↦ by
      have hi0 : i0 ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
      have hi1 : i1 ∈ (Finset.univ : Finset (Fin s)).erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      have hi2 : i2 ∈ ((Finset.univ : Finset (Fin s)).erase i0).erase i1 :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.mul_prod_erase Finset.univ h hi0,
        ← Finset.mul_prod_erase (Finset.univ.erase i0) h hi1,
        ← Finset.mul_prod_erase ((Finset.univ.erase i0).erase i1) h hi2]
      dsimp [S_rest]; ring
    have hrest : ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ ≤
        (Fintype.card G : ℝ) ^ (s - 3) := by
      calc ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖
          ≤ ∏ _i ∈ S_rest, (Fintype.card G : ℝ) := Finset.prod_le_prod₀
            (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ (norm_paperHat_indicator_le (A i) γ).trans
              (by exact_mod_cast Finset.card_le_univ (A i))
        _ = (Fintype.card G : ℝ) ^ #S_rest := Finset.prod_const _
        _ = (Fintype.card G : ℝ) ^ (s - 3) := by rw [hS_card]
    have h0_le : ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ ≤
        (Fintype.card G : ℝ) / Real.sqrt n := hΓ γ hnot
    calc ∏ i : Fin s, ‖paperHat (g i) γ‖
        ≤ ∏ i : Fin s, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hg i γ
      _ = ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖ *
            ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ :=
          hsplit _
      _ ≤ ((Fintype.card G : ℝ) / Real.sqrt n) *
            ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖ *
            (Fintype.card G : ℝ) ^ (s - 3) := by gcongr
      _ = ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
            (‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
              ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖) := by ring
  have hsum_le : ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖ ≤
      ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
        (Fintype.card G : ℝ) ^ 2 := by
    calc ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖
        ≤ ∑ γ ∈ Finset.univ \ Γ,
            ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
              (‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
                ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖) :=
          Finset.sum_le_sum hpt
      _ = ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
            ∑ γ ∈ Finset.univ \ Γ,
              ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
                ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖ := by
          rw [← Finset.mul_sum]
      _ ≤ ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
            ∑ γ : AddChar G ℂ,
              ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
                ‖paperHat (fun x : G ↦ if x ∈ A i2 then (1 : ℂ) else 0) γ‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (by positivity)
      _ ≤ ((Fintype.card G : ℝ) / Real.sqrt n) * (Fintype.card G : ℝ) ^ (s - 3) *
            (Fintype.card G : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_prod_paperHat_mul_le (A i1) (A i2)) (by positivity)
  have hpow : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) *
      (Fintype.card G : ℝ) ^ (s - 3) * (Fintype.card G : ℝ) ^ 2) =
      (Fintype.card G : ℝ) ^ (s - 1) := by
    have hpow_eq : (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (s - 3) *
        (Fintype.card G : ℝ) ^ 2 = (Fintype.card G : ℝ) ^ s := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hs_eq : (Fintype.card G : ℝ) ^ s =
        (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow_eq, hs_eq, ← mul_assoc, inv_mul_cancel₀ hG_pos.ne', one_mul]
  calc (Fintype.card G : ℝ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖
      ≤ (Fintype.card G : ℝ)⁻¹ * (((Fintype.card G : ℝ) / Real.sqrt n) *
          (Fintype.card G : ℝ) ^ (s - 3) * (Fintype.card G : ℝ) ^ 2) := by gcongr
    _ = ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) *
          (Fintype.card G : ℝ) ^ (s - 3) * (Fintype.card G : ℝ) ^ 2)) / Real.sqrt n := by ring
    _ = (Fintype.card G : ℝ) ^ (s - 1) / Real.sqrt n := by rw [hpow]

private lemma complex_pow_sub_one_eq (z : ℂ) (k : ℕ) :
    z ^ k - 1 = (∑ j ∈ Finset.range k, z ^ j) * (z - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    ring

private lemma norm_sum_mem_prod_paperHat_diff_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 3 ≤ s) (A : Fin s → Finset G) {B : Finset G} (hB : B.Nonempty)
    (Γ : Finset (AddChar G ℂ)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hB_gamma : ∀ γ ∈ Γ,
      ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ - (#B : ℂ)‖ ≤
        2 * Real.pi * σ * (#B : ℝ)) :
    let fC : Fin s → G → ℂ := fun i x ↦
      (#B : ℂ)⁻¹ * paperConvG (fun y ↦ if y ∈ A i then 1 else 0)
        (fun y ↦ if y ∈ B then 1 else 0) x
    ‖(Fintype.card G : ℂ)⁻¹ *
        ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ)‖ ≤
      2 * Real.pi * (s : ℝ) * σ * (Fintype.card G : ℝ) ^ (s - 1) := by
  intro fC
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hB_ne : (#B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let S_rest : Finset (Fin s) := (Finset.univ.erase i0).erase i1
  have hS_card : #S_rest = s - 2 := by
    have hi0 : i0 ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
    have hi1 : i1 ∈ (Finset.univ : Finset (Fin s)).erase i0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi0,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hf_hat : ∀ (i : Fin s) (γ : AddChar G ℂ),
      paperHat (fC i) γ =
        paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ *
          (paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ / (#B : ℂ)) := fun i γ ↦ by
    have hsmul : paperHat (fC i) γ = (#B : ℂ)⁻¹ *
        paperHat (paperConvG (fun y ↦ if y ∈ A i then 1 else 0)
          (fun y ↦ if y ∈ B then 1 else 0)) γ := by
      simp only [paperHat_apply, fC, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsmul, paperHat_convG, div_eq_mul_inv]; ring
  have hterm : ∀ γ ∈ Γ,
      ‖∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ ≤
        (2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2) *
          (‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖) := fun γ hγ ↦ by
    let z : ℂ := paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ / (#B : ℂ)
    have hz_norm : ‖z‖ ≤ 1 := by
      dsimp [z]
      rw [norm_div, Complex.norm_natCast, div_le_one hB_pos]
      exact norm_paperHat_indicator_le B γ
    have hz_sub : ‖z - 1‖ ≤ 2 * Real.pi * σ := by
      have heq : z - 1 =
          (paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ - (#B : ℂ)) / (#B : ℂ) := by
        dsimp [z]; field_simp [hB_ne]
      rw [heq, norm_div, Complex.norm_natCast, div_le_iff₀ hB_pos]
      exact hB_gamma γ hγ
    have hz_pow : ‖z ^ s - 1‖ ≤ 2 * Real.pi * (s : ℝ) * σ := by
      rw [complex_pow_sub_one_eq z s, norm_mul]
      have hgeom : ‖∑ k ∈ Finset.range s, z ^ k‖ ≤ (s : ℝ) := by
        calc ‖∑ k ∈ Finset.range s, z ^ k‖
            ≤ ∑ k ∈ Finset.range s, ‖z ^ k‖ := norm_sum_le _ _
          _ = ∑ k ∈ Finset.range s, ‖z‖ ^ k := Finset.sum_congr rfl fun k _ ↦ norm_pow z k
          _ ≤ ∑ _k ∈ Finset.range s, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ pow_le_one₀ (norm_nonneg z) hz_norm
          _ = (s : ℝ) := by simp
      calc ‖∑ k ∈ Finset.range s, z ^ k‖ * ‖z - 1‖
          ≤ (s : ℝ) * (2 * Real.pi * σ) := by gcongr
        _ = 2 * Real.pi * (s : ℝ) * σ := by ring
    have hprod_eq : ∏ i : Fin s, paperHat (fC i) γ =
        (∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ) * z ^ s := by
      simp_rw [hf_hat, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rfl
    have hdiff_eq : ∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ =
        (∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ) *
          (z ^ s - 1) := by
      rw [hprod_eq]; ring
    have hprod_split : ∏ i : Fin s, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ =
        ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
          ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ := by
      have hi0 : i0 ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
      have hi1 : i1 ∈ (Finset.univ : Finset (Fin s)).erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hi0,
        ← Finset.mul_prod_erase (Finset.univ.erase i0) _ hi1]
      dsimp [S_rest]; ring
    have hrest : ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ ≤
        (Fintype.card G : ℝ) ^ (s - 2) := by
      calc ∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖
          ≤ ∏ _i ∈ S_rest, (Fintype.card G : ℝ) := Finset.prod_le_prod₀
            (fun _ _ ↦ norm_nonneg _)
            fun i _ ↦ (norm_paperHat_indicator_le (A i) γ).trans
              (by exact_mod_cast Finset.card_le_univ (A i))
        _ = (Fintype.card G : ℝ) ^ #S_rest := Finset.prod_const _
        _ = (Fintype.card G : ℝ) ^ (s - 2) := by rw [hS_card]
    rw [hdiff_eq, norm_mul, norm_prod, hprod_split]
    calc ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
          (∏ i ∈ S_rest, ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖) *
          ‖z ^ s - 1‖
        ≤ ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ *
            (Fintype.card G : ℝ) ^ (s - 2) * (2 * Real.pi * (s : ℝ) * σ) := by
          gcongr
      _ = (2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2) *
            (‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
              ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖) := by ring
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card G : ℝ)⁻¹ *
        ‖∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ)‖
      ≤ (Fintype.card G : ℝ)⁻¹ *
          ∑ γ ∈ Γ, ‖∏ i : Fin s, paperHat (fC i) γ -
            ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
          ∑ γ ∈ Γ, (2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2) *
            (‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
              ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (Fintype.card G : ℝ)⁻¹ * ((2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2)) *
          ∑ γ ∈ Γ, ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ((2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2)) *
          ∑ γ : AddChar G ℂ,
            ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ *
              ‖paperHat (fun x : G ↦ if x ∈ A i1 then (1 : ℂ) else 0) γ‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity) (by positivity)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ((2 * Real.pi * (s : ℝ) * σ) * (Fintype.card G : ℝ) ^ (s - 2)) *
          (Fintype.card G : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_prod_paperHat_mul_le (A i0) (A i1)) (by positivity)
    _ = 2 * Real.pi * (s : ℝ) * σ * (Fintype.card G : ℝ) ^ (s - 1) := by
        have hpow : (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) ^ (s - 2) *
            (Fintype.card G : ℝ) ^ 2 = (Fintype.card G : ℝ) ^ (s - 1) := by
          have h1 : (Fintype.card G : ℝ) ^ (s - 2) * (Fintype.card G : ℝ) ^ 2 =
              (Fintype.card G : ℝ) ^ s := by
            rw [← pow_add]; congr 1; omega
          have hs_eq : (Fintype.card G : ℝ) ^ s =
              (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (s - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [mul_assoc, h1, hs_eq, ← mul_assoc, inv_mul_cancel₀ hG_pos.ne', one_mul]
        calc (Fintype.card G : ℝ)⁻¹ * ((2 * Real.pi * (s : ℝ) * σ) *
              (Fintype.card G : ℝ) ^ (s - 2)) * (Fintype.card G : ℝ) ^ 2
            = (2 * Real.pi * (s : ℝ) * σ) * ((Fintype.card G : ℝ)⁻¹ *
                (Fintype.card G : ℝ) ^ (s - 2) * (Fintype.card G : ℝ) ^ 2) := by ring
          _ = 2 * Real.pi * (s : ℝ) * σ * (Fintype.card G : ℝ) ^ (s - 1) := by rw [hpow]

private lemma paperL1Norm_conv_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) {B : Finset G} (hB : B.Nonempty) :
    let fC : G → ℂ := fun x ↦
      (#B : ℂ)⁻¹ * paperConvG (fun y ↦ if y ∈ S then 1 else 0)
        (fun y ↦ if y ∈ B then 1 else 0) x
    paperL1Norm (paperHat fC) ≤ Real.sqrt (#S : ℝ) / Real.sqrt (#B : ℝ) := by
  intro fC
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_hat : ∀ γ : AddChar G ℂ,
      ‖paperHat fC γ‖ = (#B : ℝ)⁻¹ *
        (‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ‖) := fun γ ↦ by
    have hsmul : paperHat fC γ = (#B : ℂ)⁻¹ *
        paperHat (paperConvG (fun y ↦ if y ∈ S then 1 else 0)
          (fun y ↦ if y ∈ B then 1 else 0)) γ := by
      simp only [paperHat_apply, fC, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsmul, paperHat_convG, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ))
    (fun γ ↦ ‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖)
    (fun γ ↦ ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ‖)
  rw [sum_norm_paperHat_indicator_sq_eq S, sum_norm_paperHat_indicator_sq_eq B] at hcs
  have hsq_eq : ((Fintype.card G : ℝ) * (#S : ℝ)) * ((Fintype.card G : ℝ) * (#B : ℝ)) =
      ((Fintype.card G : ℝ) * Real.sqrt (#S : ℝ) * Real.sqrt (#B : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hsq_eq] at hcs
  have hsum_le : ∑ γ : AddChar G ℂ,
      ‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖ *
        ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ‖ ≤
      (Fintype.card G : ℝ) * Real.sqrt (#S : ℝ) * Real.sqrt (#B : ℝ) :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      two_ne_zero).mp hcs
  rw [paperL1Norm_apply]
  simp_rw [hf_hat, ← Finset.mul_sum]
  have hdiv : Real.sqrt (#B : ℝ) / (#B : ℝ) = (Real.sqrt (#B : ℝ))⁻¹ := by
    have hsqrt_ne : Real.sqrt (#B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    rw [div_eq_iff hB_pos.ne', inv_mul_eq_div, eq_div_iff hsqrt_ne,
      Real.mul_self_sqrt hB_pos.le]
  calc (Fintype.card G : ℝ)⁻¹ * ((#B : ℝ)⁻¹ * ∑ γ : AddChar G ℂ,
        ‖paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0) γ‖ *
          ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ‖)
      ≤ (Fintype.card G : ℝ)⁻¹ * ((#B : ℝ)⁻¹ *
          ((Fintype.card G : ℝ) * Real.sqrt (#S : ℝ) * Real.sqrt (#B : ℝ))) := by gcongr
    _ = ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)) *
          (Real.sqrt (#S : ℝ) * (Real.sqrt (#B : ℝ) / (#B : ℝ))) := by ring
    _ = Real.sqrt (#S : ℝ) / Real.sqrt (#B : ℝ) := by
        rw [inv_mul_cancel₀ hG_pos.ne', one_mul, hdiv, div_eq_mul_inv]

private lemma card_tuple_zero_mem_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 2 ≤ s) (i0 : Fin s) (Z : Finset G) :
    (#(((Finset.univ : Finset (Fin s → G)).filter fun v ↦ ∑ i, v i = 0).filter
        fun v ↦ v i0 ∈ Z) : ℝ) ≤ (#Z : ℝ) * (Fintype.card G : ℝ) ^ (s - 2) := by
  have hj0 : ∃ j0 : Fin s, j0 ≠ i0 := by
    by_cases h0 : i0 = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨j0, hj0⟩ := hj0
  let ι := {j : Fin s // j ≠ i0 ∧ j ≠ j0}
  have hcard_ι : Fintype.card ι = s - 2 := by
    have heq : Fintype.card ι = #((Finset.univ.erase i0).erase j0) := by
      rw [Fintype.card_of_subtype ((Finset.univ.erase i0).erase j0)]
      intro j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hinj : Finset.card
      (((Finset.univ : Finset (Fin s → G)).filter fun v ↦ ∑ i, v i = 0).filter
        fun v ↦ v i0 ∈ Z) ≤ #(Z ×ˢ (Finset.univ : Finset (ι → G))) := by
    refine Finset.card_le_card_of_injOn (fun v ↦ (v i0, fun j : ι ↦ v j.1)) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_product.mpr ⟨hv.2, Finset.mem_univ _⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hi0_eq : v₁ i0 = v₂ i0 := congrArg Prod.fst heq
      have hrest_eq : ∀ j : Fin s, j ≠ j0 → v₁ j = v₂ j := fun j hjj0 ↦ by
        by_cases hji0 : j = i0
        · exact hji0 ▸ hi0_eq
        · exact congrFun (congrArg Prod.snd heq) ⟨j, hji0, hjj0⟩
      have hsum1 := Finset.add_sum_erase (Finset.univ : Finset (Fin s)) v₁ (Finset.mem_univ j0)
      have hsum2 := Finset.add_sum_erase (Finset.univ : Finset (Fin s)) v₂ (Finset.mem_univ j0)
      rw [hv₁.1] at hsum1
      rw [hv₂.1] at hsum2
      have herase : ∑ j ∈ Finset.univ.erase j0, v₁ j = ∑ j ∈ Finset.univ.erase j0, v₂ j :=
        Finset.sum_congr rfl fun j hj ↦ hrest_eq j (Finset.mem_erase.mp hj).1
      have hsum12 : v₁ j0 + ∑ j ∈ Finset.univ.erase j0, v₁ j =
          v₂ j0 + ∑ j ∈ Finset.univ.erase j0, v₂ j := hsum1.trans hsum2.symm
      rw [herase] at hsum12
      have hj0_eq : v₁ j0 = v₂ j0 := add_right_cancel hsum12
      ext j
      by_cases hjj0 : j = j0
      · exact hjj0 ▸ hj0_eq
      · exact hrest_eq j hjj0
  have hcast : (#(((Finset.univ : Finset (Fin s → G)).filter fun v ↦ ∑ i, v i = 0).filter
      fun v ↦ v i0 ∈ Z) : ℝ) ≤ (#(Z ×ˢ (Finset.univ : Finset (ι → G))) : ℝ) :=
    Nat.cast_le.mpr hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_ι, Nat.cast_mul,
    Nat.cast_pow] at hcast
  exact hcast

private lemma sum_prod_add_indicator_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 2 ≤ s) (f : Fin s → G → ℝ)
    (hf0 : ∀ i x, 0 ≤ f i x) (hf1 : ∀ i x, f i x ≤ 1)
    (Z : Fin s → Finset G)
    {M cZ : ℝ} (hM : ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
      ∏ i : Fin s, f i (v i) ≤ M)
    (hcZ : ∀ i : Fin s, (#(Z i) : ℝ) ≤ cZ) :
    ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
        ∏ i : Fin s, (f i (v i) + if v i ∈ Z i then 1 else 0) ≤
      M + (2 : ℝ) ^ s * cZ * (Fintype.card G : ℝ) ^ (s - 2) := by
  let T : Finset (Fin s → G) :=
    (Finset.univ : Finset (Fin s → G)).filter fun v ↦ ∑ i, v i = 0
  have hexp : ∀ v : Fin s → G,
      (∏ i : Fin s, (f i (v i) + if v i ∈ Z i then (1 : ℝ) else 0)) =
        ∑ S ∈ (Finset.univ : Finset (Fin s)).powerset,
          (∏ i ∈ S, f i (v i)) *
            (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0) := fun v ↦ by
    simp only [Finset.prod_add]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have huniv_mem : (Finset.univ : Finset (Fin s)) ∈
      (Finset.univ : Finset (Fin s)).powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  rw [← Finset.add_sum_erase _ _ huniv_mem]
  have hmain : ∑ v ∈ T, (∏ i ∈ Finset.univ, f i (v i)) *
      (∏ i ∈ Finset.univ \ Finset.univ, if v i ∈ Z i then (1 : ℝ) else 0) ≤ M := by
    simpa only [Finset.sdiff_self, Finset.prod_empty, mul_one] using hM
  have hrem : ∀ S ∈ (Finset.univ : Finset (Fin s)).powerset.erase Finset.univ,
      ∑ v ∈ T, (∏ i ∈ S, f i (v i)) *
        (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0) ≤
      cZ * (Fintype.card G : ℝ) ^ (s - 2) := fun S hS ↦ by
    have hne : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
    have hdiff_ne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.eq_univ_iff_forall.mpr fun i ↦ hempty (Finset.mem_univ i))
    obtain ⟨i0, hi0⟩ := hdiff_ne
    have hpt : ∀ v ∈ T, (∏ i ∈ S, f i (v i)) *
        (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0) ≤
        if v i0 ∈ Z i0 then (1 : ℝ) else 0 := fun v _ ↦ by
      have hf_prod : ∏ i ∈ S, f i (v i) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun i _ ↦ hf0 i (v i)) fun i _ ↦ hf1 i (v i)).trans_eq
          Finset.prod_const_one
      have hz_prod : ∏ i ∈ Finset.univ \ S, (if v i ∈ Z i then (1 : ℝ) else 0) ≤
          if v i0 ∈ Z i0 then (1 : ℝ) else 0 := by
        rw [← Finset.mul_prod_erase (Finset.univ \ S)
          (fun i ↦ if v i ∈ Z i then (1 : ℝ) else 0) hi0]
        have htail : ∏ i ∈ (Finset.univ \ S).erase i0,
            (if v i ∈ Z i then (1 : ℝ) else 0) ≤ 1 :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num)
            fun _ _ ↦ by split_ifs <;> norm_num).trans_eq Finset.prod_const_one
        exact mul_le_of_le_one_right (by split_ifs <;> norm_num) htail
      have hf_nn : 0 ≤ ∏ i ∈ S, f i (v i) := Finset.prod_nonneg fun i _ ↦ hf0 i (v i)
      calc (∏ i ∈ S, f i (v i)) *
            (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0)
          ≤ 1 * (if v i0 ∈ Z i0 then (1 : ℝ) else 0) :=
            mul_le_mul hf_prod hz_prod
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) zero_le_one
        _ = if v i0 ∈ Z i0 then (1 : ℝ) else 0 := one_mul _
    calc ∑ v ∈ T, (∏ i ∈ S, f i (v i)) *
          (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0)
        ≤ ∑ v ∈ T, if v i0 ∈ Z i0 then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = (#(T.filter fun v ↦ v i0 ∈ Z i0) : ℝ) := by rw [Finset.sum_boole]
      _ ≤ (#(Z i0) : ℝ) * (Fintype.card G : ℝ) ^ (s - 2) :=
          card_tuple_zero_mem_le hs i0 (Z i0)
      _ ≤ cZ * (Fintype.card G : ℝ) ^ (s - 2) := by gcongr; exact hcZ i0
  have hcard_erase : (#((Finset.univ : Finset (Fin s)).powerset.erase Finset.univ) : ℝ) ≤
      (2 : ℝ) ^ s := by
    have hnat : #((Finset.univ : Finset (Fin s)).powerset.erase Finset.univ) ≤ 2 ^ s :=
      (Finset.card_erase_le).trans
        (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin])
    exact_mod_cast hnat
  have hsum_rem : ∑ S ∈ (Finset.univ : Finset (Fin s)).powerset.erase Finset.univ,
      ∑ v ∈ T, (∏ i ∈ S, f i (v i)) *
        (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ s * cZ * (Fintype.card G : ℝ) ^ (s - 2) := by
    calc ∑ S ∈ (Finset.univ : Finset (Fin s)).powerset.erase Finset.univ,
          ∑ v ∈ T, (∏ i ∈ S, f i (v i)) *
            (∏ i ∈ Finset.univ \ S, if v i ∈ Z i then (1 : ℝ) else 0)
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin s)).powerset.erase Finset.univ,
            cZ * (Fintype.card G : ℝ) ^ (s - 2) := Finset.sum_le_sum hrem
      _ = (#((Finset.univ : Finset (Fin s)).powerset.erase Finset.univ) : ℝ) *
            (cZ * (Fintype.card G : ℝ) ^ (s - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ s * (cZ * (Fintype.card G : ℝ) ^ (s - 2)) := by
          gcongr
          have hcZ_nn : 0 ≤ cZ := le_trans (Nat.cast_nonneg _) (hcZ ⟨0, by omega⟩)
          positivity
      _ = (2 : ℝ) ^ s * cZ * (Fintype.card G : ℝ) ^ (s - 2) := by ring
  linarith

private lemma exists_good_shift
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hB : B.Nonempty) (f : G → ℝ)
    (hf_eq : ∀ x : G, (#B : ℝ) * f x = ∑ a ∈ A, if x - a ∈ B then (1 : ℝ) else 0)
    (thr bound : ℝ)
    (hsum_f : ∑ x ∈ Finset.univ.filter (fun x : G ↦ f x < thr), f x ≤ bound) :
    ∃ b ∈ B, (#(A.filter fun a ↦ f (a + b) < thr) : ℝ) ≤ bound := by
  have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let Ab : G → Finset G := fun b ↦ A.filter fun a ↦ f (a + b) < thr
  obtain ⟨b_0, hb_mem, hb_min⟩ := Finset.exists_min_image B (fun b ↦ #(Ab b)) hB
  refine ⟨b_0, hb_mem, ?_⟩
  have havg : (#B : ℝ) * (#(Ab b_0) : ℝ) ≤ ∑ b ∈ B, (#(Ab b) : ℝ) := by
    calc (#B : ℝ) * (#(Ab b_0) : ℝ)
        = ∑ _b ∈ B, (#(Ab b_0) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ B, (#(Ab b) : ℝ) := Finset.sum_le_sum fun b hb ↦ by exact_mod_cast hb_min b hb
  have hsum_Ab : ∑ b ∈ B, (#(Ab b) : ℝ) =
      (#B : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : G ↦ f x < thr), f x := by
    calc ∑ b ∈ B, (#(Ab b) : ℝ)
        = ∑ b ∈ B, ∑ a ∈ A, if f (a + b) < thr then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp [Ab]
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
      _ = ∑ a ∈ A, ∑ b ∈ B, if f (a + b) < thr then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ a ∈ A, ∑ x : G,
            (if f x < thr then (1 : ℝ) else 0) * (if x - a ∈ B then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have h1 : ∑ b ∈ B, (if f (a + b) < thr then (1 : ℝ) else 0) =
              ∑ b : G, (if f (a + b) < thr then (1 : ℝ) else 0) *
                (if b ∈ B then (1 : ℝ) else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · exact Finset.sum_congr rfl fun b hb ↦ by simp [hb]
            · intro b _ hbB; simp [hbB]
          rw [h1]
          exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b ↦ by
            change (if f (a + b) < thr then (1 : ℝ) else 0) * (if b ∈ B then 1 else 0) =
              (if f (a + b) < thr then (1 : ℝ) else 0) * (if (a + b) - a ∈ B then 1 else 0)
            rw [add_sub_cancel_left]
      _ = ∑ x : G, (if f x < thr then (1 : ℝ) else 0) *
            ∑ a ∈ A, (if x - a ∈ B then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ x : G, (if f x < thr then (1 : ℝ) else 0) * ((#B : ℝ) * f x) := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [← hf_eq x]
      _ = (#B : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : G ↦ f x < thr), f x := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hfx : f x < thr <;> simp [hfx]
  have hmul_le : (#B : ℝ) * (#(Ab b_0) : ℝ) ≤ (#B : ℝ) * bound :=
    havg.trans (hsum_Ab ▸ mul_le_mul_of_nonneg_left hsum_f hB_pos.le)
  exact le_of_mul_le_mul_left hmul_le hB_pos

private lemma semchankau_wrapping_zero
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {s : ℕ} (hs : 3 ≤ s) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (A : Fin s → Finset G) (hA_dense : ∀ i : Fin s, δ * (Fintype.card G : ℝ) ≤ #(A i))
    (hA_conv : (Finset.tupleAddConvolution A 0 : ℝ) < ε * (Fintype.card G : ℝ) ^ (s - 1)) :
    ∃ (τ : Fin s → ℝ) (d : Fin s → ℕ) (W Y : Fin s → Finset G) (b : G),
      (∀ i : Fin s, 0 < τ i ∧ τ i < 1 ∧ 1 ≤ d i) ∧
      (∀ i : Fin s, AddChar.IsArcWrapper (τ i) (d i) (W i)) ∧
      (∀ i : Fin s,
        (1 / 800 : ℝ) * ε ^ ((2 * (s : ℝ))⁻¹) * δ ^ (1 / 2 : ℝ) *
          ε ^ (Nat.ceil (ε⁻¹ ^ 2) : ℝ) ≤ τ i) ∧
      (∀ i : Fin s, (d i : ℝ) ≤ 2 * (τ i)⁻¹ ^ 2 * Real.log (10 / ε)) ∧
      (∀ i : Fin s,
        (#(Y i) : ℝ) ≤ 1 * ε ^ ((2 * (s : ℝ))⁻¹) * (Fintype.card G : ℝ)) ∧
      (∀ i : Fin s, A i \ Y i ⊆ W i) ∧
      (Finset.tupleAddConvolution W b : ℝ) ≤
        ((40 : ℝ) ^ s * (9 * (s : ℝ) + (2 : ℝ) ^ s)) * δ⁻¹ ^ s * ε ^ (1 / 2 : ℝ) *
          (Fintype.card G : ℝ) ^ (s - 1) := by
  let i0 : Fin s := ⟨0, by omega⟩
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG_sq : (Fintype.card G : ℝ) =
      Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G : ℝ) :=
    (Real.mul_self_sqrt hG_pos.le).symm
  have hA_pos : ∀ i : Fin s, (0 : ℝ) < (#(A i) : ℝ) := fun i ↦
    lt_of_lt_of_le (mul_pos hδ0 hG_pos) (hA_dense i)
  let n : ℕ := Nat.ceil (ε⁻¹ ^ 2)
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hsqrt_n_inv : (Real.sqrt n)⁻¹ ≤ ε := by
    have hle_n : ε⁻¹ ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
    have hle_sqrt : ε⁻¹ ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hle_n
    calc (Real.sqrt n)⁻¹ ≤ (ε⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hε0) hle_sqrt
      _ = ε := inv_inv ε
  let q : ℝ := Real.log (10 / ε)
  have hq : 2 < q := by
    have hexp2 : Real.exp 2 < 10 / ε := by
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h10 : (10 : ℝ) ≤ 10 / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
      nlinarith [Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp2
  have hexp_q : Real.exp (-q) = ε / 10 := by
    dsimp [q]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let α : ℝ := ε ^ ((2 * (s : ℝ))⁻¹)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hε0 _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one hε0.le hε1 (by positivity)
  have hε_le_α : ε ≤ α := by
    have hexp_le : (2 * (s : ℝ))⁻¹ ≤ 1 := by
      have hs1 : (1 : ℝ) ≤ 2 * (s : ℝ) := by
        have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith
      exact inv_le_one_of_one_le₀ hs1
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ ((2 * (s : ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hexp_le
  have hα_pow : α ^ s = ε ^ (1 / 2 : ℝ) := by
    have hs_ne : (s : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast α s]
    dsimp [α]
    rw [← Real.rpow_mul hε0.le, show (2 * (s : ℝ))⁻¹ * (s : ℝ) = 1 / 2 by field_simp [hs_ne]]
  set Γ : Finset (AddChar G ℂ) := Finset.univ.filter fun γ : AddChar G ℂ ↦
    (Fintype.card G : ℝ) / Real.sqrt n <
      ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖
  have hΓ_card : #Γ ≤ n := card_bohrFilter_le (A i0) hn_pos
  set B : Finset G := AddChar.angleBohrFinset Γ ε
  have hB_card : ε ^ n * (Fintype.card G : ℝ) ≤ (#B : ℝ) := by
    have htv := AddChar.card_angleBohrFinset_ge Γ hε0 hε1
    have hpow : ε ^ n ≤ ε ^ #Γ := by
      rw [← Real.rpow_natCast ε n, ← Real.rpow_natCast ε #Γ]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by exact_mod_cast hΓ_card)
    exact (mul_le_mul_of_nonneg_right hpow hG_pos.le).trans htv
  have hB_pos : (0 : ℝ) < (#B : ℝ) :=
    lt_of_lt_of_le (mul_pos (pow_pos hε0 n) hG_pos) hB_card
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)
  have hB_gamma : ∀ γ ∈ Γ,
      ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ - (#B : ℂ)‖ ≤
        2 * Real.pi * ε * (#B : ℝ) := fun γ hγ ↦ by
    rw [paperHat_indicator B γ]
    exact AddChar.norm_sum_angleBohrFinset_sub_card_le hγ
  set f : Fin s → G → ℝ := fun i x ↦
    (#B : ℝ)⁻¹ * ∑ y : G, (if y ∈ A i then (1 : ℝ) else 0) *
      (if x - y ∈ B then (1 : ℝ) else 0)
  set fC : Fin s → G → ℂ := fun i x ↦ (f i x : ℂ)
  have hfC_eq : ∀ i x, fC i x = (#B : ℂ)⁻¹ *
      paperConvG (fun y ↦ if y ∈ A i then 1 else 0)
        (fun y ↦ if y ∈ B then 1 else 0) x := fun i x ↦ by
    simp only [fC, f, paperConvG_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x ↦ by
    dsimp [f]
    exact mul_nonneg (inv_nonneg.mpr hB_pos.le)
      (Finset.sum_nonneg fun y _ ↦ by split_ifs <;> norm_num)
  have hf1 : ∀ i x, f i x ≤ 1 := fun i x ↦ by
    dsimp [f]
    have hsum : ∑ y : G, (if y ∈ A i then (1 : ℝ) else 0) * (if x - y ∈ B then (1 : ℝ) else 0) ≤
        (#B : ℝ) := by
      calc ∑ y : G, (if y ∈ A i then (1 : ℝ) else 0) * (if x - y ∈ B then (1 : ℝ) else 0)
          ≤ ∑ y : G, (if x - y ∈ B then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun y _ ↦ by split_ifs <;> norm_num
        _ = ∑ z : G, (if z ∈ B then (1 : ℝ) else 0) :=
            Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ rfl
        _ = (#B : ℝ) := by simp
    calc (#B : ℝ)⁻¹ * ∑ y : G, (if y ∈ A i then (1 : ℝ) else 0) *
            (if x - y ∈ B then (1 : ℝ) else 0)
        ≤ (#B : ℝ)⁻¹ * (#B : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB_pos.le)
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  have hf_l1 : ∀ i : Fin s,
      paperL1Norm (paperHat (fC i)) ≤ Real.sqrt (#(A i) : ℝ) / Real.sqrt (#B : ℝ) := fun i ↦ by
    have hfun : fC i = fun x ↦ (#B : ℂ)⁻¹ *
        paperConvG (fun y ↦ if y ∈ A i then 1 else 0)
          (fun y ↦ if y ∈ B then 1 else 0) x := funext (hfC_eq i)
    rw [hfun]
    exact paperL1Norm_conv_le (A i) hB_ne
  set η : Fin s → ℝ := fun i ↦ α * (#(A i) : ℝ) / (20 * (Fintype.card G : ℝ))
  set τ : Fin s → ℝ := fun i ↦
    α * Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) / (800 * (Fintype.card G : ℝ))
  have hη_pos : ∀ i : Fin s, 0 < η i := fun i ↦ div_pos (mul_pos hα_pos (hA_pos i)) (by positivity)
  have hη_le : ∀ i : Fin s, η i ≤ 1 / 20 := fun i ↦ by
    dsimp [η]
    have hA_le : (#(A i) : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Finset.card_le_univ (A i)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hα_le1 hA_le (Nat.cast_nonneg _) zero_le_one]
  have hτ_pos : ∀ i : Fin s, 0 < τ i := fun i ↦
    div_pos (mul_pos (mul_pos hα_pos (Real.sqrt_pos.mpr (hA_pos i))) (Real.sqrt_pos.mpr hB_pos))
      (by positivity)
  have hτ_lt : ∀ i : Fin s, τ i < 1 := fun i ↦ by
    dsimp [τ]
    have hA_sq : Real.sqrt (#(A i) : ℝ) ≤ Real.sqrt (Fintype.card G : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_univ (A i))
    have hB_sq : Real.sqrt (#B : ℝ) ≤ Real.sqrt (Fintype.card G : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_univ B)
    have hprod : Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) ≤ (Fintype.card G : ℝ) :=
      (mul_le_mul hA_sq hB_sq (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hG_pos.le)
    have hnum : α * Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) ≤ (Fintype.card G : ℝ) := by
      rw [mul_assoc]
      calc α * (Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ))
          ≤ 1 * (Fintype.card G : ℝ) :=
            mul_le_mul hα_le1 hprod (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              zero_le_one
        _ = (Fintype.card G : ℝ) := one_mul _
    rw [div_lt_one (by positivity)]
    linarith
  have hτ_lb : ∀ i : Fin s,
      (1 / 800 : ℝ) * α * δ ^ (1 / 2 : ℝ) * ε ^ (n : ℝ) ≤ τ i := fun i ↦ by
    have hA_rt : Real.sqrt δ * Real.sqrt (Fintype.card G : ℝ) ≤ Real.sqrt (#(A i) : ℝ) := by
      rw [← Real.sqrt_mul hδ0.le]
      exact Real.sqrt_le_sqrt (hA_dense i)
    have hB_rt : ε ^ n * Real.sqrt (Fintype.card G : ℝ) ≤ Real.sqrt (#B : ℝ) := by
      have hpow_le1 : ε ^ n ≤ 1 := pow_le_one₀ hε0.le hε1
      have hpow_sq : ε ^ n ≤ Real.sqrt (ε ^ n) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_of_le_one_left (pow_nonneg hε0.le n) hpow_le1
      have hB_rt0 : Real.sqrt (ε ^ n) * Real.sqrt (Fintype.card G : ℝ) ≤ Real.sqrt (#B : ℝ) := by
        rw [← Real.sqrt_mul (pow_nonneg hε0.le n)]
        exact Real.sqrt_le_sqrt hB_card
      exact (mul_le_mul_of_nonneg_right hpow_sq (Real.sqrt_nonneg _)).trans hB_rt0
    have hrt_prod : Real.sqrt δ * ε ^ n * (Fintype.card G : ℝ) ≤
        Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) := by
      calc Real.sqrt δ * ε ^ n * (Fintype.card G : ℝ)
          = Real.sqrt δ * ε ^ n * (Real.sqrt (Fintype.card G : ℝ) *
              Real.sqrt (Fintype.card G : ℝ)) := by rw [Real.mul_self_sqrt hG_pos.le]
        _ = (Real.sqrt δ * Real.sqrt (Fintype.card G : ℝ)) *
              (ε ^ n * Real.sqrt (Fintype.card G : ℝ)) := by ring
        _ ≤ Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) :=
            mul_le_mul hA_rt hB_rt (by positivity) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_eq_rpow δ, Real.rpow_natCast ε n]
    dsimp [τ]
    rw [le_div_iff₀ (by positivity)]
    calc (1 / 800 : ℝ) * α * Real.sqrt δ * ε ^ n * (800 * (Fintype.card G : ℝ))
        = α * (Real.sqrt δ * ε ^ n * (Fintype.card G : ℝ)) := by ring
      _ ≤ α * (Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ)) :=
          mul_le_mul_of_nonneg_left hrt_prod hα_pos.le
      _ = α * Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) := by ring
  have hδ_half : ∀ i : Fin s,
      20 * paperL1Norm (paperHat (fC i)) * τ i ≤ η i / 2 := fun i ↦ by
    have hsqrt_B : (Real.sqrt (#B : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
    calc 20 * paperL1Norm (paperHat (fC i)) * τ i
        ≤ 20 * (Real.sqrt (#(A i) : ℝ) / Real.sqrt (#B : ℝ)) * τ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf_l1 i) (by norm_num))
            (hτ_pos i).le
      _ = 20 * (Real.sqrt (#(A i) : ℝ) / Real.sqrt (#B : ℝ)) *
            (α * Real.sqrt (#(A i) : ℝ) * Real.sqrt (#B : ℝ) / (800 * (Fintype.card G : ℝ))) := rfl
      _ = (20 / 800 : ℝ) * α * (Real.sqrt (#(A i) : ℝ) * Real.sqrt (#(A i) : ℝ)) *
            (Real.sqrt (#B : ℝ) / Real.sqrt (#B : ℝ)) / (Fintype.card G : ℝ) := by ring
      _ = α * (Real.sqrt (#(A i) : ℝ) * Real.sqrt (#(A i) : ℝ)) /
            (40 * (Fintype.card G : ℝ)) := by
          rw [div_self hsqrt_B, mul_one]; ring
      _ = α * (#(A i) : ℝ) / (40 * (Fintype.card G : ℝ)) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = η i / 2 := by dsimp [η]; ring
  have hwrap : ∀ i : Fin s, ∃ (d_i : ℕ) (V_i Z_i : Finset G),
      1 ≤ d_i ∧ (d_i : ℝ) ≤ 2 * (τ i)⁻¹ ^ 2 * q ∧
      (#Z_i : ℝ) ≤ (ε / 10) * (Fintype.card G : ℝ) ∧
      AddChar.IsArcWrapper (τ i) d_i V_i ∧
      paperSublevel (f i) (η i + 20 * paperL1Norm (paperHat (fC i)) * τ i)
          (1 + 20 * paperL1Norm (paperHat (fC i)) * τ i) \ Z_i ⊆ V_i \ Z_i ∧
      V_i \ Z_i ⊆
        paperSublevel (f i) (η i - 20 * paperL1Norm (paperHat (fC i)) * τ i)
          (1 + 60 * paperL1Norm (paperHat (fC i)) * τ i) \ Z_i := fun i ↦ by
    obtain ⟨d_i, γ_i, P_i, Z_i, hd1, hd_le, _, _, hZ_le, happrox⟩ :=
      lem2_1_wrapper_approx (f i) (hτ_pos i) (hτ_lt i) hq
    let δ_i : ℝ := 20 * paperL1Norm (paperHat (fC i)) * τ i
    have hℓ_lt : η i < 1 + 2 * δ_i := by
      have h1 : η i ≤ 1 / 20 := hη_le i
      have h2 : 0 ≤ δ_i :=
        mul_nonneg (mul_nonneg (by norm_num) (paperL1Norm_nonneg _)) (hτ_pos i).le
      linarith
    obtain ⟨X_i, hW_i, hsub1, hsub2⟩ := happrox (hη_pos i).le hℓ_lt
    let V_i : Finset G := X_i.biUnion fun v ↦ AddChar.arcBohrCell γ_i (fun _ ↦ P_i) v
    have hsub1' : paperSublevel (f i) (η i + δ_i) (1 + δ_i) \ Z_i ⊆ V_i \ Z_i := by
      have heq : 1 + 2 * δ_i - δ_i = 1 + δ_i := by ring
      change paperSublevel (f i) (η i + δ_i) (1 + 2 * δ_i - δ_i) \ Z_i ⊆ V_i \ Z_i at hsub1
      rwa [heq] at hsub1
    have hsub2' : V_i \ Z_i ⊆ paperSublevel (f i) (η i - δ_i) (1 + 3 * δ_i) \ Z_i := by
      have heq : 1 + 2 * δ_i + δ_i = 1 + 3 * δ_i := by ring
      change V_i \ Z_i ⊆ paperSublevel (f i) (η i - δ_i) (1 + 2 * δ_i + δ_i) \ Z_i at hsub2
      rwa [heq] at hsub2
    have h3 : 3 * δ_i = 60 * paperL1Norm (paperHat (fC i)) * τ i := by
      dsimp [δ_i]; ring
    rw [h3] at hsub2'
    refine ⟨d_i, V_i, Z_i, hd1, ?_, ?_, hW_i, hsub1', hsub2'⟩
    · have hsq_eq : 2 * q / (τ i) ^ 2 = 2 * (τ i)⁻¹ ^ 2 * q := by
        rw [inv_pow, div_eq_mul_inv]; ring
      rwa [← hsq_eq]
    · rwa [hexp_q] at hZ_le
  choose d V Z hd1 hd_le hZ_le hV_wrap hsub_lo hsub_hi using hwrap
  have hV_pt : ∀ (i : Fin s) (x : G),
      (if x ∈ V i then (1 : ℝ) else 0) ≤
        2 * (η i)⁻¹ * (f i x + if x ∈ Z i then (1 : ℝ) else 0) := fun i x ↦ by
    by_cases hxV : x ∈ V i
    · by_cases hxZ : x ∈ Z i
      · have h2η : 1 ≤ 2 * (η i)⁻¹ := by
          have h1 : η i ≤ 1 / 20 := hη_le i
          have h2 : (20 : ℝ) ≤ (η i)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) (hη_pos i), ← one_div]; exact h1
          linarith
        simp only [hxV, hxZ, ↓reduceIte]
        have hf_nn : 0 ≤ f i x := hf0 i x
        nlinarith
      · have hmem : x ∈ V i \ Z i := Finset.mem_sdiff.mpr ⟨hxV, hxZ⟩
        have hsub := hsub_hi i hmem
        rw [Finset.mem_sdiff, mem_paperSublevel_iff] at hsub
        have hlo : η i / 2 ≤ f i x := by linarith [hsub.1.1, hδ_half i]
        simp only [hxV, hxZ, ↓reduceIte, add_zero]
        have hinv : 1 ≤ 2 * (η i)⁻¹ * (η i / 2) := by
          rw [show 2 * (η i)⁻¹ * (η i / 2) = (η i)⁻¹ * η i by ring,
            inv_mul_cancel₀ (hη_pos i).ne']
        exact hinv.trans
          (mul_le_mul_of_nonneg_left hlo (mul_nonneg zero_le_two (inv_nonneg.mpr (hη_pos i).le)))
    · simp only [hxV, ↓reduceIte]
      have hf_nn : 0 ≤ f i x := hf0 i x
      have hη_nn : 0 ≤ (η i)⁻¹ := inv_nonneg.mpr (hη_pos i).le
      have hite_nn : (0 : ℝ) ≤ if x ∈ Z i then 1 else 0 := by split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg zero_le_two hη_nn) (add_nonneg hf_nn hite_nn)
  have hmain_f : ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
      ∏ i : Fin s, f i (v i) ≤ (9 * (s : ℝ)) * ε * (Fintype.card G : ℝ) ^ (s - 1) := by
    let S_f : ℝ := ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
      ∏ i : Fin s, f i (v i)
    have hS_eq : (S_f : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ γ : AddChar G ℂ, ∏ i : Fin s, paperHat (fC i) γ := by
      rw [← sum_prod_tuple_zero_eq_paperHat fC]
      simp only [S_f, Complex.ofReal_sum, Complex.ofReal_prod]; rfl
    have hA_eq : (Finset.tupleAddConvolution A 0 : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ γ : AddChar G ℂ,
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ := by
      have h1 : (Finset.tupleAddConvolution A 0 : ℂ) =
          ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
            ∏ i : Fin s, (if v i ∈ A i then (1 : ℂ) else 0) := by
        have hr := congrArg (fun x : ℝ ↦ (x : ℂ))
          (Finset.tupleFunAddConvolution_indicator A 0)
        rw [Finset.tupleFunAddConvolution_def] at hr
        push_cast at hr
        rw [← hr]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [h1]
      exact sum_prod_tuple_zero_eq_paperHat (fun i x ↦ if x ∈ A i then (1 : ℂ) else 0)
    have hsplit : (S_f : ℂ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (fC i) γ +
        (Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ) +
        (Finset.tupleAddConvolution A 0 : ℂ) -
        (Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ,
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ := by
      have hpart : ∀ h : AddChar G ℂ → ℂ,
          ∑ γ : AddChar G ℂ, h γ = (∑ γ ∈ Γ, h γ) + ∑ γ ∈ Finset.univ \ Γ, h γ := fun h ↦
        (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
      rw [hS_eq, hA_eq, hpart _, hpart _, Finset.sum_sub_distrib]
      ring
    have hΓ_bound : ∀ γ ∉ Γ,
        ‖paperHat (fun x : G ↦ if x ∈ A i0 then (1 : ℂ) else 0) γ‖ ≤
          (Fintype.card G : ℝ) / Real.sqrt n := fun γ hγ ↦ by
      by_contra hlt; push Not at hlt
      exact hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hf_hat_le : ∀ (i : Fin s) (γ : AddChar G ℂ),
        ‖paperHat (fC i) γ‖ ≤
          ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ := fun i γ ↦ by
      have hsmul : paperHat (fC i) γ = (#B : ℂ)⁻¹ *
          paperHat (paperConvG (fun y ↦ if y ∈ A i then 1 else 0)
            (fun y ↦ if y ∈ B then 1 else 0)) γ := by
        simp only [paperHat_apply, fC, hfC_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsmul, paperHat_convG, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc (#B : ℝ)⁻¹ * (‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ *
            ‖paperHat (fun x : G ↦ if x ∈ B then (1 : ℂ) else 0) γ‖)
          ≤ (#B : ℝ)⁻¹ * (‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ *
              (#B : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_paperHat_indicator_le B γ) (norm_nonneg _))
              (inv_nonneg.mpr hB_pos.le)
        _ = ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖ := by
            rw [mul_comm _ (#B : ℝ), ← mul_assoc, inv_mul_cancel₀ hB_pos.ne', one_mul]
    have hcompl_bound : ∀ g : Fin s → G → ℂ,
        (∀ i γ, ‖paperHat (g i) γ‖ ≤
          ‖paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ‖) →
        ‖(Fintype.card G : ℂ)⁻¹ *
            ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (g i) γ‖ ≤
          ε * (Fintype.card G : ℝ) ^ (s - 1) := fun g hg ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have h1 : ‖∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (g i) γ‖ ≤
          ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, ‖paperHat (g i) γ‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_prod _ _)
      have h2 := (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hG_pos.le)).trans
        (norm_sum_compl_prod_paperHat_le hs A Γ hΓ_bound g hg)
      have h3 : (Fintype.card G : ℝ) ^ (s - 1) / Real.sqrt n ≤
          ε * (Fintype.card G : ℝ) ^ (s - 1) := by
        rw [div_eq_mul_inv, mul_comm _ (Real.sqrt n)⁻¹]
        exact mul_le_mul_of_nonneg_right hsqrt_n_inv (by positivity)
      exact h2.trans h3
    have ht1 := hcompl_bound fC hf_hat_le
    have ht2 : ‖(Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ)‖ ≤
        2 * Real.pi * (s : ℝ) * ε * (Fintype.card G : ℝ) ^ (s - 1) := by
      have hmem := norm_sum_mem_prod_paperHat_diff_le hs A hB_ne Γ hε0.le hB_gamma
      simpa only [fC, hfC_eq] using hmem
    have ht3 : ‖(Finset.tupleAddConvolution A 0 : ℂ)‖ ≤ ε * (Fintype.card G : ℝ) ^ (s - 1) := by
      rw [Complex.norm_natCast]
      exact hA_conv.le
    have ht4 := hcompl_bound (fun i x ↦ if x ∈ A i then (1 : ℂ) else 0) fun _ _ ↦ le_rfl
    have hS_norm : S_f ≤ ‖(S_f : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self S_f
    have htri : ‖(S_f : ℂ)‖ ≤ (3 + 2 * Real.pi * (s : ℝ)) * ε * (Fintype.card G : ℝ) ^ (s - 1) := by
      rw [hsplit]
      have h1 := norm_sub_le
        ((Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (fC i) γ +
          (Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
            ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ) +
          (Finset.tupleAddConvolution A 0 : ℂ))
        ((Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ,
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ)
      have h2 := norm_add_le
        ((Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (fC i) γ +
          (Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
            ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ))
        (Finset.tupleAddConvolution A 0 : ℂ)
      have h3 := norm_add_le
        ((Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Finset.univ \ Γ, ∏ i : Fin s, paperHat (fC i) γ)
        ((Fintype.card G : ℂ)⁻¹ * ∑ γ ∈ Γ, (∏ i : Fin s, paperHat (fC i) γ -
          ∏ i : Fin s, paperHat (fun x : G ↦ if x ∈ A i then (1 : ℂ) else 0) γ))
      linarith
    have hpi : 3 + 2 * Real.pi * (s : ℝ) ≤ 9 * (s : ℝ) := by
      have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith [Real.pi_le_four]
    calc S_f ≤ ‖(S_f : ℂ)‖ := hS_norm
      _ ≤ (3 + 2 * Real.pi * (s : ℝ)) * ε * (Fintype.card G : ℝ) ^ (s - 1) := htri
      _ ≤ (9 * (s : ℝ)) * ε * (Fintype.card G : ℝ) ^ (s - 1) := by gcongr
  have hsum_V : (Finset.tupleAddConvolution V 0 : ℝ) ≤
      ((40 : ℝ) ^ s * (9 * (s : ℝ) + (2 : ℝ) ^ s)) * δ⁻¹ ^ s * ε ^ (1 / 2 : ℝ) *
        (Fintype.card G : ℝ) ^ (s - 1) := by
    have hZ_bound : ∀ i : Fin s, (#(Z i) : ℝ) ≤ ε * (Fintype.card G : ℝ) := fun i ↦
      (hZ_le i).trans (by nlinarith)
    have hadd_fZ := sum_prod_add_indicator_le (by omega : 2 ≤ s) f hf0 hf1 Z hmain_f hZ_bound
    have hpow_G : (2 : ℝ) ^ s * (ε * (Fintype.card G : ℝ)) * (Fintype.card G : ℝ) ^ (s - 2) =
        (2 : ℝ) ^ s * ε * (Fintype.card G : ℝ) ^ (s - 1) := by
      have h1 : (Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (s - 2) =
          (Fintype.card G : ℝ) ^ (s - 1) := by
        rw [← pow_succ' (Fintype.card G : ℝ) (s - 2)]
        congr 1; omega
      calc (2 : ℝ) ^ s * (ε * (Fintype.card G : ℝ)) * (Fintype.card G : ℝ) ^ (s - 2)
          = (2 : ℝ) ^ s * ε * ((Fintype.card G : ℝ) * (Fintype.card G : ℝ) ^ (s - 2)) := by ring
        _ = (2 : ℝ) ^ s * ε * (Fintype.card G : ℝ) ^ (s - 1) := by rw [h1]
    rw [hpow_G] at hadd_fZ
    have hV_prod : (Finset.tupleAddConvolution V 0 : ℝ) ≤
        (∏ i : Fin s, (2 * (η i)⁻¹)) *
          ((9 * (s : ℝ) + (2 : ℝ) ^ s) * ε * (Fintype.card G : ℝ) ^ (s - 1)) := by
      rw [← Finset.tupleFunAddConvolution_indicator V 0, Finset.tupleFunAddConvolution_def]
      calc ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
            ∏ i : Fin s, (if v i ∈ V i then (1 : ℝ) else 0)
          ≤ ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
              ∏ i : Fin s, (2 * (η i)⁻¹ * (f i (v i) + if v i ∈ Z i then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun v _ ↦ Finset.prod_le_prod₀
              (fun _ _ ↦ by split_ifs <;> norm_num) fun i _ ↦ hV_pt i (v i)
        _ = (∏ i : Fin s, (2 * (η i)⁻¹)) *
              ∑ v ∈ (Finset.univ : Finset (Fin s → G)).filter (fun v ↦ ∑ i, v i = 0),
                ∏ i : Fin s, (f i (v i) + if v i ∈ Z i then (1 : ℝ) else 0) := by
            simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
        _ ≤ (∏ i : Fin s, (2 * (η i)⁻¹)) *
              ((9 * (s : ℝ) + (2 : ℝ) ^ s) * ε * (Fintype.card G : ℝ) ^ (s - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun i _ ↦ mul_nonneg zero_le_two (inv_nonneg.mpr (hη_pos i).le))
            linarith
    have hη_prod : ∏ i : Fin s, (2 * (η i)⁻¹) ≤
        (40 : ℝ) ^ s * (ε ^ (1 / 2 : ℝ))⁻¹ * δ⁻¹ ^ s := by
      have hfactor : ∀ i : Fin s, 2 * (η i)⁻¹ ≤ 40 * α⁻¹ * δ⁻¹ := fun i ↦ by
        have hη_lb : α * δ / 20 ≤ η i := by
          dsimp [η]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          calc α * δ * (20 * (Fintype.card G : ℝ))
              = 20 * α * (δ * (Fintype.card G : ℝ)) := by ring
            _ ≤ 20 * α * (#(A i) : ℝ) := by gcongr; exact hA_dense i
            _ = α * (#(A i) : ℝ) * 20 := by ring
        have hinv : (η i)⁻¹ ≤ (α * δ / 20)⁻¹ :=
          inv_anti₀ (div_pos (mul_pos hα_pos hδ0) (by norm_num)) hη_lb
        calc 2 * (η i)⁻¹ ≤ 2 * (α * δ / 20)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two
          _ = 40 * α⁻¹ * δ⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_inv]; ring
      calc ∏ i : Fin s, (2 * (η i)⁻¹)
          ≤ ∏ _i : Fin s, (40 * α⁻¹ * δ⁻¹) := Finset.prod_le_prod₀
            (fun i _ ↦ mul_nonneg zero_le_two (inv_nonneg.mpr (hη_pos i).le))
            fun i _ ↦ hfactor i
        _ = (40 * α⁻¹ * δ⁻¹) ^ s := by simp
        _ = (40 : ℝ) ^ s * (α ^ s)⁻¹ * δ⁻¹ ^ s := by rw [mul_pow, mul_pow, inv_pow]
        _ = (40 : ℝ) ^ s * (ε ^ (1 / 2 : ℝ))⁻¹ * δ⁻¹ ^ s := by rw [hα_pow]
    have hε_half : (ε ^ (1 / 2 : ℝ))⁻¹ * ε = ε ^ (1 / 2 : ℝ) := by
      have h1 : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) = ε := by
        rw [← Real.rpow_add hε0, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      have hne : ε ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
      calc (ε ^ (1 / 2 : ℝ))⁻¹ * ε
          = (ε ^ (1 / 2 : ℝ))⁻¹ * (ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ)) := by rw [h1]
        _ = ((ε ^ (1 / 2 : ℝ))⁻¹ * ε ^ (1 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) := by ring
        _ = ε ^ (1 / 2 : ℝ) := by rw [inv_mul_cancel₀ hne, one_mul]
    calc (Finset.tupleAddConvolution V 0 : ℝ)
        ≤ (∏ i : Fin s, (2 * (η i)⁻¹)) *
            ((9 * (s : ℝ) + (2 : ℝ) ^ s) * ε * (Fintype.card G : ℝ) ^ (s - 1)) := hV_prod
      _ ≤ ((40 : ℝ) ^ s * (ε ^ (1 / 2 : ℝ))⁻¹ * δ⁻¹ ^ s) *
            ((9 * (s : ℝ) + (2 : ℝ) ^ s) * ε * (Fintype.card G : ℝ) ^ (s - 1)) := by
          refine mul_le_mul_of_nonneg_right hη_prod ?_
          exact mul_nonneg (mul_nonneg (by positivity) hε0.le) (by positivity)
      _ = ((40 : ℝ) ^ s * (9 * (s : ℝ) + (2 : ℝ) ^ s)) * δ⁻¹ ^ s *
            ((ε ^ (1 / 2 : ℝ))⁻¹ * ε) * (Fintype.card G : ℝ) ^ (s - 1) := by ring
      _ = ((40 : ℝ) ^ s * (9 * (s : ℝ) + (2 : ℝ) ^ s)) * δ⁻¹ ^ s * ε ^ (1 / 2 : ℝ) *
            (Fintype.card G : ℝ) ^ (s - 1) := by rw [hε_half]
  have hb_exists : ∀ i : Fin s, ∃ b_i ∈ B,
      (#((A i).filter fun a ↦
        f i (a + b_i) < η i + 20 * paperL1Norm (paperHat (fC i)) * τ i) : ℝ) ≤
      (α / 10) * (Fintype.card G : ℝ) := fun i ↦ by
    let thr : ℝ := η i + 20 * paperL1Norm (paperHat (fC i)) * τ i
    have hf_eq : ∀ x : G, (#B : ℝ) * f i x = ∑ a ∈ A i, if x - a ∈ B then (1 : ℝ) else 0 :=
      fun x ↦ by
        dsimp [f]
        rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hsum_f_le : ∑ x ∈ Finset.univ.filter (fun x : G ↦ f i x < thr), f i x ≤
        (α / 10) * (Fintype.card G : ℝ) := by
      have hle_pt : ∀ x ∈ Finset.univ.filter (fun x : G ↦ f i x < thr), f i x ≤ 2 * η i :=
        fun x hx ↦ by
          have hfx : f i x < thr := (Finset.mem_filter.mp hx).2
          have h1 : thr ≤ (3 / 2 : ℝ) * η i := by dsimp [thr]; linarith [hδ_half i]
          have h2 : (3 / 2 : ℝ) * η i ≤ 2 * η i := by linarith [hη_pos i]
          exact hfx.le.trans (h1.trans h2)
      calc ∑ x ∈ Finset.univ.filter (fun x : G ↦ f i x < thr), f i x
          ≤ ∑ _x ∈ Finset.univ.filter (fun x : G ↦ f i x < thr), (2 * η i) :=
            Finset.sum_le_sum hle_pt
        _ = (#(Finset.univ.filter fun x : G ↦ f i x < thr) : ℝ) * (2 * η i) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card G : ℝ) * (2 * η i) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith [hη_pos i])
            exact_mod_cast Finset.card_le_univ _
        _ = (α / 10) * (#(A i) : ℝ) := by
            dsimp [η]
            rw [show (Fintype.card G : ℝ) * (2 * (α * (#(A i) : ℝ) / (20 * (Fintype.card G : ℝ)))) =
              ((Fintype.card G : ℝ) / (Fintype.card G : ℝ)) * (α / 10) * (#(A i) : ℝ) by ring,
              div_self hG_pos.ne', one_mul]
        _ ≤ (α / 10) * (Fintype.card G : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast Finset.card_le_univ _
    exact exists_good_shift (A i) B hB_ne (f i) hf_eq thr ((α / 10) * (Fintype.card G : ℝ))
      hsum_f_le
  choose b_vec _ hb_card using hb_exists
  let W : Fin s → Finset G := fun i ↦ (-b_vec i) +ᵥ V i
  let Y : Fin s → Finset G := fun i ↦
    ((A i).filter fun a ↦ f i (a + b_vec i) < η i + 20 * paperL1Norm (paperHat (fC i)) * τ i) ∪
      ((-b_vec i) +ᵥ Z i)
  let b : G := -∑ i : Fin s, b_vec i
  refine ⟨τ, d, W, Y, b, fun i ↦ ⟨hτ_pos i, hτ_lt i, hd1 i⟩,
    fun i ↦ (hV_wrap i).vadd (-b_vec i), hτ_lb, hd_le, ?_, ?_, ?_⟩
  · intro i
    have hcard_union : (#(Y i) : ℝ) ≤ (α / 10) * (Fintype.card G : ℝ) +
        (ε / 10) * (Fintype.card G : ℝ) := by
      have h1 : #(Y i) ≤ #((A i).filter fun a ↦
          f i (a + b_vec i) < η i + 20 * paperL1Norm (paperHat (fC i)) * τ i) +
          #((-b_vec i) +ᵥ Z i) := Finset.card_union_le _ _
      have h2 : (#(Y i) : ℝ) ≤ (#((A i).filter fun a ↦
          f i (a + b_vec i) < η i + 20 * paperL1Norm (paperHat (fC i)) * τ i) : ℝ) +
          (#(Z i) : ℝ) := by
        have hcast := Nat.cast_le (α := ℝ).mpr h1
        rwa [Nat.cast_add, Finset.card_vadd_finset] at hcast
      exact h2.trans (add_le_add (hb_card i) (hZ_le i))
    have hsum_le : (α / 10) * (Fintype.card G : ℝ) + (ε / 10) * (Fintype.card G : ℝ) ≤
        1 * α * (Fintype.card G : ℝ) := by
      have hε_part : (ε / 10) * (Fintype.card G : ℝ) ≤ (α / 10) * (Fintype.card G : ℝ) := by
        gcongr
      linarith [mul_nonneg hα_pos.le hG_pos.le]
    exact hcard_union.trans hsum_le
  · intro i a ha
    rw [Finset.mem_sdiff] at ha
    rcases ha with ⟨haA, haY⟩
    have ha1 : a ∉ (A i).filter fun x ↦
        f i (x + b_vec i) < η i + 20 * paperL1Norm (paperHat (fC i)) * τ i := fun hmem ↦
      haY (Finset.mem_union_left _ hmem)
    have ha2 : a ∉ (-b_vec i) +ᵥ Z i := fun hmem ↦ haY (Finset.mem_union_right _ hmem)
    rw [Finset.mem_filter, not_and, not_lt] at ha1
    have hlo := ha1 haA
    have hhi : f i (a + b_vec i) ≤ 1 + 20 * paperL1Norm (paperHat (fC i)) * τ i :=
      (hf1 i _).trans (by
        have hnn : 0 ≤ 20 * paperL1Norm (paperHat (fC i)) * τ i :=
          mul_nonneg (mul_nonneg (by norm_num) (paperL1Norm_nonneg _)) (hτ_pos i).le
        linarith)
    have hnotZ : a + b_vec i ∉ Z i := fun hz ↦
      ha2 (Finset.mem_vadd_finset.mpr ⟨a + b_vec i, hz, by simp⟩)
    have hmem_sub : a + b_vec i ∈ paperSublevel (f i)
        (η i + 20 * paperL1Norm (paperHat (fC i)) * τ i)
        (1 + 20 * paperL1Norm (paperHat (fC i)) * τ i) \ Z i :=
      Finset.mem_sdiff.mpr ⟨mem_paperSublevel_iff.mpr ⟨hlo, hhi⟩, hnotZ⟩
    have hmem_V : a + b_vec i ∈ V i := (Finset.mem_sdiff.mp (hsub_lo i hmem_sub)).1
    exact Finset.mem_vadd_finset.mpr ⟨a + b_vec i, hmem_V, by simp⟩
  · have hconv_eq : Finset.tupleAddConvolution W b = Finset.tupleAddConvolution V 0 := by
      simp only [Finset.tupleAddConvolution_def]
      refine Finset.card_nbij' (fun w i ↦ w i + b_vec i) (fun v i ↦ v i - b_vec i) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hw ⊢
        refine ⟨fun i ↦ ?_, ?_⟩
        · obtain ⟨v, hv, hvi⟩ := Finset.mem_vadd_finset.mp (hw.1 i)
          simpa [← hvi, vadd_eq_add] using hv
        · simp only [Finset.sum_add_distrib, hw.2, b, neg_add_cancel]
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
        refine ⟨fun i ↦ ?_, ?_⟩
        · exact Finset.mem_vadd_finset.mpr
            ⟨v i, hv.1 i, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
        · simp only [sub_eq_add_neg, Finset.sum_add_distrib, hv.2, zero_add,
            Finset.sum_neg_distrib, b]
      · intro w _; ext i; simp
      · intro v _; ext i; simp
    rw [hconv_eq]
    exact hsum_V

private lemma tupleAddConvolution_update_vadd
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s : ℕ} (i0 : Fin s) (F : Fin s → Finset G) (a b : G) :
    Finset.tupleAddConvolution (fun i ↦ if i = i0 then a +ᵥ F i0 else F i) (b + a) =
      Finset.tupleAddConvolution F b := by
  simp only [Finset.tupleAddConvolution_def]
  refine Finset.card_nbij' (fun w i ↦ if i = i0 then w i - a else w i)
      (fun v i ↦ if i = i0 then v i + a else v i) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hw ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = i0
      · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_vadd_finset.mp (by simpa [hi] using hw.1 i)
        simpa [hi, ← hu_eq, vadd_eq_add] using hu
      · simpa [hi] using hw.1 i
    · have hite : ∀ i : Fin s, (if i = i0 then w i - a else w i) =
          w i + (if i = i0 then -a else 0) := fun i ↦ by split_ifs <;> simp [sub_eq_add_neg]
      simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hw.2, ← sub_eq_add_neg, add_sub_cancel_right]
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = i0
      · simp only [hi, ↓reduceIte]
        exact Finset.mem_vadd_finset.mpr ⟨v i0, hi ▸ hv.1 i, by simp [vadd_eq_add, add_comm]⟩
      · simpa [hi] using hv.1 i
    · have hite : ∀ i : Fin s, (if i = i0 then v i + a else v i) =
          v i + (if i = i0 then a else 0) := fun i ↦ by split_ifs <;> simp
      simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hv.2]
  · intro w _; ext i; dsimp only; split_ifs <;> simp
  · intro v _; ext i; dsimp only; split_ifs <;> simp

/-- **Semchankau's wrapping lemma**: given `s ≥ 3` dense subsets `A_1, ..., A_s ⊆ G`
(`|A_i| ≥ δ |G|`) and some `a ∈ G` with fewer than `ε |G|^{s - 1}` representations
`a_1 + ... + a_s = a` (`a_i ∈ A_i`), each `A_i` is covered up to an exceptional set `Y_i` of size
`≤ C₃ ε^{1/(2s)} |G|` by a `(τ_i, d_i)`-wrapper `W_i` with
`τ_i ≥ C₁ ε^{1/(2s)} δ^{1/2} ε^{⌈ε^{-2}⌉}`, `d_i ≤ C₂ τ_i^{-2} log(10 / ε)`, and `W_1 + ... + W_s`
represents some `b ∈ G` at most `C₄ δ^{-s} ε^{1/2} |G|^{s - 1}` times. -/
theorem thm3_1_semchankau_wrapping :
    ∃ (C₁ C₂ C₃ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (s : ℕ), 3 ≤ s →
        ∃ (C₄ : ℝ), 0 < C₄ ∧
          ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
            {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
            ∀ (A : Fin s → Finset G),
              (∀ i : Fin s, δ * (Fintype.card G : ℝ) ≤ #(A i)) →
              (∃ a : G, (Finset.tupleAddConvolution A a : ℝ) <
                ε * (Fintype.card G : ℝ) ^ (s - 1)) →
              ∃ (τ : Fin s → ℝ) (d : Fin s → ℕ) (W Y : Fin s → Finset G) (b : G),
                (∀ i : Fin s, 0 < τ i ∧ τ i < 1 ∧ 1 ≤ d i) ∧
                (∀ i : Fin s, AddChar.IsArcWrapper (τ i) (d i) (W i)) ∧
                (∀ i : Fin s,
                  C₁ * ε ^ ((2 * (s : ℝ))⁻¹) * δ ^ (1 / 2 : ℝ) *
                    ε ^ (Nat.ceil (ε⁻¹ ^ 2) : ℝ) ≤ τ i) ∧
                (∀ i : Fin s, (d i : ℝ) ≤ C₂ * (τ i)⁻¹ ^ 2 * Real.log (10 / ε)) ∧
                (∀ i : Fin s,
                  (#(Y i) : ℝ) ≤ C₃ * ε ^ ((2 * (s : ℝ))⁻¹) * (Fintype.card G : ℝ)) ∧
                (∀ i : Fin s, A i \ Y i ⊆ W i) ∧
                (Finset.tupleAddConvolution W b : ℝ) ≤
                  C₄ * δ⁻¹ ^ s * ε ^ (1 / 2 : ℝ) * (Fintype.card G : ℝ) ^ (s - 1) := by
  refine ⟨1 / 800, 2, 1, by norm_num, by norm_num, by norm_num, fun s hs ↦ ?_⟩
  refine ⟨(40 : ℝ) ^ s * (9 * (s : ℝ) + (2 : ℝ) ^ s), by positivity, ?_⟩
  intro G _ _ _ ε δ hε0 hε1 hδ0 hδ1 A hA_dense ⟨a, hA_conv⟩
  have hnt : Nontrivial G := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hcard1 : Fintype.card G = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    have hA_univ : ∀ i : Fin s, A i = Finset.univ := fun i ↦ by
      have hpos : 0 < #(A i) := by
        have h1 := hA_dense i
        rw [hcard1, Nat.cast_one, mul_one] at h1
        exact Nat.cast_pos.mp (hδ0.trans_le h1)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact Finset.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    have hconv1 : Finset.tupleAddConvolution A a = 1 := by
      rw [Finset.tupleAddConvolution_def]
      have hset : (Fintype.piFinset A).filter (fun v ↦ ∑ i, v i = a) = {fun _ ↦ 0} := by
        ext v
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ by ext i; exact Subsingleton.elim _ _,
          fun hv ↦ hv ▸ ⟨fun i ↦ (hA_univ i).symm ▸ Finset.mem_univ _, Subsingleton.elim _ _⟩⟩
      rw [hset, Finset.card_singleton]
    simp [hconv1, hcard1] at hA_conv
    linarith
  let i0 : Fin s := ⟨0, by omega⟩
  let A' : Fin s → Finset G := fun i ↦ if i = i0 then (-a) +ᵥ A i0 else A i
  have hA'_dense : ∀ i : Fin s, δ * (Fintype.card G : ℝ) ≤ #(A' i) := fun i ↦ by
    dsimp [A']
    split_ifs with hi
    · rw [Finset.card_vadd_finset]; exact hA_dense i0
    · exact hA_dense i
  have hA'_conv : (Finset.tupleAddConvolution A' 0 : ℝ) < ε * (Fintype.card G : ℝ) ^ (s - 1) := by
    have heq := tupleAddConvolution_update_vadd i0 A (-a) a
    rw [add_neg_cancel] at heq
    rwa [heq]
  obtain ⟨τ, d, W', Y', b', hτd, hW'_wrap, hτ_lb, hd_le, hY'_le, hAY', hconv'⟩ :=
    semchankau_wrapping_zero hs hε0 hε1 hδ0 hδ1 A' hA'_dense hA'_conv
  let W : Fin s → Finset G := fun i ↦ if i = i0 then a +ᵥ W' i0 else W' i
  let Y : Fin s → Finset G := fun i ↦ if i = i0 then a +ᵥ Y' i0 else Y' i
  refine ⟨τ, d, W, Y, b' + a, hτd, ?_, hτ_lb, hd_le, ?_, ?_, ?_⟩
  · intro i
    dsimp [W]
    split_ifs with hi
    · exact hi ▸ (hW'_wrap i0).vadd a
    · exact hW'_wrap i
  · intro i
    dsimp [Y]
    split_ifs with hi
    · rw [Finset.card_vadd_finset]; exact hi ▸ hY'_le i0
    · exact hY'_le i
  · intro i x hx
    rw [Finset.mem_sdiff] at hx
    by_cases hi : i = i0
    · have hx' : (-a) + x ∈ A' i0 \ Y' i0 := by
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simp only [A', ↓reduceIte]
          exact Finset.mem_vadd_finset.mpr ⟨x, hi ▸ hx.1, by simp [vadd_eq_add]⟩
        · intro hmem
          apply hx.2
          simp only [Y, hi, ↓reduceIte]
          exact Finset.mem_vadd_finset.mpr ⟨(-a) + x, hmem, by simp [vadd_eq_add]⟩
      have hxW' := hAY' i0 hx'
      simp only [W, hi, ↓reduceIte]
      exact Finset.mem_vadd_finset.mpr ⟨(-a) + x, hxW', by simp [vadd_eq_add]⟩
    · have hxA : x ∈ A' i := by simpa only [A', hi, ↓reduceIte] using hx.1
      have hxY : x ∉ Y' i := fun hmem ↦ hx.2 (by simpa only [Y, hi, ↓reduceIte] using hmem)
      simp only [W, hi, ↓reduceIte]
      exact hAY' i (Finset.mem_sdiff.mpr ⟨hxA, hxY⟩)
  · rw [tupleAddConvolution_update_vadd i0 W' a b']
    exact hconv'

end Papers.arxiv_2601_00135
