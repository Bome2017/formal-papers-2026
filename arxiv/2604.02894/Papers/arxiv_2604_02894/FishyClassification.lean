module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Sofia Zotova, "Large
   sum-free sets in finite vector spaces II", arXiv:2604.02894,
   https://arxiv.org/abs/2604.02894. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02894.Basic
public import Papers.arxiv_2604_02894.PlanarSumFree
public import Papers.arxiv_2604_02894.FishySetup
public import Papers.arxiv_2604_02894.FishyFunctions
public import Papers.arxiv_2604_02894.FishyLargeMax
public import Papers.arxiv_2604_02894.FishyGamma
public import Papers.arxiv_2604_02894.FishyRowClaims
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Classification of Fishy Functions with Maximum Exceeding Three

This module completes the classification of fishy functions $f \colon \mathbb{F}_5^2 \to \mathbb{R}$
satisfying $\|f\|_\infty > 3$ under standard Lean axioms, following Christian Reiher and Sofia
Zotova, *"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`): combining the
large-maximum classification `lem_fish4`, the $f_\gamma$ classification `lem_gamma`, the row-sum
claims `lm18A`, `clm_0944`, and `mittlererfall` (re-exported via `FishyRowClaims`), and the
planar normality threshold `isNormalSumFree_of_isSumFree_card_ge_six`, every fishy function with
$\|f\|_\infty > 3$ either has support covered by three parallel lines or is linearly equivalent to
one of $f_\alpha, f_\beta, f_\gamma$.

## Main declarations

- `prop_fish`: Full classification of fishy functions on $\mathbb{F}_5^2$ with $\|f\|_\infty > 3$.

## Source correspondence

- `VL-configurations.tex` (Section 2 and Section `\label{sec:fish}`):
  `\label{prop:fish}`: `prop_fish`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

section FishyClassification

private lemma zmod5_sym_cases :
    ∀ x : ZMod 5, x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by decide
private lemma zmod5_1ne0 : (1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_3eqm2 : (3 : ZMod 5) = -2 := by decide
private lemma zmod5_4eqm1 : (4 : ZMod 5) = -1 := by decide
private lemma zmod5_univ_eq :
    (univ : Finset (ZMod 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
private lemma zmod5_012_distinct :
    (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) ∧
      (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) ∧ (3 : ZMod 5) ≠ 4 := by decide
private lemma zmod5_adj3 :
    ∀ S : Finset (ZMod 5), 3 ≤ S.card → ∃ x ∈ S, x + 1 ∈ S := by decide
private lemma zmod5_notMem_adj_of_card_two :
    ∀ A : Finset (ZMod 5), A.card = 2 → (∀ u ∈ A, u + 1 ∉ A) →
      ∀ x : ZMod 5, x ∉ A → ∃ u ∈ A, x = u + 1 ∨ x = u - 1 := by decide
private lemma zmod5_not2_not0_mem :
    ∀ y : ZMod 5, y ≠ 2 → y ≠ 0 → y = -2 ∨ y = -1 ∨ y = 1 := by decide
private lemma fin25_top4_card : ({0, 1, 2, 3} : Finset (Fin 25)).card = 4 := by decide
private lemma fin25_top5_card : ({0, 1, 2, 3, 4} : Finset (Fin 25)).card = 5 := by decide
private lemma fin25_ge5_of_notMem :
    ∀ i : Fin 25, i ∉ ({0, 1, 2, 3, 4} : Finset (Fin 25)) → (5 : Fin 25) ≤ i := by decide

private lemma vec2_eta (P : Fin 2 → ZMod 5) : vec2 (P 0) (P 1) = P := by
  ext i; fin_cases i <;> rfl
private lemma vec2_add (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> rfl
private lemma vec2_sub (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl

private lemma fTau_alpha : fTau .alpha = fAlpha := by rfl
private lemma fTau_beta : fTau .beta = fBeta := by rfl
private lemma fTau_gamma : fTau .gamma = fGamma := by rfl

private lemma nat_add_one_le_ceil {x : ℝ} (n : ℕ) (hx : (n : ℝ) < x) :
    ((n + 1 : ℕ) : ℝ) ≤ (Int.ceil x : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ Int.ceil x := by rw [Int.le_ceil_iff]; push_cast; linarith
  exact_mod_cast h1

private lemma apply_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (Q : Fin 2 → ZMod 5) (hle : f Q ≤ 2.5) : f Q < 2.5 :=
  lt_of_le_of_ne hle fun heq ↦
    hf.not_sum_eq_half_odd ⟨{Q}, 5, ⟨2, rfl⟩, by rw [sum_singleton, heq]; norm_num⟩

private lemma add_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P + Q) = 0 := by
  by_contra hne; have hpos := lt_of_le_of_ne (hf.nonneg (P + Q)) (Ne.symm hne)
  have h1 := nat_add_one_le_ceil 0 (by simpa using hpos); norm_num at h1
  linarith [hf.add_ceil_le hP hQ hpos]

private lemma sub_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P - Q) = 0 := by
  by_contra hne; have hpos := lt_of_le_of_ne (hf.nonneg (P - Q)) (Ne.symm hne)
  have h1 := nat_add_one_le_ceil 0 (by simpa using hpos); norm_num at h1
  linarith [hf.sub_ceil_le hP hQ hpos]

private lemma zero_eq_zero_of_exists_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) : f 0 = 0 :=
  sub_self P ▸ sub_eq_zero_of_sum_gt_five hf (by linarith) (by linarith) (by linarith)

private lemma adj_sum_le_two_of_gt_three {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h3 : 3 < f (vec2 1 0)) {x y : ZMod 5} (hx : 0 < f (vec2 x y))
    (hx1 : 0 < f (vec2 (x + 1) y)) : f (vec2 x y) + f (vec2 (x + 1) y) ≤ 2 := by
  have hsub : vec2 (x + 1) y - vec2 x y = vec2 1 0 := by rw [vec2_sub]; ring_nf
  have hceil := hf.sub_ceil_le hx1 hx (hsub ▸ (by linarith : 0 < f (vec2 1 0)))
  have h4 := nat_add_one_le_ceil 3 (by simpa using h3)
  norm_num at h4; rw [hsub] at hceil; linarith

private lemma adj_eq_zero_of_gt_two {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h3 : 3 < f (vec2 1 0)) {x y : ZMod 5} (hx : 2 < f (vec2 x y)) :
    f (vec2 (x + 1) y) = 0 ∧ f (vec2 (x - 1) y) = 0 := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    linarith [adj_sum_le_two_of_gt_three hf h3 (by linarith)
      (lt_of_le_of_ne (hf.nonneg _) (Ne.symm hne)), hf.nonneg (vec2 (x + 1) y)]
  · by_contra hne
    have hadd : x - 1 + 1 = x := by ring
    have hx' : 0 < f (vec2 (x - 1 + 1) y) := by rw [hadd]; linarith
    have hadj := adj_sum_le_two_of_gt_three hf h3
      (lt_of_le_of_ne (hf.nonneg _) (Ne.symm hne)) hx'
    rw [hadd] at hadj; linarith [hf.nonneg (vec2 (x - 1) y)]

private def mat2Equiv (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun v := vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  invFun w :=
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Δ := a * d - b * c
    vec2 (Δ⁻¹ * (d * w 0 - b * w 1)) (Δ⁻¹ * (-c * w 0 + a * w 1))
  map_add' u v := by
    ext i; fin_cases i <;>
      [change a * (u 0 + v 0) + b * (u 1 + v 1) = a * u 0 + b * u 1 + (a * v 0 + b * v 1);
       change c * (u 0 + v 0) + d * (u 1 + v 1) = c * u 0 + d * u 1 + (c * v 0 + d * v 1)] <;>
      ring
  map_smul' r v := by
    ext i; fin_cases i <;>
      [change a * (r * v 0) + b * (r * v 1) = r * (a * v 0 + b * v 1);
       change c * (r * v 0) + d * (r * v 1) = r * (c * v 0 + d * v 1)] <;> ring
  left_inv v := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i; fin_cases i <;> simp only [vec2_zero, vec2_one] <;>
      [rw [show d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1) =
        (a * d - b * c) * v 0 by ring];
       rw [show -c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1) =
        (a * d - b * c) * v 1 by ring]] <;>
      exact inv_mul_cancel_left₀ hdet _
  right_inv w := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i; fin_cases i <;> simp only [vec2_zero, vec2_one] <;>
      [rw [show a * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
          b * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1)) =
          (a * d - b * c)⁻¹ * ((a * d - b * c) * w 0) by ring];
       rw [show c * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
          d * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1)) =
          (a * d - b * c)⁻¹ * ((a * d - b * c) * w 1) by ring]] <;>
      exact inv_mul_cancel_left₀ hdet _

private lemma exists_equiv_vec2_10 {P₀ : Fin 2 → ZMod 5} (hne0 : P₀ ≠ 0) :
    ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), e P₀ = vec2 1 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hex : P₀ 0 ≠ 0 ∨ P₀ 1 ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  rcases hex with ha | hb <;>
    [refine ⟨mat2Equiv (P₀ 0)⁻¹ 0 (-P₀ 1 * (P₀ 0)⁻¹) 1 (by simp [ha]), ?_⟩;
     refine ⟨mat2Equiv 0 (P₀ 1)⁻¹ 1 (-P₀ 0 * (P₀ 1)⁻¹) (by simp [hb]), ?_⟩] <;>
    (ext i; fin_cases i <;> simp [mat2Equiv, mul_assoc, *])

private lemma not_covered_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (f ∘ e)) := by
  intro h; apply hcov
  have hsup : Function.support f = e '' Function.support (f ∘ e) := by
    ext P; simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
    exact ⟨fun hP ↦ ⟨e.symm P, by simpa using hP, e.apply_symm_apply P⟩,
      fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ⟩
  rw [hsup]; exact h.linearEquiv e

private lemma not_iso_comp {f g : (Fin 2 → ZMod 5) → ℝ}
    (hnot : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = g ∘ φ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f ∘ e = g ∘ φ := by
  rintro ⟨φ, hφ⟩; apply hnot
  exact ⟨e.symm.trans φ, funext fun P ↦ by simpa using congr_fun hφ (e.symm P)⟩

private lemma le_four_of_not_alpha {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (P : Fin 2 → ZMod 5) : f P ≤ 4 := by
  by_contra hgt; exact halpha (lem_fish4 hf ⟨P, not_le.mp hgt⟩ hcov)

private lemma sum_zmod5_eq {M : Type*} [AddCommMonoid M] (g : ZMod 5 → M) :
    ∑ x : ZMod 5, g x = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
  obtain ⟨h0, h1, h2, h3⟩ := zmod5_012_distinct
  rw [zmod5_univ_eq, sum_insert h0, sum_insert h1, sum_insert h2,
    sum_insert (by simp [h3]), sum_singleton]

private lemma sum_rows_eq_sum_univ (g : (Fin 2 → ZMod 5) → ℝ) :
    ∑ y : ZMod 5, ∑ x : ZMod 5, g (vec2 x y) = ∑ Q : Fin 2 → ZMod 5, g Q := by
  rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 ↦ g (vec2 p.2 p.1))]
  exact Fintype.sum_equiv
    { toFun := fun p : ZMod 5 × ZMod 5 ↦ vec2 p.2 p.1
      invFun := fun Q ↦ (Q 1, Q 0)
      left_inv := fun _ ↦ rfl
      right_inv := vec2_eta }
    (fun p ↦ g (vec2 p.2 p.1)) g (fun _ ↦ rfl)

private lemma exists_sign_pair {α : Type*} (x₀ x₁ x₂ : α) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (g : α → ZMod 5)
    (hg0 : g x₀ = 1 ∨ g x₀ = -1) (hg1 : g x₁ = 1 ∨ g x₁ = -1) (hg2 : g x₂ = 1 ∨ g x₂ = -1) :
    ∃ (ε : ZMod 5) (a b : α), (ε = 1 ∨ ε = -1) ∧ a ≠ b ∧
      (a = x₀ ∨ a = x₁ ∨ a = x₂) ∧ (b = x₀ ∨ b = x₁ ∨ b = x₂) ∧
      ε * g a = 1 ∧ ε * g b = 1 := by
  rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> rcases hg2 with h2 | h2
  · exact ⟨1, x₀, x₁, Or.inl rfl, h01, Or.inl rfl, Or.inr (Or.inl rfl), by simp [h0], by simp [h1]⟩
  · exact ⟨1, x₀, x₁, Or.inl rfl, h01, Or.inl rfl, Or.inr (Or.inl rfl), by simp [h0], by simp [h1]⟩
  · exact ⟨1, x₀, x₂, Or.inl rfl, h02, Or.inl rfl, Or.inr (Or.inr rfl), by simp [h0], by simp [h2]⟩
  · exact ⟨-1, x₁, x₂, Or.inr rfl, h12, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      by simp [h1], by simp [h2]⟩
  · exact ⟨1, x₁, x₂, Or.inl rfl, h12, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      by simp [h1], by simp [h2]⟩
  · exact ⟨-1, x₀, x₂, Or.inr rfl, h02, Or.inl rfl, Or.inr (Or.inr rfl),
      by simp [h0], by simp [h2]⟩
  · exact ⟨-1, x₀, x₁, Or.inr rfl, h01, Or.inl rfl, Or.inr (Or.inl rfl),
      by simp [h0], by simp [h1]⟩
  · exact ⟨-1, x₀, x₁, Or.inr rfl, h01, Or.inl rfl, Or.inr (Or.inl rfl),
      by simp [h0], by simp [h1]⟩

private lemma exists_equiv_snd_eq_linearMap (ψ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5)
    (hsurj : Function.Surjective ψ) :
    ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), ∀ v, (e v) 1 = ψ v := by
  let c := ψ (vec2 1 0); let d := ψ (vec2 0 1)
  have hψ_eq : ∀ v : Fin 2 → ZMod 5, ψ v = c * v 0 + d * v 1 := fun v ↦ by
    have hv : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [c, d, smul_eq_mul, mul_comm]
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hz; push Not at hz; obtain ⟨v, hv⟩ := hsurj 1
    rw [hψ_eq v, hz.1, hz.2] at hv; simp at hv; exact zmod5_1ne0 hv.symm
  rcases hcd with hc | hd
  · exact ⟨mat2Equiv 0 1 c d (by simp [hc]), fun v ↦ (hψ_eq v).symm⟩
  · exact ⟨mat2Equiv 1 0 c d (by simp [hd]), fun v ↦ (hψ_eq v).symm⟩

private lemma prop_fish_normalized {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (hbeta : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fBeta ∘ φ)
    (hgamma : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fGamma ∘ φ)
    (h10 : 3 < f (vec2 1 0)) : False := by
  have hle4 : ∀ Q, f Q ≤ 4 := le_four_of_not_alpha hf hcov halpha
  have hno_row : ∀ j : ZMod 5, ¬ ∀ x : ZMod 5, vec2 x j ∈ Function.support f :=
    fun j hj ↦ hbeta (clm_0944 hf hcov halpha h10 ⟨j, hj⟩)
  let S : Finset (Fin 2 → ZMod 5) := univ.filter fun Q ↦ 2 < f Q
  have hmit : 8 + 2 * (S.card : ℝ) ≤ ∑ Q ∈ S, f Q := mittlererfall hf h10 hno_row
  have hS_le4 : ∑ Q ∈ S, f Q ≤ 4 * (S.card : ℝ) := by
    have h := Finset.sum_le_sum fun Q (_ : Q ∈ S) ↦ hle4 Q; simpa [mul_comm] using h
  have hS_ge4 : 4 ≤ S.card := by
    have : (4 : ℝ) ≤ (S.card : ℝ) := by linarith
    exact_mod_cast this
  have hS_ne4 : S.card ≠ 4 := fun hc4 ↦ by
    have hall4 : ∀ Q ∈ S, f Q = 4 := fun Q hQ ↦ by
      by_contra hne
      have hlt := Finset.sum_lt_sum (fun R (_ : R ∈ S) ↦ hle4 R)
        ⟨Q, hQ, lt_of_le_of_ne (hle4 Q) hne⟩
      have h4' : ∑ _ ∈ S, (4 : ℝ) = 16 := by rw [sum_const, hc4]; norm_num
      have hm' : (8 : ℝ) + 2 * (S.card : ℝ) = 16 := by rw [hc4]; norm_num
      linarith
    have hsub : S ⊆ univ.filter (fun Q ↦ 3 ≤ f Q) :=
      fun Q hQ ↦ mem_filter.mpr ⟨mem_univ Q, by linarith [hall4 Q hQ]⟩
    have hc_ge4 : 4 ≤ (univ.filter fun Q ↦ 3 ≤ f Q).card := by
      have := card_le_card hsub; omega
    rcases lem_gamma hf ⟨vec2 1 0, h10⟩ hle4 hc_ge4 with hc | hg
    · exact hcov hc
    · exact hgamma hg
  have hS_ge5 : 5 ≤ S.card := by omega
  obtain ⟨P, hP⟩ := exists_nonincreasing_enum f
  obtain ⟨h34, _, _⟩ := lem_P4P5 hP hf hcov halpha
  have hP4_gt2 : 2 < f (P 4) := by
    by_contra hle; push Not at hle
    have hsub : S.image P.symm ⊆ ({0, 1, 2, 3} : Finset (Fin 25)) := fun i hi ↦ by
      rw [mem_image] at hi; obtain ⟨Q, hQS, rfl⟩ := hi
      have hgt : 2 < f (P (P.symm Q)) := by simpa using (mem_filter.mp hQS).2
      have hlt4 : (P.symm Q).val < 4 := by
        change P.symm Q < 4; by_contra hge; linarith [hP 4 (P.symm Q) (not_lt.mp hge)]
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hc := (card_le_card hsub).trans fin25_top4_card.le
    rw [Finset.card_image_of_injective _ P.symm.injective] at hc; omega
  let T5 : Finset (Fin 2 → ZMod 5) := ({0, 1, 2, 3, 4} : Finset (Fin 25)).image P
  have hT5_card : T5.card = 5 :=
    (Finset.card_image_of_injective _ P.injective).trans fin25_top5_card
  have hT5_sub_S : T5 ⊆ S := fun Q hQ ↦ by
    rw [mem_image] at hQ; obtain ⟨i, hi, rfl⟩ := hQ
    have hi4 : i ≤ 4 := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hP4_gt2 (hP i 4 hi4)⟩
  have hT5_sum : ∑ Q ∈ T5, f Q ≤ 13 + f (P 2) := by
    have heq : T5 = {P 0, P 1, P 2, P 3, P 4} := by ext Q; simp [T5]
    have h01 : P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 0 ≠ P 3 ∧ P 0 ≠ P 4 ∧
        P 1 ≠ P 2 ∧ P 1 ≠ P 3 ∧ P 1 ≠ P 4 ∧ P 2 ≠ P 3 ∧ P 2 ≠ P 4 ∧ P 3 ≠ P 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := P.injective h; revert this; decide)
    obtain ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩ := h01
    rw [heq, sum_insert (by simp [n01, n02, n03, n04]), sum_insert (by simp [n12, n13, n14]),
      sum_insert (by simp [n23, n24]), sum_pair n34]
    linarith [hle4 (P 0), hle4 (P 1), h34]
  have hP5_lt25 : f (P 5) < 2.5 :=
    apply_lt_five_halves hf (P 5) (by linarith [hP 4 5 (by decide), hP 3 4 (by decide)])
  have hsdiff_lt25 : ∀ Q ∈ S \ T5, f Q < 2.5 := fun Q hQ ↦ by
    have hnot : P.symm Q ∉ ({0, 1, 2, 3, 4} : Finset (Fin 25)) :=
      fun hm ↦ (mem_sdiff.mp hQ).2 (mem_image.mpr ⟨P.symm Q, hm, P.apply_symm_apply Q⟩)
    have hle := hP 5 (P.symm Q) (fin25_ge5_of_notMem _ hnot)
    simp only [Equiv.apply_symm_apply] at hle; linarith
  have hS_ne5 : S.card ≠ 5 := fun hc5 ↦ by
    have heq : T5 = S := Finset.eq_of_subset_of_card_le hT5_sub_S (by omega)
    rw [← heq, hT5_card] at hmit; norm_num at hmit; linarith [hle4 (P 2)]
  have hS_gt_bound : 15 - 2 * f (P 2) < (S.card : ℝ) := by
    have hcard_sd : (S \ T5).card + 5 = S.card := by
      have h := Finset.card_sdiff_add_card_eq_card hT5_sub_S; rwa [hT5_card] at h
    have hne_sd : (S \ T5).Nonempty := Finset.card_pos.mp (by omega)
    have hsum_sd : ∑ Q ∈ S \ T5, f Q < 2.5 * ((S.card : ℝ) - 5) := by
      have hlt := Finset.sum_lt_sum_of_nonempty hne_sd hsdiff_lt25
      have hr : ∑ _ ∈ S \ T5, (2.5 : ℝ) = 2.5 * ((S.card : ℝ) - 5) := by
        simp only [sum_const, nsmul_eq_mul]
        have hc_real : ((S \ T5).card : ℝ) + 5 = (S.card : ℝ) := by exact_mod_cast hcard_sd
        linarith
      linarith
    have hsplit : ∑ Q ∈ S \ T5, f Q + ∑ Q ∈ T5, f Q = ∑ Q ∈ S, f Q :=
      Finset.sum_sdiff hT5_sub_S
    linarith
  have hS_ge8 : 8 ≤ S.card := by
    have h7 : (7 : ℝ) < (S.card : ℝ) := by linarith [hle4 (P 2)]
    have h7n : 7 < S.card := by exact_mod_cast h7
    omega
  have hS_sf : (S : Set (Fin 2 → ZMod 5)).IsSumFree := by
    intro x hx y hy hxy; rw [mem_coe, mem_filter] at hx hy hxy
    have hceil := hf.add_ceil_le (P := x) (Q := y)
      (by linarith [hx.2]) (by linarith [hy.2]) (by linarith [hxy.2])
    have h3 := nat_add_one_le_ceil 2 (by simpa using hxy.2)
    norm_num at h3; linarith [hx.2, hy.2]
  have hS_norm : IsNormalSumFree (S : Set (Fin 2 → ZMod 5)) :=
    isNormalSumFree_of_isSumFree_card_ge_six hS_sf (by rw [Set.ncard_coe_finset]; omega)
  obtain ⟨ψ₀, hψ₀_surj, hψ₀_vals⟩ := isNormalSumFree_iff_exists_linearMap.mp hS_norm
  by_cases hP2_gt3 : 3 < f (P 2)
  · have hP012_diff : P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 1 ≠ P 2 :=
      ⟨fun h ↦ by have := P.injective h; revert this; decide,
       fun h ↦ by have := P.injective h; revert this; decide,
       fun h ↦ by have := P.injective h; revert this; decide⟩
    have hP0_S : P 0 ∈ (S : Set _) := hT5_sub_S (mem_image.mpr ⟨0, by simp, rfl⟩)
    have hP1_S : P 1 ∈ (S : Set _) := hT5_sub_S (mem_image.mpr ⟨1, by simp, rfl⟩)
    have hP2_S : P 2 ∈ (S : Set _) := hT5_sub_S (mem_image.mpr ⟨2, by simp, rfl⟩)
    obtain ⟨ε, A, B, hε, hAB, hA_mem, hB_mem, hεA, hεB⟩ :=
      exists_sign_pair (P 0) (P 1) (P 2) hP012_diff.1 hP012_diff.2.1 hP012_diff.2.2 ψ₀
        (hψ₀_vals _ hP0_S) (hψ₀_vals _ hP1_S) (hψ₀_vals _ hP2_S)
    let ψ : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 := ε • ψ₀
    have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    have hψ_surj : Function.Surjective ψ := fun c ↦ by
      obtain ⟨v, hv⟩ := hψ₀_surj (ε * c)
      exact ⟨v, by change ε * ψ₀ v = c; rw [hv, ← mul_assoc, hε_sq, one_mul]⟩
    have hψ_S : ∀ Q ∈ S, ψ Q = 1 ∨ ψ Q = -1 := fun Q hQ ↦ by
      change ε * ψ₀ Q = 1 ∨ ε * ψ₀ Q = -1
      rcases hε with rfl | rfl <;> rcases hψ₀_vals Q hQ with h | h <;> rw [h] <;> simp
    have hgt3_of_mem : ∀ X, X = P 0 ∨ X = P 1 ∨ X = P 2 → 3 < f X := fun X hX ↦ by
      rcases hX with rfl | rfl | rfl
      · exact lt_of_lt_of_le hP2_gt3 (hP 0 2 (by decide))
      · exact lt_of_lt_of_le hP2_gt3 (hP 1 2 (by decide))
      · exact hP2_gt3
    obtain ⟨eψ, heψ⟩ := exists_equiv_snd_eq_linearMap ψ hψ_surj
    let g := f ∘ eψ.symm
    have hg : IsFishy g := hf.comp_linearEquiv eψ.symm
    let A' := eψ A; let B' := eψ B
    have hA'1 : A' 1 = 1 := (heψ A).trans hεA
    have hB'1 : B' 1 = 1 := (heψ B).trans hεB
    have hAB'0 : A' 0 ≠ B' 0 := fun h0 ↦ hAB (eψ.injective (by
      ext i; fin_cases i <;> [exact h0; exact hA'1.trans hB'1.symm]))
    let F₁ : Set (ZMod 5) := {A' 0, B' 0}
    have hF₁_card : F₁.ncard = 2 := Set.ncard_pair hAB'0
    have hF₁_gt3 : ∀ u ∈ F₁, 3 < g (vec2 u 1) := fun u hu ↦ by
      rcases hu with rfl | rfl
      · have hv : eψ.symm (vec2 (A' 0) 1) = A := by
          rw [← hA'1, vec2_eta]; exact eψ.symm_apply_apply A
        simpa [g, hv] using hgt3_of_mem A hA_mem
      · have hv : eψ.symm (vec2 (B' 0) 1) = B := by
          rw [← hB'1, vec2_eta]; exact eψ.symm_apply_apply B
        simpa [g, hv] using hgt3_of_mem B hB_mem
    let S₁ : Finset (Fin 2 → ZMod 5) := S.image eψ
    let S' : Finset (ZMod 5) :=
      univ.filter fun x : ZMod 5 ↦ 2 < g (vec2 x 1) ∨ 2 < g (vec2 (-x) (-1))
    have hS₁_sub : S₁ ⊆ S'.image (fun x ↦ vec2 x 1) ∪ S'.image (fun x ↦ vec2 (-x) (-1)) :=
      fun Q hQ ↦ by
        rw [mem_image] at hQ; obtain ⟨R, hRS, rfl⟩ := hQ
        have hgR : 2 < g (eψ R) := by simpa [g] using (mem_filter.mp hRS).2
        have h1 : (eψ R) 1 = 1 ∨ (eψ R) 1 = -1 := by rw [heψ R]; exact hψ_S R hRS
        rw [mem_union, mem_image, mem_image]
        rcases h1 with hp1 | hm1
        · left; refine ⟨(eψ R) 0, mem_filter.mpr ⟨mem_univ _, Or.inl ?_⟩, ?_⟩
          · rwa [← hp1, vec2_eta]
          · rw [← hp1, vec2_eta]
        · right; refine ⟨-(eψ R) 0, mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩, ?_⟩
          · rw [neg_neg, ← hm1, vec2_eta]; exact hgR
          · rw [neg_neg, ← hm1, vec2_eta]
    have hS'_ge4 : 4 ≤ S'.card := by
      have hc1 : S₁.card = S.card := Finset.card_image_of_injective S eψ.injective
      have hc2 := (card_le_card hS₁_sub).trans (card_union_le _ _)
      have hc3 : (S'.image (fun x ↦ vec2 x 1)).card ≤ S'.card := card_image_le
      have hc4 : (S'.image (fun x ↦ vec2 (-x) (-1))).card ≤ S'.card := card_image_le
      omega
    have hS'_ncard : 4 ≤ (S' : Set (ZMod 5)).ncard := by rwa [Set.ncard_coe_finset]
    have hnegS'_ncard : 4 ≤ (-(S' : Set (ZMod 5))).ncard := by
      have himg : -(S' : Set (ZMod 5)) = (fun x : ZMod 5 ↦ -x) '' (S' : Set (ZMod 5)) := by
        ext x; exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
      rwa [himg, Set.ncard_image_of_injective _ neg_injective]
    have hnat5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
    have hadd_univ : F₁ + (S' : Set (ZMod 5)) = Set.univ :=
      add_eq_univ_of_ncard_add_ncard_gt (by omega)
    have hsub_univ : F₁ + -(S' : Set (ZMod 5)) = Set.univ :=
      add_eq_univ_of_ncard_add_ncard_gt (by omega)
    have hg_row2 : ∀ z : ZMod 5, g (vec2 z 2) = 0 := fun z ↦ by
      have hz : z ∈ F₁ + (S' : Set (ZMod 5)) := hadd_univ ▸ Set.mem_univ z
      obtain ⟨u, huF, x, hxS', rfl⟩ := Set.mem_add.mp hz
      have hu3 := hF₁_gt3 u huF
      rcases (mem_filter.mp hxS').2 with hx | hx
      · have hz0 := add_eq_zero_of_sum_gt_five hg (P := vec2 u 1) (Q := vec2 x 1)
          (by linarith) (by linarith) (by linarith)
        rwa [vec2_add, show (1 : ZMod 5) + 1 = 2 by ring] at hz0
      · have hz0 := sub_eq_zero_of_sum_gt_five hg (P := vec2 u 1) (Q := vec2 (-x) (-1))
          (by linarith) (by linarith) (by linarith)
        rwa [vec2_sub, sub_neg_eq_add, show (1 : ZMod 5) - (-1) = 2 by ring] at hz0
    have hg_row0 : ∀ z : ZMod 5, g (vec2 z 0) = 0 := fun z ↦ by
      have hz : z ∈ F₁ + -(S' : Set (ZMod 5)) := hsub_univ ▸ Set.mem_univ z
      obtain ⟨u, huF, y, hyS', rfl⟩ := Set.mem_add.mp hz
      have hxS' : -y ∈ S' := Set.mem_neg.mp hyS'
      have hu3 := hF₁_gt3 u huF
      rcases (mem_filter.mp hxS').2 with hx | hx
      · have hz0 := sub_eq_zero_of_sum_gt_five hg (P := vec2 u 1) (Q := vec2 (-y) 1)
          (by linarith) (by linarith) (by linarith)
        rwa [vec2_sub, sub_neg_eq_add, sub_self] at hz0
      · rw [neg_neg] at hx
        have hz0 := add_eq_zero_of_sum_gt_five hg (P := vec2 u 1) (Q := vec2 y (-1))
          (by linarith) (by linarith) (by linarith)
        rwa [vec2_add, show (1 : ZMod 5) + (-1) = 0 by ring] at hz0
    apply hcov; rw [coveredByThreeParallelLines_iff_exists_linearMap]
    refine ⟨ψ, hψ_surj, -2, -1, 1, fun Q hQ ↦ ?_⟩
    have hgQ : g (eψ Q) ≠ 0 := by simpa [g] using hQ
    have hne2 : ψ Q ≠ 2 := fun h2 ↦ hgQ (by
      rw [← vec2_eta (eψ Q), heψ Q, h2]; exact hg_row2 _)
    have hne0 : ψ Q ≠ 0 := fun h0 ↦ hgQ (by
      rw [← vec2_eta (eψ Q), heψ Q, h0]; exact hg_row0 _)
    exact zmod5_not2_not0_mem (ψ Q) hne2 hne0
  · have hP2_le3 : f (P 2) ≤ 3 := not_lt.mp hP2_gt3
    have h9 : (9 : ℝ) < (S.card : ℝ) := by linarith
    have h9n : 9 < S.card := by exact_mod_cast h9
    have hS_ge10 : 10 ≤ S.card := by omega
    let Sj : ZMod 5 → Finset (ZMod 5) := fun j ↦ univ.filter fun x ↦ 2 < f (vec2 x j)
    have hSj_noadj : ∀ j : ZMod 5, ∀ u ∈ Sj j, u + 1 ∉ Sj j := fun j u hu hu1 ↦ by
      rw [mem_filter] at hu hu1
      linarith [(adj_eq_zero_of_gt_two hf h10 hu.2).1, hu1.2]
    have hSj_le2 : ∀ j : ZMod 5, (Sj j).card ≤ 2 := fun j ↦ by
      by_contra hgt; obtain ⟨u, hu, hu1⟩ := zmod5_adj3 (Sj j) (not_le.mp hgt)
      exact hSj_noadj j u hu hu1
    have hSj_sum : ∑ j : ZMod 5, (Sj j).card = S.card := by
      have hr : ∑ j : ZMod 5, ((Sj j).card : ℝ) = (S.card : ℝ) := by
        have h1 : ∑ j : ZMod 5, ((Sj j).card : ℝ) =
            ∑ j : ZMod 5, ∑ x : ZMod 5, (if 2 < f (vec2 x j) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Sj, Finset.sum_boole]
        rw [h1, sum_rows_eq_sum_univ (fun Q ↦ if 2 < f Q then (1 : ℝ) else 0)]
        simp [S, Finset.sum_boole]
      exact_mod_cast hr
    have hSj_eq2 : ∀ j : ZMod 5, (Sj j).card = 2 := fun j ↦ by
      rw [sum_zmod5_eq] at hSj_sum
      have c0 := hSj_le2 0; have c1 := hSj_le2 1; have c2 := hSj_le2 2
      have c3 := hSj_le2 3; have c4 := hSj_le2 4
      rcases zmod5_sym_cases j with rfl | rfl | rfl | rfl | rfl
      · rw [← zmod5_3eqm2]; omega
      · rw [← zmod5_4eqm1]; omega
      · omega
      · omega
      · omega
    have hsup_sub : Function.support f ⊆ (S : Set (Fin 2 → ZMod 5)) := fun Q hQ ↦ by
      rw [mem_coe]; by_contra hnotS
      have hnotSj : Q 0 ∉ Sj (Q 1) := fun hm ↦
        hnotS (mem_filter.mpr ⟨mem_univ Q,
          by have := (mem_filter.mp hm).2; rwa [vec2_eta Q] at this⟩)
      obtain ⟨u, hu, hux⟩ :=
        zmod5_notMem_adj_of_card_two (Sj (Q 1)) (hSj_eq2 (Q 1)) (hSj_noadj (Q 1)) (Q 0) hnotSj
      obtain ⟨hz1, hzm1⟩ := adj_eq_zero_of_gt_two hf h10 (mem_filter.mp hu).2
      apply hQ; rw [← vec2_eta Q]
      rcases hux with h | h <;> [rw [h, hz1]; rw [h, hzm1]]
    apply hcov; rw [coveredByThreeParallelLines_iff_exists_linearMap]
    refine ⟨ψ₀, hψ₀_surj, 1, -1, 0, fun Q hQ ↦ ?_⟩
    rcases hψ₀_vals Q (hsup_sub hQ) with h1 | hm1
    · exact Or.inl h1
    · exact Or.inr (Or.inl hm1)

/-- Any fishy function $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ taking a value strictly greater
than $3$ either has support covered by three parallel lines or is linearly equivalent to one of
the three prototype functions $f_\alpha, f_\beta, f_\gamma$. -/
theorem prop_fish {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hmax3 : ∃ P : Fin 2 → ZMod 5, 3 < f P) :
    CoveredByThreeParallelLines (Function.support f) ∨
      ∃ (φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) (τ : FishyType),
        f = fTau τ ∘ φ := by
  by_cases hcov : CoveredByThreeParallelLines (Function.support f)
  · exact Or.inl hcov
  by_cases halpha : ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ
  · obtain ⟨φ, hφ⟩ := halpha; exact Or.inr ⟨φ, .alpha, fTau_alpha.symm ▸ hφ⟩
  by_cases hbeta : ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fBeta ∘ φ
  · obtain ⟨φ, hφ⟩ := hbeta; exact Or.inr ⟨φ, .beta, fTau_beta.symm ▸ hφ⟩
  by_cases hgamma : ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fGamma ∘ φ
  · obtain ⟨φ, hφ⟩ := hgamma; exact Or.inr ⟨φ, .gamma, fTau_gamma.symm ▸ hφ⟩
  exfalso
  obtain ⟨P₀, hP₀⟩ := hmax3
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := P₀) (by linarith)
  obtain ⟨e₁, he₁⟩ := exists_equiv_vec2_10 (P₀ := P₀) (fun h ↦ by rw [h, h0] at hP₀; linarith)
  have hs : e₁.symm (vec2 1 0) = P₀ := e₁.injective (by rw [e₁.apply_symm_apply, he₁])
  exact prop_fish_normalized (hf.comp_linearEquiv e₁.symm) (not_covered_comp hcov e₁.symm)
    (not_iso_comp halpha e₁.symm) (not_iso_comp hbeta e₁.symm) (not_iso_comp hgamma e₁.symm)
    (by simpa [hs] using hP₀)

end FishyClassification

end Papers.arxiv_2604_02894
