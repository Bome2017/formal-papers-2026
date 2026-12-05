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
public import Papers.arxiv_2604_02894.FishySetup
public import Papers.arxiv_2604_02894.FishyFunctions
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Classification of Fishy Functions Entering Prototype $f_\gamma$

This module formalizes the characterization of the third prototype fishy function $f_\gamma$ on
$\mathbb{F}_5^2$ under standard Lean axioms, following Christian Reiher and Sofia Zotova,
*"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`): absence of full rows when
$3 < \|f\|_\infty \le 4$ and $|\{P : 3 \le f(P)\}| = 4$, sharp row-sum rigidity
$f(R_j) = 2|R_j \cap U| + 4$ forcing $f = 4$ on $U$ and $f \in \{0, 1\}$ off $U$, and the
classification theorem `lem_gamma`.

## Main declarations

- `lem_gamma`: Classification of fishy functions $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ with
  $3 < \|f\|_\infty \le 4$ and $|\{P : 3 \le f(P)\}| \ge 4$.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:fish}`):
  `\label{lem:gamma}`,
  `\label{fig:gamma3}`: `lem_gamma`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

section GammaClassification

private lemma zmod5_sym_cases :
    ∀ x : ZMod 5, x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by decide
private lemma zmod5_shift_cases :
    ∀ a b : ZMod 5, a = b ∨ a = b + 1 ∨ a = b + 2 ∨ a = b + 3 ∨ a = b + 4 := by decide
private lemma zmod5_ne_shift_cases :
    ∀ a b : ZMod 5, a ≠ b → a = b + 1 ∨ a = b + 2 ∨ a = b + 3 ∨ a = b + 4 := by decide
private lemma zmod5_m2ne0 : (-2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_m1ne0 : (-1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_2ne0 : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_1nem1 : (1 : ZMod 5) ≠ -1 := by decide
private lemma zmod5_m2ne1 : (-2 : ZMod 5) ≠ 1 := by decide
private lemma zmod5_m2nem1 : (-2 : ZMod 5) ≠ -1 := by decide
private lemma zmod5_3eqm2 : (3 : ZMod 5) = -2 := by decide
private lemma zmod5_4eqm1 : (4 : ZMod 5) = -1 := by decide
private lemma zmod5_6eq1 : (6 : ZMod 5) = 1 := by decide
private lemma zmod5_2mulm2 : (2 : ZMod 5) * (-2) = 1 := by decide
private lemma zmod5_1subm2 : (1 : ZMod 5) - (-2) = -2 := by decide
private lemma zmod5_two_mul_ne_zero : ∀ x : ZMod 5, x ≠ 0 → 2 * x ≠ 0 := by decide
private lemma zmod5_add_two_ne : ∀ u : ZMod 5, u + 2 ≠ u := by decide
private lemma zmod5_sub_two_ne : ∀ u : ZMod 5, u - 2 ≠ u := by decide
private lemma zmod5_univ_eq :
    (Finset.univ : Finset (ZMod 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
private lemma zmod5_012_distinct :
    (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) ∧
      (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) ∧ (3 : ZMod 5) ≠ 4 := by decide
private lemma fin25_top3_card : ({0, 1, 2} : Finset (Fin 25)).card = 3 := by decide
private lemma zmod5_pair_pm1_card : ({-1, 1} : Finset (ZMod 5)).card = 2 := by decide
private lemma zmod5_pair_1m1_card : ({1, -1} : Finset (ZMod 5)).card = 2 := by decide
private lemma axes_finset_card :
    ({vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 0 (-1)} : Finset (Fin 2 → ZMod 5)).card = 4 := by
  decide
private lemma vec2_00 : vec2 (0 : ZMod 5) 0 = 0 := by decide
private lemma vec2_eta (P : Fin 2 → ZMod 5) : vec2 (P 0) (P 1) = P := by
  ext i; fin_cases i <;> rfl
private lemma vec2_add (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> rfl
private lemma vec2_sub (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl
private lemma two_nsmul_vec2 (x y : ZMod 5) :
    (2 : ℕ) • vec2 x y = vec2 (2 * x) (2 * y) := by ext i; fin_cases i <;> simp [two_mul]
private lemma zmod5_nonadj_pair :
    ∀ S : Finset (ZMod 5), S.card = 2 → (∀ x ∈ S, x + 1 ∉ S) →
      ∃ s : ZMod 5, S = {s - 1, s + 1} := by decide
private lemma zmod5_adj3 :
    ∀ S : Finset (ZMod 5), 3 ≤ S.card → ∃ x ∈ S, x + 1 ∈ S := by decide
private lemma zmod5_exists_notMem_double_mem :
    ∀ M : Finset (ZMod 5), (0 : ZMod 5) ∉ M → 1 ≤ M.card → M.card ≤ 3 →
      ∃ j : ZMod 5, j ≠ 0 ∧ j ∉ M ∧ 2 * j ∈ M := by decide
private lemma klfall_cross :
    ∀ p : ZMod 5 × ZMod 5,
      p.1 ∈ ({-2, 0, 2} : Finset (ZMod 5)) → p.2 ∈ ({-1, 0, 1, 2} : Finset (ZMod 5)) →
      ∃ a ∈ ({(-1, 0), (1, 0), (-1, 1), (1, 1)} : Finset (ZMod 5 × ZMod 5)),
        ∃ b ∈ ({(-1, 0), (1, 0), (-1, 1), (1, 1)} : Finset (ZMod 5 × ZMod 5)),
          p = a + b ∨ p = a - b := by decide
private lemma klfall_mem_xy :
    ((-2 : ZMod 5) ∈ ({-2, 0, 2} : Finset (ZMod 5)) ∧
      (0 : ZMod 5) ∈ ({-2, 0, 2} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∈ ({-2, 0, 2} : Finset (ZMod 5))) ∧
    ((-1 : ZMod 5) ∈ ({-1, 0, 1, 2} : Finset (ZMod 5)) ∧
      (0 : ZMod 5) ∈ ({-1, 0, 1, 2} : Finset (ZMod 5)) ∧
      (1 : ZMod 5) ∈ ({-1, 0, 1, 2} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∈ ({-1, 0, 1, 2} : Finset (ZMod 5))) := by decide
private lemma fAlpha_vec2_10 : fAlpha (vec2 1 0) = 5 := by rfl
private lemma fGamma_val_axes :
    fGamma (vec2 1 0) = 4 ∧ fGamma (vec2 (-1) 0) = 4 ∧
      fGamma (vec2 0 1) = 4 ∧ fGamma (vec2 0 (-1)) = 4 := ⟨by rfl, by rfl, by rfl, by rfl⟩
private lemma fGamma_val_ones :
    (∀ x : ZMod 5, x ≠ 0 → fGamma (vec2 x 2) = 1 ∧ fGamma (vec2 x (-2)) = 1) ∧
      fGamma (vec2 (-2) 1) = 1 ∧ fGamma (vec2 2 1) = 1 ∧
      fGamma (vec2 (-2) (-1)) = 1 ∧ fGamma (vec2 2 (-1)) = 1 := by
  refine ⟨fun x hx ↦ ?_, by rfl, by rfl, by rfl, by rfl⟩
  rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨by rfl, by rfl⟩ | exact absurd rfl hx
private lemma fGamma_val_zeros :
    fGamma (vec2 (-2) 0) = 0 ∧ fGamma (vec2 0 0) = 0 ∧ fGamma (vec2 2 0) = 0 ∧
      fGamma (vec2 0 2) = 0 ∧ fGamma (vec2 0 (-2)) = 0 ∧
      fGamma (vec2 (-1) 1) = 0 ∧ fGamma (vec2 1 1) = 0 ∧
      fGamma (vec2 (-1) (-1)) = 0 ∧ fGamma (vec2 1 (-1)) = 0 :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

private lemma nat_add_one_le_ceil {x : ℝ} (n : ℕ) (hx : (n : ℝ) < x) :
    ((n + 1 : ℕ) : ℝ) ≤ (Int.ceil x : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ Int.ceil x := by rw [Int.le_ceil_iff]; push_cast; linarith
  exact_mod_cast h1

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

private lemma double_eq_zero_of_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) : f (2 • P) = 0 :=
  two_nsmul P ▸ add_eq_zero_of_sum_gt_five hf (by linarith) (by linarith) (by linarith)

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

private lemma not_covered_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (f ∘ e.symm)) := by
  intro h; apply hcov
  have hsup : Function.support f = e.symm '' Function.support (f ∘ e.symm) := by
    ext P; simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
    exact ⟨fun hP ↦ ⟨e P, by simpa using hP, e.symm_apply_apply P⟩,
      fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ⟩
  rw [hsup]; exact h.linearEquiv e.symm

private lemma filter_ge_comp_card (f : (Fin 2 → ZMod 5) → ℝ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) (c : ℝ) :
    (Finset.univ.filter fun Q ↦ c ≤ f (e Q)).card =
      (Finset.univ.filter fun P ↦ c ≤ f P).card := by
  have himg : (Finset.univ.filter fun Q ↦ c ≤ f (e Q)) =
      (Finset.univ.filter fun P ↦ c ≤ f P).image e.symm := by
    ext Q; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h ↦ ⟨e Q, h, e.symm_apply_apply Q⟩, fun ⟨R, hR, hQ⟩ ↦ hQ ▸ by simpa using hR⟩
  rw [himg, Finset.card_image_of_injective _ e.symm.injective]

private lemma not_iso_fAlpha_of_le_four {f : (Fin 2 → ZMod 5) → ℝ} (hle4 : ∀ P, f P ≤ 4) :
    ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ := by
  rintro ⟨φ, hφ⟩
  have h1 := hle4 (φ.symm (vec2 1 0))
  have h2 : f (φ.symm (vec2 1 0)) = fAlpha (vec2 1 0) := by
    simpa using congr_fun hφ (φ.symm (vec2 1 0))
  rw [h2, fAlpha_vec2_10] at h1; linarith

private lemma sum_zmod5_eq {M : Type*} [AddCommMonoid M] (g : ZMod 5 → M) :
    ∑ x : ZMod 5, g x = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
  obtain ⟨h0, h1, h2, h3⟩ := zmod5_012_distinct
  rw [zmod5_univ_eq, sum_insert h0, sum_insert h1, sum_insert h2,
    sum_insert (by simp [h3]), sum_singleton]

private lemma sum_zmod5_shift (x₀ : ZMod 5) (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g x₀ + g (x₀ + 1) + g (x₀ + 2) + g (x₀ + 3) + g (x₀ + 4) := by
  rw [← Fintype.sum_equiv (Equiv.addLeft x₀) (fun x ↦ g (x₀ + x)) g (fun _ ↦ rfl), sum_zmod5_eq]
  simp only [add_zero]; ring

private lemma sum_rows_eq_sum_univ (g : (Fin 2 → ZMod 5) → ℝ) :
    ∑ y : ZMod 5, ∑ x : ZMod 5, g (vec2 x y) = ∑ Q : Fin 2 → ZMod 5, g Q := by
  rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 ↦ g (vec2 p.2 p.1))]
  exact Fintype.sum_equiv
    { toFun := fun p : ZMod 5 × ZMod 5 ↦ vec2 p.2 p.1
      invFun := fun Q ↦ (Q 1, Q 0)
      left_inv := fun _ ↦ rfl
      right_inv := vec2_eta }
    (fun p ↦ g (vec2 p.2 p.1)) g (fun _ ↦ rfl)

private lemma le_five_sub_of_card_four_ge {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    {U : Finset (Fin 2 → ZMod 5)} (hU_def : U = Finset.univ.filter fun P ↦ 3 ≤ f P)
    (hU_card : U.card = 4) {c : ℝ} (hc3 : 3 ≤ c) (hU_ge : ∀ P ∈ U, c ≤ f P)
    {Q : Fin 2 → ZMod 5} (hQU : Q ∉ U) : f Q ≤ 5 - c := by
  obtain ⟨P, hP⟩ := exists_nonincreasing_enum f
  have h34 := (lem_P4P5 hP hf hcov halpha).1
  have hP3_ge : c ≤ f (P 3) := by
    by_contra hlt; push Not at hlt
    have hsub : U.image P.symm ⊆ ({0, 1, 2} : Finset (Fin 25)) := fun i hi ↦ by
      rw [mem_image] at hi; obtain ⟨R, hRU, rfl⟩ := hi
      have hRge : c ≤ f (P (P.symm R)) := by simpa using hU_ge R hRU
      have hlt3 : (P.symm R).val < 3 := by
        change P.symm R < 3; by_contra hge; push Not at hge; linarith [hP 3 (P.symm R) hge]
      simp only [mem_insert, mem_singleton, Fin.ext_iff]; omega
    have hcard_le := (card_le_card hsub).trans fin25_top3_card.le
    rw [Finset.card_image_of_injective _ P.symm.injective, hU_card] at hcard_le; omega
  have hQ_lt3 : f Q < 3 := by
    rw [hU_def, mem_filter] at hQU; push Not at hQU; exact hQU (mem_univ Q)
  have h4_le : (4 : Fin 25) ≤ P.symm Q := by
    by_contra hlt; push Not at hlt
    have hle3 : P.symm Q ≤ 3 := by
      change (P.symm Q).val ≤ 3; change (P.symm Q).val < 4 at hlt; omega
    have hge := hP (P.symm Q) 3 hle3; simp only [Equiv.apply_symm_apply] at hge; linarith
  linarith [show f Q ≤ f (P 4) by simpa using hP 4 (P.symm Q) h4_le]

private lemma no_full_row_klfall {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h10 : 3 < f (vec2 1 0))
    (hU0 : ∀ Q ∈ ({vec2 (-1) 0, vec2 1 0, vec2 (-1) 1, vec2 1 1} : Finset _), 3 ≤ f Q)
    (hfull : ∀ x : ZMod 5, 0 < f (vec2 x (-2))) : False := by
  let UPair : Finset (ZMod 5 × ZMod 5) := {(-1, 0), (1, 0), (-1, 1), (1, 1)}
  have hUPair_gt : ∀ p ∈ UPair, 2.5 < f (vec2 p.1 p.2) := fun p hp ↦ by
    have hmem : vec2 p.1 p.2 ∈ ({vec2 (-1) 0, vec2 1 0, vec2 (-1) 1, vec2 1 1} : Finset _) := by
      simp only [UPair, mem_insert, mem_singleton] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    linarith [hU0 _ hmem]
  have hcross_zero : ∀ x ∈ ({-2, 0, 2} : Finset (ZMod 5)),
      ∀ y ∈ ({-1, 0, 1, 2} : Finset (ZMod 5)), f (vec2 x y) = 0 := by
    intro x hx y hy
    obtain ⟨a, ha, b, hb, hab⟩ := klfall_cross (x, y) hx hy
    have ha_gt := hUPair_gt a ha; have hb_gt := hUPair_gt b hb
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    rcases hab with h | h
    · rw [Prod.mk_add_mk, Prod.mk.injEq] at h; rw [h.1, h.2, ← vec2_add]
      exact add_eq_zero_of_sum_gt_five hf (by linarith) (by linarith) (by linarith)
    · rw [Prod.mk_sub_mk, Prod.mk.injEq] at h; rw [h.1, h.2, ← vec2_sub]
      exact sub_eq_zero_of_sum_gt_five hf (by linarith) (by linarith) (by linarith)
  have hpair5 : ∀ x₁ y₁ x₂ y₂ : ZMod 5, y₁ - y₂ = -2 →
      f (vec2 x₁ y₁) + f (vec2 x₂ y₂) ≤ 5 := fun x₁ y₁ x₂ y₂ hy ↦ by
    by_cases hA : 0 < f (vec2 x₁ y₁)
    · by_cases hB : 0 < f (vec2 x₂ y₂)
      · have hpos : 0 < f (vec2 x₁ y₁ - vec2 x₂ y₂) := by
          rw [vec2_sub, hy]; exact hfull (x₁ - x₂)
        have hceil := hf.sub_ceil_le hA hB hpos
        have h1 := nat_add_one_le_ceil 0 (by simpa using hpos); norm_num at h1; linarith
      · have := le_antisymm (not_lt.mp hB) (hf.nonneg _); linarith [hf.le_five (vec2 x₁ y₁)]
    · have := le_antisymm (not_lt.mp hA) (hf.nonneg _); linarith [hf.le_five (vec2 x₂ y₂)]
  have hb1 := hpair5 1 0 (-1) 2 (by ring); have hb2 := hpair5 1 (-1) (-1) 1 (by ring)
  have hb3 := hpair5 (-1) 0 1 2 (by ring); have hb4 := hpair5 (-1) (-1) 1 1 (by ring)
  have hadj_m2 : ∀ x : ZMod 5, f (vec2 x (-2)) + f (vec2 (x + 1) (-2)) ≤ 2 :=
    fun x ↦ adj_sum_le_two_of_gt_three hf h10 (hfull x) (hfull (x + 1))
  have hm2_0 := hadj_m2 0; have hm2_1 := hadj_m2 1; have hm2_2 := hadj_m2 2
  have hm2_3 := hadj_m2 3; have hm2_4 := hadj_m2 4
  rw [zero_add] at hm2_0; rw [show (1 : ZMod 5) + 1 = 2 by ring] at hm2_1
  rw [show (2 : ZMod 5) + 1 = 3 by ring] at hm2_2; rw [show (3 : ZMod 5) + 1 = 4 by ring] at hm2_3
  rw [show (4 : ZMod 5) + 1 = 0 by rw [zmod5_4eqm1]; ring] at hm2_4
  obtain ⟨⟨xm2, x0, x2⟩, ⟨ym1, y0, y1, y2⟩⟩ := klfall_mem_xy
  have hsum28 := hf.sum_univ_ge; rw [← sum_rows_eq_sum_univ] at hsum28
  simp only [sum_zmod5_eq] at hsum28
  rw [zmod5_3eqm2] at hsum28 hm2_2 hm2_3; rw [zmod5_4eqm1] at hsum28 hm2_3 hm2_4
  linarith [hcross_zero (-2) xm2 2 y2, hcross_zero 0 x0 2 y2, hcross_zero 2 x2 2 y2,
    hcross_zero (-2) xm2 1 y1, hcross_zero 0 x0 1 y1, hcross_zero 2 x2 1 y1,
    hcross_zero (-2) xm2 0 y0, hcross_zero 0 x0 0 y0, hcross_zero 2 x2 0 y0,
    hcross_zero (-2) xm2 (-1) ym1, hcross_zero 0 x0 (-1) ym1, hcross_zero 2 x2 (-1) ym1]

private lemma no_full_row_gamma {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h10 : 3 < f (vec2 1 0))
    (hU_card : (Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P).card = 4)
    (y₀ : ZMod 5) : ¬ ∀ x : ZMod 5, 0 < f (vec2 x y₀) := by
  intro hfull; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := vec2 1 0) (by linarith)
  have hy0 : y₀ ≠ 0 := fun hy ↦ by have := hfull 0; rw [hy, vec2_00, h0] at this; linarith
  let ey := mat2Equiv 1 0 0 (y₀ * (-2)⁻¹) (by simp [hy0, zmod5_2ne0])
  let f₁ := f ∘ ey; have hf₁ : IsFishy f₁ := hf.comp_linearEquiv ey
  have hey10 : ey (vec2 1 0) = vec2 1 0 := by ext i; fin_cases i <;> simp [ey, mat2Equiv]
  have heym2 : ∀ x : ZMod 5, ey (vec2 x (-2)) = vec2 x y₀ := fun x ↦ by
    ext i; fin_cases i <;> [simp [ey, mat2Equiv];
      (change 0 * x + y₀ * (-2)⁻¹ * (-2) = y₀;
       rw [zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ zmod5_m2ne0, mul_one])]
  have h10₁ : 3 < f₁ (vec2 1 0) := by simpa [f₁, hey10] using h10
  have hfull₁ : ∀ x : ZMod 5, 0 < f₁ (vec2 x (-2)) := fun x ↦ by simpa [f₁, heym2 x] using hfull x
  let U₁ := Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f₁ P
  have hU₁_card : U₁.card = 4 := (filter_ge_comp_card f ey 3).trans hU_card
  have hU₁_rows : ∀ P ∈ U₁, P 1 = 0 ∨ P 1 = 1 := fun P hP ↦ by
    rw [mem_filter] at hP; have hPvec := vec2_eta P
    have hnotm2 : P 1 ≠ -2 := fun hm2 ↦ by
      have hx : 3 ≤ f₁ (vec2 (P 0) (-2)) := by rw [← hm2, hPvec]; exact hP.2
      linarith [adj_sum_le_two_of_gt_three hf₁ h10₁ (hfull₁ (P 0)) (hfull₁ (P 0 + 1)),
        hf₁.nonneg (vec2 (P 0 + 1) (-2))]
    have hnotm1 : P 1 ≠ -1 := fun hm1 ↦ by
      have hx : 2.5 < f₁ (vec2 (P 0) (-1)) := by rw [← hm1, hPvec]; linarith [hP.2]
      have hz := double_eq_zero_of_gt_five_halves hf₁ hx
      rw [two_nsmul_vec2, show (2 : ZMod 5) * (-1) = -2 by ring] at hz; linarith [hfull₁ (2 * P 0)]
    have hnot2 : P 1 ≠ 2 := fun h2 ↦ by
      have hx : 3 ≤ f₁ (vec2 (P 0) 2) := by rw [← h2, hPvec]; exact hP.2
      have hz := sub_eq_zero_of_sum_gt_five hf₁ (P := vec2 1 0) (Q := vec2 (P 0) 2)
        (by linarith) (by linarith) (by linarith)
      rw [vec2_sub, show (0 : ZMod 5) - 2 = -2 by ring] at hz; linarith [hfull₁ (1 - P 0)]
    rcases zmod5_sym_cases (P 1) with h | h | h | h | h <;>
      first | exact Or.inl h | exact Or.inr h |
        exact absurd h hnotm2 | exact absurd h hnotm1 | exact absurd h hnot2
  let R0 : Finset (ZMod 5) := Finset.univ.filter fun x ↦ 3 ≤ f₁ (vec2 x 0)
  let R1 : Finset (ZMod 5) := Finset.univ.filter fun x ↦ 3 ≤ f₁ (vec2 x 1)
  have hno_adj : ∀ y : ZMod 5, ∀ x ∈ Finset.univ.filter (fun x ↦ 3 ≤ f₁ (vec2 x y)),
      x + 1 ∉ Finset.univ.filter (fun x ↦ 3 ≤ f₁ (vec2 x y)) := fun y x hx hx1 ↦ by
    rw [mem_filter] at hx hx1
    linarith [(adj_eq_zero_of_gt_two hf₁ h10₁ (x := x) (y := y) (by linarith [hx.2])).1, hx1.2]
  have hcard_le2 : ∀ y : ZMod 5, (Finset.univ.filter fun x ↦ 3 ≤ f₁ (vec2 x y)).card ≤ 2 :=
    fun y ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨x, hx, hx1⟩ := zmod5_adj3 _ hgt; exact hno_adj y x hx hx1
  have hR0_le2 : R0.card ≤ 2 := hcard_le2 0; have hR1_le2 : R1.card ≤ 2 := hcard_le2 1
  have hU₁_sub : U₁ ⊆ R0.image (fun x ↦ vec2 x 0) ∪ R1.image (fun x ↦ vec2 x 1) := fun P hP ↦ by
    rw [mem_union, mem_image, mem_image]
    have hP3 := (mem_filter.mp hP).2; have hPvec := vec2_eta P
    rcases hU₁_rows P hP with h0' | h1' <;>
      [left; right] <;>
      exact ⟨P 0, mem_filter.mpr ⟨mem_univ _, by first | rwa [← h0', hPvec] | rwa [← h1', hPvec]⟩,
        by first | rw [← h0', hPvec] | rw [← h1', hPvec]⟩
  have hsum_card : 4 ≤ R0.card + R1.card := by
    have h1 := (card_le_card hU₁_sub).trans (card_union_le _ _)
    have h2 : (R0.image (fun x ↦ vec2 x 0)).card ≤ R0.card := card_image_le
    have h3 : (R1.image (fun x ↦ vec2 x 1)).card ≤ R1.card := card_image_le
    omega
  have hR0_sub : R0 ⊆ {-1, 1} := fun x hx ↦ by
    rw [mem_filter] at hx
    have hx0 : x ≠ 0 := fun h ↦ by
      subst h; have hz := zero_eq_zero_of_exists_gt_five_halves hf₁ (P := vec2 1 0) (by linarith)
      rw [← vec2_00] at hz; linarith [hx.2]
    have hx2 : x ≠ 2 := fun h ↦ by
      subst h; have hz := double_eq_zero_of_gt_five_halves hf₁ (P := vec2 1 0) (by linarith)
      rw [two_nsmul_vec2, mul_one, mul_zero] at hz; linarith [hx.2]
    have hxm2 : x ≠ -2 := fun h ↦ by
      subst h; have hz := double_eq_zero_of_gt_five_halves hf₁ (P := vec2 (-2) 0) (by linarith)
      rw [two_nsmul_vec2, mul_zero, zmod5_2mulm2] at hz; linarith
    rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;>
      first | (simp; done) | exact absurd rfl hxm2 | exact absurd rfl hx0 | exact absurd rfl hx2
  have hR0_eq : R0 = {-1, 1} :=
    Finset.eq_of_subset_of_card_le hR0_sub (by rw [zmod5_pair_pm1_card]; omega)
  obtain ⟨s, hR1_eq⟩ := zmod5_nonadj_pair R1 (by omega) (hno_adj 1)
  let esh := mat2Equiv 1 s 0 1 (by simp); let f₂ := f₁ ∘ esh
  have hesh0 : ∀ x : ZMod 5, esh (vec2 x 0) = vec2 x 0 := fun x ↦ by
    ext i; fin_cases i <;> simp [esh, mat2Equiv]
  have heshm2 : ∀ x : ZMod 5, esh (vec2 x (-2)) = vec2 (x - 2 * s) (-2) := fun x ↦ by
    ext i; fin_cases i <;> [(change 1 * x + s * (-2) = x - 2 * s; ring); simp [esh, mat2Equiv]]
  have hesh1 : ∀ x : ZMod 5, esh (vec2 x 1) = vec2 (s + x) 1 := fun x ↦ by
    ext i; fin_cases i <;> [(change 1 * x + s * 1 = s + x; ring); simp [esh, mat2Equiv]]
  have hm10_3 : 3 ≤ f₂ (vec2 (-1) 0) :=
    by simpa [f₂, hesh0] using (mem_filter.mp (by rw [hR0_eq]; simp : (-1 : ZMod 5) ∈ R0)).2
  have hm11_3 : 3 ≤ f₂ (vec2 (-1) 1) := by
    simpa [f₂, hesh1 (-1), sub_eq_add_neg] using
      (mem_filter.mp (by rw [hR1_eq]; simp : s - 1 ∈ R1)).2
  have h11_3 : 3 ≤ f₂ (vec2 1 1) :=
    by simpa [f₂, hesh1 1] using (mem_filter.mp (by rw [hR1_eq]; simp : s + 1 ∈ R1)).2
  refine no_full_row_klfall (hf₁.comp_linearEquiv esh) (by simpa [f₂, hesh0] using h10₁)
    (fun Q hQ ↦ ?_) (fun x ↦ by simpa [f₂, heshm2 x] using hfull₁ (x - 2 * s))
  simp only [mem_insert, mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl <;>
    [exact hm10_3; (simpa [f₂, hesh0] using h10₁.le); exact hm11_3; exact h11_3]

private noncomputable def indU (f : (Fin 2 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5) : ℝ :=
  if 3 ≤ f P then 1 else 0

private lemma pair_le_two_ind_add_two {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h10 : 3 < f (vec2 1 0)) (hle4 : ∀ P, f P ≤ 4)
    (hle2 : ∀ P, f P < 3 → f P ≤ 2) (a j : ZMod 5) :
    f (vec2 a j) + f (vec2 (a + 1) j) ≤
      2 * (indU f (vec2 a j) + indU f (vec2 (a + 1) j)) + 2 ∧
      (f (vec2 a j) + f (vec2 (a + 1) j) =
        2 * (indU f (vec2 a j) + indU f (vec2 (a + 1) j)) + 2 →
        (3 ≤ f (vec2 a j) → f (vec2 a j) = 4) ∧
          (3 ≤ f (vec2 (a + 1) j) → f (vec2 (a + 1) j) = 4)) := by
  by_cases ha : 3 ≤ f (vec2 a j)
  · have hz1 : f (vec2 (a + 1) j) = 0 :=
      (adj_eq_zero_of_gt_two hf h10 (by linarith : 2 < f (vec2 a j))).1
    have hna1 : ¬ 3 ≤ f (vec2 (a + 1) j) := by linarith
    rw [show indU f (vec2 a j) = 1 by simp [indU, ha],
      show indU f (vec2 (a + 1) j) = 0 by simp [indU, hna1]]
    have h4 := hle4 (vec2 a j)
    exact ⟨by linarith, fun heq ↦ ⟨fun _ ↦ by linarith, fun h ↦ False.elim (hna1 h)⟩⟩
  · by_cases ha1 : 3 ≤ f (vec2 (a + 1) j)
    · have hza : f (vec2 a j) = 0 := by
        have hz := (adj_eq_zero_of_gt_two hf h10 (by linarith : 2 < f (vec2 (a + 1) j))).2
        rwa [show a + 1 - 1 = a by ring] at hz
      rw [show indU f (vec2 a j) = 0 by simp [indU, ha],
        show indU f (vec2 (a + 1) j) = 1 by simp [indU, ha1]]
      have h4 := hle4 (vec2 (a + 1) j)
      exact ⟨by linarith, fun heq ↦ ⟨fun h ↦ False.elim (ha h), fun _ ↦ by linarith⟩⟩
    · rw [show indU f (vec2 a j) = 0 by simp [indU, ha],
        show indU f (vec2 (a + 1) j) = 0 by simp [indU, ha1]]
      have hb0 := hle2 _ (not_le.mp ha); have hb1 := hle2 _ (not_le.mp ha1)
      have hsum2 : f (vec2 a j) + f (vec2 (a + 1) j) ≤ 2 := by
        by_cases hp0 : 0 < f (vec2 a j)
        · by_cases hp1 : 0 < f (vec2 (a + 1) j)
          · exact adj_sum_le_two_of_gt_three hf h10 hp0 hp1
          · have := le_antisymm (not_lt.mp hp1) (hf.nonneg _); linarith
        · have := le_antisymm (not_lt.mp hp0) (hf.nonneg _); linarith
      exact ⟨by linarith, fun _ ↦ ⟨fun h ↦ False.elim (ha h), fun h ↦ False.elim (ha1 h)⟩⟩

private lemma row_rigidity_gamma {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (h10 : 3 < f (vec2 1 0)) (hle4 : ∀ P, f P ≤ 4)
    (hU_card : (Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P).card = 4) :
    (∀ P, 3 ≤ f P → f P = 4) ∧ (∀ P, f P < 3 → f P ≤ 1) ∧
      (∀ j : ZMod 5, ∃ x₀ : ZMod 5, f (vec2 x₀ j) = 0) ∧
      (∀ j : ZMod 5, ∑ x : ZMod 5, f (vec2 x j) =
        2 * ((Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x j)).card : ℝ) + 4) := by
  have halpha := not_iso_fAlpha_of_le_four hle4
  let U := Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P
  have hle2 : ∀ P, f P < 3 → f P ≤ 2 := fun P hP ↦ by
    have hnotU : P ∉ U := by simp [U, not_le.mpr hP]
    linarith [le_five_sub_of_card_four_ge hf hcov halpha rfl hU_card le_rfl
      (fun Q hQ ↦ (mem_filter.mp hQ).2) hnotU]
  have hex_zero : ∀ j : ZMod 5, ∃ x₀ : ZMod 5, f (vec2 x₀ j) = 0 := fun j ↦ by
    have hnf := no_full_row_gamma hf h10 hU_card j
    push Not at hnf; obtain ⟨x₀, hx₀⟩ := hnf; exact ⟨x₀, le_antisymm hx₀ (hf.nonneg _)⟩
  have hind_row : ∀ j : ZMod 5, ∑ x : ZMod 5, indU f (vec2 x j) =
      ((Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x j)).card : ℝ) := fun j ↦ by
    simp only [indU, Finset.sum_boole]
  have hind_univ : ∑ Q : Fin 2 → ZMod 5, indU f Q = 4 := by
    have hc : ∑ Q : Fin 2 → ZMod 5, indU f Q = (U.card : ℝ) := by simp [indU, U, Finset.sum_boole]
    rw [hc, hU_card]; norm_num
  have hrow_le : ∀ j : ZMod 5,
      ∑ x : ZMod 5, f (vec2 x j) ≤ 2 * (∑ x : ZMod 5, indU f (vec2 x j)) + 4 := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := hex_zero j; have hi₀ : indU f (vec2 x₀ j) = 0 := by simp [indU, hx₀]
    have hp1 := (pair_le_two_ind_add_two hf h10 hle4 hle2 (x₀ + 1) j).1
    have hp3 := (pair_le_two_ind_add_two hf h10 hle4 hle2 (x₀ + 3) j).1
    rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at hp1; rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at hp3
    rw [sum_zmod5_shift x₀, sum_zmod5_shift x₀ (fun x ↦ indU f (vec2 x j)), hx₀, hi₀]; linarith
  have hrhs28 : ∑ j : ZMod 5, (2 * (∑ x : ZMod 5, indU f (vec2 x j)) + 4) = 28 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rows_eq_sum_univ, hind_univ]; norm_num
  have hlhs28 : 28 ≤ ∑ j : ZMod 5, ∑ x : ZMod 5, f (vec2 x j) := by
    rw [sum_rows_eq_sum_univ]; exact hf.sum_univ_ge
  have hrow_eq : ∀ j : ZMod 5,
      ∑ x : ZMod 5, f (vec2 x j) = 2 * (∑ x : ZMod 5, indU f (vec2 x j)) + 4 := fun j ↦ by
    by_contra hne
    linarith [Finset.sum_lt_sum (fun i _ ↦ hrow_le i)
      ⟨j, mem_univ j, lt_of_le_of_ne (hrow_le j) hne⟩]
  have hU_eq4 : ∀ P, 3 ≤ f P → f P = 4 := fun P hP3 ↦ by
    let j := P 1; obtain ⟨x₀, hx₀⟩ := hex_zero j
    have hi₀ : indU f (vec2 x₀ j) = 0 := by simp [indU, hx₀]
    have hp1 := pair_le_two_ind_add_two hf h10 hle4 hle2 (x₀ + 1) j
    have hp3 := pair_le_two_ind_add_two hf h10 hle4 hle2 (x₀ + 3) j
    rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at hp1; rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at hp3
    have heqj := hrow_eq j
    rw [sum_zmod5_shift x₀, sum_zmod5_shift x₀ (fun x ↦ indU f (vec2 x j)), hx₀, hi₀] at heqj
    have heq1 := hp1.2 (by linarith [hp1.1, hp3.1]); have heq3 := hp3.2 (by linarith [hp1.1, hp3.1])
    have hP3' : 3 ≤ f (vec2 (P 0) j) := by rwa [vec2_eta P]
    rw [← vec2_eta P]
    rcases zmod5_shift_cases (P 0) x₀ with h | h | h | h | h <;> rw [h] at hP3' ⊢ <;>
      [(rw [hx₀] at hP3'; linarith); exact heq1.1 hP3'; exact heq1.2 hP3';
       exact heq3.1 hP3'; exact heq3.2 hP3']
  have hle1 : ∀ P, f P < 3 → f P ≤ 1 := fun P hP ↦ by
    have hnotU : P ∉ U := by simp [U, not_le.mpr hP]
    linarith [le_five_sub_of_card_four_ge hf hcov halpha rfl hU_card (c := 4) (by norm_num)
      (fun Q hQ ↦ (hU_eq4 Q (mem_filter.mp hQ).2).ge) hnotU]
  exact ⟨hU_eq4, hle1, hex_zero, fun j ↦ by rw [← hind_row j]; exact hrow_eq j⟩

private lemma row_type_zero {g : ZMod 5 → ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hle1 : ∀ x, g x ≤ 1) (hsum : ∑ x : ZMod 5, g x = 4)
    {x₀ : ZMod 5} (hx₀ : g x₀ = 0) {x : ZMod 5} (hx : x ≠ x₀) : g x = 1 := by
  have hshift := sum_zmod5_shift x₀ g; rw [hx₀, hsum] at hshift
  have b1 := hle1 (x₀ + 1); have b2 := hle1 (x₀ + 2)
  have b3 := hle1 (x₀ + 3); have b4 := hle1 (x₀ + 4); have _ := hnn x
  rcases zmod5_ne_shift_cases x x₀ hx with rfl | rfl | rfl | rfl <;> linarith

private lemma row_type_one {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h10 : 3 < f (vec2 1 0)) (hle1 : ∀ P, f P < 3 → f P ≤ 1) {j u : ZMod 5}
    (hu : f (vec2 u j) = 4) (hnot : ∀ x : ZMod 5, x ≠ u → f (vec2 x j) < 3)
    (hsum : ∑ x : ZMod 5, f (vec2 x j) = 6) :
    f (vec2 (u + 1) j) = 0 ∧ f (vec2 (u - 1) j) = 0 ∧
      f (vec2 (u + 2) j) = 1 ∧ f (vec2 (u - 2) j) = 1 := by
  obtain ⟨hz1, hzm1⟩ := adj_eq_zero_of_gt_two hf h10 (x := u) (y := j) (by linarith)
  have hshift := sum_zmod5_shift u (fun x ↦ f (vec2 x j))
  rw [hu, hz1, hsum, show u + 4 = u - 1 by rw [zmod5_4eqm1]; ring, hzm1,
    show u + 3 = u - 2 by rw [zmod5_3eqm2]; ring] at hshift
  have b2 := hle1 _ (hnot (u + 2) (zmod5_add_two_ne u))
  have bm2 := hle1 _ (hnot (u - 2) (zmod5_sub_two_ne u))
  exact ⟨hz1, hzm1, by linarith, by linarith⟩

private lemma row_type_two {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    {u₁ u₂ : ZMod 5} (hne : u₁ ≠ u₂) (hu₁ : g u₁ = 4) (hu₂ : g u₂ = 4)
    (hsum : ∑ x : ZMod 5, g x ≤ 8) {x : ZMod 5} (hx1 : x ≠ u₁) (hx2 : x ≠ u₂) : g x = 0 := by
  have hpair : ∑ z ∈ ({u₁, u₂, x} : Finset (ZMod 5)), g z ≤ ∑ z : ZMod 5, g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ ↦ hnn z)
  rw [Finset.sum_insert (by simp [hne, hx1.symm]), Finset.sum_pair hx2.symm, hu₁, hu₂] at hpair
  linarith [hnn x]

private lemma lem_gamma_fig {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f) (h10 : f (vec2 1 0) = 4)
    (hU_card : (Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P).card = 4)
    (hU_eq4 : ∀ P, 3 ≤ f P → f P = 4) (hle1 : ∀ P, f P < 3 → f P ≤ 1)
    (hrow_eq : ∀ j : ZMod 5, ∑ x : ZMod 5, f (vec2 x j) =
      2 * ((Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x j)).card : ℝ) + 4)
    (hR1_ne : (Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x 1)).Nonempty)
    (hR2_emp : (Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x 2)) = ∅)
    (h02 : f (vec2 0 2) = 0) : f = fGamma := by
  have h10_gt3 : 3 < f (vec2 1 0) := by linarith
  let U := Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P
  have hones_of_not3 : ∀ j : ZMod 5, (∀ x : ZMod 5, f (vec2 x j) < 3) → f (vec2 0 j) = 0 →
      ∀ x : ZMod 5, x ≠ 0 → f (vec2 x j) = 1 := fun j hlt3 h0j x hx ↦ by
    have hemp : (Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x j)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun z _ ↦ not_le.mpr (hlt3 z)
    have h := hrow_eq j; rw [hemp, card_empty] at h; norm_num at h
    exact row_type_zero (fun z ↦ hf.nonneg _) (fun z ↦ hle1 _ (hlt3 z)) h h0j hx
  have hsum6_of_zero : ∀ j : ZMod 5, f (vec2 0 j) = 4 →
      (∀ x : ZMod 5, x ≠ 0 → f (vec2 x j) < 3) → ∑ x : ZMod 5, f (vec2 x j) = 6 :=
    fun j h0j hlt3 ↦ by
      have heq0 : (Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x j)) = {0} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h ↦ by by_contra hne; linarith [hlt3 x hne], fun h ↦ h ▸ by linarith⟩
      have h := hrow_eq j; rw [heq0, card_singleton] at h; norm_num at h; exact h
  have hnot3_R2 : ∀ x : ZMod 5, f (vec2 x 2) < 3 := fun x ↦ by
    by_contra hge; exact notMem_empty x (hR2_emp ▸ mem_filter.mpr ⟨mem_univ _, not_lt.mp hge⟩)
  have hR2_ones := hones_of_not3 2 hnot3_R2 h02
  have hR1_not_ne0 : ∀ x : ZMod 5, x ≠ 0 → f (vec2 x 1) < 3 := fun x hx ↦ by
    by_contra hge; push Not at hge
    have hz := double_eq_zero_of_gt_five_halves hf (P := vec2 x 1) (by linarith)
    rw [two_nsmul_vec2, mul_one, hR2_ones (2 * x) (zmod5_two_mul_ne_zero x hx)] at hz; linarith
  obtain ⟨x₁, hx₁⟩ := hR1_ne
  have hx₁0 : x₁ = 0 := by by_contra hne; linarith [(mem_filter.mp hx₁).2, hR1_not_ne0 x₁ hne]
  subst hx₁0; have h01 : f (vec2 0 1) = 4 := hU_eq4 _ (mem_filter.mp hx₁).2
  obtain ⟨h11_0, hm11_0, h21_1, hm21_1⟩ :=
    row_type_one hf h10_gt3 hle1 h01 hR1_not_ne0 (hsum6_of_zero 1 h01 hR1_not_ne0)
  rw [zero_add] at h11_0 h21_1; rw [zero_sub] at hm11_0 hm21_1
  have hnot_double_pos : ∀ P : Fin 2 → ZMod 5, 0 < f (2 • P) → f P < 3 := fun P hpos ↦ by
    by_contra hge; linarith [double_eq_zero_of_gt_five_halves hf (P := P) (by linarith)]
  have hnot_sub_pos : ∀ A P : Fin 2 → ZMod 5, f A = 4 → 0 < f (A - P) → f P < 3 :=
    fun A P hA hpos ↦ by
      by_contra hge; linarith [sub_eq_zero_of_sum_gt_five hf (P := A) (Q := P)
        (by linarith) (by linarith) (by linarith)]
  have h00_0 : f (vec2 0 0) = 0 :=
    vec2_00.symm ▸ zero_eq_zero_of_exists_gt_five_halves hf (P := vec2 1 0) (by linarith)
  have h20_0 : f (vec2 2 0) = 0 := by
    have hz := double_eq_zero_of_gt_five_halves hf (P := vec2 1 0) (by linarith)
    rwa [two_nsmul_vec2, mul_one, mul_zero] at hz
  have hm20_lt3 : f (vec2 (-2) 0) < 3 :=
    hnot_double_pos _ (by rw [two_nsmul_vec2, mul_zero, zmod5_2mulm2]; linarith)
  have h1m1_0 : f (vec2 1 (-1)) = 0 := by
    have hz := sub_eq_zero_of_sum_gt_five hf (P := vec2 1 0) (Q := vec2 0 1)
      (by linarith) (by linarith) (by linarith)
    rwa [vec2_sub, sub_zero, zero_sub] at hz
  have hnot3_Rm2 : ∀ x : ZMod 5, f (vec2 x (-2)) < 3 := fun x ↦ by
    rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl
    · exact hnot_sub_pos (vec2 1 0) _ h10 (by
        rw [vec2_sub, zmod5_1subm2, show (0 : ZMod 5) - (-2) = 2 by ring,
          hR2_ones (-2) zmod5_m2ne0]; norm_num)
    · exact hnot_double_pos _ (by
        rw [two_nsmul_vec2, show (2 : ZMod 5) * (-1) = -2 by ring, zmod5_2mulm2, hm21_1]; norm_num)
    · exact hnot_double_pos _ (by rw [two_nsmul_vec2, mul_zero, zmod5_2mulm2]; linarith)
    · exact hnot_double_pos _ (by rw [two_nsmul_vec2, mul_one, zmod5_2mulm2, h21_1]; norm_num)
    · exact hnot_sub_pos (vec2 1 0) _ h10 (by
        rw [vec2_sub, show (1 : ZMod 5) - 2 = -1 by ring, show (0 : ZMod 5) - (-2) = 2 by ring,
          hR2_ones (-1) zmod5_m1ne0]; norm_num)
  have hRm1_not_ne0 : ∀ x : ZMod 5, x ≠ 0 → f (vec2 x (-1)) < 3 := fun x hx ↦ by
    rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl
    · exact hnot_sub_pos (vec2 0 1) _ h01 (by
        rw [vec2_sub, show (0 : ZMod 5) - (-2) = 2 by ring, show (1 : ZMod 5) - (-1) = 2 by ring,
          hR2_ones 2 zmod5_2ne0]; norm_num)
    · exact hnot_sub_pos (vec2 1 0) _ h10 (by
        rw [vec2_sub, show (1 : ZMod 5) - (-1) = 2 by ring, show (0 : ZMod 5) - (-1) = 1 by ring,
          h21_1]; norm_num)
    · exact absurd rfl hx
    · linarith
    · exact hnot_sub_pos (vec2 0 1) _ h01 (by
        rw [vec2_sub, zero_sub, show (1 : ZMod 5) - (-1) = 2 by ring, hR2_ones (-2) zmod5_m2ne0]
        norm_num)
  have hU_sub : U ⊆ {vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 0 (-1)} := fun P hPU ↦ by
    have hP3 := (mem_filter.mp hPU).2; rw [← vec2_eta P] at hP3 ⊢
    rcases zmod5_sym_cases (P 1) with hy | hy | hy | hy | hy <;> rw [hy] at hP3 ⊢
    · linarith [hnot3_Rm2 (P 0)]
    · by_cases hx0 : P 0 = 0 <;> [(rw [hx0]; simp); linarith [hRm1_not_ne0 (P 0) hx0]]
    · rcases zmod5_sym_cases (P 0) with hx | hx | hx | hx | hx <;> rw [hx] at hP3 ⊢ <;>
        first | (simp; done) | linarith
    · by_cases hx0 : P 0 = 0 <;> [(rw [hx0]; simp); linarith [hR1_not_ne0 (P 0) hx0]]
    · linarith [hnot3_R2 (P 0)]
  have hU_eq : U = {vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 0 (-1)} :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [hU_card, axes_finset_card])
  have hm10 : f (vec2 (-1) 0) = 4 := hU_eq4 _ (mem_filter.mp (by rw [hU_eq]; simp : _ ∈ U)).2
  have h0m1 : f (vec2 0 (-1)) = 4 := hU_eq4 _ (mem_filter.mp (by rw [hU_eq]; simp : _ ∈ U)).2
  have hm20_0 : f (vec2 (-2) 0) = 0 := by
    have hsub0 : (Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x 0)) ⊆ {1, -1} := fun x hx ↦ by
      have hx3 := (mem_filter.mp hx).2
      rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;> first | (simp; done) | linarith
    have hc_le2 : ((Finset.univ.filter fun x : ZMod 5 ↦ 3 ≤ f (vec2 x 0)).card : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card hsub0).trans zmod5_pair_1m1_card.le
    exact row_type_two (g := fun z ↦ f (vec2 z 0)) (fun z ↦ hf.nonneg _)
      zmod5_1nem1 h10 hm10 (by linarith [hrow_eq 0]) zmod5_m2ne1 zmod5_m2nem1
  obtain ⟨h1m1_0', hm1m1_0, h2m1_1, hm2m1_1⟩ :=
    row_type_one hf h10_gt3 hle1 h0m1 hRm1_not_ne0 (hsum6_of_zero (-1) h0m1 hRm1_not_ne0)
  rw [zero_add] at h1m1_0' h2m1_1; rw [zero_sub] at hm1m1_0 hm2m1_1
  have h0m2_0 : f (vec2 0 (-2)) = 0 := by
    have hz := double_eq_zero_of_gt_five_halves hf (P := vec2 0 (-1)) (by linarith)
    rwa [two_nsmul_vec2, mul_zero, show (2 : ZMod 5) * (-1) = -2 by ring] at hz
  have hRm2_ones := hones_of_not3 (-2) hnot3_Rm2 h0m2_0
  obtain ⟨g10, gm10, g01, g0m1⟩ := fGamma_val_axes
  obtain ⟨gones2, gm21, g21, gm2m1, g2m1⟩ := fGamma_val_ones
  obtain ⟨gm20, g00, g20, g02, g0m2, gm11, g11, gm1m1, g1m1⟩ := fGamma_val_zeros
  ext P; rw [← vec2_eta P]; rcases zmod5_sym_cases (P 1) with hy | hy | hy | hy | hy <;> rw [hy]
  · by_cases hx0 : P 0 = 0 <;>
      [rw [hx0, h0m2_0, g0m2]; rw [hRm2_ones (P 0) hx0, (gones2 (P 0) hx0).2]]
  · rcases zmod5_sym_cases (P 0) with hx | hx | hx | hx | hx <;> rw [hx] <;>
      [rw [hm2m1_1, gm2m1]; rw [hm1m1_0, gm1m1]; rw [h0m1, g0m1];
       rw [h1m1_0, g1m1]; rw [h2m1_1, g2m1]]
  · rcases zmod5_sym_cases (P 0) with hx | hx | hx | hx | hx <;> rw [hx] <;>
      [rw [hm20_0, gm20]; rw [hm10, gm10]; rw [h00_0, g00]; rw [h10, g10]; rw [h20_0, g20]]
  · rcases zmod5_sym_cases (P 0) with hx | hx | hx | hx | hx <;> rw [hx] <;>
      [rw [hm21_1, gm21]; rw [hm11_0, gm11]; rw [h01, g01]; rw [h11_0, g11]; rw [h21_1, g21]]
  · by_cases hx0 : P 0 = 0 <;>
      [rw [hx0, h02, g02]; rw [hR2_ones (P 0) hx0, (gones2 (P 0) hx0).1]]

/-- If $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ is a fishy function with $3 < \|f\|_\infty \le 4$
and at least four points satisfy $f(P) \ge 3$, then either $\mathrm{supp}(f)$ can be covered by
three parallel lines or $f$ is linearly equivalent to $f_\gamma$. -/
theorem lem_gamma {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hmax3 : ∃ P : Fin 2 → ZMod 5, 3 < f P)
    (hle4 : ∀ P : Fin 2 → ZMod 5, f P ≤ 4)
    (hcard4 : 4 ≤ (Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P).card) :
    CoveredByThreeParallelLines (Function.support f) ∨
      ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fGamma ∘ φ := by
  by_cases hcov : CoveredByThreeParallelLines (Function.support f)
  · exact Or.inl hcov
  refine Or.inr ?_; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have halpha := not_iso_fAlpha_of_le_four hle4
  have hU_card : (Finset.univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f P).card = 4 :=
    le_antisymm ((card_le_card fun P hP ↦ mem_filter.mpr
      ⟨mem_univ _, by linarith [(mem_filter.mp hP).2]⟩).trans
      (lem_P4P5_subset hf hcov halpha).2.2) hcard4
  obtain ⟨P₀, hP₀⟩ := hmax3
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := P₀) (by linarith)
  have hne0 : P₀ ≠ 0 := fun h ↦ by rw [h, h0] at hP₀; linarith
  have hex_coord : P₀ 0 ≠ 0 ∨ P₀ 1 ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  obtain ⟨e₁, he₁⟩ :
      ∃ e₁ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), e₁ P₀ = vec2 1 0 := by
    rcases hex_coord with ha | hb <;>
      [refine ⟨mat2Equiv (P₀ 0)⁻¹ 0 (-P₀ 1 * (P₀ 0)⁻¹) 1 (by simp [ha]), ?_⟩;
       refine ⟨mat2Equiv 0 (P₀ 1)⁻¹ 1 (-P₀ 0 * (P₀ 1)⁻¹) (by simp [hb]), ?_⟩] <;>
      (ext i; fin_cases i <;> simp [mat2Equiv, mul_assoc, *])
  let f₁ := f ∘ e₁.symm; have hf₁ : IsFishy f₁ := hf.comp_linearEquiv e₁.symm
  have h10₁ : 3 < f₁ (vec2 1 0) := by
    have hs : e₁.symm (vec2 1 0) = P₀ := e₁.injective (by rw [e₁.apply_symm_apply, he₁])
    simpa [f₁, hs] using hP₀
  have hU₁_card : (Finset.univ.filter fun Q ↦ 3 ≤ f₁ Q).card = 4 :=
    (filter_ge_comp_card f e₁.symm 3).trans hU_card
  obtain ⟨hU₁_eq4, hle1₁, hex_zero₁, hrow_eq₁⟩ :=
    row_rigidity_gamma hf₁ (not_covered_comp hcov e₁) h10₁ (fun Q ↦ hle4 (e₁.symm Q)) hU₁_card
  let Uj : ZMod 5 → Finset (ZMod 5) := fun j ↦ Finset.univ.filter fun x ↦ 3 ≤ f₁ (vec2 x j)
  have hUj_le2 : ∀ j : ZMod 5, (Uj j).card ≤ 2 := fun j ↦ by
    by_contra hgt; push Not at hgt; obtain ⟨x, hx, hx1⟩ := zmod5_adj3 (Uj j) hgt
    rw [mem_filter] at hx hx1
    linarith [(adj_eq_zero_of_gt_two hf₁ h10₁ (x := x) (y := j) (by linarith [hx.2])).1, hx1.2]
  have hUj_sum : ∑ j : ZMod 5, (Uj j).card = 4 := by
    have hr : ∑ j : ZMod 5, ((Uj j).card : ℝ) = ∑ Q : Fin 2 → ZMod 5, indU f₁ Q := by
      rw [← sum_rows_eq_sum_univ]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Uj, indU, Finset.sum_boole]
    exact_mod_cast hr.trans (by simp [indU, Finset.sum_boole, hU₁_card] : _ = (4 : ℝ))
  let M : Finset (ZMod 5) := Finset.univ.filter fun j ↦ (Uj j).card = 0
  have h0_pos : 1 ≤ (Uj 0).card :=
    Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, h10₁.le⟩⟩
  have h0_notM : (0 : ZMod 5) ∉ M := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hM_bounds : 1 ≤ M.card ∧ M.card ≤ 3 := by
    have hM_sum : M.card = ∑ j : ZMod 5, (if (Uj j).card = 0 then 1 else 0) := by
      simp [M, Finset.sum_boole]
    rw [sum_zmod5_eq] at hUj_sum hM_sum
    have c0 := hUj_le2 0; have c1 := hUj_le2 1; have c2 := hUj_le2 2
    have c3 := hUj_le2 3; have c4 := hUj_le2 4; split_ifs at hM_sum <;> omega
  obtain ⟨j₀, hj₀_ne0, hj₀_notM, h2j₀_M⟩ :=
    zmod5_exists_notMem_double_mem M h0_notM hM_bounds.1 hM_bounds.2
  obtain ⟨x₂, hx₂⟩ := hex_zero₁ (2 * j₀)
  let e₂ := mat2Equiv 1 (3 * x₂) 0 j₀ (by simp [hj₀_ne0]); let f₂ := f₁ ∘ e₂
  have he₂_row : ∀ x y : ZMod 5, e₂ (vec2 x y) = vec2 (x + 3 * x₂ * y) (j₀ * y) := fun x y ↦ by
    ext i; fin_cases i <;>
      [(change 1 * x + 3 * x₂ * y = x + 3 * x₂ * y; ring); (change 0 * x + j₀ * y = j₀ * y; ring)]
  have hf₂_row_sum : ∀ y : ZMod 5, ∑ x : ZMod 5, f₂ (vec2 x y) =
      ∑ z : ZMod 5, f₁ (vec2 z (j₀ * y)) := fun y ↦ by
    rw [show (∑ x : ZMod 5, f₂ (vec2 x y)) = ∑ x : ZMod 5, f₁ (vec2 (x + 3 * x₂ * y) (j₀ * y)) from
      Finset.sum_congr rfl fun x _ ↦ by simp [f₂, he₂_row x y]]
    exact Fintype.sum_equiv (Equiv.addRight (3 * x₂ * y))
      (fun x ↦ f₁ (vec2 (x + 3 * x₂ * y) (j₀ * y))) (fun z ↦ f₁ (vec2 z (j₀ * y))) (fun _ ↦ rfl)
  have hf₂_Uj_card : ∀ y : ZMod 5,
      (univ.filter fun x : ZMod 5 ↦ 3 ≤ f₂ (vec2 x y)).card = (Uj (j₀ * y)).card := fun y ↦ by
    have himg : (univ.filter fun x : ZMod 5 ↦ 3 ≤ f₂ (vec2 x y)).image
        (fun x ↦ x + 3 * x₂ * y) = Uj (j₀ * y) := by
      ext z; simp only [Uj, mem_image, mem_filter, mem_univ, true_and, f₂, Function.comp_apply]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ by rwa [he₂_row x y] at hx, fun hz ↦
        ⟨z - 3 * x₂ * y, by rw [he₂_row, show z - 3 * x₂ * y + 3 * x₂ * y = z by ring]; exact hz,
          by ring⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h ↦ by linear_combination h)]
  have hR1₂_ne : (univ.filter fun x : ZMod 5 ↦ 3 ≤ f₂ (vec2 x 1)).Nonempty := by
    rw [← Finset.card_pos, hf₂_Uj_card 1, mul_one]
    exact Nat.pos_of_ne_zero fun hc0 ↦ hj₀_notM (mem_filter.mpr ⟨mem_univ _, hc0⟩)
  have hR2₂_emp : (univ.filter fun x : ZMod 5 ↦ 3 ≤ f₂ (vec2 x 2)) = ∅ := by
    rw [← Finset.card_eq_zero, hf₂_Uj_card 2, mul_comm j₀ 2]; exact (mem_filter.mp h2j₀_M).2
  have h02₂ : f₂ (vec2 0 2) = 0 := by
    have h6 : (0 : ZMod 5) + 3 * x₂ * 2 = x₂ := by
      rw [zero_add, show 3 * x₂ * 2 = (6 : ZMod 5) * x₂ by ring, zmod5_6eq1, one_mul]
    simpa [f₂, he₂_row 0 2, h6, mul_comm j₀ 2] using hx₂
  have hf₂_eq : f₂ = fGamma :=
    lem_gamma_fig (hf₁.comp_linearEquiv e₂)
      (by simpa [f₂, he₂_row 1 0] using hU₁_eq4 (vec2 1 0) h10₁.le)
      ((filter_ge_comp_card f₁ e₂ 3).trans hU₁_card)
      (fun Q hQ ↦ hU₁_eq4 (e₂ Q) hQ) (fun Q hQ ↦ hle1₁ (e₂ Q) hQ)
      (fun y ↦ by rw [hf₂_row_sum y, hf₂_Uj_card y, hrow_eq₁ (j₀ * y)])
      hR1₂_ne hR2₂_emp h02₂
  exact ⟨e₁.trans e₂.symm, funext fun P ↦ by simpa [f₂, f₁] using congr_fun hf₂_eq (e₂.symm (e₁ P))⟩

end GammaClassification

end Papers.arxiv_2604_02894
