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
public import Papers.arxiv_2604_02894.FishyLargeMax
public import Papers.arxiv_2604_02894.FishyGamma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Row-Sum Claims for Fishy Functions with Maximum Exceeding Three

This module establishes the horizontal row-sum bounds and intermediate structural claims in the
$\|f\|_\infty > 3$ classification of fishy functions on $\mathbb{F}_5^2$ under standard Lean
axioms, following Christian Reiher and Sofia Zotova, *"Large sum-free sets in finite vector
spaces II"* (`arXiv:2604.02894`).

## Main declarations

- `lm18A`: If $\mathrm{supp}(f)$ is not covered by three parallel lines and $f$ is not linearly
  equivalent to $f_\alpha$, then $-2Q \notin \mathrm{supp}(f)$ whenever $f(Q) > 3$.
- `clm_0944`: Under the same hypotheses with $f(1, 0) > 3$, if some horizontal row lies in
  $\mathrm{supp}(f)$, then $f$ is linearly equivalent to $f_\beta$.
- `mittlererfall`: When no horizontal row lies in $\mathrm{supp}(f)$, $S = \{Q : f(Q) > 2\}$
  satisfies $8 + 2|S| \le \sum_{Q \in S} f(Q)$.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:fish}`):
  `\label{lm18A}` & `\label{tab:mittlererFall}` (`lm18A`), `\label{clm:0944}` (`clm_0944`),
  `\label{mittlererfall}` (`mittlererfall`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

section FishyRowClaims

private lemma zmod5_sym_cases :
    ∀ x : ZMod 5, x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by decide
private lemma zmod5_2ne0 : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_1ne0 : (1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_3eqm2 : (3 : ZMod 5) = -2 := by decide
private lemma zmod5_4eqm1 : (4 : ZMod 5) = -1 := by decide
private lemma zmod5_2mul3 : ∀ j : ZMod 5, 2 * (3 * j) = j := by decide
private lemma zmod5_2mul4 : ∀ j : ZMod 5, 2 * (4 * j) = 3 * j := by decide
private lemma zmod5_card_univ : (univ : Finset (ZMod 5)).card = 5 := by decide
private lemma zmod5_univ_eq :
    (univ : Finset (ZMod 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
private lemma zmod5_012_distinct :
    (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) ∧
      (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) ∧ (3 : ZMod 5) ≠ 4 := by decide
private lemma zmod5_ne_diff_cases :
    ∀ a b : ZMod 5, a ≠ b → b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 := by decide
private lemma zmod5_card3_decomp :
    ∀ S : Finset (ZMod 5), S.card = 3 →
      ∃ a b : ZMod 5, a ≠ b ∧ a ≠ b + 1 ∧ S = {a, b, b + 1} := by decide
private lemma zmod5_card4_compl :
    ∀ S : Finset (ZMod 5), S.card = 4 →
      ∃ x₀ : ZMod 5, x₀ ∉ S ∧ x₀ + 1 ∈ S ∧ x₀ + 2 ∈ S ∧ x₀ + 3 ∈ S ∧ x₀ + 4 ∈ S := by decide
private lemma zmod5_card5_mem :
    ∀ S : Finset (ZMod 5), S.card = 5 → ∀ x : ZMod 5, x ∈ S := by decide
private lemma zmod5_card_cases (S : Finset (ZMod 5)) :
    S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by
  have : S.card ≤ 5 := (card_le_univ S).trans_eq zmod5_card_univ; omega
private lemma zmod5_triple_134_card :
    ∀ j : ZMod 5, j ≠ 0 → ({j, 3 * j, 4 * j} : Finset (ZMod 5)).card = 3 := by decide
private lemma vec2_00 : vec2 (0 : ZMod 5) 0 = 0 := by decide

private lemma vec2_eta (P : Fin 2 → ZMod 5) : vec2 (P 0) (P 1) = P := by
  ext i; fin_cases i <;> rfl
private lemma vec2_add (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> rfl
private lemma vec2_sub (x₁ y₁ x₂ y₂ : ZMod 5) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl
private lemma two_nsmul_vec2 (x y : ZMod 5) :
    (2 : ℕ) • vec2 x y = vec2 (2 * x) (2 * y) := by ext i; fin_cases i <;> simp [two_mul]
private lemma neg2_zsmul_vec2 (x y : ZMod 5) :
    (-2 : ℤ) • vec2 x y = vec2 (-2 * x) (-2 * y) := by
  ext i; fin_cases i <;> simp [two_mul]

private lemma fBeta_axes : fBeta (vec2 (-1) 0) = 4 ∧ fBeta (vec2 1 0) = 4 := ⟨by rfl, by rfl⟩
private lemma fBeta_row0_zeros :
    fBeta (vec2 (-2) 0) = 0 ∧ fBeta (vec2 0 0) = 0 ∧ fBeta (vec2 2 0) = 0 :=
  ⟨by rfl, by rfl, by rfl⟩
private lemma fBeta_nonzero_row (x y : ZMod 5) (hy : y ≠ 0) : fBeta (vec2 x y) = 1 := by
  rcases zmod5_sym_cases y with rfl | rfl | rfl | rfl | rfl
  · rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact absurd rfl hy
  · rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases zmod5_sym_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma fGamma_neg2_eq_zero (R : Fin 2 → ZMod 5) (hR : 3 < fGamma R) :
    fGamma ((-2 : ℤ) • R) = 0 := by
  rw [← vec2_eta R] at hR ⊢; rw [neg2_zsmul_vec2]
  rcases zmod5_sym_cases (R 0) with hx | hx | hx | hx | hx <;>
    rcases zmod5_sym_cases (R 1) with hy | hy | hy | hy | hy <;> rw [hx, hy] at hR ⊢ <;>
    first | rfl | (change (3 : ℝ) < 1 at hR; linarith) | (change (3 : ℝ) < 0 at hR; linarith)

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

/-! ### Row-Sum Bounds (Table 2) -/

private lemma sum_eq_sum_pos {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x) :
    ∑ x : ZMod 5, g x = ∑ x ∈ univ.filter (fun x ↦ 0 < g x), g x :=
  (Finset.sum_subset (subset_univ _) fun x _ hx ↦
    le_antisymm (not_lt.mp fun hp ↦ hx (mem_filter.mpr ⟨mem_univ x, hp⟩)) (hnn x)).symm

private lemma row_card0_eq {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 0) : ∑ x : ZMod 5, g x = 0 := by
  rw [sum_eq_sum_pos hnn, card_eq_zero.mp hc, sum_empty]

private lemma row_card1_eq {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 1) :
    ∃ a : ZMod 5, ∑ x : ZMod 5, g x = g a := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hc
  exact ⟨a, by rw [sum_eq_sum_pos hnn, ha, sum_singleton]⟩

private lemma row_card2_eq {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 2) :
    ∃ a b : ZMod 5, a ≠ b ∧ 0 < g a ∧ 0 < g b ∧ ∑ x : ZMod 5, g x = g a + g b := by
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp hc
  have hmem : ∀ z ∈ ({a, b} : Finset (ZMod 5)), 0 < g z := fun z hz ↦ by
    have hm : z ∈ univ.filter (fun x ↦ 0 < g x) := by rwa [hS]
    exact (mem_filter.mp hm).2
  exact ⟨a, b, hab, hmem a (by simp), hmem b (by simp),
    by rw [sum_eq_sum_pos hnn, hS, sum_pair hab]⟩

private lemma row_card3_bound {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hadj : ∀ x, 0 < g x → 0 < g (x + 1) → g x + g (x + 1) ≤ 2)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 3) :
    ∃ a : ZMod 5, 0 < g a ∧ ∑ x : ZMod 5, g x ≤ g a + 2 := by
  obtain ⟨a, b, hab, hab1, hS⟩ := zmod5_card3_decomp _ hc
  have hmem : ∀ z ∈ ({a, b, b + 1} : Finset (ZMod 5)), 0 < g z := fun z hz ↦ by
    have hm : z ∈ univ.filter (fun x ↦ 0 < g x) := by rwa [hS]
    exact (mem_filter.mp hm).2
  have hbne : b ≠ b + 1 := fun h ↦ zmod5_1ne0 (by linear_combination -h)
  rw [sum_eq_sum_pos hnn, hS, sum_insert (by simp [hab, hab1]), sum_pair hbne]
  exact ⟨a, hmem a (by simp), by linarith [hadj b (hmem b (by simp)) (hmem (b + 1) (by simp))]⟩

private lemma row_card4_le_four {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hadj : ∀ x, 0 < g x → 0 < g (x + 1) → g x + g (x + 1) ≤ 2)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 4) : ∑ x : ZMod 5, g x ≤ 4 := by
  obtain ⟨x₀, hx₀, hx1, hx2, hx3, hx4⟩ := zmod5_card4_compl _ hc
  have hz0 : g x₀ = 0 :=
    le_antisymm (not_lt.mp fun hp ↦ hx₀ (mem_filter.mpr ⟨mem_univ _, hp⟩)) (hnn x₀)
  have h12 := hadj (x₀ + 1) (mem_filter.mp hx1).2
    (by rw [show x₀ + 1 + 1 = x₀ + 2 by ring]; exact (mem_filter.mp hx2).2)
  have h34 := hadj (x₀ + 3) (mem_filter.mp hx3).2
    (by rw [show x₀ + 3 + 1 = x₀ + 4 by ring]; exact (mem_filter.mp hx4).2)
  rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at h12; rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at h34
  rw [sum_zmod5_shift x₀, hz0]; linarith

private lemma row_card5_le_five_and_eq {g : ZMod 5 → ℝ}
    (hadj : ∀ x, 0 < g x → 0 < g (x + 1) → g x + g (x + 1) ≤ 2)
    (hc : (univ.filter fun x ↦ 0 < g x).card = 5) :
    (∀ x, 0 < g x) ∧ ∑ x : ZMod 5, g x ≤ 5 ∧
      (∑ x : ZMod 5, g x = 5 → ∀ x : ZMod 5, g x = 1) := by
  have hpos : ∀ x, 0 < g x := fun x ↦ (mem_filter.mp (zmod5_card5_mem _ hc x)).2
  have ha : ∀ x, g x + g (x + 1) ≤ 2 := fun x ↦ hadj x (hpos x) (hpos (x + 1))
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
  rw [zero_add] at h0; rw [show (1 : ZMod 5) + 1 = 2 by ring] at h1
  rw [show (2 : ZMod 5) + 1 = 3 by ring] at h2; rw [show (3 : ZMod 5) + 1 = 4 by ring] at h3
  rw [show (4 : ZMod 5) + 1 = 0 by rw [zmod5_4eqm1]; ring] at h4
  have hle5 : ∑ x : ZMod 5, g x ≤ 5 := by rw [sum_zmod5_eq]; linarith
  refine ⟨hpos, hle5, fun heq5 ↦ ?_⟩
  have hge1 : ∀ x₀ : ZMod 5, 1 ≤ g x₀ := fun x₀ ↦ by
    have p1 := ha (x₀ + 1); have p3 := ha (x₀ + 3)
    rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at p1; rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at p3
    have hs := sum_zmod5_shift x₀ g; linarith
  intro x₀
  have hs := sum_zmod5_shift x₀ g
  linarith [hge1 x₀, hge1 (x₀ + 1), hge1 (x₀ + 2), hge1 (x₀ + 3), hge1 (x₀ + 4)]

private lemma row_sum_lt_of_bound {g : ZMod 5 → ℝ} (hnn : ∀ x, 0 ≤ g x)
    (hadj : ∀ x, 0 < g x → 0 < g (x + 1) → g x + g (x + 1) ≤ 2) :
    ((∀ x, g x < 2.5) → ∑ x : ZMod 5, g x ≤ 5 ∧
      (∑ x : ZMod 5, g x = 5 → ∀ x, 0 < g x)) ∧
    ((∀ x, g x < 2) → ∑ x : ZMod 5, g x ≤ 5 ∧
      (∑ x : ZMod 5, g x = 5 → ∀ x, 0 < g x) ∧
      ((univ.filter fun x ↦ 0 < g x).card ≤ 3 → ∑ x : ZMod 5, g x < 4)) := by
  have hcase := zmod5_card_cases (univ.filter fun x : ZMod 5 ↦ 0 < g x)
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · rcases hcase with h0 | h1 | h2 | h3 | h4 | h5
    · have hs := row_card0_eq hnn h0; exact ⟨by linarith, fun h ↦ by linarith⟩
    · obtain ⟨a, hs⟩ := row_card1_eq hnn h1
      exact ⟨by linarith [hlt a], fun h ↦ by linarith [hlt a]⟩
    · obtain ⟨a, b, _, _, _, hs⟩ := row_card2_eq hnn h2
      exact ⟨by linarith [hlt a, hlt b], fun h ↦ by linarith [hlt a, hlt b]⟩
    · obtain ⟨a, _, hle⟩ := row_card3_bound hnn hadj h3
      exact ⟨by linarith [hlt a], fun h ↦ by linarith [hlt a]⟩
    · have hle := row_card4_le_four hnn hadj h4; exact ⟨by linarith, fun h ↦ by linarith⟩
    · obtain ⟨hpos, hle5, _⟩ := row_card5_le_five_and_eq hadj h5; exact ⟨hle5, fun _ ↦ hpos⟩
  · rcases hcase with h0 | h1 | h2 | h3 | h4 | h5
    · have hs := row_card0_eq hnn h0
      exact ⟨by linarith, fun h ↦ by linarith, fun _ ↦ by linarith⟩
    · obtain ⟨a, hs⟩ := row_card1_eq hnn h1
      exact ⟨by linarith [hlt a], fun h ↦ by linarith [hlt a], fun _ ↦ by linarith [hlt a]⟩
    · obtain ⟨a, b, _, _, _, hs⟩ := row_card2_eq hnn h2
      exact ⟨by linarith [hlt a, hlt b], fun h ↦ by linarith [hlt a, hlt b],
        fun _ ↦ by linarith [hlt a, hlt b]⟩
    · obtain ⟨a, _, hle⟩ := row_card3_bound hnn hadj h3
      exact ⟨by linarith [hlt a], fun h ↦ by linarith [hlt a], fun _ ↦ by linarith [hlt a]⟩
    · have hle := row_card4_le_four hnn hadj h4
      exact ⟨by linarith, fun h ↦ by linarith, fun hc ↦ by omega⟩
    · obtain ⟨hpos, hle5, _⟩ := row_card5_le_five_and_eq hadj h5
      exact ⟨hle5, fun _ ↦ hpos, fun hc ↦ by omega⟩

/-! ### Vanishing at $-2Q$ (`lm18A`) -/

/-- If $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ is a fishy function whose support cannot be
covered by three parallel lines and which is not linearly equivalent to $f_\alpha$, then
$-2Q \notin \mathrm{supp}(f)$ for every $Q \in \mathbb{F}_5^2$ with $3 < f(Q)$. -/
theorem lm18A {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    {Q : Fin 2 → ZMod 5} (hQ : 3 < f Q) :
    (-2 : ℤ) • Q ∉ Function.support f := by
  by_cases hgamma : ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fGamma ∘ φ
  · obtain ⟨φ, rfl⟩ := hgamma
    rw [Function.mem_support, not_not, Function.comp_apply, map_zsmul]
    exact fGamma_neg2_eq_zero (φ Q) hQ
  intro hmem
  have hle4 : ∀ P, f P ≤ 4 := le_four_of_not_alpha hf hcov halpha
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := Q) (by linarith)
  obtain ⟨e₁, he₁⟩ := exists_equiv_vec2_10 (P₀ := Q) (fun h ↦ by rw [h, h0] at hQ; linarith)
  let f₁ := f ∘ e₁.symm
  have hf₁ : IsFishy f₁ := hf.comp_linearEquiv e₁.symm
  have hcov₁ := not_covered_comp hcov e₁.symm
  have halpha₁ := not_iso_comp halpha e₁.symm
  have hgamma₁ := not_iso_comp hgamma e₁.symm
  have hle4₁ : ∀ P, f₁ P ≤ 4 := fun P ↦ hle4 (e₁.symm P)
  have heQ : e₁.symm (vec2 1 0) = Q := e₁.injective (by rw [e₁.apply_symm_apply, he₁])
  have h10 : 3 < f₁ (vec2 1 0) := by simpa [f₁, heQ] using hQ
  have hcard3 : (univ.filter fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f₁ P).card ≤ 3 := by
    by_contra hgt; push Not at hgt
    rcases lem_gamma hf₁ ⟨vec2 1 0, h10⟩ hle4₁ hgt with hc | hg
    · exact hcov₁ hc
    · exact hgamma₁ hg
  have hm20_pos : 0 < f₁ (vec2 (-2) 0) := by
    have hm2 : e₁.symm (vec2 (-2) 0) = (-2 : ℤ) • Q := by
      rw [← heQ, ← map_zsmul, neg2_zsmul_vec2, mul_one, mul_zero]
    exact lt_of_le_of_ne (hf₁.nonneg _) (Ne.symm (by simpa [f₁, hm2] using hmem))
  have hstep2 : ∀ x y : ZMod 5, f₁ (vec2 x y) + f₁ (vec2 (x + 2) y) ≤ 5 := fun x y ↦ by
    by_cases ha : 0 < f₁ (vec2 x y)
    · by_cases hb : 0 < f₁ (vec2 (x + 2) y)
      · have hsub : vec2 x y - vec2 (x + 2) y = vec2 (-2) 0 := by rw [vec2_sub]; ring_nf
        have hceil := hf₁.sub_ceil_le ha hb (hsub ▸ hm20_pos)
        have h1 := nat_add_one_le_ceil 0 (by simpa [hsub] using hm20_pos)
        norm_num at h1; rw [hsub] at hceil; linarith
      · have := le_antisymm (not_lt.mp hb) (hf₁.nonneg _); linarith [hle4₁ (vec2 x y)]
    · have := le_antisymm (not_lt.mp ha) (hf₁.nonneg _); linarith [hle4₁ (vec2 (x + 2) y)]
  let rSum : ZMod 5 → ℝ := fun j ↦ ∑ x : ZMod 5, f₁ (vec2 x j)
  have hrow_info : ∀ j : ZMod 5, rSum j ≤ 6 ∧
      (5 < rSum j → ∃ a : ZMod 5, 3 < f₁ (vec2 a j)) := fun j ↦ by
    have hnn : ∀ x, 0 ≤ f₁ (vec2 x j) := fun x ↦ hf₁.nonneg _
    have hadj : ∀ x, 0 < f₁ (vec2 x j) → 0 < f₁ (vec2 (x + 1) j) →
        f₁ (vec2 x j) + f₁ (vec2 (x + 1) j) ≤ 2 :=
      fun x hx hx1 ↦ adj_sum_le_two_of_gt_three hf₁ h10 hx hx1
    rcases zmod5_card_cases (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x j)) with
      h0 | h1 | h2 | h3 | h4 | h5
    · have hs : rSum j = 0 := row_card0_eq hnn h0; exact ⟨by linarith, fun h ↦ by linarith⟩
    · obtain ⟨a, hs⟩ := row_card1_eq hnn h1
      change rSum j = _ at hs
      exact ⟨by linarith [hle4₁ (vec2 a j)], fun h ↦ by linarith [hle4₁ (vec2 a j)]⟩
    · obtain ⟨a, b, hab, ha, hb, hs⟩ := row_card2_eq hnn h2
      change rSum j = _ at hs
      have h5 : f₁ (vec2 a j) + f₁ (vec2 b j) ≤ 5 := by
        rcases zmod5_ne_diff_cases a b hab with rfl | rfl | rfl | rfl
        · linarith [hadj a ha hb]
        · linarith [hadj b hb ha]
        · exact hstep2 a j
        · linarith [hstep2 b j]
      exact ⟨by linarith, fun h ↦ by linarith⟩
    · obtain ⟨a, _, hle⟩ := row_card3_bound hnn hadj h3
      change rSum j ≤ _ at hle
      exact ⟨by linarith [hle4₁ (vec2 a j)], fun h ↦ ⟨a, by linarith⟩⟩
    · have hle : rSum j ≤ 4 := row_card4_le_four hnn hadj h4
      exact ⟨by linarith, fun h ↦ by linarith⟩
    · have hle5 : rSum j ≤ 5 := (row_card5_le_five_and_eq hadj h5).2.1
      exact ⟨by linarith, fun h ↦ by linarith⟩
  let M : Finset (ZMod 5) := univ.filter fun j ↦ 5 < rSum j
  let Mc : Finset (ZMod 5) := univ.filter fun j ↦ ¬ 5 < rSum j
  have hM_le3 : M.card ≤ 3 := by
    classical
    let pickX : ZMod 5 → ZMod 5 := fun j ↦
      if h : ∃ a : ZMod 5, 3 < f₁ (vec2 a j) then Classical.choose h else 0
    have hsub : M.image (fun j ↦ vec2 (pickX j) j) ⊆
        univ.filter (fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f₁ P) := fun P hP ↦ by
      rw [mem_image] at hP; obtain ⟨j, hjM, rfl⟩ := hP
      have hex := (hrow_info j).2 (mem_filter.mp hjM).2
      have hgt : 3 < f₁ (vec2 (pickX j) j) := by
        simpa only [pickX, hex, ↓reduceDIte] using hex.choose_spec
      exact mem_filter.mpr ⟨mem_univ _, hgt.le⟩
    have hinj : Function.Injective (fun j : ZMod 5 ↦ vec2 (pickX j) j) :=
      fun j₁ j₂ h ↦ by simpa using congr_fun h 1
    exact (Finset.card_image_of_injective M hinj).symm.le.trans ((card_le_card hsub).trans hcard3)
  have hM_bound : ∀ j : ZMod 5, rSum j ≤ 5 + if 5 < rSum j then (1 : ℝ) else 0 := fun j ↦ by
    split_ifs with h <;> linarith [(hrow_info j).1]
  have hsum28 : 28 ≤ ∑ j : ZMod 5, rSum j := by
    simpa [rSum, sum_rows_eq_sum_univ] using hf₁.sum_univ_ge
  have hrhs : ∑ j : ZMod 5, (5 + if 5 < rSum j then (1 : ℝ) else 0) = 25 + (M.card : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h5s : ∑ _ : ZMod 5, (5 : ℝ) = 25 := by rw [sum_zmod5_eq]; norm_num
    rw [h5s]; simp [M, Finset.sum_boole]
  have hM_ge3 : 3 ≤ M.card := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hM_bound j
    have : (3 : ℝ) ≤ (M.card : ℝ) := by linarith
    exact_mod_cast this
  have hM_card : M.card = 3 := le_antisymm hM_le3 hM_ge3
  have hMc_card : Mc.card = 2 := by
    have hsM : M.card = ∑ j : ZMod 5, (if 5 < rSum j then 1 else 0) := by simp [M, Finset.sum_boole]
    have hsMc : Mc.card = ∑ j : ZMod 5, (if ¬ 5 < rSum j then 1 else 0) := by
      simp [Mc, Finset.sum_boole]
    rw [sum_zmod5_eq] at hsM hsMc; split_ifs at hsM hsMc <;> omega
  have hrSum_eq : ∀ j : ZMod 5, rSum j = 5 + if 5 < rSum j then (1 : ℝ) else 0 := fun j ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ ↦ hM_bound i)
      ⟨j, mem_univ j, lt_of_le_of_ne (hM_bound j) hne⟩
    rw [hrhs, hM_card] at hlt; norm_num at hlt; linarith
  have hMc_lt3 : ∀ j ∈ Mc, ∀ x : ZMod 5, f₁ (vec2 x j) < 3 := fun j hjMc x ↦ by
    by_contra hge; push Not at hge
    classical
    let pickX : ZMod 5 → ZMod 5 := fun i ↦
      if i = j then x
      else if h : ∃ a : ZMod 5, 3 < f₁ (vec2 a i) then Classical.choose h else 0
    have hjnotM : j ∉ M := fun hjM ↦ (mem_filter.mp hjMc).2 (mem_filter.mp hjM).2
    have hsub : (insert j M).image (fun i ↦ vec2 (pickX i) i) ⊆
        univ.filter (fun P : Fin 2 → ZMod 5 ↦ 3 ≤ f₁ P) := fun P hP ↦ by
      rw [mem_image] at hP; obtain ⟨i, hi, rfl⟩ := hP
      rw [mem_insert] at hi; rcases hi with rfl | hiM
      · simp only [pickX, ↓reduceIte]; exact mem_filter.mpr ⟨mem_univ _, hge⟩
      · have hij : i ≠ j := fun h ↦ hjnotM (h ▸ hiM)
        have hex := (hrow_info i).2 (mem_filter.mp hiM).2
        simp only [pickX, hij, ↓reduceIte, hex, ↓reduceDIte]
        exact mem_filter.mpr ⟨mem_univ _, hex.choose_spec.le⟩
    have hinj : Function.Injective (fun i : ZMod 5 ↦ vec2 (pickX i) i) :=
      fun i₁ i₂ h ↦ by simpa using congr_fun h 1
    have hc := (card_le_card hsub).trans hcard3
    rw [Finset.card_image_of_injective _ hinj, card_insert_of_notMem hjnotM, hM_card] at hc
    omega
  have hMc_full_or_gt25 : ∀ j ∈ Mc,
      (∀ x : ZMod 5, 0 < f₁ (vec2 x j)) ∨ ∃ x : ZMod 5, 2.5 < f₁ (vec2 x j) := fun j hjMc ↦ by
    have hj5 : rSum j = 5 := by simpa [(mem_filter.mp hjMc).2] using hrSum_eq j
    have hnn : ∀ x, 0 ≤ f₁ (vec2 x j) := fun x ↦ hf₁.nonneg _
    have hadj : ∀ x, 0 < f₁ (vec2 x j) → 0 < f₁ (vec2 (x + 1) j) →
        f₁ (vec2 x j) + f₁ (vec2 (x + 1) j) ≤ 2 :=
      fun x hx hx1 ↦ adj_sum_le_two_of_gt_three hf₁ h10 hx hx1
    have hlt3 := hMc_lt3 j hjMc
    rcases zmod5_card_cases (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x j)) with
      h0 | h1 | h2 | h3 | h4 | h5
    · have hs : rSum j = 0 := row_card0_eq hnn h0; linarith
    · obtain ⟨a, hs⟩ := row_card1_eq hnn h1; change rSum j = _ at hs; linarith [hlt3 a]
    · obtain ⟨a, b, _, _, _, hs⟩ := row_card2_eq hnn h2; change rSum j = _ at hs
      right; by_contra hle; push Not at hle
      linarith [apply_lt_five_halves hf₁ (vec2 a j) (hle a),
        apply_lt_five_halves hf₁ (vec2 b j) (hle b)]
    · obtain ⟨a, _, hle⟩ := row_card3_bound hnn hadj h3
      change rSum j ≤ _ at hle; linarith [hlt3 a]
    · have hle : rSum j ≤ 4 := row_card4_le_four hnn hadj h4; linarith
    · exact Or.inl (row_card5_le_five_and_eq hadj h5).1
  have hex_full : ∃ j₀ ∈ Mc, ∀ x : ZMod 5, 0 < f₁ (vec2 x j₀) := by
    by_contra hnone; push Not at hnone
    have hall : ∀ j : ZMod 5, ∃ x : ZMod 5, 2.5 < f₁ (vec2 x j) := fun j ↦ by
      by_cases hj : 5 < rSum j
      · obtain ⟨a, ha⟩ := (hrow_info j).2 hj; exact ⟨a, by linarith⟩
      · rcases hMc_full_or_gt25 j (mem_filter.mpr ⟨mem_univ j, hj⟩) with hf' | hg'
        · obtain ⟨x, hx⟩ := hnone j (mem_filter.mpr ⟨mem_univ j, hj⟩)
          exact absurd (hf' x) (not_lt.mpr hx)
        · exact hg'
    classical
    have hsub : univ.image (fun j : ZMod 5 ↦ vec2 (Classical.choose (hall j)) j) ⊆
        univ.filter (fun P : Fin 2 → ZMod 5 ↦ 2.5 < f₁ P) := fun P hP ↦ by
      rw [mem_image] at hP; obtain ⟨j, _, rfl⟩ := hP
      exact mem_filter.mpr ⟨mem_univ _, (hall j).choose_spec⟩
    have hinj : Function.Injective (fun j : ZMod 5 ↦ vec2 (Classical.choose (hall j)) j) :=
      fun j₁ j₂ h ↦ by simpa using congr_fun h 1
    have hc := (card_le_card hsub).trans (lem_P4P5_subset hf₁ hcov₁ halpha₁).2.2
    rw [Finset.card_image_of_injective _ hinj, zmod5_card_univ] at hc; omega
  obtain ⟨j₀, hj₀Mc, hfull0⟩ := hex_full
  have hj₀_ne0 : j₀ ≠ 0 := fun h ↦ by
    have hp := hfull0 0; rw [h, vec2_00, zero_eq_zero_of_exists_gt_five_halves hf₁
      (P := vec2 1 0) (by linarith)] at hp; linarith
  have hstep_half : ∀ k : ZMod 5, (∀ x : ZMod 5, 0 < f₁ (vec2 x (2 * k))) →
      k ∈ Mc ∧ ∀ x : ZMod 5, 0 < f₁ (vec2 x k) := fun k hk ↦ by
    have hlt25 : ∀ x : ZMod 5, f₁ (vec2 x k) < 2.5 := fun x ↦ by
      refine apply_lt_five_halves hf₁ _ ?_; by_contra hgt
      have hz := double_eq_zero_of_gt_five_halves hf₁ (not_le.mp hgt)
      rw [two_nsmul_vec2] at hz; linarith [hk (2 * x)]
    have hkMc : k ∈ Mc := mem_filter.mpr ⟨mem_univ k, fun h5 ↦ by
      obtain ⟨a, ha⟩ := (hrow_info k).2 h5; linarith [hlt25 a]⟩
    refine ⟨hkMc, ?_⟩
    rcases hMc_full_or_gt25 k hkMc with hf' | ⟨x, hx⟩
    · exact hf'
    · linarith [hlt25 x]
  have h1 : 3 * j₀ ∈ Mc ∧ ∀ x : ZMod 5, 0 < f₁ (vec2 x (3 * j₀)) :=
    hstep_half (3 * j₀) (by rwa [zmod5_2mul3])
  have h2 : 4 * j₀ ∈ Mc ∧ ∀ x : ZMod 5, 0 < f₁ (vec2 x (4 * j₀)) :=
    hstep_half (4 * j₀) (by rw [zmod5_2mul4]; exact h1.2)
  have hsub3 : ({j₀, 3 * j₀, 4 * j₀} : Finset (ZMod 5)) ⊆ Mc := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> [exact hj₀Mc; exact h1.1; exact h2.1]
  have hcard_le := card_le_card hsub3
  rw [zmod5_triple_134_card j₀ hj₀_ne0, hMc_card] at hcard_le; omega

/-! ### Full-Row Characterization of $f_\beta$ (`clm_0944`) -/

/-- If $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ is a fishy function with $3 < f(1, 0)$ whose
support cannot be covered by three parallel lines, is not linearly equivalent to $f_\alpha$,
and contains an entire horizontal row, then $f$ is linearly equivalent to $f_\beta$. -/
theorem clm_0944 {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (h10 : 3 < f (vec2 1 0))
    (hrow : ∃ j : ZMod 5, ∀ x : ZMod 5, vec2 x j ∈ Function.support f) :
    ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fBeta ∘ φ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨j₀, hj₀_row⟩ := hrow
  have hfull_j₀ : ∀ x : ZMod 5, 0 < f (vec2 x j₀) := fun x ↦
    lt_of_le_of_ne (hf.nonneg _) (Ne.symm (hj₀_row x))
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := vec2 1 0) (by linarith)
  have hj₀_ne0 : j₀ ≠ 0 := fun h ↦ by have hp := hfull_j₀ 0; rw [h, vec2_00, h0] at hp; linarith
  let ey := mat2Equiv 1 0 0 (j₀ * 2⁻¹) (by simp [hj₀_ne0, zmod5_2ne0])
  let f₁ := f ∘ ey
  have hf₁ : IsFishy f₁ := hf.comp_linearEquiv ey
  have hcov₁ := not_covered_comp hcov ey
  have halpha₁ := not_iso_comp halpha ey
  have hle4 : ∀ P, f₁ P ≤ 4 := le_four_of_not_alpha hf₁ hcov₁ halpha₁
  have hey10 : ey (vec2 1 0) = vec2 1 0 := by ext i; fin_cases i <;> simp [ey, mat2Equiv]
  have hey2 : ∀ x : ZMod 5, ey (vec2 x 2) = vec2 x j₀ := fun x ↦ by
    ext i; fin_cases i <;> [simp [ey, mat2Equiv];
      (change 0 * x + j₀ * 2⁻¹ * 2 = j₀;
       rw [zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ zmod5_2ne0, mul_one])]
  have h10₁ : 3 < f₁ (vec2 1 0) := by simpa [f₁, hey10] using h10
  have hR2 : ∀ x : ZMod 5, 0 < f₁ (vec2 x 2) := fun x ↦ by simpa [f₁, hey2 x] using hfull_j₀ x
  have hadj : ∀ j x : ZMod 5, 0 < f₁ (vec2 x j) → 0 < f₁ (vec2 (x + 1) j) →
      f₁ (vec2 x j) + f₁ (vec2 (x + 1) j) ≤ 2 :=
    fun j x hx hx1 ↦ adj_sum_le_two_of_gt_three hf₁ h10₁ hx hx1
  let rSum : ZMod 5 → ℝ := fun j ↦ ∑ x : ZMod 5, f₁ (vec2 x j)
  have hR2_info := row_card5_le_five_and_eq (hadj 2) (by
    rw [filter_true_of_mem fun x _ ↦ hR2 x]; exact zmod5_card_univ)
  have hRm2_lt2 : ∀ x : ZMod 5, f₁ (vec2 x (-2)) < 2 := fun x ↦ by
    by_cases hx : 0 < f₁ (vec2 x (-2))
    · have hsub : vec2 1 0 - vec2 x (-2) = vec2 (1 - x) 2 := by rw [vec2_sub]; ring_nf
      have hceil := hf₁.sub_ceil_le (by linarith) hx (hsub ▸ hR2 (1 - x))
      have h1 := nat_add_one_le_ceil 0 (by simpa [hsub] using hR2 (1 - x))
      norm_num at h1; rw [hsub] at hceil; linarith
    · linarith [not_lt.mp hx]
  have hRm2_info := (row_sum_lt_of_bound (fun x ↦ hf₁.nonneg _) (hadj (-2))).2 hRm2_lt2
  have hlt25_of_double : ∀ k : ZMod 5, (∀ x : ZMod 5, 0 < f₁ (vec2 x (2 * k))) →
      ∀ x : ZMod 5, f₁ (vec2 x k) < 2.5 := fun k hk x ↦ by
    refine apply_lt_five_halves hf₁ _ ?_; by_contra hgt
    have hz := double_eq_zero_of_gt_five_halves hf₁ (not_le.mp hgt)
    rw [two_nsmul_vec2] at hz; linarith [hk (2 * x)]
  have hR1_lt25 : ∀ x : ZMod 5, f₁ (vec2 x 1) < 2.5 :=
    hlt25_of_double 1 (by simpa using hR2)
  have hR1_info := (row_sum_lt_of_bound (fun x ↦ hf₁.nonneg _) (hadj 1)).1 hR1_lt25
  have hRm1_le3 : ∀ x : ZMod 5, f₁ (vec2 x (-1)) ≤ 3 := fun x ↦ by
    by_contra hgt
    have hn := lm18A hf₁ hcov₁ halpha₁ (not_le.mp hgt)
    rw [neg2_zsmul_vec2, show (-2 : ZMod 5) * (-1) = 2 by ring, Function.mem_support, not_not] at hn
    linarith [hR2 (-2 * x)]
  have h00_0 : f₁ (vec2 0 0) = 0 :=
    vec2_00.symm ▸ zero_eq_zero_of_exists_gt_five_halves hf₁ (P := vec2 1 0) (by linarith)
  have h20_0 : f₁ (vec2 2 0) = 0 := by
    have hz := double_eq_zero_of_gt_five_halves hf₁ (P := vec2 1 0) (by linarith)
    rwa [two_nsmul_vec2, mul_one, mul_zero] at hz
  have hm20_0 : f₁ (vec2 (-2) 0) = 0 := by
    have hn := lm18A hf₁ hcov₁ halpha₁ h10₁
    rwa [neg2_zsmul_vec2, mul_one, mul_zero, Function.mem_support, not_not] at hn
  have hR0_eq : rSum 0 = f₁ (vec2 (-1) 0) + f₁ (vec2 1 0) := by
    simp only [rSum, sum_zmod5_eq, zmod5_3eqm2, zmod5_4eqm1, h00_0, h20_0, hm20_0]; ring
  have hR0_le8 : rSum 0 ≤ 8 := by rw [hR0_eq]; linarith [hle4 (vec2 (-1) 0), hle4 (vec2 1 0)]
  have hsum5_rows : rSum (-2) + rSum (-1) + rSum 0 + rSum 1 + rSum 2 =
      ∑ Q : Fin 2 → ZMod 5, f₁ Q := by
    rw [← sum_rows_eq_sum_univ, sum_zmod5_eq, zmod5_3eqm2, zmod5_4eqm1]; dsimp [rSum]; ring
  have hRm1_le5 : rSum (-1) ≤ 5 := by
    by_contra hgt5; push Not at hgt5
    have hnn : ∀ x, 0 ≤ f₁ (vec2 x (-1)) := fun x ↦ hf₁.nonneg _
    have hScard2 : (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x (-1))).card = 2 ∧
        rSum (-1) ≤ 6 := by
      rcases zmod5_card_cases (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x (-1))) with
        hc | hc | hc | hc | hc | hc
      · have hs : rSum (-1) = 0 := row_card0_eq hnn hc; linarith
      · obtain ⟨a, hs⟩ := row_card1_eq hnn hc; change rSum (-1) = _ at hs; linarith [hRm1_le3 a]
      · obtain ⟨a, b, _, _, _, hs⟩ := row_card2_eq hnn hc; change rSum (-1) = _ at hs
        exact ⟨hc, by linarith [hRm1_le3 a, hRm1_le3 b]⟩
      · obtain ⟨a, _, hle⟩ := row_card3_bound hnn (hadj (-1)) hc
        change rSum (-1) ≤ _ at hle; linarith [hRm1_le3 a]
      · have hle : rSum (-1) ≤ 4 := row_card4_le_four hnn (hadj (-1)) hc; linarith
      · have hle5 : rSum (-1) ≤ 5 := (row_card5_le_five_and_eq (hadj (-1)) hc).2.1; linarith
    obtain ⟨x₁, x₂, hx12, hx₁_pos, hx₂_pos, hsum_ab⟩ := row_card2_eq hnn hScard2.1
    change rSum (-1) = _ at hsum_ab
    obtain ⟨a, b, hab, ha_pos, hb_pos, hab5, ha25⟩ :
        ∃ a b : ZMod 5, a ≠ b ∧ 0 < f₁ (vec2 a (-1)) ∧ 0 < f₁ (vec2 b (-1)) ∧
          5 < f₁ (vec2 a (-1)) + f₁ (vec2 b (-1)) ∧ 2.5 < f₁ (vec2 a (-1)) := by
      rcases le_total (f₁ (vec2 x₂ (-1))) (f₁ (vec2 x₁ (-1))) with hle | hle
      · exact ⟨x₁, x₂, hx12, hx₁_pos, hx₂_pos, by linarith, by linarith⟩
      · exact ⟨x₂, x₁, hx12.symm, hx₂_pos, hx₁_pos, by linarith, by linarith⟩
    have hz_2a : f₁ (vec2 (2 * a) (-2)) = 0 := by
      have hz := double_eq_zero_of_gt_five_halves hf₁ ha25
      rwa [two_nsmul_vec2, show (2 : ZMod 5) * (-1) = -2 by ring] at hz
    have hz_ab : f₁ (vec2 (a + b) (-2)) = 0 := by
      have hz := add_eq_zero_of_sum_gt_five hf₁ ha_pos hb_pos hab5
      rwa [vec2_add, show (-1 : ZMod 5) + (-1) = -2 by ring] at hz
    have hne_pts : 2 * a ≠ a + b := fun h ↦ hab (by linear_combination h)
    have hSm2_le3 : (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x (-2))).card ≤ 3 := by
      have hsub : (univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x (-2))) ⊆
          (univ.erase (2 * a)).erase (a + b) := fun z hz ↦ by
        have hzp := (mem_filter.mp hz).2
        exact mem_erase.mpr ⟨fun h ↦ by rw [h, hz_ab] at hzp; linarith,
          mem_erase.mpr ⟨fun h ↦ by rw [h, hz_2a] at hzp; linarith, mem_univ z⟩⟩
      have hc_er : ((univ.erase (2 * a)).erase (a + b)).card = 3 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne_pts.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), zmod5_card_univ]
      exact (card_le_card hsub).trans hc_er.le
    have hRm2_lt4 : rSum (-2) < 4 := hRm2_info.2.2 hSm2_le3
    linarith [hf₁.sum_univ_ge, hsum5_rows, hScard2.2, hR0_le8, hR1_info.1, hR2_info.2.1]
  have hge28 : 28 ≤ rSum (-2) + rSum (-1) + rSum 0 + rSum 1 + rSum 2 :=
    hsum5_rows.symm ▸ hf₁.sum_univ_ge
  have hm2_5 : rSum (-2) = 5 := by linarith [hRm2_info.1, hR0_le8, hR1_info.1, hR2_info.2.1]
  have hm1_5 : rSum (-1) = 5 := by linarith [hRm2_info.1, hR0_le8, hR1_info.1, hR2_info.2.1]
  have h0_8 : rSum 0 = 8 := by linarith [hRm2_info.1, hR0_le8, hR1_info.1, hR2_info.2.1]
  have h1_5 : rSum 1 = 5 := by linarith [hRm2_info.1, hR0_le8, hR1_info.1, hR2_info.2.1]
  have h2_5 : rSum 2 = 5 := by linarith [hRm2_info.1, hR0_le8, hR1_info.1, hR2_info.2.1]
  have hRm2_full : ∀ x : ZMod 5, 0 < f₁ (vec2 x (-2)) := hRm2_info.2.1 hm2_5
  have hR1_full : ∀ x : ZMod 5, 0 < f₁ (vec2 x 1) := hR1_info.2 h1_5
  have hRm1_lt25 : ∀ x : ZMod 5, f₁ (vec2 x (-1)) < 2.5 :=
    hlt25_of_double (-1) (by rwa [show (2 : ZMod 5) * (-1) = -2 by ring])
  have hRm1_full : ∀ x : ZMod 5, 0 < f₁ (vec2 x (-1)) :=
    ((row_sum_lt_of_bound (fun x ↦ hf₁.nonneg _) (hadj (-1))).1 hRm1_lt25).2 hm1_5
  have hones_of_full : ∀ j : ZMod 5, (∀ x : ZMod 5, 0 < f₁ (vec2 x j)) → rSum j = 5 →
      ∀ x : ZMod 5, f₁ (vec2 x j) = 1 := fun j hfull hj5 ↦
    (row_card5_le_five_and_eq (hadj j) (by
      rw [filter_true_of_mem fun x _ ↦ hfull x]; exact zmod5_card_univ)).2.2 hj5
  have hm10_4 : f₁ (vec2 (-1) 0) = 4 := by
    linarith [hR0_eq, h0_8, hle4 (vec2 (-1) 0), hle4 (vec2 1 0)]
  have h10_4 : f₁ (vec2 1 0) = 4 := by
    linarith [hR0_eq, h0_8, hle4 (vec2 (-1) 0), hle4 (vec2 1 0)]
  have hf₁_eq : f₁ = fBeta := by
    ext P; rw [← vec2_eta P]
    by_cases hy : P 1 = 0
    · rw [hy]
      obtain ⟨bm10, b10⟩ := fBeta_axes; obtain ⟨bm20, b00, b20⟩ := fBeta_row0_zeros
      rcases zmod5_sym_cases (P 0) with hx | hx | hx | hx | hx <;> rw [hx] <;>
        [rw [hm20_0, bm20]; rw [hm10_4, bm10]; rw [h00_0, b00]; rw [h10_4, b10]; rw [h20_0, b20]]
    · rw [fBeta_nonzero_row (P 0) (P 1) hy]
      rcases zmod5_sym_cases (P 1) with h | h | h | h | h
      · rw [h]; exact hones_of_full (-2) hRm2_full hm2_5 (P 0)
      · rw [h]; exact hones_of_full (-1) hRm1_full hm1_5 (P 0)
      · exact absurd h hy
      · rw [h]; exact hones_of_full 1 hR1_full h1_5 (P 0)
      · rw [h]; exact hones_of_full 2 hR2 h2_5 (P 0)
  exact ⟨ey.symm, funext fun P ↦ by simpa [f₁] using congr_fun hf₁_eq (ey.symm P)⟩

/-! ### Row-Sum Lower Bound Without Full Rows (`mittlererfall`) -/

/-- If $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ is a fishy function with $3 < f(1, 0)$ and no
horizontal row is completely contained in $\mathrm{supp}(f)$, then the set
$S = \{Q \in \mathbb{F}_5^2 : 2 < f(Q)\}$ satisfies $8 + 2|S| \le \sum_{Q \in S} f(Q)$. -/
theorem mittlererfall {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h10 : 3 < f (vec2 1 0))
    (hno_row : ∀ j : ZMod 5, ¬ ∀ x : ZMod 5, vec2 x j ∈ Function.support f) :
    8 + 2 * ((Finset.univ.filter fun Q : Fin 2 → ZMod 5 ↦ 2 < f Q).card : ℝ) ≤
      ∑ Q ∈ Finset.univ.filter (fun Q : Fin 2 → ZMod 5 ↦ 2 < f Q), f Q := by
  let indS : (Fin 2 → ZMod 5) → ℝ := fun P ↦ if 2 < f P then 1 else 0
  let valS : (Fin 2 → ZMod 5) → ℝ := fun P ↦ if 2 < f P then f P else 0
  have hpair : ∀ a j : ZMod 5,
      f (vec2 a j) + f (vec2 (a + 1) j) + 2 * (indS (vec2 a j) + indS (vec2 (a + 1) j)) ≤
        2 + valS (vec2 a j) + valS (vec2 (a + 1) j) := fun a j ↦ by
    by_cases ha : 2 < f (vec2 a j)
    · have hz1 := (adj_eq_zero_of_gt_two hf h10 ha).1
      simp only [indS, valS, ha, ↓reduceIte, hz1]; norm_num; linarith
    · by_cases ha1 : 2 < f (vec2 (a + 1) j)
      · have hza : f (vec2 a j) = 0 := by
          have hz := (adj_eq_zero_of_gt_two hf h10 ha1).2
          rwa [show a + 1 - 1 = a by ring] at hz
        simp only [indS, valS, ha1, ↓reduceIte, hza]; norm_num; linarith
      · simp only [indS, valS, ha, ha1, ↓reduceIte]
        have hb0 := not_lt.mp ha; have hb1 := not_lt.mp ha1
        by_cases hp0 : 0 < f (vec2 a j)
        · by_cases hp1 : 0 < f (vec2 (a + 1) j)
          · linarith [adj_sum_le_two_of_gt_three hf h10 hp0 hp1]
          · have := le_antisymm (not_lt.mp hp1) (hf.nonneg _); linarith
        · have := le_antisymm (not_lt.mp hp0) (hf.nonneg _); linarith
  have hrow : ∀ j : ZMod 5,
      (∑ x : ZMod 5, f (vec2 x j)) + 2 * (∑ x : ZMod 5, indS (vec2 x j)) ≤
        4 + ∑ x : ZMod 5, valS (vec2 x j) := fun j ↦ by
    have hnf := hno_row j; simp only [Function.mem_support, not_forall, not_not] at hnf
    obtain ⟨x₀, hx₀⟩ := hnf
    have hi0 : indS (vec2 x₀ j) = 0 := by simp [indS, hx₀]
    have hv0 : valS (vec2 x₀ j) = 0 := by simp [valS, hx₀]
    have hp1 := hpair (x₀ + 1) j; have hp3 := hpair (x₀ + 3) j
    rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at hp1; rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at hp3
    rw [sum_zmod5_shift x₀, sum_zmod5_shift x₀ (fun x ↦ indS (vec2 x j)),
      sum_zmod5_shift x₀ (fun x ↦ valS (vec2 x j)), hx₀, hi0, hv0]; linarith
  have hsum5 := Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hrow j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_rows_eq_sum_univ, sum_rows_eq_sum_univ, sum_rows_eq_sum_univ] at hsum5
  have h4 : ∑ _ : ZMod 5, (4 : ℝ) = 20 := by rw [sum_zmod5_eq]; norm_num
  have hind : ∑ Q : Fin 2 → ZMod 5, indS Q =
      ((univ.filter fun Q : Fin 2 → ZMod 5 ↦ 2 < f Q).card : ℝ) := by simp [indS, Finset.sum_boole]
  have hval : ∑ Q : Fin 2 → ZMod 5, valS Q =
      ∑ Q ∈ univ.filter (fun Q : Fin 2 → ZMod 5 ↦ 2 < f Q), f Q := by
    simp [valS, Finset.sum_filter]
  linarith [hf.sum_univ_ge]

end FishyRowClaims

end Papers.arxiv_2604_02894
