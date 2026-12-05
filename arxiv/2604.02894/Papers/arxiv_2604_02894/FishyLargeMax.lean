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
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-!
# Classification of Fishy Functions with Maximum Exceeding Four

This module formalizes the $\|f\|_\infty > 4$ case (`lem_fish4`) of the classification of fishy
functions on $\mathbb{F}_5^2$ under standard Lean axioms, following Christian Reiher and Sofia
Zotova, *"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`):

1. **Absence of full rows**: No row $\mathbb{F}_5 \times \{y\}$ is completely contained in the
   support of a fishy function $f$ with $\|f\|_\infty > 4$ that is neither covered by three
   parallel lines nor linearly equivalent to $f_\alpha$.
2. **Row-sum and large-value bounds**: For $T = \{Q \in \mathbb{F}_5^2 : f(Q) > 1\}$, we establish
   $18 + |T| \le f(T)$, $8 \le |T| \le 10$, and $13 - |T| \le f(P_2)$.
3. **Classification (`lem_fish4`)**: Any fishy function taking a value strictly greater than $4$
   whose support cannot be covered by three parallel lines is linearly equivalent to $f_\alpha$.

## Main declarations

- `lem_fish4`: Classification of fishy functions $f : \mathbb{F}_5^2 \to \mathbb{R}$ with
  $\exists P, 4 < f(P)$ and support not covered by three parallel lines.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:fish}`):
  - `\label{lem:fish4}`, `\label{T>5gross}`: `lem_fish4`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

section MaxGtFourClassification

private lemma nat_add_one_le_ceil {x : ℝ} (n : ℕ) (hx : (n : ℝ) < x) :
    ((n + 1 : ℕ) : ℝ) ≤ (Int.ceil x : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ Int.ceil x := by
    rw [Int.le_ceil_iff]; push_cast; linarith
  exact_mod_cast h1

private lemma sum_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (X : Finset (Fin 2 → ZMod 5)) (hle : ∑ Q ∈ X, f Q ≤ 2.5) : ∑ Q ∈ X, f Q < 2.5 :=
  lt_of_le_of_ne hle fun heq ↦ hf.not_sum_eq_half_odd ⟨X, 5, ⟨2, rfl⟩, by linarith⟩

private lemma apply_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (Q : Fin 2 → ZMod 5) (hle : f Q ≤ 2.5) : f Q < 2.5 := by
  simpa using sum_lt_five_halves hf {Q} (by simpa using hle)

private lemma add_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P + Q) = 0 := by
  by_contra hne
  have hpos : 0 < f (P + Q) := lt_of_le_of_ne (hf.nonneg (P + Q)) (Ne.symm hne)
  have hceil := hf.add_ceil_le hP hQ hpos
  have h1 := nat_add_one_le_ceil 0 (by simpa using hpos); norm_num at h1; linarith

private lemma sub_eq_zero_of_sum_gt_five {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P Q : Fin 2 → ZMod 5} (hP : 0 < f P) (hQ : 0 < f Q) (h5 : 5 < f P + f Q) :
    f (P - Q) = 0 := by
  by_contra hne
  have hpos : 0 < f (P - Q) := lt_of_le_of_ne (hf.nonneg (P - Q)) (Ne.symm hne)
  have hceil := hf.sub_ceil_le hP hQ hpos
  have h1 := nat_add_one_le_ceil 0 (by simpa using hpos); norm_num at h1; linarith

private lemma double_eq_zero_of_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) : f (2 • P) = 0 := by
  have hadd := add_eq_zero_of_sum_gt_five hf (by linarith) (by linarith)
    (by linarith : 5 < f P + f P)
  rwa [← two_nsmul] at hadd

private lemma zero_eq_zero_of_exists_gt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {P : Fin 2 → ZMod 5} (hP : 2.5 < f P) : f 0 = 0 := by
  have hsub := sub_eq_zero_of_sum_gt_five hf (by linarith) (by linarith)
    (by linarith : 5 < f P + f P)
  rwa [sub_self] at hsub

private def mat2Equiv (a b c d : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun v := vec2 (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  invFun w :=
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Δ := a * d - b * c
    vec2 (Δ⁻¹ * (d * w 0 - b * w 1)) (Δ⁻¹ * (-c * w 0 + a * w 1))
  map_add' u v := by
    ext i; fin_cases i
    · change a * (u 0 + v 0) + b * (u 1 + v 1) = (a * u 0 + b * u 1) + (a * v 0 + b * v 1); ring
    · change c * (u 0 + v 0) + d * (u 1 + v 1) = (c * u 0 + d * u 1) + (c * v 0 + d * v 1); ring
  map_smul' r v := by
    ext i; fin_cases i
    · change a * (r * v 0) + b * (r * v 1) = r * (a * v 0 + b * v 1); ring
    · change c * (r * v 0) + d * (r * v 1) = r * (c * v 0 + d * v 1); ring
  left_inv v := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i; fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc (a * d - b * c)⁻¹ * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 0) := by ring
        _ = v 0 := inv_mul_cancel_left₀ hdet (v 0)
    · calc (a * d - b * c)⁻¹ * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 1) := by ring
        _ = v 1 := inv_mul_cancel_left₀ hdet (v 1)
  right_inv w := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i; fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc a * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            b * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 0) := by ring
        _ = w 0 := inv_mul_cancel_left₀ hdet (w 0)
    · calc c * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            d * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 1) := by ring
        _ = w 1 := inv_mul_cancel_left₀ hdet (w 1)

private lemma support_comp_linearEquiv (f : (Fin 2 → ZMod 5) → ℝ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    Function.support (f ∘ e.symm) = e '' Function.support f := by
  ext Q; simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
  exact ⟨fun h ↦ ⟨e.symm Q, h, e.apply_symm_apply Q⟩,
    fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ by simpa using hP⟩

private lemma not_covered_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (f ∘ e.symm)) := by
  rw [support_comp_linearEquiv]; intro h; apply hcov
  have himg : Function.support f = e.symm '' (e '' Function.support f) := by ext P; simp
  rw [himg]; exact h.linearEquiv e.symm

private lemma not_iso_fAlpha_comp {f : (Fin 2 → ZMod 5) → ℝ}
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), (f ∘ e.symm) = fAlpha ∘ φ := by
  rintro ⟨φ, hφ⟩; apply halpha; refine ⟨e.trans φ, ?_⟩
  ext Q; simpa using congr_fun hφ (e Q)

private lemma sum_univ_fin_two_eq_rows (g : (Fin 2 → ZMod 5) → ℝ) :
    ∑ Q : Fin 2 → ZMod 5, g Q =
      (g (vec2 (-2) 2) + g (vec2 (-1) 2) + g (vec2 0 2) + g (vec2 1 2) + g (vec2 2 2)) +
      (g (vec2 (-2) 1) + g (vec2 (-1) 1) + g (vec2 0 1) + g (vec2 1 1) + g (vec2 2 1)) +
      (g (vec2 (-2) 0) + g (vec2 (-1) 0) + g (vec2 0 0) + g (vec2 1 0) + g (vec2 2 0)) +
      (g (vec2 (-2) (-1)) + g (vec2 (-1) (-1)) + g (vec2 0 (-1)) +
        g (vec2 1 (-1)) + g (vec2 2 (-1))) +
      (g (vec2 (-2) (-2)) + g (vec2 (-1) (-2)) + g (vec2 0 (-2)) +
        g (vec2 1 (-2)) + g (vec2 2 (-2))) := by
  let pts : List (Fin 2 → ZMod 5) :=
    [vec2 (-2) 2, vec2 (-1) 2, vec2 0 2, vec2 1 2, vec2 2 2,
     vec2 (-2) 1, vec2 (-1) 1, vec2 0 1, vec2 1 1, vec2 2 1,
     vec2 (-2) 0, vec2 (-1) 0, vec2 0 0, vec2 1 0, vec2 2 0,
     vec2 (-2) (-1), vec2 (-1) (-1), vec2 0 (-1), vec2 1 (-1), vec2 2 (-1),
     vec2 (-2) (-2), vec2 (-1) (-2), vec2 0 (-2), vec2 1 (-2), vec2 2 (-2)]
  have hnd : pts.Nodup := by decide
  have huniv : Finset.univ = pts.toFinset := by decide
  rw [huniv, List.sum_toFinset _ hnd]
  dsimp only [pts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

private lemma zmod5_adj3 : ∀ U : Finset (ZMod 5), 3 ≤ U.card → ∃ x ∈ U, x + 1 ∈ U := by decide
private lemma zmod5_pair_adj : ∀ q₁ q₂ r : ZMod 5, q₁ ≠ q₂ → r ≠ q₁ → r ≠ q₂ →
    (q₁ - q₂ = 1 ∨ q₂ - q₁ = 1) ∨
    (r - q₁ = 1 ∨ q₁ - r = 1 ∨ r - q₂ = 1 ∨ q₂ - r = 1) := by decide
private lemma zmod5_2ne0 : (2 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_2inv2 : (2 : ZMod 5)⁻¹ * 2 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_mul_cancel₀ zmod5_2ne0
private lemma zmod5_0subm2 : (0 : ZMod 5) - (-2 : ZMod 5) = 2 := by decide
private lemma zmod5_2smul1 : (2 : ℕ) • (1 : ZMod 5) = 2 := by decide
private lemma zmod5_3eqm2 : (3 : ZMod 5) = -2 := by decide
private lemma zmod5_4eqm1 : (4 : ZMod 5) = -1 := by decide
private lemma zmod5_0nem1 : (0 : ZMod 5) ≠ -1 := by decide
private lemma zmod5_1ne0 : (1 : ZMod 5) ≠ 0 := by decide
private lemma zmod5_1nem1 : (1 : ZMod 5) ≠ -1 := by decide
private lemma vec2_00 : vec2 (0 : ZMod 5) 0 = 0 := by decide
private lemma zmod5_add_ne2 : ∀ x : ZMod 5, x ≠ x + 2 := by decide
private lemma zmod5_add_ne3 : ∀ x : ZMod 5, x ≠ x + 3 := by decide
private lemma fin25_lt4 :
    ∀ a b : Fin 25, b ≤ 4 → a < b → a ∈ ({0, 1, 2, 3} : Finset (Fin 25)) := by decide
private lemma fin25_ge5 :
    ∀ j : Fin 25, j ∉ ({0, 1, 2, 3, 4} : Finset (Fin 25)) → (5 : Fin 25) ≤ j := by decide
private lemma fin25_le_mem4 :
    ∀ k : Fin 25, k ≤ 2 → k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 25)) := by decide
private lemma fin25_top4_card : ({0, 1, 2, 3} : Finset (Fin 25)).card = 4 := by decide
private lemma fin25_top5_card : ({0, 1, 2, 3, 4} : Finset (Fin 25)).card = 5 := by decide
private lemma fin25_top6_card : ({0, 1, 2, 3, 4, 5} : Finset (Fin 25)).card = 6 := by decide
private lemma fin25_le4 :
    ∀ k : Fin 25, k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 25)) → k ≤ 4 := by decide
private lemma fin25_le5 :
    ∀ k : Fin 25, k ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 25)) → k ≤ 5 := by decide

private lemma adj_sum_le_one_of_gt_four {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {x y : ZMod 5} (hx : 0 < f (vec2 x y))
    (hx1 : 0 < f (vec2 (x + 1) y)) : f (vec2 x y) + f (vec2 (x + 1) y) ≤ 1 := by
  have hsub_eq : vec2 (x + 1) y - vec2 x y = vec2 1 0 := by ext i; fin_cases i <;> simp
  have hceil := hf.sub_ceil_le hx1 hx (hsub_eq ▸ (by linarith : 0 < f (vec2 1 0)))
  have h5 := nat_add_one_le_ceil 4 (by simpa using h4)
  norm_num at h5; rw [hsub_eq] at hceil; linarith

private lemma adj_eq_zero_of_gt_one {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y x₀ x₁ : ZMod 5} (hx0 : 1 < f (vec2 x₀ y))
    (hadj : x₁ - x₀ = 1 ∨ x₀ - x₁ = 1) : f (vec2 x₁ y) = 0 := by
  by_contra hne; have hp1 : 0 < f (vec2 x₁ y) := lt_of_le_of_ne (hf.nonneg _) (Ne.symm hne)
  rcases hadj with h | h
  · have hx01 : x₀ + 1 = x₁ := by linear_combination -h
    have := adj_sum_le_one_of_gt_four hf h4 (by linarith) (hx01 ▸ hp1)
    rw [hx01] at this; linarith [hf.nonneg (vec2 x₁ y)]
  · have hx11 : x₁ + 1 = x₀ := by linear_combination -h
    have := adj_sum_le_one_of_gt_four hf h4 hp1 (hx11 ▸ (by linarith))
    rw [hx11] at this; linarith [hf.nonneg (vec2 x₁ y)]

private lemma adj_sum_le_one_of_all_le_one {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y : ZMod 5} (hle : ∀ x : ZMod 5, f (vec2 x y) ≤ 1)
    (x : ZMod 5) : f (vec2 x y) + f (vec2 (x + 1) y) ≤ 1 := by
  by_cases hx : 0 < f (vec2 x y)
  · by_cases hx1 : 0 < f (vec2 (x + 1) y)
    · exact adj_sum_le_one_of_gt_four hf h4 hx hx1
    · have := le_antisymm (not_lt.mp hx1) (hf.nonneg _); linarith [hle x]
  · have := le_antisymm (not_lt.mp hx) (hf.nonneg _); linarith [hle (x + 1)]

private lemma sum_zmod5_eq (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have huniv : (Finset.univ : Finset (ZMod 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) :=
    by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]; ring

private lemma sum_zmod5_shift (x₀ : ZMod 5) (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g x₀ + g (x₀ + 1) + g (x₀ + 2) + g (x₀ + 3) + g (x₀ + 4) := by
  rw [← Fintype.sum_equiv (Equiv.addLeft x₀) (fun x ↦ g (x₀ + x)) g (fun _ ↦ rfl), sum_zmod5_eq]
  simp only [add_zero]

private lemma row_sum_lt_five_halves_of_all_le_one {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y : ZMod 5} (hle : ∀ x : ZMod 5, f (vec2 x y) ≤ 1) :
    ∑ x : ZMod 5, f (vec2 x y) < 2.5 := by
  have hadj := adj_sum_le_one_of_all_le_one hf h4 hle
  have h0 := hadj 0; have h1 := hadj 1; have h2 := hadj 2
  have h3 := hadj 3; have h4' := hadj 4
  rw [show (0 : ZMod 5) + 1 = 1 by decide] at h0
  rw [show (1 : ZMod 5) + 1 = 2 by decide] at h1
  rw [show (2 : ZMod 5) + 1 = 3 by decide] at h2
  rw [show (3 : ZMod 5) + 1 = 4 by decide] at h3
  rw [show (4 : ZMod 5) + 1 = 0 by decide] at h4'
  have himg : ∑ Q ∈ Finset.univ.image (fun x ↦ vec2 x y), f Q = ∑ x : ZMod 5, f (vec2 x y) :=
    Finset.sum_image (fun x₁ _ x₂ _ h ↦ by simpa using congr_fun h 0)
  rw [← himg]
  exact sum_lt_five_halves hf _ (by rw [himg, sum_zmod5_eq]; linarith)

private lemma row_sum_le_two_of_exists_zero {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y x₀ : ZMod 5} (hle : ∀ x : ZMod 5, f (vec2 x y) ≤ 1)
    (hx0 : f (vec2 x₀ y) = 0) : ∑ x : ZMod 5, f (vec2 x y) ≤ 2 := by
  have hadj1 := adj_sum_le_one_of_all_le_one hf h4 hle (x₀ + 1)
  have hadj3 := adj_sum_le_one_of_all_le_one hf h4 hle (x₀ + 3)
  rw [show x₀ + 1 + 1 = x₀ + 2 by ring] at hadj1
  rw [show x₀ + 3 + 1 = x₀ + 4 by ring] at hadj3
  rw [sum_zmod5_shift x₀, hx0]; linarith

private lemma row_gt_one_zeros {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y x₀ : ZMod 5} (hx0 : 1 < f (vec2 x₀ y)) :
    f (vec2 (x₀ + 1) y) = 0 ∧ f (vec2 (x₀ + 4) y) = 0 :=
  ⟨adj_eq_zero_of_gt_one hf h4 hx0 (Or.inl (by ring)),
    adj_eq_zero_of_gt_one hf h4 hx0 (Or.inr (by rw [zmod5_4eqm1]; ring))⟩

private lemma row_filter_card_le_two_of_gt_one {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y x₀ : ZMod 5} (hx0 : 1 < f (vec2 x₀ y))
    (hnot23 : ¬ (0 < f (vec2 (x₀ + 2) y) ∧ 0 < f (vec2 (x₀ + 3) y))) :
    (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f (vec2 x y)).card ≤ 2 := by
  obtain ⟨hz1, hz4⟩ := row_gt_one_zeros hf h4 hx0
  obtain ⟨x₂, hz2, h12, h42⟩ :
      ∃ x₂ : ZMod 5, f (vec2 x₂ y) = 0 ∧ x₀ + 1 ≠ x₂ ∧ x₀ + 4 ≠ x₂ := by
    by_cases h2 : 0 < f (vec2 (x₀ + 2) y)
    · exact ⟨x₀ + 3, le_antisymm (not_lt.mp fun h ↦ hnot23 ⟨h2, h⟩) (hf.nonneg _),
        fun h ↦ absurd (by linear_combination h : (1 : ZMod 5) = 3) (by decide),
        fun h ↦ absurd (by linear_combination h : (4 : ZMod 5) = 3) (by decide)⟩
    · exact ⟨x₀ + 2, le_antisymm (not_lt.mp h2) (hf.nonneg _),
        fun h ↦ absurd (by linear_combination h : (1 : ZMod 5) = 2) (by decide),
        fun h ↦ absurd (by linear_combination h : (4 : ZMod 5) = 2) (by decide)⟩
  have hsub : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f (vec2 x y)) ⊆
      Finset.univ \ {x₀ + 1, x₀ + 4, x₂} := fun x hx ↦ by
    rw [mem_filter] at hx; rw [mem_sdiff, mem_insert, mem_insert, mem_singleton]
    exact ⟨mem_univ _, by rintro (rfl | rfl | rfl) <;> linarith [hx.2]⟩
  have hc3 : ({x₀ + 1, x₀ + 4, x₂} : Finset (ZMod 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [show x₀ + 1 ≠ x₀ + 4 from
      fun h ↦ absurd (by linear_combination h : (1 : ZMod 5) = 4) (by decide), h12]),
      Finset.card_pair h42]
  have hs := Finset.card_sdiff_of_subset (subset_univ ({x₀ + 1, x₀ + 4, x₂} : Finset (ZMod 5)))
  have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
  exact (card_le_card hsub).trans (by omega)

private lemma row_sum_le_of_all_le {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {y : ZMod 5} {M : ℝ} (hM1 : 1.25 ≤ M)
    (hM : ∀ x : ZMod 5, f (vec2 x y) ≤ M) : ∑ x : ZMod 5, f (vec2 x y) ≤ 2 * M := by
  by_cases hex : ∃ x₀ : ZMod 5, 1 < f (vec2 x₀ y)
  · obtain ⟨x₀, hx0⟩ := hex; obtain ⟨hz1, hz4⟩ := row_gt_one_zeros hf h4 hx0
    have h23 : f (vec2 (x₀ + 2) y) + f (vec2 (x₀ + 3) y) ≤ M := by
      by_cases h2 : 0 < f (vec2 (x₀ + 2) y)
      · by_cases h3 : 0 < f (vec2 (x₀ + 3) y)
        · have hx21 : x₀ + 2 + 1 = x₀ + 3 := by ring
          have := adj_sum_le_one_of_gt_four hf h4 h2 (hx21 ▸ h3); rw [hx21] at this; linarith
        · have := le_antisymm (not_lt.mp h3) (hf.nonneg _); linarith [hM (x₀ + 2)]
      · have := le_antisymm (not_lt.mp h2) (hf.nonneg _); linarith [hM (x₀ + 3)]
    rw [sum_zmod5_shift x₀, hz1, hz4]; linarith [hM x₀]
  · push Not at hex; linarith [row_sum_lt_five_halves_of_all_le_one hf h4 hex]

private lemma no_full_row_of_gt_four {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (y : ZMod 5) : ¬ ∀ x : ZMod 5, 0 < f (vec2 x y) := by
  intro hfull; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := vec2 1 0) (by linarith)
  have hy0 : y ≠ 0 := fun hy ↦ by have := hfull 0; rw [hy, vec2_00, h0] at this; linarith
  let e := mat2Equiv 1 0 0 (y * 2⁻¹) (by simp [hy0, zmod5_2ne0]); let f' := f ∘ e
  have hf' : IsFishy f' := hf.comp_linearEquiv e
  have he10 : e (vec2 1 0) = vec2 1 0 := by ext i; fin_cases i <;> simp [e, mat2Equiv]
  have he2 : ∀ x : ZMod 5, e (vec2 x 2) = vec2 x y := fun x ↦ by
    ext i; fin_cases i <;> [simp [e, mat2Equiv];
      (change 0 * x + y * 2⁻¹ * 2 = y; rw [zero_mul, zero_add, mul_assoc, zmod5_2inv2, mul_one])]
  have h4' : 4 < f' (vec2 1 0) := by simpa [f', he10] using h4
  have hfull2 : ∀ x : ZMod 5, 0 < f' (vec2 x 2) := fun x ↦ by simpa [f', he2 x] using hfull x
  have hR2 : ∑ x : ZMod 5, f' (vec2 x 2) < 2.5 :=
    row_sum_lt_five_halves_of_all_le_one hf' h4' fun x ↦ by
      linarith [adj_sum_le_one_of_gt_four hf' h4' (hfull2 x) (hfull2 (x + 1)),
        hf'.nonneg (vec2 (x + 1) 2)]
  have hRm2 : ∑ x : ZMod 5, f' (vec2 x (-2)) < 2.5 :=
    row_sum_lt_five_halves_of_all_le_one hf' h4' fun x ↦ by
      by_contra hgt; push Not at hgt
      have hsub : vec2 1 0 - vec2 x (-2) = vec2 (1 - x) 2 := by
        ext i; fin_cases i <;> [simp; exact zmod5_0subm2]
      have hceil := hf'.sub_ceil_le (by linarith : 0 < f' (vec2 1 0)) (by linarith)
        (hsub ▸ hfull2 (1 - x))
      have h1 := nat_add_one_le_ceil 0 (by simpa [hsub] using hfull2 (1 - x))
      norm_num at h1; rw [hsub] at hceil; linarith
  have h1le25 : ∀ x : ZMod 5, f' (vec2 x 1) ≤ 2.5 := fun x ↦ by
    by_contra hgt; push Not at hgt; have hz := double_eq_zero_of_gt_five_halves hf' hgt
    rw [show (2 : ℕ) • vec2 x 1 = vec2 (2 * x) 2 by
      ext i; fin_cases i <;>
        [(change (2 : ℕ) • x = 2 * x; rw [nsmul_eq_mul]; rfl); exact zmod5_2smul1]] at hz
    linarith [hfull2 (2 * x)]
  have hR1 := row_sum_le_of_all_le hf' h4' (y := 1) (by norm_num) h1le25
  have hR0 := row_sum_le_of_all_le hf' h4' (y := 0) (by norm_num) (fun x ↦ hf'.le_five _)
  have hRm1 := row_sum_le_of_all_le hf' h4' (y := -1) (by norm_num) (fun x ↦ hf'.le_five _)
  have h23 : 23 < (∑ x : ZMod 5, f' (vec2 x 0)) + (∑ x : ZMod 5, f' (vec2 x (-1))) +
      (∑ x : ZMod 5, f' (vec2 x 1)) := by
    have hsum28 := hf'.sum_univ_ge; rw [sum_univ_fin_two_eq_rows] at hsum28
    simp only [sum_zmod5_eq] at hR2 hRm2 hsum28 ⊢
    rw [← zmod5_3eqm2] at hRm2 hsum28; rw [← zmod5_4eqm1] at hsum28 ⊢; linarith
  have hgt8_card : ∀ r : ZMod 5, 8 < ∑ x : ZMod 5, f' (vec2 x r) →
      ((Finset.univ.filter fun x : ZMod 5 ↦ 0 < f' (vec2 x r)).image
        (fun x ↦ vec2 x r)).card ≤ 2 := fun r h8 ↦ by
    refine card_image_le.trans ?_
    obtain ⟨x₀, hx0⟩ : ∃ x₀ : ZMod 5, 1 < f' (vec2 x₀ r) := by
      by_contra hle; push Not at hle
      linarith [row_sum_lt_five_halves_of_all_le_one hf' h4' hle]
    refine row_filter_card_le_two_of_gt_one hf' h4' hx0 fun ⟨h2, h3⟩ ↦ ?_
    obtain ⟨hz1, hz4⟩ := row_gt_one_zeros hf' h4' hx0
    have hx21 : x₀ + 2 + 1 = x₀ + 3 := by ring
    have hadj := adj_sum_le_one_of_gt_four hf' h4' h2 (hx21 ▸ h3); rw [hx21] at hadj
    rw [sum_zmod5_shift x₀, hz1, hz4] at h8; linarith [hf'.le_five (vec2 x₀ r)]
  let S₀ := (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f' (vec2 x 0)).image (fun x ↦ vec2 x 0)
  let Sm1 := (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f' (vec2 x (-1))).image
    (fun x ↦ vec2 x (-1))
  have hS₀_card : S₀.card ≤ 2 := hgt8_card 0 (by linarith)
  have hSm1_card : Sm1.card ≤ 2 := hgt8_card (-1) (by linarith)
  have hsum_filter : ∀ r : ZMod 5, ∑ x : ZMod 5, f' (vec2 x r) =
      ∑ Q ∈ (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f' (vec2 x r)).image (fun x ↦ vec2 x r),
        f' Q := fun r ↦ by
    rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ by simpa using congr_fun h 0), Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      split_ifs with hx <;> [rfl; exact le_antisymm (not_lt.mp hx) (hf'.nonneg _)]
  have hdisj0m1 : Disjoint S₀ Sm1 := Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
    rw [mem_image] at h1 h2; obtain ⟨x, _, rfl⟩ := h1; obtain ⟨z, _, heq⟩ := h2
    exact absurd (by simpa using (congr_fun heq 1).symm : (0 : ZMod 5) = -1) zmod5_0nem1
  have hsum0m1 : (∑ x : ZMod 5, f' (vec2 x 0)) + (∑ x : ZMod 5, f' (vec2 x (-1))) =
      ∑ Q ∈ S₀ ∪ Sm1, f' Q := by rw [hsum_filter 0, hsum_filter (-1), Finset.sum_union hdisj0m1]
  have hsub := lem_P4P5_subset hf' (by simpa [f'] using not_covered_comp hcov e.symm)
    (by simpa [f'] using not_iso_fAlpha_comp halpha e.symm)
  by_cases hex1 : ∃ x₀ : ZMod 5, 1 < f' (vec2 x₀ 1)
  · obtain ⟨x₀, hx0⟩ := hex1; obtain ⟨hz1, hz4⟩ := row_gt_one_zeros hf' h4' hx0
    by_cases h23' : 0 < f' (vec2 (x₀ + 2) 1) ∧ 0 < f' (vec2 (x₀ + 3) 1)
    · have hx21 : x₀ + 2 + 1 = x₀ + 3 := by ring
      have hadj23 := adj_sum_le_one_of_gt_four hf' h4' h23'.1 (hx21 ▸ h23'.2)
      rw [hx21] at hadj23
      have hR1_eq : ∑ x : ZMod 5, f' (vec2 x 1) =
          f' (vec2 x₀ 1) + f' (vec2 (x₀ + 2) 1) + f' (vec2 (x₀ + 3) 1) := by
        rw [sum_zmod5_shift x₀, hz1, hz4]; ring
      have hsumU : ∑ Q ∈ S₀ ∪ Sm1 ∪ {vec2 x₀ 1}, f' Q =
          (∑ Q ∈ S₀ ∪ Sm1, f' Q) + f' (vec2 x₀ 1) := by
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr fun hmem ↦ by
          rcases mem_union.mp hmem with h | h <;> rw [mem_image] at h <;>
            obtain ⟨x, _, heq⟩ := h
          · exact zmod5_1ne0 (by simpa using congr_fun heq 1)
          · exact zmod5_1nem1 (by simpa using (congr_fun heq 1).symm)), Finset.sum_singleton]
      have hU20 := hsub.2.1 (S₀ ∪ Sm1 ∪ {vec2 x₀ 1})
        ((card_union_le _ _).trans (by have := card_union_le S₀ Sm1; simp; omega))
      linarith
    · let S₁ := (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f' (vec2 x 1)).image (fun x ↦ vec2 x 1)
      have hS₁_card : S₁.card ≤ 2 :=
        card_image_le.trans (row_filter_card_le_two_of_gt_one hf' h4' hx0 h23')
      have hdisj1 : Disjoint (S₀ ∪ Sm1) S₁ := Finset.disjoint_left.mpr fun Q h12 h1 ↦ by
        rw [mem_image] at h1; obtain ⟨x, _, rfl⟩ := h1
        rcases mem_union.mp h12 with h | h <;> rw [mem_image] at h <;> obtain ⟨z, _, heq⟩ := h
        · exact zmod5_1ne0 (by simpa using congr_fun heq 1)
        · exact zmod5_1nem1 (by simpa using (congr_fun heq 1).symm)
      have hsumU : ∑ Q ∈ S₀ ∪ Sm1 ∪ S₁, f' Q =
          (∑ Q ∈ S₀ ∪ Sm1, f' Q) + ∑ x : ZMod 5, f' (vec2 x 1) := by
        rw [Finset.sum_union hdisj1, hsum_filter 1]
      have hU225 := hsub.1 (S₀ ∪ Sm1 ∪ S₁)
        ((card_union_le _ _).trans (by have := card_union_le S₀ Sm1; omega))
      linarith
  · push Not at hex1; have hR1_lt := row_sum_lt_five_halves_of_all_le_one hf' h4' hex1
    have hU20 := hsub.2.1 (S₀ ∪ Sm1) ((card_union_le S₀ Sm1).trans (by omega)); linarith

private lemma row_claim_grosserfall {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (y : ZMod 5) :
    (∑ x : ZMod 5, f (vec2 x y)) +
      (Finset.univ.filter fun x : ZMod 5 ↦ 1 < f (vec2 x y)).card ≤
      2 + ∑ x ∈ Finset.univ.filter (fun x : ZMod 5 ↦ 1 < f (vec2 x y)), f (vec2 x y) := by
  let Ty := Finset.univ.filter fun x : ZMod 5 ↦ 1 < f (vec2 x y)
  change (∑ x : ZMod 5, f (vec2 x y)) + (Ty.card : ℝ) ≤ 2 + ∑ x ∈ Ty, f (vec2 x y)
  have hTy_le2 : (Ty.card : ℝ) ≤ 2 := by
    suffices h : Ty.card ≤ 2 by exact_mod_cast h
    by_contra hgt; push Not at hgt; obtain ⟨x, hx, hx1⟩ := zmod5_adj3 Ty hgt
    rw [mem_filter] at hx hx1
    have hadj := adj_sum_le_one_of_gt_four hf h4 (x := x) (y := y)
      (by linarith [hx.2]) (by linarith [hx1.2])
    linarith [hx.2, hx1.2]
  by_cases hex : ∃ x₀ : ZMod 5, 1 < f (vec2 x₀ y)
  · obtain ⟨x₀, hx0⟩ := hex; obtain ⟨hz1, hz4⟩ := row_gt_one_zeros hf h4 hx0
    have hrow : ∑ x : ZMod 5, f (vec2 x y) =
        f (vec2 x₀ y) + f (vec2 (x₀ + 2) y) + f (vec2 (x₀ + 3) y) := by
      rw [sum_zmod5_shift x₀, hz1, hz4]; ring
    have hpair_step : ∀ x₂ : ZMod 5, 1 < f (vec2 x₂ y) →
        ∑ x ∈ ({x₀, x₂} : Finset (ZMod 5)), f (vec2 x y) ≤ ∑ x ∈ Ty, f (vec2 x y) :=
      fun x₂ hx2 ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx <;>
          [exact mem_filter.mpr ⟨mem_univ _, hx0⟩;
           (rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hx2⟩)])
        fun _ _ _ ↦ hf.nonneg _
    by_cases h2 : 1 < f (vec2 (x₀ + 2) y)
    · have hz3 := adj_eq_zero_of_gt_one hf h4 h2 (x₁ := x₀ + 3) (Or.inl (by ring))
      have hsum2 := hpair_step (x₀ + 2) h2; rw [Finset.sum_pair (zmod5_add_ne2 x₀)] at hsum2
      linarith
    · by_cases h3 : 1 < f (vec2 (x₀ + 3) y)
      · have hz2 := adj_eq_zero_of_gt_one hf h4 h3 (x₁ := x₀ + 2) (Or.inr (by ring))
        have hsum2 := hpair_step (x₀ + 3) h3; rw [Finset.sum_pair (zmod5_add_ne3 x₀)] at hsum2
        linarith
      · push Not at h2 h3
        have hle23 : f (vec2 (x₀ + 2) y) + f (vec2 (x₀ + 3) y) ≤ 1 := by
          by_cases hp2 : 0 < f (vec2 (x₀ + 2) y)
          · by_cases hp3 : 0 < f (vec2 (x₀ + 3) y)
            · have hx21 : x₀ + 2 + 1 = x₀ + 3 := by ring
              have := adj_sum_le_one_of_gt_four hf h4 hp2 (hx21 ▸ hp3); rwa [hx21] at this
            · have := le_antisymm (not_lt.mp hp3) (hf.nonneg _); linarith
          · have := le_antisymm (not_lt.mp hp2) (hf.nonneg _); linarith
        have hsub1 : ({x₀} : Finset (ZMod 5)) ⊆ Ty :=
          Finset.singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hx0⟩)
        have hsum1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ f (vec2 x y))
          hsub1 fun _ _ _ ↦ hf.nonneg _
        have hTy_sub1 : Ty ⊆ {x₀} := fun x hx ↦ by
          rw [mem_filter] at hx; by_contra hne
          rcases (by decide : ∀ a b : ZMod 5,
            a ≠ b → a = b + 1 ∨ a = b + 2 ∨ a = b + 3 ∨ a = b + 4) x x₀ (by simpa using hne) with
            rfl | rfl | rfl | rfl <;> linarith [hx.2, hz1, hz4, h2, h3]
        have hcard1 : (Ty.card : ℝ) ≤ 1 :=
          by exact_mod_cast (card_le_card hTy_sub1).trans (Finset.card_singleton x₀).le
        rw [Finset.sum_singleton] at hsum1; linarith
  · push Not at hex
    have hTy0 : Ty = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ ↦ not_lt.mpr (hex x)
    have hnotfull := no_full_row_of_gt_four hf h4 hcov halpha y
    push Not at hnotfull; obtain ⟨x₀, hx0⟩ := hnotfull
    have hle2 := row_sum_le_two_of_exists_zero hf h4 hex (le_antisymm hx0 (hf.nonneg _))
    rw [hTy0, Finset.card_empty, Finset.sum_empty]; norm_num; linarith

private lemma not_adj_of_ge_four {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {v Q R : Fin 2 → ZMod 5} (hv : 4 ≤ f v) (hQ : 1 < f Q) (hR : 0 < f R) :
    R - Q ≠ v ∧ Q - R ≠ v := by
  have h2Q := nat_add_one_le_ceil 1 (by simpa using hQ); norm_num at h2Q
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hqv : Q + v = R := by linear_combination -h
    have := hf.add_ceil_le (by linarith) (by linarith) (hqv ▸ hR)
    have h1R := nat_add_one_le_ceil 0 (by simpa using hR)
    norm_num at h1R; rw [hqv] at this; linarith
  · have hrv : R + v = Q := by linear_combination -h
    have hQ' : 0 < f (R + v) := hrv.symm ▸ (by linarith : 0 < f Q)
    have := hf.add_ceil_le hR (by linarith) hQ'; rw [hrv] at this; linarith

private lemma rowT_card_le_two {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 ≤ f (vec2 1 0)) {T : Finset (Fin 2 → ZMod 5)}
    (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q) (y : ZMod 5) :
    (T.filter fun Q ↦ Q 1 = y).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hinj : Set.InjOn (fun Q : Fin 2 → ZMod 5 ↦ Q 0) (T.filter fun Q ↦ Q 1 = y) :=
    fun Q₁ h1 Q₂ h2 heq ↦ by
      rw [mem_coe, mem_filter] at h1 h2
      ext i; fin_cases i <;> [exact heq; exact h1.2.trans h2.2.symm]
  obtain ⟨x, hx, hx1⟩ := zmod5_adj3 _ ((Finset.card_image_of_injOn hinj).symm ▸ hgt)
  rw [mem_image] at hx hx1; obtain ⟨Q₁, hQ₁, rfl⟩ := hx; obtain ⟨Q₂, hQ₂, hQ₂x⟩ := hx1
  rw [mem_filter, hT_def, mem_filter] at hQ₁ hQ₂
  have hsub : Q₂ - Q₁ = vec2 1 0 := by
    ext i; fin_cases i <;>
      [(change Q₂ 0 - Q₁ 0 = 1; rw [hQ₂x]; ring);
       (change Q₂ 1 - Q₁ 1 = 0; rw [hQ₁.2, hQ₂.2, sub_self])]
  exact (not_adj_of_ge_four hf h4 hQ₁.1.2 (by linarith [hQ₂.1.2])).1 hsub

private lemma card_nine_row_eq {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {T I : Finset (Fin 2 → ZMod 5)} (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q)
    (hI_def : I = Finset.univ.filter fun Q ↦ 0 < f Q) (h9 : T.card = 9)
    (hv4 : 4 ≤ f (vec2 1 0)) {A B : Fin 2 → ZMod 5} (hA : A ∈ I) (hB : B ∈ I)
    (hAT : A ∉ T) (hBT : B ∉ T) : A 1 = B 1 := by
  have hT_mem : ∀ Q ∈ T, 1 < f Q := fun Q hQ ↦ by rw [hT_def, mem_filter] at hQ; exact hQ.2
  have hnot_diff10 : ∀ P₁ ∈ I, ∀ P₂ ∈ I, (P₁ ∈ T ∨ P₂ ∈ T) → P₁ 1 = P₂ 1 →
      P₁ 0 - P₂ 0 ≠ 1 := fun P₁ h1 P₂ h2 hT hy h0 ↦ by
    have heq : P₁ - P₂ = vec2 1 0 := by
      ext i; fin_cases i <;> [exact h0; (change P₁ 1 - P₂ 1 = 0; rw [hy, sub_self])]
    rw [hI_def, mem_filter] at h1 h2
    rcases hT with hT | hT
    · exact (not_adj_of_ge_four hf hv4 (hT_mem P₁ hT) h2.2).2 heq
    · exact (not_adj_of_ge_four hf hv4 (hT_mem P₂ hT) h1.2).1 heq
  let rowT := fun y : ZMod 5 ↦ T.filter fun Q ↦ Q 1 = y
  have hrow_le2 : ∀ y : ZMod 5, (rowT y).card ≤ 2 := fun y ↦ rowT_card_le_two hf hv4 hT_def y
  have hnot_row2 : ∀ R ∈ I, R ∉ T → (rowT (R 1)).card ≠ 2 := fun R hRI hRT hc2 ↦ by
    obtain ⟨Q₁, Q₂, hQne, hrow_eq⟩ := Finset.card_eq_two.mp hc2
    have hQ₁ : Q₁ ∈ rowT (R 1) := by rw [hrow_eq]; simp
    have hQ₂ : Q₂ ∈ rowT (R 1) := by rw [hrow_eq]; simp
    rw [mem_filter] at hQ₁ hQ₂
    have hQ₁I : Q₁ ∈ I := hI_def ▸ mem_filter.mpr ⟨mem_univ _, by linarith [hT_mem Q₁ hQ₁.1]⟩
    have hQ₂I : Q₂ ∈ I := hI_def ▸ mem_filter.mpr ⟨mem_univ _, by linarith [hT_mem Q₂ hQ₂.1]⟩
    rcases zmod5_pair_adj (Q₁ 0) (Q₂ 0) (R 0)
      (fun h ↦ hQne (by ext i; fin_cases i <;> [exact h; exact hQ₁.2.trans hQ₂.2.symm]))
      (fun h ↦ hRT ((by ext i; fin_cases i <;> [exact h; exact hQ₁.2.symm] : R = Q₁) ▸ hQ₁.1))
      (fun h ↦ hRT ((by ext i; fin_cases i <;> [exact h; exact hQ₂.2.symm] : R = Q₂) ▸ hQ₂.1)) with
      (h | h) | (h | h | h | h) <;>
      first | exact hnot_diff10 Q₁ hQ₁I Q₂ hQ₂I (Or.inl hQ₁.1) (hQ₁.2.trans hQ₂.2.symm) h |
        exact hnot_diff10 Q₂ hQ₂I Q₁ hQ₁I (Or.inl hQ₂.1) (hQ₂.2.trans hQ₁.2.symm) h |
        exact hnot_diff10 R hRI Q₁ hQ₁I (Or.inr hQ₁.1) hQ₁.2.symm h |
        exact hnot_diff10 Q₁ hQ₁I R hRI (Or.inl hQ₁.1) hQ₁.2 h |
        exact hnot_diff10 R hRI Q₂ hQ₂I (Or.inr hQ₂.1) hQ₂.2.symm h |
        exact hnot_diff10 Q₂ hQ₂I R hRI (Or.inl hQ₂.1) hQ₂.2 h
  have hsum_row : ∑ y : ZMod 5, (rowT y).card = 9 := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun Q : Fin 2 → ZMod 5 ↦ Q 1)
      (t := Finset.univ) (fun _ _ ↦ mem_univ _), h9]
  by_contra hne
  have hle1 : (rowT (A 1)).card ≤ 1 := by
    have := hrow_le2 (A 1); have := hnot_row2 A hA hAT; omega
  have hle2 : (rowT (B 1)).card ≤ 1 := by
    have := hrow_le2 (B 1); have := hnot_row2 B hB hBT; omega
  have hrest := Finset.sum_le_card_nsmul (Finset.univ \ ({A 1, B 1} : Finset (ZMod 5)))
    (fun y ↦ (rowT y).card) 2 fun y _ ↦ hrow_le2 y
  rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_pair hne,
    show (Finset.univ : Finset (ZMod 5)).card = 5 by decide, smul_eq_mul] at hrest
  have htot := Finset.sum_sdiff (subset_univ ({A 1, B 1} : Finset (ZMod 5)))
    (f := fun y ↦ (rowT y).card)
  rw [Finset.sum_pair hne, hsum_row] at htot; omega

private lemma card_nine_sdiff_unique {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    {T I : Finset (Fin 2 → ZMod 5)} (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q)
    (hI_def : I = Finset.univ.filter fun Q ↦ 0 < f Q) (h9 : T.card = 9)
    (hv4 : 4 ≤ f (vec2 1 0)) (hv4' : 4 ≤ f (vec2 0 1))
    {A B : Fin 2 → ZMod 5} (hA : A ∈ I) (hB : B ∈ I) (hAT : A ∉ T) (hBT : B ∉ T) : A = B := by
  have h1 : A 1 = B 1 := card_nine_row_eq hf hT_def hI_def h9 hv4 hA hB hAT hBT
  let eswap := mat2Equiv 0 1 1 0 (by decide)
  have heswap_10 : eswap.symm (vec2 1 0) = vec2 0 1 := by
    apply eswap.injective; rw [eswap.apply_symm_apply]; decide
  let f' := f ∘ eswap.symm
  let T' := Finset.univ.filter fun Q ↦ 1 < f' Q
  let I' := Finset.univ.filter fun Q ↦ 0 < f' Q
  have hT'_img : T' = T.image eswap := by
    ext Q; simp only [T', hT_def, mem_filter, mem_univ, true_and, mem_image, f',
      Function.comp_apply]
    exact ⟨fun h ↦ ⟨eswap.symm Q, h, eswap.apply_symm_apply Q⟩,
      fun ⟨R, hR, hQ⟩ ↦ hQ ▸ by simpa using hR⟩
  have hI'_img : I' = I.image eswap := by
    ext Q; simp only [I', hI_def, mem_filter, mem_univ, true_and, mem_image, f',
      Function.comp_apply]
    exact ⟨fun h ↦ ⟨eswap.symm Q, h, eswap.apply_symm_apply Q⟩,
      fun ⟨R, hR, hQ⟩ ↦ hQ ▸ by simpa using hR⟩
  have h9' : T'.card = 9 := by rw [hT'_img, Finset.card_image_of_injective _ eswap.injective, h9]
  have hAT' : eswap A ∉ T' := fun h ↦ by
    rw [hT'_img, mem_image] at h; obtain ⟨R, hR, hRA⟩ := h; exact hAT (eswap.injective hRA ▸ hR)
  have hBT' : eswap B ∉ T' := fun h ↦ by
    rw [hT'_img, mem_image] at h; obtain ⟨R, hR, hRB⟩ := h; exact hBT (eswap.injective hRB ▸ hR)
  have hAI' : eswap A ∈ I' := by rw [hI'_img]; exact mem_image_of_mem eswap hA
  have hBI' : eswap B ∈ I' := by rw [hI'_img]; exact mem_image_of_mem eswap hB
  have h0 : (eswap A) 1 = (eswap B) 1 := card_nine_row_eq (hf.comp_linearEquiv eswap.symm)
    (T := T') (I := I') rfl rfl h9' (by simpa [f', heswap_10] using hv4') hAI' hBI' hAT' hBT'
  have heswap_1 : ∀ Q : Fin 2 → ZMod 5, (eswap Q) 1 = Q 0 :=
    fun Q ↦ by simp [eswap, mat2Equiv]
  rw [heswap_1 A, heswap_1 B] at h0; ext i; fin_cases i <;> [exact h0; exact h1]

private lemma card_ten_support_eq {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (h4 : 4 < f (vec2 1 0)) {T I : Finset (Fin 2 → ZMod 5)}
    (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q)
    (hI_def : I = Finset.univ.filter fun Q ↦ 0 < f Q) (h10 : T.card = 10) : I = T := by
  ext Q; constructor
  · intro hQ; rw [hI_def, mem_filter] at hQ; by_contra hQT
    let rowT := fun y : ZMod 5 ↦ T.filter fun R ↦ R 1 = y
    have hrow_le2 : ∀ y : ZMod 5, (rowT y).card ≤ 2 :=
      fun y ↦ rowT_card_le_two hf (by linarith) hT_def y
    have hsum10 : ∑ y : ZMod 5, (rowT y).card = 10 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun R : Fin 2 → ZMod 5 ↦ R 1)
        (t := Finset.univ) (fun _ _ ↦ mem_univ _), h10]
    have hrow2 : (rowT (Q 1)).card = 2 := by
      by_contra hne; have hlt1 : (rowT (Q 1)).card ≤ 1 := by have := hrow_le2 (Q 1); omega
      have hrest := Finset.sum_le_card_nsmul (Finset.univ \ {Q 1}) (fun y ↦ (rowT y).card) 2
        fun y _ ↦ hrow_le2 y
      rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_singleton,
        show (Finset.univ : Finset (ZMod 5)).card = 5 by decide, smul_eq_mul] at hrest
      have htot := Finset.sum_sdiff (subset_univ {Q 1}) (f := fun y ↦ (rowT y).card)
      rw [Finset.sum_singleton] at htot; omega
    obtain ⟨R₁, R₂, hRne, hrow_eq⟩ := Finset.card_eq_two.mp hrow2
    have hR₁ : R₁ ∈ rowT (Q 1) := by rw [hrow_eq]; simp
    have hR₂ : R₂ ∈ rowT (Q 1) := by rw [hrow_eq]; simp
    rw [mem_filter] at hR₁ hR₂
    have hR_gt : ∀ R ∈ rowT (Q 1), 1 < f (vec2 (R 0) (Q 1)) := fun R hR ↦ by
      rw [mem_filter, hT_def, mem_filter] at hR
      rw [show vec2 (R 0) (Q 1) = R by ext i; fin_cases i <;> [rfl; exact hR.2.symm]]
      exact hR.1.2
    have hR₁_gt := hR_gt R₁ (by rw [hrow_eq]; simp)
    have hR₂_gt := hR_gt R₂ (by rw [hrow_eq]; simp)
    have hQ_pos : 0 < f (vec2 (Q 0) (Q 1)) := by
      rw [show vec2 (Q 0) (Q 1) = Q by ext i; fin_cases i <;> rfl]; exact hQ.2
    have hadj_no : ∀ a b : ZMod 5, 0 < f (vec2 a (Q 1)) → 1 < f (vec2 b (Q 1)) →
        a - b ≠ 1 ∧ b - a ≠ 1 := fun a b ha hb ↦ ⟨fun h ↦ by
      have hba : b + 1 = a := by linear_combination -h
      have := adj_sum_le_one_of_gt_four hf h4 (by linarith) (hba ▸ ha)
      rw [hba] at this; linarith,
      fun h ↦ by
      have hab : a + 1 = b := by linear_combination -h
      have := adj_sum_le_one_of_gt_four hf h4 ha (hab ▸ (by linarith))
      rw [hab] at this; linarith⟩
    rcases zmod5_pair_adj (R₁ 0) (R₂ 0) (Q 0)
      (fun h ↦ hRne (by ext i; fin_cases i <;> [exact h; exact hR₁.2.trans hR₂.2.symm]))
      (fun h ↦ hQT ((by ext i; fin_cases i <;> [exact h; exact hR₁.2.symm] : Q = R₁) ▸ hR₁.1))
      (fun h ↦ hQT ((by ext i; fin_cases i <;> [exact h; exact hR₂.2.symm] : Q = R₂) ▸ hR₂.1)) with
      (h | h) | (h | h | h | h) <;>
      first | exact (hadj_no (R₁ 0) (R₂ 0) (by linarith) hR₂_gt).1 h |
        exact (hadj_no (R₁ 0) (R₂ 0) (by linarith) hR₂_gt).2 h |
        exact (hadj_no (Q 0) (R₁ 0) hQ_pos hR₁_gt).1 h |
        exact (hadj_no (Q 0) (R₁ 0) hQ_pos hR₁_gt).2 h |
        exact (hadj_no (Q 0) (R₂ 0) hQ_pos hR₂_gt).1 h |
        exact (hadj_no (Q 0) (R₂ 0) hQ_pos hR₂_gt).2 h
  · intro hQ; rw [hT_def, mem_filter] at hQ; rw [hI_def, mem_filter]
    exact ⟨mem_univ _, by linarith [hQ.2]⟩

private lemma lem_fish4_axes {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f)) (h4 : 4 < f (vec2 1 0))
    {T : Finset (Fin 2 → ZMod 5)} (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q)
    (hT8 : 8 ≤ T.card) (hT10 : T.card ≤ 10)
    (h10_ge : 13 - (T.card : ℝ) ≤ f (vec2 1 0)) (h01_ge : 13 - (T.card : ℝ) ≤ f (vec2 0 1))
    (hT_sum_lt28 : T.card = 8 → ∑ Q ∈ T, f Q < 28) : False := by
  let I : Finset (Fin 2 → ZMod 5) := Finset.univ.filter fun Q ↦ 0 < f Q
  have hI_coe : (I : Set (Fin 2 → ZMod 5)) = Function.support f := by
    ext Q; simp only [I, mem_coe, mem_filter, mem_univ, true_and, Function.mem_support]
    exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hf.nonneg Q) h.symm⟩
  have hI9 : 9 ≤ I.card := by
    have hTI : T ⊆ I := fun Q hQ ↦ by
      rw [hT_def, mem_filter] at hQ; exact mem_filter.mpr ⟨mem_univ _, by linarith [hQ.2]⟩
    by_cases h8 : T.card = 8
    · have hsum_univ : ∑ Q ∈ I, f Q = ∑ Q : Fin 2 → ZMod 5, f Q :=
        Finset.sum_filter_of_ne fun Q _ hQ0 ↦ lt_of_le_of_ne (hf.nonneg Q) hQ0.symm
      have hsumI : 28 ≤ ∑ Q ∈ I, f Q := hsum_univ ▸ hf.sum_univ_ge
      have hne : T ≠ I := fun heq ↦ by have := hT_sum_lt28 h8; rw [heq] at this; linarith
      exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTI, hne⟩)).trans_le'
        (by omega)
    · exact le_trans (by omega) (Finset.card_le_card hTI)
  have hli : LinearIndependent (ZMod 5) ![vec2 1 0, vec2 0 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i <;> [simpa using congr_fun hc 0; simpa using congr_fun hc 1]
  have hT_mem : ∀ Q ∈ T, 1 < f Q := fun Q hQ ↦ by rw [hT_def, mem_filter] at hQ; exact hQ.2
  have hnot_sub : ∀ v : Fin 2 → ZMod 5, (v = vec2 1 0 ∨ v = vec2 0 1) →
      (T.card = 8 → 5 ≤ f v) →
      (T.card = 10 → ∀ A B : Fin 2 → ZMod 5, A ∈ T → B ∈ T → A - B = v → False) →
      v ∉ I - I := fun v hv h8_v h10_v hmem ↦ by
    rw [Finset.mem_sub] at hmem; obtain ⟨A, hA, B, hB, hAB⟩ := hmem
    have hA' := (mem_filter.mp hA).2; have hB' := (mem_filter.mp hB).2
    have hAB' : B + v = A := by linear_combination -hAB
    rcases lt_trichotomy T.card 9 with h8 | h9 | h10
    · have hv5 := h8_v (by omega); have := hf.add_ceil_le hB' (by linarith) (hAB' ▸ hA')
      have h1A := nat_add_one_le_ceil 0 (by simpa using hA')
      norm_num at h1A; rw [hAB'] at this; linarith
    · have hv4 : 4 ≤ f (vec2 1 0) := by rw [h9] at h10_ge; norm_num at h10_ge; exact h10_ge
      have hv4' : 4 ≤ f (vec2 0 1) := by rw [h9] at h01_ge; norm_num at h01_ge; exact h01_ge
      have hvv : 4 ≤ f v := by rcases hv with rfl | rfl <;> [exact hv4; exact hv4']
      by_cases hAT : A ∈ T
      · exact (not_adj_of_ge_four hf hvv (hT_mem A hAT) hB').2 hAB
      · by_cases hBT : B ∈ T
        · exact (not_adj_of_ge_four hf hvv (hT_mem B hBT) hA').1 hAB
        · have hAB_eq := card_nine_sdiff_unique hf hT_def rfl h9 hv4 hv4' hA hB hAT hBT
          rw [hAB_eq, sub_self] at hAB
          rcases hv with rfl | rfl <;>
            [exact absurd (congr_fun hAB 0) (by decide);
             exact absurd (congr_fun hAB 1) (by decide)]
    · have h10eq : T.card = 10 := by omega
      have hIT := card_ten_support_eq hf h4 hT_def rfl h10eq
      exact h10_v h10eq A B (hIT ▸ hA) (hIT ▸ hB) hAB
  have hu : vec2 1 0 ∉ I - I := by
    refine hnot_sub (vec2 1 0) (Or.inl rfl)
      (fun h8 ↦ by rw [h8] at h10_ge; norm_num at h10_ge; exact h10_ge)
      (fun _ A B hAT hBT hAB ↦ ?_)
    have hBvec : vec2 (B 0) (B 1) = B := by ext i; fin_cases i <;> rfl
    have hAvec : vec2 (B 0 + 1) (B 1) = A := by
      rw [← show B + vec2 1 0 = A by linear_combination -hAB]; ext i; fin_cases i <;> simp
    have hA_gt := hT_mem A hAT; have hB_gt := hT_mem B hBT
    rw [← hAvec] at hA_gt; rw [← hBvec] at hB_gt
    linarith [adj_sum_le_one_of_gt_four hf h4 (by linarith) (by linarith)]
  have hv : vec2 0 1 ∉ I - I := by
    refine hnot_sub (vec2 0 1) (Or.inr rfl)
      (fun h8 ↦ by rw [h8] at h01_ge; norm_num at h01_ge; exact h01_ge)
      (fun h10 A B hAT hBT hAB ↦ ?_)
    have hv3 : 3 ≤ f (vec2 0 1) := by rw [h10] at h01_ge; norm_num at h01_ge; exact h01_ge
    have hAB' : B + vec2 0 1 = A := by linear_combination -hAB
    have hA_gt := hT_mem A hAT; have hB_gt := hT_mem B hBT
    have h2A := nat_add_one_le_ceil 1 (by simpa using hA_gt); norm_num at h2A
    have hB_pos : 0 < f (B + vec2 0 1) := hAB'.symm ▸ (by linarith : 0 < f A)
    have := hf.add_ceil_le (by linarith) (by linarith) hB_pos; rw [hAB'] at this; linarith
  have hcovI := lem_Spiel I hI9 ⟨vec2 1 0, vec2 0 1, hli, hu, hv⟩
  rw [hI_coe] at hcovI; exact hcov hcovI

private lemma lem_fish4_card_bounds {f : (Fin 2 → ZMod 5) → ℝ} {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i)) (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (h4 : 4 < f (vec2 1 0)) {T top5 : Finset (Fin 2 → ZMod 5)}
    (hT_def : T = Finset.univ.filter fun Q ↦ 1 < f Q)
    (htop5_def : top5 = ({0, 1, 2, 3, 4} : Finset (Fin 25)).image P) :
    8 ≤ T.card ∧ T.card ≤ 10 ∧ top5 ⊆ T ∧
      13 - (T.card : ℝ) ≤ f (P 2) ∧ (T.card = 8 → ∑ Q ∈ T, f Q < 28) := by
  let Ty : ZMod 5 → Finset (ZMod 5) := fun y ↦ Finset.univ.filter fun x ↦ 1 < f (vec2 x y)
  have hTy_le2 : ∀ y : ZMod 5, (Ty y).card ≤ 2 := fun y ↦ by
    by_contra hgt; push Not at hgt; obtain ⟨x, hx, hx1⟩ := zmod5_adj3 (Ty y) hgt
    rw [mem_filter] at hx hx1
    have := adj_sum_le_one_of_gt_four hf h4 (x := x) (y := y)
      (by linarith [hx.2]) (by linarith [hx1.2])
    linarith [hx.2, hx1.2]
  have hfiber : ∀ y : ZMod 5, (T.filter fun Q ↦ Q 1 = y) = (Ty y).image (fun x ↦ vec2 x y) :=
    fun y ↦ by
      ext Q; simp only [hT_def, Ty, mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun ⟨hQ, hy⟩ ↦ ⟨Q 0, ?_, ?_⟩, fun ⟨x, hx, hQ⟩ ↦ hQ ▸ ⟨hx, rfl⟩⟩
      · convert hQ using 2; ext i; fin_cases i <;> [rfl; exact hy.symm]
      · ext i; fin_cases i <;> [rfl; exact hy.symm]
  have hT_card_sum : T.card = ∑ y : ZMod 5, (Ty y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun Q : Fin 2 → ZMod 5 ↦ Q 1)
      (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
    exact Finset.sum_congr rfl fun y _ ↦
      by rw [hfiber y, Finset.card_image_of_injOn (fun x₁ _ x₂ _ h ↦ by simpa using congr_fun h 0)]
  have hT10 : T.card ≤ 10 :=
    hT_card_sum ▸ (Finset.sum_le_sum fun y _ ↦ hTy_le2 y).trans (by decide)
  have hgrosser : 18 + (T.card : ℝ) ≤ ∑ Q ∈ T, f Q := by
    have hT_sum_eq : ∑ Q ∈ T, f Q = ∑ y : ZMod 5, ∑ x ∈ Ty y, f (vec2 x y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := (Finset.univ : Finset (ZMod 5)))
        (g := fun Q : Fin 2 → ZMod 5 ↦ Q 1) (fun _ _ ↦ mem_univ _) f]
      exact Finset.sum_congr rfl fun y _ ↦
        by rw [hfiber y, Finset.sum_image (fun x₁ _ x₂ _ h ↦ by simpa using congr_fun h 0)]
    have hsum_rows : ∑ y : ZMod 5, ∑ x : ZMod 5, f (vec2 x y) = ∑ Q : Fin 2 → ZMod 5, f Q := by
      rw [sum_univ_fin_two_eq_rows]; simp only [sum_zmod5_eq]; rw [zmod5_3eqm2, zmod5_4eqm1]; ring
    have hineq : (∑ y : ZMod 5, ∑ x : ZMod 5, f (vec2 x y)) +
        ∑ y : ZMod 5, ((Ty y).card : ℝ) ≤ 10 + ∑ y : ZMod 5, ∑ x ∈ Ty y, f (vec2 x y) := by
      have h5 : (∑ _y : ZMod 5, (2 : ℝ)) = 10 := by norm_num
      rw [← Finset.sum_add_distrib, ← h5, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ ↦ row_claim_grosserfall hf h4 hcov halpha y
    have hcard_cast : ∑ y : ZMod 5, ((Ty y).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hT_card_sum.symm
    linarith [hf.sum_univ_ge]
  have hT5 : 5 ≤ T.card := by
    by_contra hlt; push Not at hlt
    have hle5 := Finset.sum_le_card_nsmul T f 5 fun Q _ ↦ hf.le_five Q
    have hcard_r : (T.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : T.card ≤ 4)
    rw [nsmul_eq_mul] at hle5; linarith
  have htop5_card : top5.card = 5 :=
    htop5_def ▸ (Finset.card_image_of_injective _ P.injective).trans fin25_top5_card
  have htop5_sub : top5 ⊆ T := by
    rw [htop5_def, hT_def]; intro Q hQ; rw [mem_image] at hQ; obtain ⟨k, hk, rfl⟩ := hQ
    rw [mem_filter]; refine ⟨mem_univ _, ?_⟩; by_contra hle; push Not at hle
    have hsub_T : (Finset.univ.filter fun Q : Fin 2 → ZMod 5 ↦ 1 < f Q) ⊆
        ({0, 1, 2, 3} : Finset (Fin 25)).image P := fun R hR ↦ by
      rw [mem_filter] at hR
      refine mem_image.mpr ⟨P.symm R, fin25_lt4 (P.symm R) k (fin25_le4 k hk) ?_, by simp⟩
      by_contra hk_le; push Not at hk_le
      have := hP k (P.symm R) hk_le; simp at this; linarith [hR.2]
    have := (card_le_card hsub_T).trans
      ((Finset.card_image_of_injective _ P.injective).trans fin25_top4_card).le
    rw [← hT_def] at this; omega
  have hP5_ge : ∀ Q ∈ T \ top5, f Q ≤ f (P 5) := fun Q hQ ↦ by
    rw [mem_sdiff, htop5_def] at hQ
    have hnot : P.symm Q ∉ ({0, 1, 2, 3, 4} : Finset (Fin 25)) :=
      fun hmem ↦ hQ.2 (mem_image.mpr ⟨P.symm Q, hmem, by simp⟩)
    simpa using hP 5 (P.symm Q) (fin25_ge5 (P.symm Q) hnot)
  have hsub := lem_P4P5_subset hf hcov halpha
  have hP5_le25 : f (P 5) ≤ 2.5 := by
    by_contra hgt; push Not at hgt
    have h6 : ({0, 1, 2, 3, 4, 5} : Finset (Fin 25)).image P ⊆
        Finset.univ.filter fun Q ↦ 2.5 < f Q := fun Q hQ ↦ by
      rw [mem_image] at hQ; obtain ⟨k, hk, rfl⟩ := hQ
      rw [mem_filter]; exact ⟨mem_univ _, lt_of_lt_of_le hgt (hP k 5 (fin25_le5 k hk))⟩
    have := (card_le_card h6).trans hsub.2.2
    rw [Finset.card_image_of_injective _ P.injective, fin25_top6_card] at this; omega
  have hsdiff_card : (T \ top5).card = T.card - 5 :=
    (Finset.card_sdiff_of_subset htop5_sub).trans (by rw [htop5_card])
  have hT_split : ∑ Q ∈ T, f Q = (∑ Q ∈ top5, f Q) + ∑ Q ∈ T \ top5, f Q := by
    rw [← Finset.sum_sdiff htop5_sub, add_comm]
  have hT8 : 8 ≤ T.card := by
    have h20 := hsub.2.1 top5 htop5_card.le
    have hrem := Finset.sum_le_card_nsmul (T \ top5) f (f (P 5)) hP5_ge
    rw [nsmul_eq_mul, hsdiff_card] at hrem
    have hlt25 : f (P 5) < 2.5 := apply_lt_five_halves hf (P 5) hP5_le25
    by_contra hlt8; push Not at hlt8
    rcases (by omega : T.card = 5 ∨ T.card = 6 ∨ T.card = 7) with h | h | h <;>
      [ (have h1 : ((T.card - 5 : ℕ) : ℝ) = 0 := by rw [h]; norm_num
         have h2 : (T.card : ℝ) = 5 := by rw [h]; norm_num
         rw [h1, zero_mul] at hrem; linarith);
        (have h1 : ((T.card - 5 : ℕ) : ℝ) = 1 := by rw [h]; norm_num
         have h2 : (T.card : ℝ) = 6 := by rw [h]; norm_num
         rw [h1, one_mul] at hrem; linarith);
        (have h1 : ((T.card - 5 : ℕ) : ℝ) = 2 := by rw [h]; norm_num
         have h2 : (T.card : ℝ) = 7 := by rw [h]; norm_num
         rw [h1] at hrem; linarith) ]
  have hT_gt25 : 25 < ∑ Q ∈ T, f Q := by
    have h8r : (8 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT8
    linarith
  have hP5_le2 : f (P 5) ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h6 : ({0, 1, 2, 3, 4, 5} : Finset (Fin 25)).image P ⊆
        Finset.univ.filter fun Q ↦ 2 < f Q := fun Q hQ ↦ by
      rw [mem_image] at hQ; obtain ⟨k, hk, rfl⟩ := hQ
      rw [mem_filter]; exact ⟨mem_univ _, lt_of_lt_of_le hgt (hP k 5 (fin25_le5 k hk))⟩
    have hle6 := card_le_card h6
    rw [Finset.card_image_of_injective _ P.injective, fin25_top6_card] at hle6
    exact hcov (lem_albern hf hle6 (hT_def ▸ hT_gt25))
  have htop5_eq : ∑ Q ∈ top5, f Q = f (P 0) + f (P 1) + f (P 2) + f (P 3) + f (P 4) := by
    have hnd : ({0, 1, 2, 3, 4} : Finset (Fin 25)).image P =
        insert (P 0) (insert (P 1) (insert (P 2) (insert (P 3) {P 4}))) := by ext Q; simp
    rw [htop5_def, hnd]; have hinj := P.injective
    rw [sum_insert (by simp [hinj.eq_iff]), sum_insert (by simp [hinj.eq_iff]),
      sum_insert (by simp [hinj.eq_iff]), sum_insert (by simp [hinj.eq_iff]), sum_singleton]; ring
  have h34 := (lem_P4P5 hP hf hcov halpha).1
  have htop5_bound : ∑ Q ∈ top5, f Q ≤ 15 + f (P 2) := by
    rw [htop5_eq]; linarith [hf.le_five (P 0), hf.le_five (P 1)]
  have hrem_bound : ∑ Q ∈ T \ top5, f Q ≤ ((T.card - 5 : ℕ) : ℝ) * 2 :=
    (Finset.sum_le_card_nsmul (T \ top5) f (f (P 5)) hP5_ge).trans
      (by
        rw [nsmul_eq_mul, hsdiff_card]
        exact mul_le_mul_of_nonneg_left hP5_le2 (Nat.cast_nonneg _))
  have hcast5 : ((T.card - 5 : ℕ) : ℝ) = (T.card : ℝ) - 5 := by rw [Nat.cast_sub hT5]; norm_num
  have hP2_ge : 13 - (T.card : ℝ) ≤ f (P 2) := by rw [hcast5] at hrem_bound; linarith
  refine ⟨hT8, hT10, htop5_sub, hP2_ge, fun h8 ↦ ?_⟩
  have h1 : ((T.card - 5 : ℕ) : ℝ) * 2 = 6 := by rw [h8]; norm_num
  linarith [hf.le_five (P 2)]

private lemma lem_fish4_normalized {f : (Fin 2 → ZMod 5) → ℝ} {P : Fin 25 ≃ (Fin 2 → ZMod 5)}
    (hP : ∀ i j : Fin 25, i ≤ j → f (P j) ≤ f (P i)) (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ)
    (hP0 : P 0 = vec2 1 0) (h4 : 4 < f (vec2 1 0)) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨T, hT_def⟩ : ∃ T : Finset (Fin 2 → ZMod 5),
      T = Finset.univ.filter fun Q ↦ 1 < f Q := ⟨_, rfl⟩
  obtain ⟨top5, htop5_def⟩ : ∃ top5 : Finset (Fin 2 → ZMod 5),
      top5 = ({0, 1, 2, 3, 4} : Finset (Fin 25)).image P := ⟨_, rfl⟩
  obtain ⟨hT8, hT10, htop5_sub, hP2_ge, hT_lt28⟩ :=
    lem_fish4_card_bounds hP hf hcov halpha h4 hT_def htop5_def
  have hP12_not0 : (P 1) 1 ≠ 0 ∨ (P 2) 1 ≠ 0 := by
    by_contra h00; push Not at h00
    have hPT : ∀ k : Fin 25, k ≤ 2 → P k ∈ T :=
      fun k hk ↦ htop5_sub (htop5_def ▸ mem_image.mpr ⟨k, fin25_le_mem4 k hk, rfl⟩)
    have hP0_T := hPT 0 (by decide); have hP1_T := hPT 1 (by decide)
    have hP2_T := hPT 2 (by decide); rw [hT_def, mem_filter] at hP0_T hP1_T hP2_T
    have h01 : (P 0) 0 ≠ (P 1) 0 := fun h ↦
      absurd (P.injective (by ext i; fin_cases i <;> [exact h; simp [hP0, h00.1]])) (by decide)
    have h02 : (P 0) 0 ≠ (P 2) 0 := fun h ↦
      absurd (P.injective (by ext i; fin_cases i <;> [exact h; simp [hP0, h00.2]])) (by decide)
    have h12 : (P 1) 0 ≠ (P 2) 0 := fun h ↦
      absurd (P.injective (by ext i; fin_cases i <;> [exact h; exact h00.1.trans h00.2.symm]))
        (by decide)
    have hsub0 : {(P 0) 0, (P 1) 0, (P 2) 0} ⊆
        Finset.univ.filter (fun x : ZMod 5 ↦ 1 < f (vec2 x 0)) := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · rw [show vec2 ((P 0) 0) 0 = P 0 by ext i; fin_cases i <;> [rfl; simp [hP0]]]
        exact hP0_T.2
      · rw [show vec2 ((P 1) 0) 0 = P 1 by ext i; fin_cases i <;> [rfl; exact h00.1.symm]]
        exact hP1_T.2
      · rw [show vec2 ((P 2) 0) 0 = P 2 by ext i; fin_cases i <;> [rfl; exact h00.2.symm]]
        exact hP2_T.2
    have hc3 : ({(P 0) 0, (P 1) 0, (P 2) 0} : Finset (ZMod 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    obtain ⟨x, hx, hx1⟩ := zmod5_adj3 _ (hc3 ▸ card_le_card hsub0); rw [mem_filter] at hx hx1
    have hadj := adj_sum_le_one_of_gt_four hf h4 (x := x) (y := 0)
      (by linarith [hx.2]) (by linarith [hx1.2])
    linarith [hx.2, hx1.2]
  obtain ⟨Qstar, hQ1, hQ_ge⟩ :
      ∃ Qstar : Fin 2 → ZMod 5, Qstar 1 ≠ 0 ∧ 13 - (T.card : ℝ) ≤ f Qstar :=
    hP12_not0.elim (fun h1 ↦ ⟨P 1, h1, le_trans hP2_ge (hP 1 2 (by decide))⟩)
      (fun h2 ↦ ⟨P 2, h2, hP2_ge⟩)
  let e₂ := mat2Equiv 1 (-(Qstar 0) * (Qstar 1)⁻¹) 0 (Qstar 1)⁻¹ (by simp [hQ1])
  let f' := f ∘ e₂.symm
  have hs10 : e₂.symm (vec2 1 0) = vec2 1 0 := by
    apply e₂.injective; rw [e₂.apply_symm_apply]; ext i; fin_cases i <;> simp [e₂, mat2Equiv]
  have hs01 : e₂.symm (vec2 0 1) = Qstar := by
    apply e₂.injective; rw [e₂.apply_symm_apply]
    ext i; fin_cases i <;> simp [e₂, mat2Equiv, mul_assoc, inv_mul_cancel₀ hQ1]
  obtain ⟨T', hT'_def⟩ : ∃ T' : Finset (Fin 2 → ZMod 5),
      T' = Finset.univ.filter fun Q ↦ 1 < f' Q := ⟨_, rfl⟩
  have hT'_img : T' = T.image e₂ := by
    ext Q; simp only [hT'_def, hT_def, mem_filter, mem_univ, true_and, mem_image, f',
      Function.comp_apply]
    exact ⟨fun h ↦ ⟨e₂.symm Q, h, e₂.apply_symm_apply Q⟩,
      fun ⟨R, hR, hQ⟩ ↦ hQ ▸ by simpa using hR⟩
  have hT'_card : T'.card = T.card := by
    rw [hT'_img, Finset.card_image_of_injective _ e₂.injective]
  have hP0_ge : 13 - (T.card : ℝ) ≤ f (vec2 1 0) :=
    hP0 ▸ le_trans hP2_ge (hP 0 2 (by decide))
  refine lem_fish4_axes (hf.comp_linearEquiv e₂.symm) (not_covered_comp hcov e₂)
    (by simpa [f', hs10] using h4) hT'_def (hT'_card ▸ hT8) (hT'_card ▸ hT10)
    (by rw [hT'_card]; simpa [f', hs10] using hP0_ge)
    (by rw [hT'_card]; simpa [f', hs01] using hQ_ge) (fun h8 ↦ ?_)
  have hsum_eq : ∑ Q ∈ T', f' Q = ∑ Q ∈ T, f Q := by
    rw [hT'_img, Finset.sum_image (fun x _ y _ h ↦ e₂.injective h)]
    exact Finset.sum_congr rfl fun Q _ ↦ by simp [f']
  rw [hsum_eq]; exact hT_lt28 (by omega)

/-- If $f$ is a fishy function with $\|f\|_\infty > 4$ whose support cannot be covered by three
parallel lines, then $f$ is linearly equivalent to $f_\alpha$. -/
theorem lem_fish4 {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hmax4 : ∃ P : Fin 2 → ZMod 5, 4 < f P)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f)) :
    ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ := by
  by_contra halpha; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P₀, hP₀⟩ := exists_nonincreasing_enum f; obtain ⟨Q₀, hQ₀⟩ := hmax4
  have hle_P0 := hP₀ 0 (P₀.symm Q₀) (Fin.zero_le _); simp only [Equiv.apply_symm_apply] at hle_P0
  have h4_P0 : 4 < f (P₀ 0) := lt_of_lt_of_le hQ₀ hle_P0
  have h0 : f 0 = 0 := zero_eq_zero_of_exists_gt_five_halves hf (P := P₀ 0) (by linarith)
  have hne0 : P₀ 0 ≠ 0 := fun h ↦ by rw [h, h0] at h4_P0; linarith
  have hex_coord : (P₀ 0) 0 ≠ 0 ∨ (P₀ 0) 1 ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  obtain ⟨e₁, he₁⟩ :
      ∃ e₁ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), e₁ (P₀ 0) = vec2 1 0 := by
    rcases hex_coord with ha | hb
    · refine ⟨mat2Equiv ((P₀ 0) 0)⁻¹ 0 (-(P₀ 0) 1 * ((P₀ 0) 0)⁻¹) 1 (by simp [ha]), ?_⟩
      ext i; fin_cases i <;> simp [mat2Equiv, mul_assoc, inv_mul_cancel₀ ha]
    · refine ⟨mat2Equiv 0 ((P₀ 0) 1)⁻¹ 1 (-(P₀ 0) 0 * ((P₀ 0) 1)⁻¹) (by simp [hb]), ?_⟩
      ext i; fin_cases i <;> simp [mat2Equiv, mul_assoc, inv_mul_cancel₀ hb]
  let f₁ := f ∘ e₁.symm; let P₁ := P₀.trans e₁.toEquiv
  have hP₁0 : P₁ 0 = vec2 1 0 := by simp [P₁, Equiv.trans_apply, he₁]
  have h4₁ : 4 < f₁ (vec2 1 0) := by
    have : e₁.symm (vec2 1 0) = P₀ 0 := by apply e₁.injective; rw [e₁.apply_symm_apply, he₁]
    simpa [f₁, this] using h4_P0
  exact lem_fish4_normalized (fun i j hij ↦ by simpa [f₁, P₁] using hP₀ i j hij)
    (hf.comp_linearEquiv e₁.symm) (not_covered_comp hcov e₁)
    (not_iso_fAlpha_comp halpha e₁) hP₁0 h4₁

end MaxGtFourClassification

end Papers.arxiv_2604_02894
