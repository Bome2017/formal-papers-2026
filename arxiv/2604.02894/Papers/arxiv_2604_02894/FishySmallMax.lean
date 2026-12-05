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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import Papers.arxiv_2604_02894.FishyFunctions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Adjacent-Pair Lower Bound for Fishy Functions Bounded Above by Three

This module formalizes the adjacent-pair lower bound for fishy functions $f \colon \mathbb{F}_5^2
\to \mathbb{R}$ satisfying $\|f\|_\infty \le 3$ under standard Lean axioms, following Christian
Reiher and Sofia Zotova, *"Large sum-free sets in finite vector spaces II"* (`arXiv:2604.02894`):

1. **Counterexample when covered by parallel lines**: `lem314Counterexample` takes value $3$ on
   $\{-1, 1\} \times \mathbb{F}_5$ and $0$ elsewhere, showing that the adjacent-pair conclusion
   fails without the non-covering hypothesis (`exists_fishy_counterexample_lem_314`).
2. **Two-point row bound**: `fishy_row_sum_lt_of_card_two` shows that if $\|f\|_\infty \le 3$,
   every row sums to at most $6$, $f(\pm 1, 0) > 2.5$, and $\mathrm{supp}(f)$ is not covered by
   three parallel lines, then any nonzero row meeting $\mathrm{supp}(f)$ in exactly $2$ points has
   row sum strictly less than $5.5$.
3. **Sharp repaired adjacent-pair bound**: `lem_314` and its disjunctive corollary
   `lem_314_or_covered`.

## Source correspondence

- `VL-configurations.tex` (Section `\label{sec:fish}`):
  - Lemma 3.14, Table 3, and
    Figure 3.5:
    `lem314Counterexample`, `exists_fishy_counterexample_lem_314`,
    `card_gt_five_halves_le_four_of_le_three`, `fishy_row_sum_lt_of_card_two`, `lem_314`,
    `lem_314_or_covered`.

## Formalization notes

In `arXiv:2604.02894v1` (`VL-configurations.tex`, lines 1753–1800), the proof at
line 1793 invokes `\label{lem:P4P5}` (`lem_P4P5_subset`) to deduce that at most $4$ points satisfy
$f(Q) > 2.5$, which requires that $\mathrm{supp}(f)$ is not covered by three parallel lines. The
function `lem314Counterexample` with $P = (1, 0)$ satisfies all literal hypotheses of
`\label{lem:314}` while having no $Q$ with both $Q$ and $P + Q$ in $\mathrm{supp}(f)$
(`README.md`, `## Formalization Notes`). Adding
`¬ CoveredByThreeParallelLines (Function.support f)` repairs the lemma sharply (`lem_314`).
-/

public section

namespace Papers.arxiv_2604_02894

open Finset
open scoped Pointwise

/-! ### 1. Finite Helpers on $\mathbb{F}_5$ and $\mathbb{F}_5^2$ -/

section FiniteHelpers

private lemma univ_zmod5_eq :
    (Finset.univ : Finset (ZMod 5)) =
      insert (-2) (insert (-1) (insert 0 (insert 1 {2}))) := by decide

private lemma sum_zmod5_eq (g : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, g x = g (-2) + g (-1) + g 0 + g 1 + g 2 := by
  rw [univ_zmod5_eq, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

private lemma sum_univ_eq_sum_rows (f : (Fin 2 → ZMod 5) → ℝ) :
    ∑ Q : Fin 2 → ZMod 5, f Q = ∑ j : ZMod 5, ∑ x : ZMod 5, f (vec2 x j) := by
  let e : (ZMod 5 × ZMod 5) ≃ (Fin 2 → ZMod 5) :=
    { toFun := fun p ↦ vec2 p.2 p.1
      invFun := fun Q ↦ (Q 1, Q 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun Q ↦ by ext i; fin_cases i <;> simp }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

private lemma zmod5_pm1_sum_diff :
    ∀ a b : ZMod 5, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (a + b ≠ 1 ∧ a + b ≠ -1) ∧ (a - b ≠ 1 ∧ a - b ≠ -1) := by decide

private lemma zmod5_nonadj_pair :
    ∀ x₁ x₂ : ZMod 5, x₁ ≠ x₂ → x₂ ≠ x₁ + 1 → x₁ ≠ x₂ + 1 →
      ∃ b : ZMod 5, ({x₁, x₂} : Finset (ZMod 5)) = {b - 1, b + 1} := by decide

private lemma zmod5_card_three_adj :
    ∀ S : Finset (ZMod 5), S.card = 3 → ∃ x : ZMod 5, x ∈ S ∧ x + 1 ∈ S := by decide

private lemma zmod5_card_four_eq :
    ∀ S : Finset (ZMod 5), S.card = 4 →
      ∃ u : ZMod 5, S = {u + 1, u + 2, u + 3, u + 4} := by decide

private lemma zmod5_add_one_ne_self : ∀ x : ZMod 5, x + 1 ≠ x := by decide
private lemma zmod5_sub_one_ne_add_one : ∀ b : ZMod 5, b - 1 ≠ b + 1 := by decide
private lemma zmod5_four_distinct :
    ∀ u : ZMod 5, u + 1 ≠ u + 2 ∧ u + 1 ≠ u + 3 ∧ u + 1 ≠ u + 4 ∧
      u + 2 ≠ u + 3 ∧ u + 2 ≠ u + 4 ∧ u + 3 ≠ u + 4 := by decide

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
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc (a * d - b * c)⁻¹ * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 0) := by ring
        _ = v 0 := inv_mul_cancel_left₀ hdet (v 0)
    · calc (a * d - b * c)⁻¹ * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * v 1) := by ring
        _ = v 1 := inv_mul_cancel_left₀ hdet (v 1)
  right_inv w := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ext i
    fin_cases i <;> simp only [vec2_zero, vec2_one]
    · calc a * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            b * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 0) := by ring
        _ = w 0 := inv_mul_cancel_left₀ hdet (w 0)
    · calc c * ((a * d - b * c)⁻¹ * (d * w 0 - b * w 1)) +
            d * ((a * d - b * c)⁻¹ * (-c * w 0 + a * w 1))
          = (a * d - b * c)⁻¹ * ((a * d - b * c) * w 1) := by ring
        _ = w 1 := inv_mul_cancel_left₀ hdet (w 1)

private lemma not_covered_comp_equiv {f : (Fin 2 → ZMod 5) → ℝ}
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5)) :
    ¬ CoveredByThreeParallelLines (Function.support (f ∘ e)) := by
  intro h
  apply hcov
  have himg : e '' Function.support (f ∘ e) = Function.support f := by
    ext P
    simp only [Set.mem_image, Function.mem_support, Function.comp_apply]
    exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ,
      fun hP ↦ ⟨e.symm P, by simpa using hP, e.apply_symm_apply P⟩⟩
  exact himg ▸ h.linearEquiv e

end FiniteHelpers

/-! ### 2. Counterexample When Covered by Parallel Lines -/

section Counterexample

private def ceWeight (Q : Fin 2 → ZMod 5) : ℕ :=
  if Q 0 = 1 ∨ Q 0 = -1 then 3 else 0

private lemma sum_ceWeight : ∑ Q : Fin 2 → ZMod 5, ceWeight Q = 30 := by decide

/-- Fishy function taking value $3$ on the two vertical lines $\{-1, 1\} \times \mathbb{F}_5$ and
$0$ elsewhere, witnessing that the non-covering hypothesis in the adjacent-pair bound is
necessary. -/
def lem314Counterexample (Q : Fin 2 → ZMod 5) : ℝ :=
  if Q 0 = 1 ∨ Q 0 = -1 then 3 else 0

/-- Pointwise evaluation of `lem314Counterexample`. -/
@[simp]
theorem lem314Counterexample_apply (Q : Fin 2 → ZMod 5) :
    lem314Counterexample Q = if Q 0 = 1 ∨ Q 0 = -1 then 3 else 0 := by rfl

private lemma lem314Counterexample_eq_nat (Q : Fin 2 → ZMod 5) :
    lem314Counterexample Q = (ceWeight Q : ℝ) := by
  simp only [lem314Counterexample_apply, ceWeight]
  split_ifs <;> norm_num

/-- `lem314Counterexample` is a fishy function on $\mathbb{F}_5^2$. -/
theorem lem314Counterexample_isFishy : IsFishy lem314Counterexample := by
  rw [isFishy_iff]
  refine ⟨fun Q ↦ ?_, ?_, fun Q ↦ ?_, ?_, ?_⟩
  · rw [lem314Counterexample_eq_nat]; exact Nat.cast_nonneg _
  · have hcast : ∑ Q : Fin 2 → ZMod 5, lem314Counterexample Q =
        ((∑ Q : Fin 2 → ZMod 5, ceWeight Q : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun Q _ ↦ lem314Counterexample_eq_nat Q
    rw [hcast, sum_ceWeight]; norm_num
  · simp only [lem314Counterexample_apply]; split_ifs <;> norm_num
  · rintro ⟨X, k, ⟨m, rfl⟩, hX⟩
    let N : ℕ := ∑ Q ∈ X, ceWeight Q
    have hcast : ∑ Q ∈ X, lem314Counterexample Q = (N : ℝ) := by
      dsimp only [N]; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun Q _ ↦ lem314Counterexample_eq_nat Q
    rw [hcast] at hX
    have hr : (2 * (N : ℝ)) = 2 * (m : ℝ) + 1 := by push_cast at hX; linarith
    have hint : (2 * (N : ℤ)) = 2 * m + 1 := by exact_mod_cast hr
    omega
  · intro A B ε hε hA hB hAB
    have hA0 : A 0 = 1 ∨ A 0 = -1 := by
      by_contra h; rw [lem314Counterexample_apply] at hA; simp [h] at hA
    have hB0 : B 0 = 1 ∨ B 0 = -1 := by
      by_contra h; rw [lem314Counterexample_apply] at hB; simp [h] at hB
    have hAB0 : (A + ε • B) 0 = 1 ∨ (A + ε • B) 0 = -1 := by
      by_contra h; rw [lem314Counterexample_apply] at hAB
      simp only [h, ↓reduceIte, lt_self_iff_false] at hAB
    rcases hε with rfl | rfl
    · simp only [one_smul, Pi.add_apply] at hAB0
      have hno := (zmod5_pm1_sum_diff (A 0) (B 0) hA0 hB0).1
      tauto
    · rw [neg_one_smul, ← sub_eq_add_neg] at hAB0
      simp only [Pi.sub_apply] at hAB0
      have hno := (zmod5_pm1_sum_diff (A 0) (B 0) hA0 hB0).2
      tauto

/-- Genuine counterexample showing that if `Function.support f` is covered by three parallel lines,
a fishy function $f$ with $\|f\|_\infty \le 3$, $f(P) > 2.8$, and $f(-P) > 2.5$ need not admit any
$Q \in \mathrm{supp}(f)$ with $P + Q \in \mathrm{supp}(f)$ and $f(Q) + f(P + Q) > 2.2$. -/
theorem exists_fishy_counterexample_lem_314 :
    ∃ (f : (Fin 2 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5),
      IsFishy f ∧ (∀ Q, f Q ≤ 3) ∧
      CoveredByThreeParallelLines (Function.support f) ∧
      2.8 < f P ∧ 2.5 < f (-P) ∧
      ¬ ∃ Q : Fin 2 → ZMod 5,
        Q ∈ Function.support f ∧ P + Q ∈ Function.support f ∧ 2.2 < f Q + f (P + Q) := by
  refine ⟨lem314Counterexample, vec2 1 0, lem314Counterexample_isFishy, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q; simp only [lem314Counterexample_apply]; split_ifs <;> norm_num
  · rw [coveredByThreeParallelLines_iff_exists_linearMap]
    refine ⟨LinearMap.proj 0, fun c ↦ ⟨vec2 c 0, by simp⟩, 1, -1, 0, fun Q hQ ↦ ?_⟩
    rw [Function.mem_support, lem314Counterexample_apply] at hQ
    by_cases h : Q 0 = 1 ∨ Q 0 = -1
    · rcases h with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hQ
  · simp only [lem314Counterexample_apply, vec2_zero]; norm_num
  · have hm : (-vec2 1 0) 0 = (-1 : ZMod 5) := by simp
    simp only [lem314Counterexample_apply, hm, or_true, ↓reduceIte]; norm_num
  · rintro ⟨Q, hQ, hPQ, -⟩
    rw [Function.mem_support, lem314Counterexample_apply] at hQ hPQ
    have hQ0 : Q 0 = 1 ∨ Q 0 = -1 := by
      by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hQ
    have hPQ0 : (vec2 1 0 + Q) 0 = 1 ∨ (vec2 1 0 + Q) 0 = -1 := by
      by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hPQ
    simp only [Pi.add_apply, vec2_zero] at hPQ0
    have hno := (zmod5_pm1_sum_diff 1 (Q 0) (Or.inl rfl) hQ0).1
    tauto

end Counterexample

/-! ### 3. Two-Point Row Bound and Repaired Adjacent-Pair Lemma -/

section RepairedLemma

private lemma nat_add_one_le_ceil {x : ℝ} (n : ℕ) (hx : (n : ℝ) < x) :
    ((n + 1 : ℕ) : ℝ) ≤ (Int.ceil x : ℝ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) ≤ Int.ceil x := by
    rw [Int.le_ceil_iff]; push_cast; linarith
  exact_mod_cast h1

private lemma row_sum_ne_five_halves_mul {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (j : ZMod 5) (k : ℤ) (hk : Odd k) :
    ∑ x : ZMod 5, f (vec2 x j) ≠ (k : ℝ) / 2 := by
  intro heq
  let X : Finset (Fin 2 → ZMod 5) := Finset.univ.image (fun x : ZMod 5 ↦ vec2 x j)
  have hinj : Function.Injective (fun x : ZMod 5 ↦ vec2 x j) := fun x₁ x₂ h ↦ by
    simpa using congr_fun h 0
  have hX : ∑ Q ∈ X, f Q = ∑ x : ZMod 5, f (vec2 x j) :=
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)
  exact hf.not_sum_eq_half_odd ⟨X, k, hk, hX.trans heq⟩

private lemma apply_lt_five_halves {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (Q : Fin 2 → ZMod 5) (hle : f Q ≤ 2.5) : f Q < 2.5 := by
  refine lt_of_le_of_ne hle fun heq ↦ hf.not_sum_eq_half_odd ⟨{Q}, 5, ⟨2, rfl⟩, ?_⟩
  rw [Finset.sum_singleton]; linarith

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

private lemma fAlpha_10 : fAlpha ![1, 0] = 5 := by
  change (if (![1, 0] : Fin 2 → ZMod 5) = ![1, 0] ∨ ![1, 0] = ![-1, 0] ∨
      ![1, 0] = ![0, 1] ∨ ![1, 0] = ![0, -1] then (5 : ℝ) else _) = 5
  split_ifs with hc <;> first | rfl | exact absurd (Or.inl rfl) hc

/-- For any fishy function bounded above by $3$ whose support is not covered by three parallel
lines, at most $4$ points satisfy $2.5 < f(Q)$. -/
theorem card_gt_five_halves_le_four_of_le_three {f : (Fin 2 → ZMod 5) → ℝ}
    (hf : IsFishy f) (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (hle3 : ∀ Q : Fin 2 → ZMod 5, f Q ≤ 3) :
    (Finset.univ.filter fun Q ↦ 2.5 < f Q).card ≤ 4 := by
  have halpha : ¬ ∃ φ : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), f = fAlpha ∘ φ := by
    rintro ⟨φ, hφ⟩
    have hle := hle3 (φ.symm ![1, 0])
    have heval : f (φ.symm ![1, 0]) = fAlpha ![1, 0] := by
      simpa only [Function.comp_apply, φ.apply_symm_apply] using congr_fun hφ (φ.symm ![1, 0])
    linarith [fAlpha_10]
  exact (lem_P4P5_subset hf hcov halpha).2.2

/-- If $f$ is a fishy function with $\|f\|_\infty \le 3$, non-covered support, every row sum at
most $6$, and $f(\pm 1, 0) > 2.5$, then any nonzero row $j \ne 0$ meeting $\mathrm{supp}(f)$ in
exactly $2$ points satisfies $\sum_{x \in \mathbb{F}_5} f(x, j) < 5.5$. -/
theorem fishy_row_sum_lt_of_card_two {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (hle3 : ∀ Q : Fin 2 → ZMod 5, f Q ≤ 3)
    (hrow6 : ∀ k : ZMod 5, ∑ x : ZMod 5, f (vec2 x k) ≤ 6)
    (h10 : 2.5 < f (vec2 1 0)) (hm10 : 2.5 < f (vec2 (-1) 0))
    {j : ZMod 5} (hj : j ≠ 0)
    (hcard : (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f (vec2 x j)).card = 2) :
    ∑ x : ZMod 5, f (vec2 x j) < 5.5 := by
  by_contra hge
  push Not at hge
  have hgt : 5.5 < ∑ x : ZMod 5, f (vec2 x j) :=
    lt_of_le_of_ne hge (Ne.symm <| by
      have hne := row_sum_ne_five_halves_mul hf j 11 ⟨5, by omega⟩
      norm_num at hne ⊢; exact hne)
  let S := Finset.univ.filter fun x : ZMod 5 ↦ 0 < f (vec2 x j)
  have hsum_S : ∑ x : ZMod 5, f (vec2 x j) = ∑ x ∈ S, f (vec2 x j) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
    simp only [S, mem_filter, mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hf.nonneg _)
  have hS_card : S.card = 2 := hcard
  obtain ⟨x₁, x₂, hx12, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hsum_pair : ∑ x : ZMod 5, f (vec2 x j) = f (vec2 x₁ j) + f (vec2 x₂ j) := by
    rw [hsum_S, hS_eq, Finset.sum_pair hx12]
  have hx1_pos : 0 < f (vec2 x₁ j) := by
    have hm : x₁ ∈ S := by rw [hS_eq]; simp
    exact (Finset.mem_filter.mp hm).2
  have hx2_pos : 0 < f (vec2 x₂ j) := by
    have hm : x₂ ∈ S := by rw [hS_eq]; simp
    exact (Finset.mem_filter.mp hm).2
  have hadj_le3 : ∀ x : ZMod 5, 0 < f (vec2 x j) → 0 < f (vec2 (x + 1) j) →
      f (vec2 x j) + f (vec2 (x + 1) j) ≤ 3 := fun x h1 h2 ↦ by
    have hdiff : vec2 (x + 1) j - vec2 x j = vec2 1 0 := by ext i; fin_cases i <;> simp
    have hc := hf.sub_ceil_le h2 h1 (hdiff ▸ by linarith : 0 < f (vec2 (x + 1) j - vec2 x j))
    rw [hdiff] at hc
    have h3 : (3 : ℝ) ≤ (Int.ceil (f (vec2 1 0)) : ℝ) := by
      have h := nat_add_one_le_ceil (x := f (vec2 1 0)) 2 (by norm_num; linarith)
      norm_num at h; exact h
    linarith
  have hnot_adj1 : x₂ ≠ x₁ + 1 := fun h ↦ by
    subst h; linarith [hadj_le3 x₁ hx1_pos hx2_pos, hsum_pair]
  have hnot_adj2 : x₁ ≠ x₂ + 1 := fun h ↦ by
    subst h; linarith [hadj_le3 x₂ hx2_pos hx1_pos, hsum_pair]
  obtain ⟨b, hb⟩ := zmod5_nonadj_pair x₁ x₂ hx12 hnot_adj1 hnot_adj2
  let e := mat2Equiv 1 b 0 j (by simp [hj])
  let f' : (Fin 2 → ZMod 5) → ℝ := f ∘ e
  have hf' : IsFishy f' := hf.comp_linearEquiv e
  have hcov' : ¬ CoveredByThreeParallelLines (Function.support f') := not_covered_comp_equiv hcov e
  have hle3' : ∀ Q, f' Q ≤ 3 := fun Q ↦ hle3 (e Q)
  have he_apply : ∀ x y : ZMod 5, e (vec2 x y) = vec2 (x + b * y) (j * y) := fun x y ↦ by
    ext i; fin_cases i <;> simp [e, mat2Equiv]
  have hrow6' : ∀ k : ZMod 5, ∑ x : ZMod 5, f' (vec2 x k) ≤ 6 := fun k ↦ by
    have hbij : ∑ x : ZMod 5, f (vec2 (x + b * k) (j * k)) =
        ∑ x' : ZMod 5, f (vec2 x' (j * k)) :=
      Fintype.sum_equiv (Equiv.addRight (b * k)) _ _ (fun _ ↦ rfl)
    have heq : ∑ x : ZMod 5, f' (vec2 x k) = ∑ x : ZMod 5, f (vec2 (x + b * k) (j * k)) :=
      Finset.sum_congr rfl fun x _ ↦ by simp only [f', Function.comp_apply, he_apply]
    rw [heq, hbij]; exact hrow6 (j * k)
  have hf'_10 : 2.5 < f' (vec2 1 0) := by
    simpa [f', Function.comp_apply, he_apply] using h10
  have hf'_m10 : 2.5 < f' (vec2 (-1) 0) := by
    simpa [f', Function.comp_apply, he_apply] using hm10
  have hpair_b : f' (vec2 (-1) 1) + f' (vec2 1 1) = ∑ x : ZMod 5, f (vec2 x j) := by
    have h1 : f' (vec2 (-1) 1) + f' (vec2 1 1) =
        f (vec2 (b - 1) j) + f (vec2 (b + 1) j) := by
      simp only [f', Function.comp_apply, he_apply, mul_one]
      rw [show (-1 : ZMod 5) + b = b - 1 by ring, show (1 : ZMod 5) + b = b + 1 by ring]
    rw [h1, hsum_S, hS_eq, hb, Finset.sum_pair (zmod5_sub_one_ne_add_one b)]
  have hf'_m11 : 2.5 < f' (vec2 (-1) 1) := by linarith [hle3' (vec2 1 1)]
  have hf'_11 : 2.5 < f' (vec2 1 1) := by linarith [hle3' (vec2 (-1) 1)]
  let C : Finset (Fin 2 → ZMod 5) := {vec2 (-1) 0, vec2 1 0, vec2 (-1) 1, vec2 1 1}
  have hC_card : C.card = 4 := by
    have hn1 : vec2 (-1) 0 ∉ ({vec2 1 0, vec2 (-1) 1, vec2 1 1} : Finset _) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ (by decide : (-1 : ZMod 5) ≠ 1) (by simpa using congr_fun h 0),
        fun h ↦ (by decide : (0 : ZMod 5) ≠ 1) (by simpa using congr_fun h 1),
        fun h ↦ (by decide : (0 : ZMod 5) ≠ 1) (by simpa using congr_fun h 1)⟩
    have hn2 : vec2 1 0 ∉ ({vec2 (-1) 1, vec2 1 1} : Finset _) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ (by decide : (0 : ZMod 5) ≠ 1) (by simpa using congr_fun h 1),
        fun h ↦ (by decide : (0 : ZMod 5) ≠ 1) (by simpa using congr_fun h 1)⟩
    have hn3 : vec2 (-1) 1 ≠ vec2 1 1 := fun h ↦
      (by decide : (-1 : ZMod 5) ≠ 1) (by simpa using congr_fun h 0)
    dsimp only [C]
    rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2, Finset.card_pair hn3]
  let F := Finset.univ.filter fun Q : Fin 2 → ZMod 5 ↦ 2.5 < f' Q
  have hCF_sub : C ⊆ F := fun Q hQ ↦ by
    simp only [C, mem_insert, mem_singleton] at hQ
    simp only [F, mem_filter, mem_univ, true_and]
    rcases hQ with rfl | rfl | rfl | rfl <;> assumption
  have hCF_eq : C = F := Finset.eq_of_subset_of_card_le hCF_sub
    ((card_gt_five_halves_le_four_of_le_three hf' hcov' hle3').trans_eq hC_card.symm)
  have hlt_of_not_C : ∀ Q ∉ C, f' Q < 2.5 := fun Q hQ ↦ by
    have hle : f' Q ≤ 2.5 := by
      by_contra h; push Not at h
      exact hQ (hCF_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ Q, h⟩)
    exact apply_lt_five_halves hf' Q hle
  have hnotC : ∀ x y : ZMod 5, y ≠ 0 → y ≠ 1 → vec2 x y ∉ C := fun x y hy0 hy1 hmem ↦ by
    simp only [C, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hy0 (by simpa using congr_fun h 1)
    · exact hy0 (by simpa using congr_fun h 1)
    · exact hy1 (by simpa using congr_fun h 1)
    · exact hy1 (by simpa using congr_fun h 1)
  have hz_m22 : f' (vec2 (-2) 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 (-1) 1))
      (by linarith : 0 < f' (vec2 (-1) 1)) (by linarith)
    rwa [show vec2 (-1) 1 + vec2 (-1) 1 = vec2 (-2) 2 by ext i; fin_cases i <;> decide] at h
  have hz_02 : f' (vec2 0 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 (-1) 1))
      (by linarith : 0 < f' (vec2 1 1)) (by linarith)
    rwa [show vec2 (-1) 1 + vec2 1 1 = vec2 0 2 by ext i; fin_cases i <;> decide] at h
  have hz_22 : f' (vec2 2 2) = 0 := by
    have h := add_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 1 1))
      (by linarith : 0 < f' (vec2 1 1)) (by linarith)
    rwa [show vec2 1 1 + vec2 1 1 = vec2 2 2 by ext i; fin_cases i <;> decide] at h
  have hz_m2m1 : f' (vec2 (-2) (-1)) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 (-1) 0))
      (by linarith : 0 < f' (vec2 1 1)) (by linarith)
    rwa [show vec2 (-1) 0 - vec2 1 1 = vec2 (-2) (-1) by ext i; fin_cases i <;> decide] at h
  have hz_0m1 : f' (vec2 0 (-1)) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 1 0))
      (by linarith : 0 < f' (vec2 1 1)) (by linarith)
    rwa [show vec2 1 0 - vec2 1 1 = vec2 0 (-1) by ext i; fin_cases i <;> decide] at h
  have hz_2m1 : f' (vec2 2 (-1)) = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf' (by linarith : 0 < f' (vec2 1 0))
      (by linarith : 0 < f' (vec2 (-1) 1)) (by linarith)
    rwa [show vec2 1 0 - vec2 (-1) 1 = vec2 2 (-1) by ext i; fin_cases i <;> decide] at h
  have hrow2_lt5 : ∑ x : ZMod 5, f' (vec2 x 2) < 5 := by
    rw [sum_zmod5_eq, hz_m22, hz_02, hz_22]
    linarith [hlt_of_not_C _ (hnotC (-1) 2 (by decide) (by decide)),
      hlt_of_not_C _ (hnotC 1 2 (by decide) (by decide))]
  have hrowm1_lt5 : ∑ x : ZMod 5, f' (vec2 x (-1)) < 5 := by
    rw [sum_zmod5_eq, hz_m2m1, hz_0m1, hz_2m1]
    linarith [hlt_of_not_C _ (hnotC (-1) (-1) (by decide) (by decide)),
      hlt_of_not_C _ (hnotC 1 (-1) (by decide) (by decide))]
  have htot := hf'.sum_univ_ge
  rw [sum_univ_eq_sum_rows, sum_zmod5_eq] at htot
  linarith [hrow6' (-2), hrow6' 0, hrow6' 1]

private lemma row_minifall_bounds {g : ZMod 5 → ℝ}
    (hnonneg : ∀ x, 0 ≤ g x) (hle3 : ∀ x, g x ≤ 3)
    (hadj : ∀ x : ZMod 5, 0 < g x → 0 < g (x + 1) → g x + g (x + 1) ≤ 2.2) :
    let S := Finset.univ.filter fun x : ZMod 5 ↦ 0 < g x
    (∑ x : ZMod 5, g x ≤ 6) ∧ (5.5 < ∑ x : ZMod 5, g x → S.card = 2) := by
  intro S
  have hsum_S : ∑ x : ZMod 5, g x = ∑ x ∈ S, g x := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
    simp only [S, mem_filter, mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hnonneg x)
  have hpos_of_mem : ∀ x ∈ S, 0 < g x := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hcard_le5 : S.card ≤ 5 := (Finset.card_le_univ S).trans_eq (by decide)
  have hcases : (S.card ≠ 2 → ∑ x : ZMod 5, g x ≤ 5.5) ∧ ∑ x : ZMod 5, g x ≤ 6 := by
    interval_cases hcard : S.card
    · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty] at hsum_S
      exact ⟨fun _ ↦ by linarith, by linarith⟩
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha, Finset.sum_singleton] at hsum_S
      exact ⟨fun _ ↦ by linarith [hle3 a], by linarith [hle3 a]⟩
    · obtain ⟨a, b, hab, hS2⟩ := Finset.card_eq_two.mp hcard
      rw [hS2, Finset.sum_pair hab] at hsum_S
      exact ⟨fun hne ↦ absurd rfl hne, by linarith [hle3 a, hle3 b]⟩
    · obtain ⟨x, hxS, hx1S⟩ := zmod5_card_three_adj S hcard
      let R := (S.erase (x + 1)).erase x
      have hx_mem_er : x ∈ S.erase (x + 1) :=
        Finset.mem_erase.mpr ⟨(zmod5_add_one_ne_self x).symm, hxS⟩
      have hR_card : R.card = 1 := by
        dsimp only [R]
        rw [Finset.card_erase_of_mem hx_mem_er, Finset.card_erase_of_mem hx1S, hcard]
      obtain ⟨z, hzR⟩ := Finset.card_eq_one.mp hR_card
      have hsum_R : ∑ y ∈ S, g y = g x + g (x + 1) + g z := by
        have h1 : ∑ y ∈ S, g y = g (x + 1) + ∑ y ∈ S.erase (x + 1), g y :=
          (Finset.add_sum_erase S g hx1S).symm
        have h2 : ∑ y ∈ S.erase (x + 1), g y = g x + ∑ y ∈ R, g y :=
          (Finset.add_sum_erase _ g hx_mem_er).symm
        rw [h1, h2, hzR, Finset.sum_singleton]; ring
      have hadj_x := hadj x (hpos_of_mem x hxS) (hpos_of_mem (x + 1) hx1S)
      rw [hsum_S, hsum_R]
      exact ⟨fun _ ↦ by linarith [hle3 z], by linarith [hle3 z]⟩
    · obtain ⟨u, hu⟩ := zmod5_card_four_eq S hcard
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := zmod5_four_distinct u
      have hm1 : u + 1 ∈ S := by rw [hu]; simp
      have hm2 : u + 2 ∈ S := by rw [hu]; simp
      have hm3 : u + 3 ∈ S := by rw [hu]; simp
      have hm4 : u + 4 ∈ S := by rw [hu]; simp
      have hsum4 : ∑ y ∈ S, g y = g (u + 1) + g (u + 2) + g (u + 3) + g (u + 4) := by
        rw [hu, sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]),
          sum_insert (by simp [d34]), sum_singleton]
        ring
      have hp1 : g (u + 1) + g (u + 2) ≤ 2.2 := by
        have h := hadj (u + 1) (hpos_of_mem _ hm1)
          (by rw [show u + 1 + 1 = u + 2 by ring]; exact hpos_of_mem _ hm2)
        rwa [show u + 1 + 1 = u + 2 by ring] at h
      have hp2 : g (u + 3) + g (u + 4) ≤ 2.2 := by
        have h := hadj (u + 3) (hpos_of_mem _ hm3)
          (by rw [show u + 3 + 1 = u + 4 by ring]; exact hpos_of_mem _ hm4)
        rwa [show u + 3 + 1 = u + 4 by ring] at h
      rw [hsum_S, hsum4]
      exact ⟨fun _ ↦ by linarith, by linarith⟩
    · have hS_univ : S = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by rw [hcard]; decide)
      have hpos_all : ∀ x : ZMod 5, 0 < g x := fun x ↦ hpos_of_mem x (hS_univ ▸ Finset.mem_univ x)
      have hshift : ∑ x : ZMod 5, g (x + 1) = ∑ x : ZMod 5, g x :=
        Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ ↦ rfl)
      have h2sum : 2 * ∑ x : ZMod 5, g x ≤ 11 := by
        have hle : ∑ x : ZMod 5, (g x + g (x + 1)) ≤ ∑ _x : ZMod 5, (2.2 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ hadj x (hpos_all x) (hpos_all (x + 1))
        rw [Finset.sum_add_distrib, hshift, Finset.sum_const,
          show (Finset.univ : Finset (ZMod 5)).card = 5 by decide] at hle
        norm_num at hle; linarith
      exact ⟨fun _ ↦ by linarith, by linarith⟩
  exact ⟨hcases.2, fun hgt ↦ by by_contra hne; linarith [hcases.1 hne]⟩

/-- For any fishy function $f \colon \mathbb{F}_5^2 \to \mathbb{R}$ with $\|f\|_\infty \le 3$ whose
support is not covered by three parallel lines, every point $P \in \mathbb{F}_5^2$ satisfying
$2.8 < f(P)$ and $2.5 < f(-P)$ admits $Q \in \mathrm{supp}(f)$ with $P + Q \in \mathrm{supp}(f)$
and $2.2 < f(Q) + f(P + Q)$. -/
theorem lem_314 {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hcov : ¬ CoveredByThreeParallelLines (Function.support f))
    (hle3 : ∀ Q : Fin 2 → ZMod 5, f Q ≤ 3)
    {P : Fin 2 → ZMod 5} (hP : 2.8 < f P) (hmP : 2.5 < f (-P)) :
    ∃ Q : Fin 2 → ZMod 5,
      Q ∈ Function.support f ∧ P + Q ∈ Function.support f ∧ 2.2 < f Q + f (P + Q) := by
  by_contra hno
  push Not at hno
  have hf0 : f 0 = 0 := by
    have h := sub_eq_zero_of_sum_gt_five hf (by linarith : 0 < f P)
      (by linarith : 0 < f P) (by linarith)
    rwa [sub_self] at h
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by rw [h0, hf0] at hP; linarith
  have he_ex : ∃ e : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5), e (vec2 1 0) = P := by
    by_cases hP0 : P 0 ≠ 0
    · refine ⟨mat2Equiv (P 0) 0 (P 1) 1 (by simp [hP0]), ?_⟩
      ext i; fin_cases i <;> simp [mat2Equiv]
    · push Not at hP0
      have hP1 : P 1 ≠ 0 := fun hP1 ↦ hP_ne0 (by ext i; fin_cases i <;> assumption)
      refine ⟨mat2Equiv 0 1 (P 1) 0 (by simp [hP1]), ?_⟩
      ext i; fin_cases i <;> simp [mat2Equiv, hP0]
  obtain ⟨e, heP⟩ := he_ex
  let f₁ : (Fin 2 → ZMod 5) → ℝ := f ∘ e
  have hf₁ : IsFishy f₁ := hf.comp_linearEquiv e
  have hcov₁ : ¬ CoveredByThreeParallelLines (Function.support f₁) := not_covered_comp_equiv hcov e
  have hle3₁ : ∀ Q, f₁ Q ≤ 3 := fun Q ↦ hle3 (e Q)
  have hf₁_10 : 2.8 < f₁ (vec2 1 0) := by simpa [f₁, heP] using hP
  have hf₁_m10 : 2.5 < f₁ (vec2 (-1) 0) := by
    have hneg : e (vec2 (-1) 0) = -P := by
      rw [show vec2 (-1 : ZMod 5) 0 = -vec2 1 0 by ext i; fin_cases i <;> simp, map_neg, heP]
    simpa [f₁, hneg] using hmP
  have hadj₁ : ∀ j x : ZMod 5, 0 < f₁ (vec2 x j) → 0 < f₁ (vec2 (x + 1) j) →
      f₁ (vec2 x j) + f₁ (vec2 (x + 1) j) ≤ 2.2 := fun j x hx hx1 ↦ by
    have hsum_pt : e (vec2 (x + 1) j) = P + e (vec2 x j) := by
      rw [← heP, ← map_add]
      congr 1; ext i; fin_cases i <;> simp [add_comm]
    have h1 : e (vec2 x j) ∈ Function.support f := Function.mem_support.mpr (ne_of_gt hx)
    have h2 : P + e (vec2 x j) ∈ Function.support f :=
      hsum_pt ▸ Function.mem_support.mpr (ne_of_gt hx1)
    simpa [f₁, Function.comp_apply, hsum_pt] using hno (e (vec2 x j)) h1 h2
  have hbounds : ∀ j : ZMod 5,
      (∑ x : ZMod 5, f₁ (vec2 x j) ≤ 6) ∧
      (5.5 < ∑ x : ZMod 5, f₁ (vec2 x j) →
        (Finset.univ.filter fun x : ZMod 5 ↦ 0 < f₁ (vec2 x j)).card = 2) :=
    fun j ↦ row_minifall_bounds (fun x ↦ hf₁.nonneg _) (fun x ↦ hle3₁ _) (hadj₁ j)
  have hrow6 : ∀ j : ZMod 5, ∑ x : ZMod 5, f₁ (vec2 x j) ≤ 6 := fun j ↦ (hbounds j).1
  have hex_j : ∃ j : ZMod 5, j ≠ 0 ∧ 5.5 ≤ ∑ x : ZMod 5, f₁ (vec2 x j) := by
    by_contra hall; push Not at hall
    have htot := hf₁.sum_univ_ge
    rw [sum_univ_eq_sum_rows, sum_zmod5_eq] at htot
    linarith [hrow6 0, hall (-2) (by decide), hall (-1) (by decide),
      hall 1 (by decide), hall 2 (by decide)]
  obtain ⟨j, hj0, hj_ge⟩ := hex_j
  have hj_gt : 5.5 < ∑ x : ZMod 5, f₁ (vec2 x j) :=
    lt_of_le_of_ne hj_ge (Ne.symm <| by
      have hne := row_sum_ne_five_halves_mul hf₁ j 11 ⟨5, by omega⟩
      norm_num at hne ⊢; exact hne)
  have hcard2 := (hbounds j).2 hj_gt
  have hlt := fishy_row_sum_lt_of_card_two hf₁ hcov₁ hle3₁ hrow6
    (by linarith) hf₁_m10 hj0 hcard2
  linarith

/-- Disjunctive adjacent-pair bound: for any fishy function $f$ with $\|f\|_\infty \le 3$,
$2.8 < f(P)$, and $2.5 < f(-P)$, either $\mathrm{supp}(f)$ is covered by three parallel lines or
there exists $Q \in \mathrm{supp}(f)$ with $P + Q \in \mathrm{supp}(f)$ and
$2.2 < f(Q) + f(P + Q)$. -/
theorem lem_314_or_covered {f : (Fin 2 → ZMod 5) → ℝ} (hf : IsFishy f)
    (hle3 : ∀ Q : Fin 2 → ZMod 5, f Q ≤ 3)
    {P : Fin 2 → ZMod 5} (hP : 2.8 < f P) (hmP : 2.5 < f (-P)) :
    CoveredByThreeParallelLines (Function.support f) ∨
      ∃ Q : Fin 2 → ZMod 5,
        Q ∈ Function.support f ∧ P + Q ∈ Function.support f ∧ 2.2 < f Q + f (P + Q) := by
  by_cases hcov : CoveredByThreeParallelLines (Function.support f)
  · exact Or.inl hcov
  · exact Or.inr (lem_314 hf hcov hle3 hP hmP)

private def lem314WitnessNat (Q : Fin 2 → ZMod 5) : ℕ :=
  if Q 0 = 1 then if Q 1 = -1 ∨ Q 1 = -2 then 3 else 2
  else if Q 0 = -1 then if Q 1 = 1 ∨ Q 1 = 2 then 3 else 2
  else if Q 0 = 2 then if Q 1 = 0 ∨ Q 1 = -1 then 1 else 0
  else if Q 0 = -2 then if Q 1 = 0 ∨ Q 1 = 1 then 1 else 0
  else 0

/-- Explicit fishy function on $\mathbb{F}_5^2$ bounded above by $3$ whose support is not covered
by three parallel lines and which satisfies $f(1, -1) = f(-1, 1) = 3$. -/
noncomputable def lem314Witness (Q : Fin 2 → ZMod 5) : ℝ :=
  (lem314WitnessNat Q : ℝ)

/-- Pointwise evaluation of `lem314Witness`. -/
@[simp]
theorem lem314Witness_apply (Q : Fin 2 → ZMod 5) :
    lem314Witness Q =
      if Q 0 = 1 then if Q 1 = -1 ∨ Q 1 = -2 then 3 else 2
      else if Q 0 = -1 then if Q 1 = 1 ∨ Q 1 = 2 then 3 else 2
      else if Q 0 = 2 then if Q 1 = 0 ∨ Q 1 = -1 then 1 else 0
      else if Q 0 = -2 then if Q 1 = 0 ∨ Q 1 = 1 then 1 else 0
      else 0 := by
  simp only [lem314Witness, lem314WitnessNat]
  split_ifs <;> norm_num

private lemma lem314WitnessNat_sum_ge :
    28 ≤ ∑ Q : Fin 2 → ZMod 5, lem314WitnessNat Q := by decide

private lemma lem314WitnessNat_le_three :
    ∀ Q : Fin 2 → ZMod 5, lem314WitnessNat Q ≤ 3 := by decide

private lemma lem314WitnessNat_le_five :
    ∀ Q : Fin 2 → ZMod 5, lem314WitnessNat Q ≤ 5 := by decide

private lemma lem314WitnessNat_triples :
    ∀ P Q : Fin 2 → ZMod 5, 0 < lem314WitnessNat P → 0 < lem314WitnessNat Q →
      (0 < lem314WitnessNat (P + Q) →
        lem314WitnessNat P + lem314WitnessNat Q + lem314WitnessNat (P + Q) ≤ 6) ∧
      (0 < lem314WitnessNat (P - Q) →
        lem314WitnessNat P + lem314WitnessNat Q + lem314WitnessNat (P - Q) ≤ 6) := by
  decide

private lemma lem314Witness_isFishy : IsFishy lem314Witness := by
  rw [isFishy_iff]
  refine ⟨fun Q ↦ Nat.cast_nonneg _, ?_, fun Q ↦ ?_, ?_, ?_⟩
  · have hcast : ∑ Q : Fin 2 → ZMod 5, lem314Witness Q =
        ((∑ Q : Fin 2 → ZMod 5, lem314WitnessNat Q : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; rfl
    rw [hcast]
    exact_mod_cast lem314WitnessNat_sum_ge
  · simp only [lem314Witness]
    exact_mod_cast lem314WitnessNat_le_five Q
  · rintro ⟨X, k, ⟨m, rfl⟩, hX⟩
    let N : ℕ := ∑ Q ∈ X, lem314WitnessNat Q
    have hcast : ∑ Q ∈ X, lem314Witness Q = (N : ℝ) := by
      dsimp only [N]; rw [Nat.cast_sum]; rfl
    rw [hcast] at hX
    have hr : (2 * (N : ℝ)) = 2 * (m : ℝ) + 1 := by push_cast at hX; linarith
    have hint : (2 * (N : ℤ)) = 2 * m + 1 := by exact_mod_cast hr
    omega
  · intro P Q ε hε hP hQ hPQ
    simp only [lem314Witness] at hP hQ hPQ ⊢
    have hPn : 0 < lem314WitnessNat P := by exact_mod_cast hP
    have hQn : 0 < lem314WitnessNat Q := by exact_mod_cast hQ
    have hPQn : 0 < lem314WitnessNat (P + ε • Q) := by exact_mod_cast hPQ
    have hceil : (Int.ceil ((lem314WitnessNat (P + ε • Q) : ℝ)) : ℝ) =
        (lem314WitnessNat (P + ε • Q) : ℝ) := by
      rw [Int.ceil_natCast]
      norm_cast
    rw [hceil]
    rcases hε with rfl | rfl
    · simp only [one_smul] at hPQn ⊢
      exact_mod_cast (lem314WitnessNat_triples P Q hPn hQn).1 hPQn
    · rw [neg_one_smul, ← sub_eq_add_neg] at hPQn ⊢
      exact_mod_cast (lem314WitnessNat_triples P Q hPn hQn).2 hPQn

private def lem314WitnessPts : List (ZMod 5 × ZMod 5) :=
  [(1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (-1, 0), (2, 0), (-2, 0)]

private lemma lem314WitnessPts_pos :
    ∀ p ∈ lem314WitnessPts, 0 < lem314WitnessNat (vec2 p.1 p.2) := by decide

private lemma lem314WitnessPts_card :
    ∀ ab : ZMod 5 × ZMod 5, ab.1 ≠ 0 ∨ ab.2 ≠ 0 →
      4 ≤ (lem314WitnessPts.map (fun p ↦ ab.1 * p.1 + ab.2 * p.2)).toFinset.card := by decide

private lemma not_coveredByThreeParallelLines_lem314Witness :
    ¬ CoveredByThreeParallelLines (Function.support lem314Witness) := by
  rw [coveredByThreeParallelLines_iff_exists_linearMap]
  rintro ⟨φ, hsurj, c₁, c₂, c₃, hc⟩
  let a : ZMod 5 := φ (vec2 1 0)
  let b : ZMod 5 := φ (vec2 0 1)
  have hφ_eq : ∀ Q : Fin 2 → ZMod 5, φ Q = a * Q 0 + b * Q 1 := by
    intro Q
    have hdecomp : Q = Q 0 • vec2 1 0 + Q 1 • vec2 0 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp [a, b, smul_eq_mul, mul_comm]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hzero
    push Not at hzero
    obtain ⟨Q, hQ1⟩ := hsurj 1
    rw [hφ_eq Q, hzero.1, hzero.2] at hQ1
    simp only [zero_mul, add_zero] at hQ1
    exact absurd hQ1 (by decide)
  let S := (lem314WitnessPts.map (fun p ↦ a * p.1 + b * p.2)).toFinset
  have hSsub : S ⊆ {c₁, c₂, c₃} := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    have hpos : (0 : ℝ) < lem314Witness (vec2 p.1 p.2) := by
      simp only [lem314Witness]
      exact_mod_cast lem314WitnessPts_pos p hp
    have hmem : vec2 p.1 p.2 ∈ Function.support lem314Witness :=
      Function.mem_support.mpr (ne_of_gt hpos)
    have hφp : φ (vec2 p.1 p.2) = a * p.1 + b * p.2 := by
      simpa using hφ_eq (vec2 p.1 p.2)
    rw [← hφp]
    rcases hc (vec2 p.1 p.2) hmem with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  have hScard : S.card ≤ 3 :=
    le_trans (Finset.card_le_card hSsub)
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))
  have hge4 : 4 ≤ S.card := lem314WitnessPts_card (a, b) hab
  omega

private lemma lem314WitnessNat_eval_1_m1 : lem314WitnessNat (vec2 1 (-1)) = 3 := by decide

private lemma lem314WitnessNat_eval_neg_1_m1 : lem314WitnessNat (-vec2 1 (-1)) = 3 := by decide

/-- Non-vacuity witness for the sharp repaired Lemma 3.14 (`lem_314`): there exist a fishy
function `f : (Fin 2 → ZMod 5) → ℝ` with `‖f‖_∞ ≤ 3` whose support is not covered by three
parallel lines and a point `P` with `2.8 < f P` and `2.5 < f (-P)`. -/
theorem exists_noncovered_fishy_le_three :
    ∃ (f : (Fin 2 → ZMod 5) → ℝ) (P : Fin 2 → ZMod 5),
      IsFishy f ∧ ¬ CoveredByThreeParallelLines (Function.support f) ∧
        (∀ Q : Fin 2 → ZMod 5, f Q ≤ 3) ∧ 2.8 < f P ∧ 2.5 < f (-P) := by
  refine ⟨lem314Witness, vec2 1 (-1), lem314Witness_isFishy,
    not_coveredByThreeParallelLines_lem314Witness, fun Q ↦ ?_, ?_, ?_⟩
  · simp only [lem314Witness]
    exact_mod_cast lem314WitnessNat_le_three Q
  · have heval : lem314Witness (vec2 1 (-1)) = 3 := by
      simp only [lem314Witness]
      exact_mod_cast lem314WitnessNat_eval_1_m1
    linarith
  · have heval : lem314Witness (-vec2 1 (-1)) = 3 := by
      simp only [lem314Witness]
      exact_mod_cast lem314WitnessNat_eval_neg_1_m1
    linarith

end RepairedLemma

end Papers.arxiv_2604_02894
