module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 3.1–3.2: SBQP Dual Lemma, Counterexamples, and Sherstov's Polynomial

This module formalizes the foundational dual and polynomial lemmas of Sections 2 and 3 of
`arXiv:2607.08888`:

1. `apdeg_dual_nonstrict_counterexample` and `sbqp_dual_nonstrict_counterexample`: compiling
   counterexamples to the literal non-strict correlation inequalities in `t:apdeg-dual`
   (`prelims.tex:54-63`) and `l:sbqp-dual` (`sbqp-lower-bound.tex:12-20`), paired with the sharp
   strict-inequality repair `sbqp_dual`.
2. `and_oneSidedApproxDegree_bounds`: recall of Theorem `t:and-apdeg`
   (`PaperLib.QueryComplexity.and_oneSidedApproxDegree_bounds`).
3. `sherstovPoly` and `sherstov_polynomial`: proof of Sherstov's Lemma `l:sherstov-polynomial`
   (`sbqp-lower-bound.tex:73-83`) under standard Lean axioms.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString PaperLib.QueryComplexity

namespace Papers.arxiv_2607_08888

/-! ### Section 2 & 3.1: Dual Lemmas and Equality-Case Counterexamples -/

private lemma weight_two (x : BitString 2) :
    weight x = (if x 0 = true then 1 else 0) + (if x 1 = true then 1 else 0) := by
  rw [weight, Finset.card_filter, Fin.sum_univ_two]

private lemma sum_bitString_two (g : BitString 2 → ℝ) :
    ∑ x : BitString 2, g x = ∑ a : Bool, ∑ b : Bool, g (fun i => if i = 0 then a else b) := by
  let e : Bool × Bool ≃ BitString 2 :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl }
  refine (Fintype.sum_equiv e (fun p => g (e p)) g (fun _ => rfl)).symm.trans ?_
  exact Fintype.sum_prod_type _

/-- Counterexample to the literal non-strict correlation inequality in `t:apdeg-dual`
(`prelims.tex:54-63`): for `n = 2`, `d = 1`, `ε = 1/2`, `f = AND_2`, the function
`ψ = -(1/4) χ_{0,1}` satisfies `⟨f, ψ⟩ = 1/2 ≥ ε`, `‖ψ‖₁ = 1`, `PureHighDegree ψ 1`, and
`ψ x ≤ 0` whenever `f x = true`, yet `p(x) = (1 + x₀ + x₁) / 2` is a degree-1 `(1/2)`-two-sided
and `(1/2)`-one-sided approximation to `AND_2`, so `signApproxDegree (1/2) (andFun 2) ≤ 1` and
`oneSidedApproxDegree (1/2) (andFun 2) ≤ 1`. -/
theorem apdeg_dual_nonstrict_counterexample :
    ∃ (ψ : BitString 2 → ℝ),
      innerSum (signFun (andFun 2)) ψ = 1 / 2 ∧
      l1Norm ψ = 1 ∧
      PureHighDegree ψ 1 ∧
      (∀ x, andFun 2 x = true → ψ x ≤ 0) ∧
      signApproxDegree (1 / 2) (andFun 2) ≤ 1 ∧
      oneSidedApproxDegree (1 / 2) (andFun 2) ≤ 1 := by
  let ψ : BitString 2 → ℝ := fun x => -(1 / 4) * chi ℝ Finset.univ x
  let p : BitString 2 → ℝ := fun x =>
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x +
      (1 / 2 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x
  have hcorr : innerSum (signFun (andFun 2)) ψ = 1 / 2 := by
    rw [innerSum_eq_sum, sum_bitString_two]
    simp [ψ, signFun_eq_signVal, andFun_apply, weight_two, chi_eq_prod_signVal, Fin.prod_univ_two,
      signVal]
    norm_num
  have hl1 : l1Norm ψ = 1 := by
    rw [l1Norm_eq_sum, sum_bitString_two]
    simp [ψ, chi_eq_prod_signVal, Fin.prod_univ_two, signVal]
    norm_num
  have hphd : PureHighDegree ψ 1 := by
    rw [pureHighDegree_iff_fourierCoeff]
    intro S hS
    have hne : (Finset.univ : Finset (Fin 2)) ≠ S := by
      intro h; subst h; simp at hS
    have hsum : ∑ x : BitString 2, chi ℝ Finset.univ x * chi ℝ S x = 0 := by
      have hexp := expect_chi_mul_chi (Finset.univ : Finset (Fin 2)) S
      simp only [hne, ↓reduceIte, expect_eq_sum_div_card] at hexp
      have hcard : ((Fintype.card (BitString 2) : ℕ) : ℝ) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp hexp).resolve_right hcard
    rw [fourierCoeff_eq_sum]
    have hnum : ∑ x : BitString 2, ψ x * chi ℝ S x = 0 := by
      simp only [ψ]
      rw [show ∑ x : BitString 2, -(1 / 4 : ℝ) * chi ℝ Finset.univ x * chi ℝ S x =
          -(1 / 4 : ℝ) * ∑ x : BitString 2, chi ℝ Finset.univ x * chi ℝ S x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
      rw [hsum, mul_zero]
    rw [hnum, zero_div]
  have honesided : ∀ x, andFun 2 x = true → ψ x ≤ 0 := by
    intro x hx
    have hx1 : x = fun _ => true := by
      funext i
      simp only [andFun_apply, decide_eq_true_eq] at hx
      by_contra h
      have hlt : weight x < 2 := by
        have hsub : (Finset.univ.filter fun j : Fin 2 => x j = true) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hmem : i ∈ Finset.univ.filter (fun j : Fin 2 => x j = true) :=
            heq.symm ▸ Finset.mem_univ i
          exact h (Finset.mem_filter.mp hmem).2
        simpa [weight] using Finset.card_lt_card hsub
      omega
    subst hx1
    simp only [ψ, chi_const_true, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hp_deg : p ∈ lowDegree ℝ (Fin 2) 1 := by
    have h0 : (fun _ : BitString 2 => (1 / 2 : ℝ)) ∈ lowDegree ℝ (Fin 2) 1 :=
      const_mem_lowDegree 1 (1 / 2 : ℝ)
    have h1 : (fun x : BitString 2 => (1 / 2 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x) ∈
        lowDegree ℝ (Fin 2) 1 :=
      Submodule.smul_mem _ (1 / 2 : ℝ)
        (by simpa using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 2)))
    have h2 : (fun x : BitString 2 => (1 / 2 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x) ∈
        lowDegree ℝ (Fin 2) 1 :=
      Submodule.smul_mem _ (1 / 2 : ℝ)
        (by simpa using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 2)))
    exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2
  have hp_approx : ∀ x : BitString 2, |p x - signVal (andFun 2 x)| ≤ 1 / 2 := by
    intro x
    cases h0v : x 0 <;> cases h1v : x 1 <;>
      simp [andFun_apply, p, weight_two, chi_eq_prod_signVal, h0v, h1v, signVal] <;> norm_num
  have hdeg_two : signApproxDegree (1 / 2) (andFun 2) ≤ 1 :=
    signApproxDegree_le_of_mem_lowDegree hp_deg hp_approx
  have hdeg_one : oneSidedApproxDegree (1 / 2) (andFun 2) ≤ 1 :=
    (oneSidedApproxDegree_le_signApproxDegree (by norm_num) (andFun 2)).trans hdeg_two
  exact ⟨ψ, hcorr, hl1, hphd, honesided, hdeg_two, hdeg_one⟩

/-- Sharp strict-inequality repair of **Lemma 3.1** (`l:sbqp-dual`, `sbqp-lower-bound.tex:12-20`):
for all `f : BitString n → Bool`, `M* > 0`, `ε ≥ 0`, `d : ℕ`, if there exists a relaxed
`(M*, ε, d)`-SBQP dual `φ` for `f` (with strict `2 * ε < ⟨φ, f⟩`), then no degree-`d`
polynomial `(M*, ε)`-SBQP-approximates `f`. -/
theorem sbqp_dual {n d : ℕ} {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε)
    {f : BooleanFunction n} {φ : BitString n → ℝ}
    (hdual : RelaxedSBQPDual M ε d f φ) :
    ¬ HasSBQPApproxDeg d M ε f := by
  rintro ⟨p, hp, happrox⟩
  have horth : innerSum p φ = 0 := innerSum_comm p φ ▸ pureHighDegree_innerSum_eq_zero hdual.phd hp
  have hupper : innerSum (signFun f) φ ≤
      ε * l1Norm φ + M * ∑ x : BitString n with f x = true ∧ 0 < φ x, φ x := by
    have hpt : ∀ x : BitString n,
        (signFun f x - p x) * φ x ≤
          ε * |φ x| + M * (if f x = true ∧ 0 < φ x then φ x else 0) := by
      intro x
      cases hfx : f x
      · have h2 := (happrox x).2 hfx
        have habs : |signFun f x - p x| ≤ ε := by
          rw [abs_le]; simp only [signFun_of_false hfx]; exact ⟨by linarith, by linarith⟩
        have h1 : (signFun f x - p x) * φ x ≤ ε * |φ x| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _))
        have h0 : (if (false : Bool) = true ∧ 0 < φ x then φ x else 0) = 0 := by simp
        rw [h0, mul_zero, add_zero]; exact h1
      · have h1 := (happrox x).1 hfx
        by_cases hφ : 0 < φ x
        · simp only [hfx, hφ, and_self, ↓reduceIte, signFun_of_true]
          have hsub : -1 - p x ≤ M + ε := by linarith
          have hmul := mul_le_mul_of_nonneg_right hsub hφ.le
          rw [abs_of_pos hφ]; linarith
        · push Not at hφ
          simp only [hfx, show ¬ (0 < φ x) by linarith, and_false, ↓reduceIte, mul_zero, add_zero,
            signFun_of_true, abs_of_nonpos hφ]
          have hsub : -ε ≤ -1 - p x := by linarith
          nlinarith
    have hsum : ∑ x : BitString n, (signFun f x - p x) * φ x ≤
        ∑ x : BitString n, (ε * |φ x| + M * (if f x = true ∧ 0 < φ x then φ x else 0)) :=
      Finset.sum_le_sum fun x _ => hpt x
    have hlhs : ∑ x : BitString n, (signFun f x - p x) * φ x = innerSum (signFun f) φ := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← innerSum_eq_sum, horth, sub_zero]
    rw [hlhs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, ← l1Norm_eq_sum] at hsum
    exact hsum
  have h1 : ε * l1Norm φ ≤ ε := by
    have := mul_le_mul_of_nonneg_left hdual.l1_le hε; linarith
  have h2 : M * ∑ x : BitString n with f x = true ∧ 0 < φ x, φ x ≤ ε := by
    have := mul_le_mul_of_nonneg_left hdual.oneSidedErr hM.le
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  linarith [hdual.corr_gt]

/-- Counterexample to the literal non-strict inequality `⟨φ, f⟩ ≥ 2ε` in `l:sbqp-dual`
(`sbqp-lower-bound.tex:12-20`): for `n = 2`, `d = 1`, `M* = 1`, `ε = 1/4`, `f = OR_2`,
`φ = (1/4) χ_{0,1}` satisfies all four literal conditions (including `⟨φ, f⟩ = 1/2 = 2ε`), yet
`p(x) = (-3 + 3 x₀ + 3 x₁) / 4` is a degree-1 `(1, 1/4)`-SBQP approximation to `OR_2`. -/
theorem sbqp_dual_nonstrict_counterexample :
    ∃ (φ : BitString 2 → ℝ),
      innerSum (signFun (orFun 2)) φ = 2 * (1 / 4 : ℝ) ∧
      l1Norm φ = 1 ∧
      PureHighDegree φ 1 ∧
      (∑ x : BitString 2 with orFun 2 x = true ∧ 0 < φ x, φ x) ≤ (1 / 4 : ℝ) / 1 ∧
      HasSBQPApproxDeg 1 1 (1 / 4) (orFun 2) := by
  let φ : BitString 2 → ℝ := fun x => (1 / 4 : ℝ) * chi ℝ Finset.univ x
  let p : BitString 2 → ℝ := fun x =>
    -(3 / 4 : ℝ) + (3 / 4 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x +
      (3 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x
  have hcorr : innerSum (signFun (orFun 2)) φ = 2 * (1 / 4 : ℝ) := by
    rw [innerSum_eq_sum, sum_bitString_two]
    simp [φ, signFun_eq_signVal, orFun_apply, weight_two, chi_eq_prod_signVal, Fin.prod_univ_two,
      signVal]
    norm_num
  have hl1 : l1Norm φ = 1 := by
    rw [l1Norm_eq_sum, sum_bitString_two]
    simp [φ, chi_eq_prod_signVal, Fin.prod_univ_two, signVal]
    norm_num
  have hphd : PureHighDegree φ 1 := by
    rw [pureHighDegree_iff_fourierCoeff]
    intro S hS
    have hne : (Finset.univ : Finset (Fin 2)) ≠ S := by intro h; subst h; simp at hS
    have hsum : ∑ x : BitString 2, chi ℝ Finset.univ x * chi ℝ S x = 0 := by
      have hexp := expect_chi_mul_chi (Finset.univ : Finset (Fin 2)) S
      simp only [hne, ↓reduceIte, expect_eq_sum_div_card] at hexp
      exact (div_eq_zero_iff.mp hexp).resolve_right (by norm_num)
    rw [fourierCoeff_eq_sum]
    have hnum : ∑ x : BitString 2, φ x * chi ℝ S x = 0 := by
      simp only [φ]
      rw [show ∑ x : BitString 2, (1 / 4 : ℝ) * chi ℝ Finset.univ x * chi ℝ S x =
          (1 / 4 : ℝ) * ∑ x : BitString 2, chi ℝ Finset.univ x * chi ℝ S x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
      rw [hsum, mul_zero]
    rw [hnum, zero_div]
  have herr : (∑ x : BitString 2 with orFun 2 x = true ∧ 0 < φ x, φ x) ≤ (1 / 4 : ℝ) / 1 := by
    have hle : (∑ x : BitString 2 with orFun 2 x = true ∧ 0 < φ x, φ x) = 1 / 4 := by
      rw [Finset.sum_filter, sum_bitString_two]
      simp [φ, orFun_apply, weight_two, chi_eq_prod_signVal, Fin.prod_univ_two, signVal]
      norm_num
    linarith
  have hp_deg : p ∈ lowDegree ℝ (Fin 2) 1 := by
    have h0 : (fun _ : BitString 2 => -(3 / 4 : ℝ)) ∈ lowDegree ℝ (Fin 2) 1 :=
      const_mem_lowDegree 1 (-(3 / 4 : ℝ))
    have h1 : (fun x : BitString 2 => (3 / 4 : ℝ) * chi ℝ ({0} : Finset (Fin 2)) x) ∈
        lowDegree ℝ (Fin 2) 1 :=
      Submodule.smul_mem _ (3 / 4 : ℝ)
        (by simpa using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 2)))
    have h2 : (fun x : BitString 2 => (3 / 4 : ℝ) * chi ℝ ({1} : Finset (Fin 2)) x) ∈
        lowDegree ℝ (Fin 2) 1 :=
      Submodule.smul_mem _ (3 / 4 : ℝ)
        (by simpa using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 2)))
    exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2
  have hp_approx : IsSBQPApprox 1 (1 / 4) (orFun 2) p := by
    intro x
    cases h0v : x 0 <;> cases h1v : x 1 <;>
      simp [orFun_apply, p, weight_two, chi_eq_prod_signVal, h0v, h1v, signVal] <;> norm_num
  exact ⟨φ, hcorr, hl1, hphd, herr, ⟨p, hp_deg, hp_approx⟩⟩

/-- Recall of **Theorem 3.2** (`t:and-apdeg`, `sbqp-lower-bound.tex:62-64`): universal constants
`1 / 25` and `20` such that `1/25 * √(m log₂(1/γ)) < adeg⁻_γ(AND_m) ≤ 20 * √(m log₂(1/γ))`
for all `m ≥ 1` and `γ ∈ [2^{-m}, 1/3]`. -/
theorem and_oneSidedApproxDegree_bounds {m : ℕ} (hm : 1 ≤ m) {γ : ℝ}
    (hγ0 : (2 : ℝ) ^ (-(m : ℤ)) ≤ γ) (hγ1 : γ ≤ 1 / 3) :
    (1 / 25 : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / γ)) <
      (oneSidedApproxDegree γ (andFun m) : ℝ) ∧
    (oneSidedApproxDegree γ (andFun m) : ℝ) ≤
      20 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / γ)) :=
  ⟨PaperLib.QueryComplexity.and_oneSidedApproxDegree_lower hm hγ0 hγ1,
    PaperLib.QueryComplexity.and_oneSidedApproxDegree_upper hm hγ0 hγ1⟩

/-! ### Section 3.2: Sherstov's Polynomial Lemma (`l:sherstov-polynomial`) -/

/-- Sherstov's degree-`k` multilinear polynomial `p_k : (Fin m → ℝ) → ℝ` evaluated on
`z ∈ [-1, 1]^m` (where `t_j = (1 - z_j) / 2 ∈ [0, 1]`):
`p_k(z) = k! * ∑_{S ⊆ Fin m, |S| ≤ k} (-1)^{k - |S|} ∏_{j ∈ S} ((1 - z_j) / 2)`. -/
@[expose] noncomputable def sherstovPoly {m : ℕ} (k : ℕ) (z : Fin m → ℝ) : ℝ :=
  (Nat.factorial k : ℝ) *
    ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k),
      (-1 : ℝ) ^ (k - S.card) * ∏ j ∈ S, ((1 - z j) / 2)

/-- Explicit multilinear sum expansion of `sherstovPoly`. -/
lemma sherstovPoly_eq_sum {m : ℕ} (k : ℕ) (z : Fin m → ℝ) :
    sherstovPoly k z = (Nat.factorial k : ℝ) *
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin m) => S.card ≤ k),
        (-1 : ℝ) ^ (k - S.card) * ∏ j ∈ S, ((1 - z j) / 2) := by rfl

/-- Binomial alternating-sum identity: `k! * ∑_{s=0}^k (-1)^{k - s} C(w, s) = ∏_{i=1}^k (w - i)`. -/
private lemma alternating_choose_eq_falling {k w : ℕ} :
    (Nat.factorial k : ℝ) *
        ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ) =
      ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    induction w with
    | zero =>
      have hlhs : ∑ s ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose 0 s : ℝ) = (-1 : ℝ) ^ (k + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hs0)]
        · simp
      rw [hlhs]
      have hprod : ∏ i ∈ Finset.Icc 1 (k + 1), ((0 : ℝ) - (i : ℝ)) =
          (-1 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by
        have h1 : ∀ i ∈ Finset.Icc 1 (k + 1), ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
          fun i _ => by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega]
        congr 1
        have hfac : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (Nat.factorial n : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihn, Nat.factorial_succ]; push_cast; ring
        exact hfac (k + 1)
      simp only [Nat.cast_zero]
      rw [hprod]; ring
    | succ w ihw =>
      have hpascal : ∑ s ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose (w + 1) s : ℝ) =
          (∑ s ∈ Finset.range (k + 2), (-1 : ℝ) ^ (k + 1 - s) * (Nat.choose w s : ℝ)) +
          (∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ)) := by
        rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
          Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib,
          show ∀ s, k + 1 - (s + 1) = k - s by intro s; omega]
        ring
      rw [hpascal, mul_add, ihw, show (Nat.factorial (k + 1) : ℝ) *
          ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ) =
          ((k : ℝ) + 1) * ((Nat.factorial k : ℝ) *
            ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) * (Nat.choose w s : ℝ)) by
          rw [Nat.factorial_succ]; push_cast; ring, ih]
      have hprod_split : ∏ i ∈ Finset.Icc 1 (k + 1), ((w : ℝ) - (i : ℝ)) =
          ((w : ℝ) - ((k : ℝ) + 1)) * ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]; push_cast; rfl
      have hprod_succ : ∏ i ∈ Finset.Icc 1 (k + 1), (((w + 1 : ℕ) : ℝ) - (i : ℝ)) =
          (w : ℝ) * ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
        rw [show Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        have hshift : ∏ i ∈ Finset.Icc 2 (k + 1), (((w + 1 : ℕ) : ℝ) - (i : ℝ)) =
            ∏ i ∈ Finset.Icc 1 k, ((w : ℝ) - (i : ℝ)) := by
          refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi; simp only [Finset.mem_Icc] at hi
            rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
        rw [hshift]; push_cast; ring
      rw [hprod_split, hprod_succ]; ring

/-- On Boolean strings `z ∈ BitString m` (mapped to `±1` via `signVal`), `sherstovPoly k` agrees
with `∏_{i=1}^k (weight z - i)`. -/
lemma sherstovPoly_signVal {m k : ℕ} (z : BitString m) :
    sherstovPoly k (fun j => signVal (z j)) =
      ∏ i ∈ Finset.Icc 1 k, ((weight z : ℝ) - (i : ℝ)) := by
  rw [← alternating_choose_eq_falling]
  simp only [sherstovPoly]
  congr 1
  have h1 : ∀ S : Finset (Fin m),
      ∏ j ∈ S, ((1 - signVal (z j)) / 2) = if ∀ j ∈ S, z j = true then 1 else 0 := by
    intro S
    split_ifs with hS
    · exact Finset.prod_eq_one fun j hj => by simp [hS j hj]
    · push Not at hS; obtain ⟨j₀, hj₀, hne⟩ := hS
      have hf : z j₀ = false := Bool.eq_false_iff.mpr hne
      exact Finset.prod_eq_zero hj₀ (by simp [hf])
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
  let Zset : Finset (Fin m) := Finset.univ.filter fun j => z j = true
  have hsub_eq : ∑ S ∈ Finset.univ.powerset,
      (if S.card ≤ k then if ∀ j ∈ S, z j = true then (-1 : ℝ) ^ (k - S.card) else 0 else 0) =
      ∑ S ∈ Zset.powerset with S.card ≤ k, (-1 : ℝ) ^ (k - S.card) := by
    rw [Finset.sum_filter]
    trans ∑ S ∈ Zset.powerset,
        (if S.card ≤ k then if ∀ j ∈ S, z j = true then (-1 : ℝ) ^ (k - S.card) else 0 else 0)
    · refine (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _))
        fun S _ hnot => ?_).symm
      have hnot_all : ¬ ∀ j ∈ S, z j = true := fun hall =>
        hnot (Finset.mem_powerset.mpr fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩)
      simp [hnot_all]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hall : ∀ j ∈ S, z j = true := fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hj)).2
      split_ifs <;> rfl
  rw [hsub_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))
    (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hfilter : (Zset.powerset.filter (fun S => S.card ≤ k)).filter (fun S => S.card = s) =
      Zset.powersetCard s := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hsle⟩, h2⟩
  rw [hfilter, Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rfl

/-- Probability-distribution multilinearity for `sherstovPoly k`:
if `∑ a, w j a = 1` for every `j`, then
`∑ x, (∏ j, w j (x j)) * sherstovPoly k (fun j => z j (x j)) =
  sherstovPoly k (fun j => ∑ a, w j a * z j a)`. -/
lemma sherstovPoly_expect_prob {m k : ℕ} {α : Type*} [Fintype α]
    (w : Fin m → α → ℝ) (hw : ∀ j, ∑ a : α, w j a = 1) (z : Fin m → α → ℝ) :
    ∑ x : Fin m → α, (∏ j : Fin m, w j (x j)) * sherstovPoly k (fun j => z j (x j)) =
      sherstovPoly k (fun j => ∑ a : α, w j a * z j a) := by
  simp only [sherstovPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hfactor : ∀ S : Finset (Fin m),
      ∑ x : Fin m → α, (∏ j : Fin m, w j (x j)) *
          ((Nat.factorial k : ℝ) * ((-1 : ℝ) ^ (k - S.card) *
            ∏ j ∈ S, ((1 - z j (x j)) / 2))) =
        (Nat.factorial k : ℝ) * ((-1 : ℝ) ^ (k - S.card) *
          ∏ j ∈ S, ((1 - ∑ a : α, w j a * z j a) / 2)) := by
    intro S
    have h1 : ∀ x : Fin m → α,
        (∏ j : Fin m, w j (x j)) *
          ((Nat.factorial k : ℝ) * ((-1 : ℝ) ^ (k - S.card) *
            ∏ j ∈ S, ((1 - z j (x j)) / 2))) =
        (Nat.factorial k : ℝ) * (-1 : ℝ) ^ (k - S.card) *
          ∏ j : Fin m, (w j (x j) * (if j ∈ S then (1 - z j (x j)) / 2 else 1)) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_ite_mem Finset.univ S, Finset.univ_inter]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin m) (a : α) =>
      w j a * (if j ∈ S then (1 - z j a) / 2 else 1))]
    rw [mul_assoc]
    congr 2
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
    have hA : ∏ j ∈ Finset.univ.filter (fun j => j ∈ S),
        ∑ a : α, w j a * (if j ∈ S then (1 - z j a) / 2 else 1) =
        ∏ j ∈ S, ((1 - ∑ a : α, w j a * z j a) / 2) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceIte]
      have hdiv : (∑ a : α, w j a * (1 / 2 : ℝ) - ∑ a : α, w j a * (z j a / 2)) =
          (1 - ∑ a : α, w j a * z j a) / 2 := by
        have h1 : ∑ a : α, w j a * (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
          rw [← Finset.sum_mul, hw j, one_mul]
        have h2 : ∑ a : α, w j a * (z j a / 2) = (∑ a : α, w j a * z j a) / 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, h2]; ring
      rw [← hdiv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hB : ∏ j ∈ Finset.univ.filter (fun j => j ∉ S),
        ∑ a : α, w j a * (if j ∈ S then (1 - z j a) / 2 else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2, hw j]
    rw [hA, hB, mul_one]
  refine Finset.sum_congr rfl fun S _ => ?_
  have := hfactor S
  simp_rw [← mul_assoc] at this ⊢
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

/-- **Lemma 3.3** (`l:sherstov-polynomial`, `sbqp-lower-bound.tex:73-83`):
for every even `k : ℕ`, `m : ℕ`, `z : Fin m → ℝ` in `[-1, 1]^m`, and `η ∈ [0, 1)`:
1. `0 ≤ sherstovPoly k z`,
2. `sherstovPoly k (fun _ => 1 - 2 * η) ≤ sherstovPoly k (fun _ => 1) * (1 - η)^m *
   (1 + η^{k+1}/(1-η)^m * C(m, k+1))`. -/
theorem sherstov_polynomial {m k : ℕ} (hk : Even k) :
    (∀ z : Fin m → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) → 0 ≤ sherstovPoly k z) ∧
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      sherstovPoly k (fun _ : Fin m => 1 - 2 * η) ≤
        sherstovPoly k (fun _ : Fin m => (1 : ℝ)) * (1 - η) ^ m *
          (1 + η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ))) := by
  have hbool_nonneg : ∀ y : BitString m, 0 ≤ sherstovPoly k (fun j => signVal (y j)) := by
    intro y
    rw [sherstovPoly_signVal]
    rcases Nat.eq_zero_or_pos (weight y) with hw0 | hwpos
    · rw [hw0]
      have hprod : ∏ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) =
          (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
        have h1 : ∀ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
          fun i _ => by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Nat.card_Icc, show k + 1 - 1 = k by omega]
        congr 1
        have hfac : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (Nat.factorial n : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihn, Nat.factorial_succ]; push_cast; ring
        exact hfac k
      simp only [Nat.cast_zero]
      rw [hprod, hk.neg_one_pow, one_mul]
      positivity
    · by_cases hwk : weight y ≤ k
      · have hmem : weight y ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hwpos, hwk⟩
        rw [Finset.prod_eq_zero hmem (sub_self _)]
      · refine Finset.prod_nonneg fun i hi => ?_
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
        have : (i : ℝ) ≤ (weight y : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
  constructor
  · intro z hz
    let w : Fin m → Bool → ℝ := fun j b => if b then (1 - z j) / 2 else (1 + z j) / 2
    have hw_prob : ∀ j, ∑ b : Bool, w j b = 1 := fun j => by simp [w]; ring
    have hw_nn : ∀ j b, 0 ≤ w j b := fun j b => by
      cases b <;> simp [w] <;> linarith [(hz j).1, (hz j).2]
    have hmean : ∀ j, ∑ b : Bool, w j b * signVal b = z j := fun j => by
      simp [w, signVal]; ring
    have hexp := sherstovPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
    simp_rw [hmean] at hexp
    rw [← hexp]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hw_nn j (y j)) (hbool_nonneg y)
  · intro η hη0 hη1
    let w : Fin m → Bool → ℝ := fun _ b => if b then η else 1 - η
    have hw_prob : ∀ j, ∑ b : Bool, w j b = 1 := fun _ => by simp [w]
    have hmean : ∀ j, ∑ b : Bool, w j b * signVal b = 1 - 2 * η := fun _ => by
      simp [w, signVal]; ring
    have hexp := sherstovPoly_expect_prob (k := k) w hw_prob (fun _ b => signVal b)
    simp_rw [hmean] at hexp
    rw [← hexp]
    have hp1 : sherstovPoly k (fun _ : Fin m => (1 : ℝ)) = (Nat.factorial k : ℝ) := by
      have h0 := sherstovPoly_signVal (m := m) (k := k) (fun _ => false)
      have hw0 : weight (fun _ : Fin m => false) = 0 := by simp [weight]
      simp only [signVal_false] at h0
      rw [h0, hw0]
      simp only [Nat.cast_zero]
      have h1 : ∀ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
        fun i _ => by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul]
      have hfac : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (Nat.factorial n : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.prod_insert (by simp), ihn, Nat.factorial_succ]; push_cast; ring
      exact hfac k
    have hprod_w : ∀ y : BitString m,
        ∏ j : Fin m, w j (y j) = η ^ weight y * (1 - η) ^ (m - weight y) := by
      intro y
      have hcard : #{j : Fin m | y j = false} = m - weight y := by
        simpa [Fintype.card_fin] using card_filter_eq_false_eq_card_sub_weight y
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => y j = true)]
      have hA : ∏ j ∈ Finset.univ.filter (fun j => y j = true), w j (y j) = η ^ weight y := by
        trans ∏ _j ∈ Finset.univ.filter (fun j => y j = true), η
        · exact Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
        · rw [Finset.prod_const]; rfl
      have hB : ∏ j ∈ Finset.univ.filter (fun j => ¬ y j = true), w j (y j) =
          (1 - η) ^ (m - weight y) := by
        have hnot : Finset.univ.filter (fun j : Fin m => ¬ y j = true) =
            Finset.univ.filter (fun j : Fin m => y j = false) := by ext j; simp
        rw [hnot]
        trans ∏ _j ∈ Finset.univ.filter (fun j => y j = false), (1 - η)
        · exact Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_filter.mp hj).2]
        · rw [Finset.prod_const, hcard]
      rw [hA, hB]
    simp_rw [hprod_w, sherstovPoly_signVal]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := weight)
      (t := Finset.range (m + 1))
      (fun y _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using weight_le (x := y))))]
    have hgroup : ∀ s ∈ Finset.range (m + 1),
        ∑ y ∈ Finset.univ.filter (fun y : BitString m => weight y = s),
          η ^ weight y * (1 - η) ^ (m - weight y) *
            ∏ i ∈ Finset.Icc 1 k, ((weight y : ℝ) - (i : ℝ)) =
        (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
          ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) := by
      intro s _
      rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const]
      have hcard_s : #{y : BitString m | weight y = s} = Nat.choose m s := by
        let e : {y : BitString m // weight y = s} ≃ {S : Finset (Fin m) // S.card = s} :=
          { toFun := fun ⟨y, hy⟩ => ⟨Finset.univ.filter fun j => y j = true, hy⟩
            invFun := fun ⟨S, hS⟩ => ⟨fun j => decide (j ∈ S), by
              simp only [weight]; convert hS; ext j; simp⟩
            left_inv := fun ⟨y, _⟩ => by apply Subtype.ext; funext j; simp
            right_inv := fun ⟨S, _⟩ => by apply Subtype.ext; ext j; simp }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype]
        have hset : (Finset.univ.filter fun S : Finset (Fin m) => S.card = s) =
            (Finset.univ : Finset (Fin m)).powersetCard s := by
          ext S; simp [Finset.mem_powersetCard]
        rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_s, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl hgroup]
    have hsplit : ∑ s ∈ Finset.range (m + 1),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) =
        (Nat.factorial k : ℝ) * (1 - η) ^ m +
        ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun s => k + 1 ≤ s),
        add_comm]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          Nat.cast_zero]
        have h1 : ∀ i ∈ Finset.Icc 1 k, ((0 : ℝ) - (i : ℝ)) = (-1 : ℝ) * (i : ℝ) :=
          fun i _ => by ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
          show k + 1 - 1 = k by omega, hk.neg_one_pow, one_mul]
        have hfac : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (Nat.factorial n : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihn, Nat.factorial_succ]; push_cast; ring
        rw [hfac k]; ring
      · intro s hs hs0
        have hsk : s ≤ k := by have := (Finset.mem_filter.mp hs).2; omega
        have hmem : s ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs0, hsk⟩
        rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
      · intro h0; exfalso; apply h0
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), by omega⟩
    rw [hsplit, hp1]
    have htail : ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) ≤
        (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := by
      have hterm_le : ∀ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
          (Nat.choose m s : ℝ) * η ^ s * (1 - η) ^ (m - s) *
            ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) ≤
          (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
            ((Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) * η ^ (s - (k + 1)) *
              (1 - η) ^ (m - (k + 1) - (s - (k + 1)))) := by
        intro s hs
        have hsk : k + 1 ≤ s := (Finset.mem_filter.mp hs).2
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        have hfall_eq : ∏ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) =
            (Nat.factorial k : ℝ) * (Nat.choose (s - 1) k : ℝ) := by
          have h1 : ∀ i ∈ Finset.Icc 1 k, ((s : ℝ) - (i : ℝ)) = ((s - i : ℕ) : ℝ) := fun i hi => by
            have := (Finset.mem_Icc.mp hi).2; rw [Nat.cast_sub (by omega)]
          rw [Finset.prod_congr rfl h1, ← Nat.cast_prod]
          have hnat : (∏ i ∈ Finset.Icc 1 k, (s - i)) = Nat.factorial k * Nat.choose (s - 1) k := by
            have hdesc := Nat.descFactorial_eq_factorial_mul_choose (s - 1) k
            have hprod_desc : ∀ r : ℕ, r + 1 ≤ s →
                ∏ i ∈ Finset.Icc 1 r, (s - i) = (s - 1).descFactorial r := by
              intro r
              induction r with
              | zero => intro _; simp
              | succ r ihr =>
                intro hr
                rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
                rw [Finset.prod_insert (by simp), ihr (by omega), Nat.descFactorial_succ,
                  show s - 1 - r = s - (r + 1) by omega, mul_comm]
            rw [hprod_desc k hsk, hdesc, mul_comm]
          exact_mod_cast hnat
        have hchoose_id : (s : ℝ) * (Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ) =
            ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) *
              (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) := by
          have hnat : s * Nat.choose m s * Nat.choose (s - 1) k =
              (k + 1) * Nat.choose m (k + 1) * Nat.choose (m - (k + 1)) (s - (k + 1)) := by
            have h1 : s * Nat.choose (s - 1) k = (k + 1) * Nat.choose s (k + 1) := by
              have hcm := Nat.choose_mul (n := s) (k := k + 1) (s := 1) (by omega)
              simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hcm
              linarith
            have h2 := Nat.choose_mul (n := m) (k := s) (s := k + 1) hsk
            calc s * Nat.choose m s * Nat.choose (s - 1) k
                = Nat.choose m s * (s * Nat.choose (s - 1) k) := by ring
              _ = Nat.choose m s * ((k + 1) * Nat.choose s (k + 1)) := by rw [h1]
              _ = (k + 1) * (Nat.choose m s * Nat.choose s (k + 1)) := by ring
              _ = (k + 1) * (Nat.choose m (k + 1) * Nat.choose (m - (k + 1)) (s - (k + 1))) := by
                  rw [h2]
              _ = (k + 1) * Nat.choose m (k + 1) * Nat.choose (m - (k + 1)) (s - (k + 1)) := by ring
          exact_mod_cast hnat
        have hchoose_le : (Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ) ≤
            (Nat.choose m (k + 1) : ℝ) * (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) := by
          have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
          have hk1s : ((k + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hsk
          have hmul : (s : ℝ) * ((Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ)) ≤
              (s : ℝ) * ((Nat.choose m (k + 1) : ℝ) *
                (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ)) := by
            rw [← mul_assoc, hchoose_id, mul_assoc]
            exact mul_le_mul_of_nonneg_right hk1s (by positivity)
          exact le_of_mul_le_mul_left hmul hspos
        rw [hfall_eq, show η ^ s = η ^ (k + 1) * η ^ (s - (k + 1)) by
          rw [← pow_add, Nat.add_sub_of_le hsk], show m - (k + 1) - (s - (k + 1)) = m - s by omega]
        calc (Nat.choose m s : ℝ) * (η ^ (k + 1) * η ^ (s - (k + 1))) * (1 - η) ^ (m - s) *
              ((Nat.factorial k : ℝ) * (Nat.choose (s - 1) k : ℝ))
            = (Nat.factorial k : ℝ) * η ^ (k + 1) *
                ((Nat.choose m s : ℝ) * (Nat.choose (s - 1) k : ℝ)) *
                (η ^ (s - (k + 1)) * (1 - η) ^ (m - s)) := by ring
          _ ≤ (Nat.factorial k : ℝ) * η ^ (k + 1) *
                ((Nat.choose m (k + 1) : ℝ) * (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ)) *
                (η ^ (s - (k + 1)) * (1 - η) ^ (m - s)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hchoose_le (by positivity))
                (mul_nonneg (pow_nonneg hη0 _) (pow_nonneg (by linarith) _))
          _ = _ := by ring
      calc ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s), _
          ≤ ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
              (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
                ((Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) * η ^ (s - (k + 1)) *
                  (1 - η) ^ (m - (k + 1) - (s - (k + 1)))) :=
            Finset.sum_le_sum hterm_le
        _ = (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) *
              ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s),
                (Nat.choose (m - (k + 1)) (s - (k + 1)) : ℝ) * η ^ (s - (k + 1)) *
                  (1 - η) ^ (m - (k + 1) - (s - (k + 1))) := (Finset.mul_sum _ _ _).symm
        _ ≤ (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hkm : k + 1 ≤ m
            · have hsum_bin : ∑ j ∈ Finset.range (m - (k + 1) + 1),
                  (Nat.choose (m - (k + 1)) j : ℝ) * η ^ j * (1 - η) ^ (m - (k + 1) - j) = 1 := by
                have h := add_pow η (1 - η) (m - (k + 1))
                simp only [add_sub_cancel, one_pow] at h
                exact (Finset.sum_congr rfl fun j _ => by ring).trans h.symm
              refine (le_of_eq (Finset.sum_bij (fun s _ => s - (k + 1)) ?_ ?_ ?_ ?_)).trans_eq
                hsum_bin
              · intro s hs
                have h1 := (Finset.mem_filter.mp hs).2
                have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
                exact Finset.mem_range.mpr (by omega)
              · intro a ha b hb h
                have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
              · intro j hj
                have hjlt := Finset.mem_range.mp hj
                exact ⟨j + (k + 1),
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
              · intro _ _; rfl
            · have hemp : (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s) = ∅ := by
                ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
                  iff_false]; omega
              rw [hemp, Finset.sum_empty]; norm_num
        _ = (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := mul_one _
    have hpos : 0 < (1 - η) ^ m := pow_pos (by linarith) m
    calc (Nat.factorial k : ℝ) * (1 - η) ^ m +
          ∑ s ∈ (Finset.range (m + 1)).filter (fun s => k + 1 ≤ s), _
        ≤ (Nat.factorial k : ℝ) * (1 - η) ^ m +
          (Nat.factorial k : ℝ) * η ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) := by linarith
      _ = (Nat.factorial k : ℝ) * (1 - η) ^ m *
          (1 + η ^ (k + 1) / (1 - η) ^ m * (Nat.choose m (k + 1) : ℝ)) := by
          field_simp [hpos.ne']

end Papers.arxiv_2607_08888
