module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.CutoffDimension
public import Papers.arxiv_2606_14698.Defs
public import Papers.arxiv_2606_14698.FlatBranchBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2606_14698.FlatMinimizers
import Papers.arxiv_2606_14698.RolleCounting

/-!
# Flat Regime $\ell^p$ Inequality (Theorem 6), Proposition 7, and Entropy Inequality (Theorem 5)

This module completes the flat pyramid formalization from Section 3 (`flat.tex`, lines 166–280)
and Section 1 (`main.tex`, lines 211–267) of `arXiv:2606.14698v1` (*Resolving the Edge of a Quantum
Pyramid* by Alvan Arulandu) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_14698.flat_lt_one_k0_ge_two`,
  `Papers.arxiv_2606_14698.flat_lt_one_k0_eq_one`,
  `Papers.arxiv_2606_14698.flat_gt_one_k0_ge_two`,
  `Papers.arxiv_2606_14698.flat_gt_one_k0_eq_one`: Lemmas 3.7–3.10 reducing the `k₂ = 1`
  families to `2 ^ (1 - α)` and `flatAsymBranch d α` with sharp equality characterizations.
- `Papers.arxiv_2606_14698.flat_three_two_lpPow_eq`: exceptional constancy `lpPow 2 x = 1 / 2`
  on `flatSphere 3`.
- `Papers.arxiv_2606_14698.flat_main_min_bound`, `Papers.arxiv_2606_14698.flat_main_max_bound`,
  `Papers.arxiv_2606_14698.csInf_lpPow_flatSphere`,
  `Papers.arxiv_2606_14698.csSup_lpPow_flatSphere`, `Papers.arxiv_2606_14698.flat_main_eq_iff`,
  `Papers.arxiv_2606_14698.flat_lp_main`: Theorem 6, sharp $\ell^p$
  extremal bounds and complete equality characterization for all $d \ge 2$ and
  $\alpha \in (0, 1) \cup (1, \infty)$.
- `Papers.arxiv_2606_14698.flatEntropyBound`,
  `Papers.arxiv_2606_14698.flat_main_implies_flat_ineq`: Proposition 7 showing Theorem 6 implies
  Theorem 5 via the Rényi $\alpha \to 1^-$ limit and real-to-complex concavity.
- `Papers.arxiv_2606_14698.flat_entropy_ineq`,
  `Papers.arxiv_2606_14698.pairDiffVec_complex_attains_flat_entropy`,
  `flatAsymVec_complex_attains_flat_entropy`: Theorem 5 and sharp equality attainment.

## Source correspondence

- `flat.tex`: Lemmas 3.7–3.10 (lines 166–250) and Final Lemma
  (lines 252–280).
- `main.tex`: Theorem 5 (`\label{thm:flat-ineq}`, lines 211–219),
  Theorem 6 (`\label{thm:flat-main}`, lines 222–236), and Proposition 7 (lines 238–267).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped InnerProductSpace Topology

/-! ### Part 1: Block-Form Reductions (`lemma:a1/2_k0>=2` through `lemma:alpha>1_k2=1_k0=1`) -/

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = (f a + fun x ↦ ∑ i ∈ s, f i x) :=
        funext fun x ↦ Finset.sum_insert ha
      exact hfun ▸ Continuous.add (hf a) ih
  exact h Finset.univ

private lemma sum_sq_of_norm_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∑ j : Fin d, (x.ofLp j) ^ 2 = 1 := by
  rw [← one_pow 2, ← hx, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mem_flatSphere_of_isUpToPermNeg {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d) (hperm : IsUpToPermNeg x x') : x' ∈ flatSphere d := by
  rw [mem_flatSphere_iff] at hx ⊢
  refine ⟨hperm.symm.norm_eq.trans hx.1, ?_⟩
  have hsq := hperm.sq_realCoordSum_eq
  rw [hx.2, zero_pow two_ne_zero] at hsq
  exact sq_eq_zero_iff.1 hsq.symm

private lemma block_split_sum {d k₀ : ℕ} (hkd : k₀ ≤ d) (s₀ s₁ s₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hform : ∀ i : Fin d, x.ofLp i = if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂)
    (F : ℝ → ℝ) :
    let b : Fin (d - k₀) → ℝ := fun t ↦ if t.1 + 1 < d - k₀ then s₁ else s₂
    (∑ i : Fin d, F (x.ofLp i)) = (k₀ : ℝ) * F (-s₀) + ∑ t : Fin (d - k₀), F (b t) := by
  intro b
  let m := d - k₀
  have hsum_k : k₀ + m = d := Nat.add_sub_of_le hkd
  let e : Fin k₀ ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr hsum_k)
  rw [← Equiv.sum_comp e fun i ↦ F (x.ofLp i), Fintype.sum_sum_type]
  have hL : (∑ i : Fin k₀, F (x.ofLp (e (Sum.inl i)))) = (k₀ : ℝ) * F (-s₀) := by
    have heach : ∀ i : Fin k₀, x.ofLp (e (Sum.inl i)) = -s₀ := fun i ↦ by
      rw [hform]
      have hlt : (e (Sum.inl i)).1 < k₀ := by simp [e, finSumFinEquiv_apply_left]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : (∑ t : Fin m, F (x.ofLp (e (Sum.inr t)))) = ∑ t : Fin m, F (b t) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hval : (e (Sum.inr t)).1 = k₀ + t.1 := by simp [e, finSumFinEquiv_apply_right]
    have hnot : ¬(e (Sum.inr t)).1 < k₀ := Nat.not_lt.mpr (by rw [hval]; exact Nat.le_add_right _ _)
    rw [hform, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hlt_iff : (e (Sum.inr t)).1 + 1 < d ↔ t.1 + 1 < m := by rw [hval]; dsimp [m]; omega
    by_cases ht : t.1 + 1 < m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlt_iff.2 ht) h]
      dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mt hlt_iff.1 ht)]
      dsimp [b]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  rw [hL, hR]

private lemma isUpToPermNeg_flatAsymVec_of_k0_eq_pred {d : ℕ} (hd : 2 ≤ d)
    {s₀ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₂ : 0 < s₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i = if i.1 < d - 1 then -s₀ else s₂) :
    IsUpToPermNeg x (flatAsymVec d hd) := by
  rw [mem_flatSphere_iff] at hx
  have hx_sum : ∑ i : Fin d, x.ofLp i = 0 := (realCoordSum_eq x).symm.trans hx.2
  have hx_sq : ∑ i : Fin d, (x.ofLp i) ^ 2 = 1 := sum_sq_of_norm_eq_one hx.1
  have hsum_eval : ∑ i : Fin d, x.ofLp i = ((d : ℝ) - 1) * (-s₀) + s₂ := by
    have h := block_split_sum (by omega : d - 1 ≤ d) s₀ s₂ s₂
      (fun i ↦ by rw [hform i]; split_ifs <;> rfl) id
    simp only [id_eq, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
    have h1 : d - (d - 1) = 1 := by omega
    rw [h1] at h
    simpa [Fin.sum_univ_one] using h
  have hsq_eval : ∑ i : Fin d, (x.ofLp i) ^ 2 = ((d : ℝ) - 1) * s₀ ^ 2 + s₂ ^ 2 := by
    have h := block_split_sum (by omega : d - 1 ≤ d) s₀ s₂ s₂
      (fun i ↦ by rw [hform i]; split_ifs <;> rfl) (· ^ 2)
    simp only [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, neg_sq] at h
    have h1 : d - (d - 1) = 1 := by omega
    rw [h1] at h
    simpa [Fin.sum_univ_one] using h
  have hs₂_eq : s₂ = ((d : ℝ) - 1) * s₀ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hs₀_sq : s₀ ^ 2 = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
    have hmul : (d : ℝ) * ((d : ℝ) - 1) * s₀ ^ 2 = 1 := by rw [hs₂_eq] at hsq_eval; linarith
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hs₀_val : s₀ = (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ := by
    have hsq : s₀ ^ 2 = ((Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) ^ 2 := by
      rw [hs₀_sq, inv_pow, Real.sq_sqrt (mul_nonneg hd0.le hd1.le)]
    exact (sq_eq_sq₀ hs₀.le (inv_nonneg.2 (Real.sqrt_nonneg _))).1 hsq
  have hs₂_val : s₂ = Real.sqrt (((d : ℝ) - 1) / d) := by
    have hsq : s₂ ^ 2 = (Real.sqrt (((d : ℝ) - 1) / d)) ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg hd1.le hd0.le), hs₂_eq, mul_pow, hs₀_sq]
      field_simp [hd0.ne', hd1.ne']
    exact (sq_eq_sq₀ hs₂.le (Real.sqrt_nonneg _)).1 hsq
  rw [isUpToPermNeg_iff]
  let i0 : Fin d := ⟨0, by omega⟩
  let il : Fin d := ⟨d - 1, by omega⟩
  have h0l : i0 ≠ il := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, il] at this; omega
  refine ⟨Equiv.swap i0 il, 1, Or.inl rfl, fun j ↦ ?_⟩
  rw [one_mul, hform j, flatAsymVec_apply]
  by_cases hj : j = il
  · subst hj
    have hnot : ¬il.1 < d - 1 := by dsimp [il]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Equiv.swap_apply_right, hs₂_val]
    simp [i0]
  · have hj_lt : j.1 < d - 1 := by
      have hjne : j.1 ≠ d - 1 := fun h ↦ hj (Fin.ext h)
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_lt h]
    by_cases hj0 : j = i0
    · subst hj0
      rw [Equiv.swap_apply_left]
      have hne0 : il.1 ≠ 0 := by dsimp [il]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, hs₀_val]
    · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj]
      have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, hs₀_val]

private lemma isUpToPermNeg_flatAsymVec_of_single_neg {d : ℕ} (hd : 2 ≤ d)
    {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i = if i.1 < 1 then -s₀ else s₁) :
    IsUpToPermNeg x (flatAsymVec d hd) := by
  rw [mem_flatSphere_iff] at hx
  have hx_sum : ∑ i : Fin d, x.ofLp i = 0 := (realCoordSum_eq x).symm.trans hx.2
  have hx_sq : ∑ i : Fin d, (x.ofLp i) ^ 2 = 1 := sum_sq_of_norm_eq_one hx.1
  have hsum_eval : ∑ i : Fin d, x.ofLp i = -s₀ + ((d : ℝ) - 1) * s₁ := by
    have h := block_split_sum (by omega : 1 ≤ d) s₀ s₁ s₁
      (fun i ↦ by rw [hform i]; split_ifs <;> rfl) id
    simp only [id_eq, Nat.cast_one, one_mul, ite_self] at h
    have hconst : ∑ t : Fin (d - 1), s₁ = ((d : ℝ) - 1) * s₁ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one]
    linarith
  have hsq_eval : ∑ i : Fin d, (x.ofLp i) ^ 2 = s₀ ^ 2 + ((d : ℝ) - 1) * s₁ ^ 2 := by
    have h := block_split_sum (by omega : 1 ≤ d) s₀ s₁ s₁
      (fun i ↦ by rw [hform i]; split_ifs <;> rfl) (· ^ 2)
    simp only [Nat.cast_one, one_mul, neg_sq, ite_self] at h
    have hconst : ∑ t : Fin (d - 1), s₁ ^ 2 = ((d : ℝ) - 1) * s₁ ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one]
    linarith
  have hs₀_eq : s₀ = ((d : ℝ) - 1) * s₁ := by linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hs₁_sq : s₁ ^ 2 = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
    have hmul : (d : ℝ) * ((d : ℝ) - 1) * s₁ ^ 2 = 1 := by rw [hs₀_eq] at hsq_eval; linarith
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hs₁_val : s₁ = (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ := by
    have hsq : s₁ ^ 2 = ((Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) ^ 2 := by
      rw [hs₁_sq, inv_pow, Real.sq_sqrt (mul_nonneg hd0.le hd1.le)]
    exact (sq_eq_sq₀ hs₁.le (inv_nonneg.2 (Real.sqrt_nonneg _))).1 hsq
  have hs₀_val : s₀ = Real.sqrt (((d : ℝ) - 1) / d) := by
    have hsq : s₀ ^ 2 = (Real.sqrt (((d : ℝ) - 1) / d)) ^ 2 := by
      rw [Real.sq_sqrt (div_nonneg hd1.le hd0.le), hs₀_eq, mul_pow, hs₁_sq]
      field_simp [hd0.ne', hd1.ne']
    exact (sq_eq_sq₀ hs₀.le (Real.sqrt_nonneg _)).1 hsq
  rw [isUpToPermNeg_iff]
  refine ⟨Equiv.refl _, -1, Or.inr rfl, fun j ↦ ?_⟩
  rw [Equiv.refl_apply, hform j, flatAsymVec_apply]
  by_cases hj : j.1 = 0
  · have hj1 : j.1 < 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      hs₀_val]
    ring
  · have hj1 : ¬j.1 < 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      hs₁_val]
    ring

private lemma block_u_bounds {d k₀ : ℕ} (hk0_ge : 1 ≤ k₀) (hk0_le : k₀ ≤ d - 1)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i = if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    let m := d - k₀
    let b : Fin m → ℝ := fun t ↦ if t.1 + 1 < m then s₁ else s₂
    let u : ℝ := (k₀ : ℝ) * s₀ ^ 2
    (∀ t : Fin m, 0 < b t) ∧
      (∑ t : Fin m, b t = (k₀ : ℝ) * s₀) ∧
      (∑ t : Fin m, b t ^ 2 = 1 - u) ∧
      (0 < u ∧ u < 1) ∧
      (1 / ((k₀ : ℝ) + 1) ≤ u ∧ u ≤ ((d : ℝ) - k₀) / d) := by
  intro m b u
  rw [mem_flatSphere_iff] at hx
  have hkd : k₀ ≤ d := by omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hb_pos : ∀ t : Fin m, 0 < b t := fun t ↦ by
    dsimp [b]; split_ifs
    · exact hs₁
    · exact hs₁.trans_le hs₁₂
  have hsum_b : ∑ t : Fin m, b t = (k₀ : ℝ) * s₀ := by
    have h0 : ∑ i : Fin d, x.ofLp i = 0 := (realCoordSum_eq x).symm.trans hx.2
    have hsp := block_split_sum hkd s₀ s₁ s₂ hform id
    simp only [id_eq] at hsp
    linarith
  have hsq_b : ∑ t : Fin m, b t ^ 2 = 1 - u := by
    have h1 : ∑ i : Fin d, (x.ofLp i) ^ 2 = 1 := sum_sq_of_norm_eq_one hx.1
    have hsp := block_split_sum hkd s₀ s₁ s₂ hform (· ^ 2)
    rw [neg_sq] at hsp
    dsimp [u]; linarith
  have hk0_pos : (0 : ℝ) < k₀ := by exact_mod_cast hk0_ge
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hu_pos : 0 < u := mul_pos hk0_pos (sq_pos_of_pos hs₀)
  have hu_lt1 : u < 1 := by
    have hpos_sum : 0 < ∑ t : Fin m, b t ^ 2 :=
      Finset.sum_pos (fun t _ ↦ sq_pos_of_pos (hb_pos t)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    linarith
  have hle_left : 1 / ((k₀ : ℝ) + 1) ≤ u := by
    have hsq_le : ∑ t : Fin m, b t ^ 2 ≤ (∑ t : Fin m, b t) ^ 2 := by
      have hcs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ le_refl (b t ^ 2)
      have hsq_nonneg : ∀ t : Fin m, 0 ≤ b t := fun t ↦ (hb_pos t).le
      clear hcs
      have hind : ∀ s : Finset (Fin m), ∑ t ∈ s, b t ^ 2 ≤ (∑ t ∈ s, b t) ^ 2 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
          have ha0 : 0 ≤ b a := hsq_nonneg a
          have hs0 : 0 ≤ ∑ t ∈ s, b t := Finset.sum_nonneg fun t _ ↦ hsq_nonneg t
          nlinarith
      exact hind Finset.univ
    have hku : (∑ t : Fin m, b t) ^ 2 = (k₀ : ℝ) * u := by
      rw [hsum_b]; dsimp [u]; ring
    have h1le : 1 ≤ ((k₀ : ℝ) + 1) * u := by linarith
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have hle_right : u ≤ ((d : ℝ) - k₀) / d := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) b
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [hsum_b, hsq_b, show (m : ℝ) = (d : ℝ) - k₀ by
      dsimp [m]; rw [Nat.cast_sub hkd]] at hcs
    have hku : ((k₀ : ℝ) * s₀) ^ 2 = (k₀ : ℝ) * u := by dsimp [u]; ring
    rw [hku] at hcs
    have hdu : (d : ℝ) * u ≤ (d : ℝ) - k₀ := by linarith
    exact (le_div_iff₀ hd_pos).2 (by linarith)
  exact ⟨hb_pos, hsum_b, hsq_b, ⟨hu_pos, hu_lt1⟩, ⟨hle_left, hle_right⟩⟩

private lemma k0_branch_concave_convex {d k₀ : ℕ} (hk0_ge : 1 ≤ k₀) (hk0_le : k₀ ≤ d - 1)
    (α u : ℝ) (hu : u ∈ Icc (1 / ((k₀ : ℝ) + 1)) (((d : ℝ) - k₀) / d)) :
    let g : ℝ → ℝ := fun t ↦ (k₀ : ℝ) ^ (1 - α) * t ^ α + (1 - t) ^ α
    g (1 / ((k₀ : ℝ) + 1)) = flatLeftBranch α k₀ ∧
      g (((d : ℝ) - k₀) / d) = flatRightBranch d α k₀ ∧
      (0 < α → α < 1 → min (flatLeftBranch α k₀) (flatRightBranch d α k₀) ≤ g u) ∧
      (1 < α → g u ≤ max (flatLeftBranch α k₀) (flatRightBranch d α k₀)) := by
  intro g
  have hk0_pos : (0 : ℝ) < k₀ := by exact_mod_cast hk0_ge
  have hk01_pos : (0 : ℝ) < (k₀ : ℝ) + 1 := by linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdk_pos : (0 : ℝ) < (d : ℝ) - k₀ := by
    have : (k₀ : ℝ) < d := by exact_mod_cast (by omega : k₀ < d)
    linarith
  have hleft_eq : g (1 / ((k₀ : ℝ) + 1)) = flatLeftBranch α k₀ := by
    dsimp [g]; rw [flatLeftBranch_apply]
    have h1m : 1 - 1 / ((k₀ : ℝ) + 1) = (k₀ : ℝ) / ((k₀ : ℝ) + 1) := by
      field_simp [hk01_pos.ne']; ring
    rw [h1m, Real.div_rpow zero_le_one hk01_pos.le, Real.one_rpow,
      Real.div_rpow hk0_pos.le hk01_pos.le]
    ring
  have hright_eq : g (((d : ℝ) - k₀) / d) = flatRightBranch d α k₀ := by
    dsimp [g]; rw [flatRightBranch_apply]
    have h1m : 1 - ((d : ℝ) - k₀) / d = (k₀ : ℝ) / d := by
      field_simp [hd_pos.ne']; ring
    rw [h1m, Real.div_rpow hdk_pos.le hd_pos.le, Real.div_rpow hk0_pos.le hd_pos.le,
      div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
    ring
  have hab : 1 / ((k₀ : ℝ) + 1) ≤ ((d : ℝ) - k₀) / d := hu.1.trans hu.2
  have ha0 : 0 ≤ 1 / ((k₀ : ℝ) + 1) := by positivity
  have hb1 : ((d : ℝ) - k₀) / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
  refine ⟨hleft_eq, hright_eq, fun hα0 hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · have hconc1 : ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ (k₀ : ℝ) ^ (1 - α) * t ^ α) :=
      (Real.concaveOn_rpow hα0.le hα1.le).smul (Real.rpow_nonneg hk0_pos.le _)
    have hconc2 : ConcaveOn ℝ (Icc 0 1) (fun t : ℝ ↦ (1 - t) ^ α) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hmemx : 1 - x ∈ Ici (0 : ℝ) := sub_nonneg.2 hx.2
      have hmemy : 1 - y ∈ Ici (0 : ℝ) := sub_nonneg.2 hy.2
      have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
        linear_combination -hab
      have hcc := (Real.concaveOn_rpow hα0.le hα1.le).2 hmemx hmemy ha hb hab
      simp only [smul_eq_mul] at hcc ⊢
      rwa [← hlin] at hcc
    have hconc : ConcaveOn ℝ (Icc 0 1) g :=
      (hconc1.subset (Icc_subset_Ici_self) (convex_Icc 0 1)).add hconc2
    rw [← hleft_eq, ← hright_eq]
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hua : u = 1 / ((k₀ : ℝ) + 1) := le_antisymm (hu.2.trans_eq heq.symm) hu.1
      rw [hua, heq, min_self]
    · set a := 1 / ((k₀ : ℝ) + 1)
      set b := ((d : ℝ) - k₀) / d
      let θ : ℝ := (b - u) / (b - a)
      let η : ℝ := (u - a) / (b - a)
      have hba : 0 < b - a := sub_pos.2 hlt
      have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.2 hu.2) hba.le
      have hη : 0 ≤ η := div_nonneg (sub_nonneg.2 hu.1) hba.le
      have hsum1 : θ + η = 1 := by dsimp [θ, η]; field_simp [hba.ne']; ring
      have hcomb : θ • a + η • b = u := by
        change θ * a + η * b = u
        dsimp [θ, η]; field_simp [hba.ne']; ring
      have hle := hconc.2 ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab, hb1⟩ hθ hη hsum1
      rw [hcomb] at hle
      have hmin : min (g a) (g b) = (θ + η) * min (g a) (g b) := by rw [hsum1, one_mul]
      calc min (g a) (g b) = θ * min (g a) (g b) + η * min (g a) (g b) := by linarith
        _ ≤ θ * g a + η * g b := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
        _ ≤ g u := hle
  · have hconv1 : ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ (k₀ : ℝ) ^ (1 - α) * t ^ α) :=
      (convexOn_rpow hα1.le).smul (Real.rpow_nonneg hk0_pos.le _)
    have hconv2 : ConvexOn ℝ (Icc 0 1) (fun t : ℝ ↦ (1 - t) ^ α) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hmemx : 1 - x ∈ Ici (0 : ℝ) := sub_nonneg.2 hx.2
      have hmemy : 1 - y ∈ Ici (0 : ℝ) := sub_nonneg.2 hy.2
      have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
        linear_combination -hab
      have hcv := (convexOn_rpow hα1.le).2 hmemx hmemy ha hb hab
      simp only [smul_eq_mul] at hcv ⊢
      rwa [← hlin] at hcv
    have hconv : ConvexOn ℝ (Icc 0 1) g :=
      (hconv1.subset (Icc_subset_Ici_self) (convex_Icc 0 1)).add hconv2
    rw [← hleft_eq, ← hright_eq]
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hua : u = 1 / ((k₀ : ℝ) + 1) := le_antisymm (hu.2.trans_eq heq.symm) hu.1
      rw [hua, heq, max_self]
    · set a := 1 / ((k₀ : ℝ) + 1)
      set b := ((d : ℝ) - k₀) / d
      let θ : ℝ := (b - u) / (b - a)
      let η : ℝ := (u - a) / (b - a)
      have hba : 0 < b - a := sub_pos.2 hlt
      have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.2 hu.2) hba.le
      have hη : 0 ≤ η := div_nonneg (sub_nonneg.2 hu.1) hba.le
      have hsum1 : θ + η = 1 := by dsimp [θ, η]; field_simp [hba.ne']; ring
      have hcomb : θ • a + η • b = u := by
        change θ * a + η * b = u
        dsimp [θ, η]; field_simp [hba.ne']; ring
      have hle := hconv.2 ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab, hb1⟩ hθ hη hsum1
      rw [hcomb] at hle
      have hmax : (θ + η) * max (g a) (g b) = max (g a) (g b) := by rw [hsum1, one_mul]
      calc g u ≤ θ * g a + η * g b := hle
        _ ≤ θ * max (g a) (g b) + η * max (g a) (g b) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = max (g a) (g b) := by linarith

private lemma k0_rpow_u_eq {k₀ : ℕ} (hk0 : 1 ≤ k₀) {s₀ α : ℝ} (hs₀ : 0 < s₀) :
    (k₀ : ℝ) * s₀ ^ (2 * α) = (k₀ : ℝ) ^ (1 - α) * ((k₀ : ℝ) * s₀ ^ 2) ^ α := by
  have hk0_pos : (0 : ℝ) < k₀ := by exact_mod_cast hk0
  rw [Real.mul_rpow hk0_pos.le (sq_nonneg s₀), ← Real.rpow_natCast s₀ 2,
    ← Real.rpow_mul hs₀.le]
  push_cast
  rw [← mul_assoc, ← Real.rpow_add hk0_pos, sub_add_cancel, Real.rpow_one]

/-- Lemma 3.7 (`\label{lemma:a1/2_k0>=2}`, `flat.tex:166-208`): for `α ∈ (1/2, 1)`, `4 ≤ d`,
any `x ∈ flatSphere d` with `k₂ = 1` block form and `2 ≤ k₀ ≤ d - 1` satisfies
`min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ lpPow α x`, and equality forces `k₀ = d - 1` and
`IsUpToPermNeg x (flatAsymVec d _)`. -/
theorem flat_lt_one_k0_ge_two {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) {d k₀ : ℕ}
    (hd : 4 ≤ d) (hk0_ge : 2 ≤ k₀) (hk0_le : k₀ ≤ d - 1) {s₀ s₁ s₂ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i =
      if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ lpPow α x ∧
      (lpPow α x = min (2 ^ (1 - α)) (flatAsymBranch d α) →
        k₀ = d - 1 ∧ IsUpToPermNeg x (flatAsymVec d (by omega))) := by
  have hkd : k₀ ≤ d := by omega
  let m := d - k₀
  let b : Fin m → ℝ := fun t ↦ if t.1 + 1 < m then s₁ else s₂
  let u : ℝ := (k₀ : ℝ) * s₀ ^ 2
  obtain ⟨hb_pos, _, hsq_b, ⟨_, _⟩, hu_mem⟩ :=
    block_u_bounds (by omega : 1 ≤ k₀) hk0_le hs₀ hs₁ hs₁₂ hx hform
  have hlp_eq : lpPow α x = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin m, b t ^ (2 * α) := by
    rw [lpPow_eq]
    have hsp := block_split_sum hkd s₀ s₁ s₂ hform (fun r ↦ |r| ^ (2 * α))
    rw [hsp, abs_neg, abs_of_pos hs₀]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
  have h2α_pos : 0 < 2 * α := by linarith
  have h2α_lt2 : 2 * α < 2 := by linarith
  have hanti : (∑ t : Fin m, (b t) ^ 2) ^ α ≤ ∑ t : Fin m, (b t) ^ (2 * α) := by
    have hlp := lp_norm_antitone b h2α_pos h2α_lt2
    have habs2 : ∑ t : Fin m, |b t| ^ (2 : ℝ) = ∑ t : Fin m, (b t) ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t), Real.rpow_two]
    have habs2α : ∑ t : Fin m, |b t| ^ (2 * α) = ∑ t : Fin m, (b t) ^ (2 * α) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
    rw [habs2, habs2α] at hlp
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) hlp h2α_pos.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb_pos _).le _),
      one_div_mul_cancel h2α_pos.ne', Real.rpow_one, show (1 / 2 : ℝ) * (2 * α) = α by ring]
      at hpow
    exact hpow
  have hk_neg_eq : (k₀ : ℝ) * s₀ ^ (2 * α) = (k₀ : ℝ) ^ (1 - α) * u ^ α :=
    k0_rpow_u_eq (by omega) hs₀
  have hconc := (k0_branch_concave_convex (by omega : 1 ≤ k₀) hk0_le α u hu_mem).2.2.1
    (by linarith) hα1
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
  have hd_cast4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk0_cast2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0_ge
  have hk0_cast_le : (k₀ : ℝ) ≤ (d : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hk0_le
  have hleft_ge := flatLeftBranch_ge_min hd_cast (α := α) hα hα1
    ⟨by linarith, hk0_cast_le⟩
  have hright_ge := flatRightBranch_ge_min hd_cast4 (α := α) hα hα1
    ⟨hk0_cast2, hk0_cast_le⟩
  have hmin_le : min (2 ^ (1 - α)) (flatAsymBranch d α) ≤
      (k₀ : ℝ) ^ (1 - α) * u ^ α + (1 - u) ^ α :=
    (le_min hleft_ge hright_ge).trans hconc
  have hbound : min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ lpPow α x := by
    rw [hlp_eq, hk_neg_eq]; linarith [hsq_b ▸ hanti]
  refine ⟨hbound, fun heq ↦ ?_⟩
  have hk0_pred : k₀ = d - 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
    have hne_eq : (∑ t : Fin m, |b t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≠
        (∑ t : Fin m, |b t| ^ (2 * α)) ^ (1 / (2 * α)) := by
      intro heq_lp
      have huniq := (lp_norm_eq_iff b h2α_pos h2α_lt2).1 heq_lp
      exact h01 (huniq i0 i1 (hb_pos i0).ne' (hb_pos i1).ne')
    have hlt_lp : (∑ t : Fin m, |b t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) <
        (∑ t : Fin m, |b t| ^ (2 * α)) ^ (1 / (2 * α)) :=
      lt_of_le_of_ne (lp_norm_antitone b h2α_pos h2α_lt2) hne_eq
    have hlt_pow := Real.rpow_lt_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      hlt_lp h2α_pos
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel h2α_pos.ne', Real.rpow_one, show (1 / 2 : ℝ) * (2 * α) = α by ring]
      at hlt_pow
    have habs2 : ∑ t : Fin m, |b t| ^ (2 : ℝ) = ∑ t : Fin m, (b t) ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t), Real.rpow_two]
    have habs2α : ∑ t : Fin m, |b t| ^ (2 * α) = ∑ t : Fin m, (b t) ^ (2 * α) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
    rw [habs2, habs2α, hsq_b] at hlt_pow
    linarith
  subst hk0_pred
  refine ⟨rfl, isUpToPermNeg_flatAsymVec_of_k0_eq_pred (by omega) hs₀ (hs₁.trans_le hs₁₂) hx ?_⟩
  intro i
  rw [hform i]
  by_cases hi : i.1 < d - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · have hnot : ¬i.1 + 1 < d := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma k0_eq_one_lpPow_eq {α : ℝ} {d : ℕ} (hd : 3 ≤ d) {s₀ s₁ s₂ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i =
      if i.1 < 1 then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    lpPow α x = flatSingleNegBranch d α (s₂ / s₁) := by
  rw [mem_flatSphere_iff] at hx
  let t : ℝ := s₂ / s₁
  have ht1 : 1 ≤ t := (one_le_div hs₁).2 hs₁₂
  have hs₂_eq : s₂ = t * s₁ := (div_mul_cancel₀ s₂ hs₁.ne').symm
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm_eq : ((d - 1 : ℕ) : ℝ) - 1 = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hsum_pos : ∀ (F : ℝ → ℝ),
      (∑ j : Fin (d - 1), F (if j.1 + 1 < d - 1 then s₁ else s₂)) =
        F s₂ + ((d : ℝ) - 2) * F s₁ := fun F ↦ by
    let il : Fin (d - 1) := ⟨d - 2, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il)]
    have hil : (if il.1 + 1 < d - 1 then s₁ else s₂) = s₂ := by
      dsimp [il]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hrest : ∀ j ∈ Finset.univ.erase il,
        F (if j.1 + 1 < d - 1 then s₁ else s₂) = F s₁ := fun j hj ↦ by
      have hjne : j.1 ≠ d - 2 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
      have hjlt : j.1 + 1 < d - 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]
    rw [hil, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d - 1), Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one]
    ring_nf
  have hs₀_eq : s₀ = ((d : ℝ) - 2 + t) * s₁ := by
    have h0 : ∑ i : Fin d, x.ofLp i = 0 := (realCoordSum_eq x).symm.trans hx.2
    have hsp := block_split_sum (by omega : 1 ≤ d) s₀ s₁ s₂ hform id
    simp only [id_eq, Nat.cast_one, one_mul] at hsp
    have hpos_id : ∑ j : Fin (d - 1), (if j.1 + 1 < d - 1 then s₁ else s₂) =
        s₂ + ((d : ℝ) - 2) * s₁ := hsum_pos id
    rw [hpos_id] at hsp
    have hlin : -s₀ + (s₂ + ((d : ℝ) - 2) * s₁) = 0 := by linarith
    rw [hs₂_eq] at hlin; linarith
  have hden_pos : 0 < ((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2 := by nlinarith
  have hs₁_sq : s₁ ^ 2 = (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2)⁻¹ := by
    have h1 : ∑ i : Fin d, (x.ofLp i) ^ 2 = 1 := sum_sq_of_norm_eq_one hx.1
    have hsp := block_split_sum (by omega : 1 ≤ d) s₀ s₁ s₂ hform (· ^ 2)
    simp only [Nat.cast_one, one_mul, neg_sq] at hsp
    rw [hsum_pos (· ^ 2)] at hsp
    have hsq1 : s₀ ^ 2 + (s₂ ^ 2 + ((d : ℝ) - 2) * s₁ ^ 2) = 1 := by linarith
    rw [hs₀_eq, hs₂_eq] at hsq1
    have hmul : (((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) * s₁ ^ 2 = 1 := by linarith
    exact eq_inv_of_mul_eq_one_right hmul
  have hs₀_pow : s₀ ^ (2 * α) = ((d : ℝ) - 2 + t) ^ (2 * α) * s₁ ^ (2 * α) := by
    rw [hs₀_eq, Real.mul_rpow (by linarith) hs₁.le]
  have hs₂_pow : s₂ ^ (2 * α) = t ^ (2 * α) * s₁ ^ (2 * α) := by
    rw [hs₂_eq, Real.mul_rpow (by linarith) hs₁.le]
  have hs₁_pow : s₁ ^ (2 * α) =
      ((((d : ℝ) - 2 + t) ^ 2 + ((d : ℝ) - 2) + t ^ 2) ^ α)⁻¹ := by
    rw [← Real.inv_rpow hden_pos.le, ← hs₁_sq, ← Real.rpow_natCast s₁ 2, ← Real.rpow_mul hs₁.le]
    push_cast; rfl
  have hlp_sp : lpPow α x = s₀ ^ (2 * α) + ((d : ℝ) - 2) * s₁ ^ (2 * α) + s₂ ^ (2 * α) := by
    rw [lpPow_eq]
    have hsp := block_split_sum (by omega : 1 ≤ d) s₀ s₁ s₂ hform (fun r ↦ |r| ^ (2 * α))
    simp only [Nat.cast_one, one_mul, abs_neg, abs_of_pos hs₀] at hsp
    rw [hsum_pos (fun r ↦ |r| ^ (2 * α)), abs_of_pos hs₁, abs_of_pos (hs₁.trans_le hs₁₂)] at hsp
    linarith
  rw [hlp_sp, hs₀_pow, hs₂_pow, show ((d : ℝ) - 2 + t) ^ (2 * α) * s₁ ^ (2 * α) +
    ((d : ℝ) - 2) * s₁ ^ (2 * α) + t ^ (2 * α) * s₁ ^ (2 * α) =
    (((d : ℝ) - 2 + t) ^ (2 * α) + ((d : ℝ) - 2) + t ^ (2 * α)) * s₁ ^ (2 * α) by ring,
    hs₁_pow, ← div_eq_mul_inv, flatSingleNegBranch_apply]

/-- Lemma 3.8 (`\label{lemma:alpha1/2_k0=1}`, `flat.tex:210-225`): for `α ∈ (1/2, 1)`, `3 ≤ d`,
any `x ∈ flatSphere d` with `k₀ = 1, k₂ = 1` block form satisfies
`lpPow α x = flatSingleNegBranch d α (s₂ / s₁) ≥ min (2 ^ (1 - α)) (flatAsymBranch d α)` and the
sharp equality characterization. -/
theorem flat_lt_one_k0_eq_one {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) {d : ℕ} (hd : 3 ≤ d)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i =
      if i.1 < 1 then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    lpPow α x = flatSingleNegBranch d α (s₂ / s₁) ∧
      min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ lpPow α x ∧
      (lpPow α x = min (2 ^ (1 - α)) (flatAsymBranch d α) ↔
        s₂ = s₁ ∧ flatAsymBranch d α ≤ 2 ^ (1 - α)) ∧
      (s₂ = s₁ → IsUpToPermNeg x (flatAsymVec d (by omega))) := by
  have hbranch := k0_eq_one_lpPow_eq (α := α) hd hs₀ hs₁ hs₁₂ hx hform
  have ht1 : 1 ≤ s₂ / s₁ := (one_le_div hs₁).2 hs₁₂
  refine ⟨hbranch, hbranch ▸ flatSingleNegBranch_ge_min hd hα hα1 ht1, ?_, fun h21 ↦ ?_⟩
  · rw [hbranch, flatSingleNegBranch_eq_min_iff hd hα hα1 ht1, div_eq_one_iff_eq hs₁.ne']
  · refine isUpToPermNeg_flatAsymVec_of_single_neg (by omega) hs₀ hs₁ hx fun i ↦ ?_
    rw [hform i]
    split_ifs <;> simp [h21]

/-- Lemma 3.9 (`\label{lemma:alpha>1_k2=1_k0>=2}`, `flat.tex:227-241`): for `1 < α`, `4 ≤ d`,
any `x ∈ flatSphere d` with `k₂ = 1` block form and `2 ≤ k₀ ≤ d - 1` satisfies
`lpPow α x ≤ max (2 ^ (1 - α)) (flatAsymBranch d α)`, and equality forces `k₀ = d - 1` and
`IsUpToPermNeg x (flatAsymVec d _)`. -/
theorem flat_gt_one_k0_ge_two {α : ℝ} (hα1 : 1 < α) {d k₀ : ℕ}
    (hd : 4 ≤ d) (hk0_ge : 2 ≤ k₀) (hk0_le : k₀ ≤ d - 1) {s₀ s₁ s₂ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i =
      if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    lpPow α x ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) ∧
      (lpPow α x = max (2 ^ (1 - α)) (flatAsymBranch d α) →
        k₀ = d - 1 ∧ IsUpToPermNeg x (flatAsymVec d (by omega))) := by
  have hkd : k₀ ≤ d := by omega
  let m := d - k₀
  let b : Fin m → ℝ := fun t ↦ if t.1 + 1 < m then s₁ else s₂
  let u : ℝ := (k₀ : ℝ) * s₀ ^ 2
  obtain ⟨hb_pos, _, hsq_b, ⟨_, _⟩, hu_mem⟩ :=
    block_u_bounds (by omega : 1 ≤ k₀) hk0_le hs₀ hs₁ hs₁₂ hx hform
  have hlp_eq : lpPow α x = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin m, b t ^ (2 * α) := by
    rw [lpPow_eq]
    have hsp := block_split_sum hkd s₀ s₁ s₂ hform (fun r ↦ |r| ^ (2 * α))
    rw [hsp, abs_neg, abs_of_pos hs₀]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
  have h2α_pos : 0 < 2 * α := by linarith
  have h2_lt_2α : (2 : ℝ) < 2 * α := by linarith
  have hanti : ∑ t : Fin m, (b t) ^ (2 * α) ≤ (∑ t : Fin m, (b t) ^ 2) ^ α := by
    have hlp := lp_norm_antitone b (by norm_num : (0 : ℝ) < 2) h2_lt_2α
    have habs2 : ∑ t : Fin m, |b t| ^ (2 : ℝ) = ∑ t : Fin m, (b t) ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t), Real.rpow_two]
    have habs2α : ∑ t : Fin m, |b t| ^ (2 * α) = ∑ t : Fin m, (b t) ^ (2 * α) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
    rw [habs2, habs2α] at hlp
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb_pos _).le _) _)
      hlp h2α_pos.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb_pos _).le _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_cancel h2α_pos.ne', Real.rpow_one, show (1 / 2 : ℝ) * (2 * α) = α by ring]
      at hpow
    exact hpow
  have hk_neg_eq : (k₀ : ℝ) * s₀ ^ (2 * α) = (k₀ : ℝ) ^ (1 - α) * u ^ α :=
    k0_rpow_u_eq (by omega) hs₀
  have hconv := (k0_branch_concave_convex (by omega : 1 ≤ k₀) hk0_le α u hu_mem).2.2.2 hα1
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
  have hd_cast4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hk0_cast2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0_ge
  have hk0_cast_le : (k₀ : ℝ) ≤ (d : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hk0_le
  have hleft_le := flatLeftBranch_le_max hd_cast hα1 ⟨by linarith, hk0_cast_le⟩
  have hright_le := flatRightBranch_le_max hd_cast4 hα1 ⟨hk0_cast2, hk0_cast_le⟩
  have hmax_ge : (k₀ : ℝ) ^ (1 - α) * u ^ α + (1 - u) ^ α ≤
      max (2 ^ (1 - α)) (flatAsymBranch d α) :=
    hconv.trans (max_le hleft_le hright_le)
  have hbound : lpPow α x ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) := by
    rw [hlp_eq, hk_neg_eq]; linarith [hsq_b ▸ hanti]
  refine ⟨hbound, fun heq ↦ ?_⟩
  have hk0_pred : k₀ = d - 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
    have hne_eq : (∑ t : Fin m, |b t| ^ (2 * α)) ^ (1 / (2 * α)) ≠
        (∑ t : Fin m, |b t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      intro heq_lp
      have huniq := (lp_norm_eq_iff b (by norm_num : (0 : ℝ) < 2) h2_lt_2α).1 heq_lp
      exact h01 (huniq i0 i1 (hb_pos i0).ne' (hb_pos i1).ne')
    have hlt_lp : (∑ t : Fin m, |b t| ^ (2 * α)) ^ (1 / (2 * α)) <
        (∑ t : Fin m, |b t| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      lt_of_le_of_ne (lp_norm_antitone b (by norm_num : (0 : ℝ) < 2) h2_lt_2α) hne_eq
    have hlt_pow := Real.rpow_lt_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      hlt_lp h2α_pos
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel h2α_pos.ne', Real.rpow_one, show (1 / 2 : ℝ) * (2 * α) = α by ring]
      at hlt_pow
    have habs2 : ∑ t : Fin m, |b t| ^ (2 : ℝ) = ∑ t : Fin m, (b t) ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t), Real.rpow_two]
    have habs2α : ∑ t : Fin m, |b t| ^ (2 * α) = ∑ t : Fin m, (b t) ^ (2 * α) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [abs_of_pos (hb_pos t)]
    rw [habs2, habs2α, hsq_b] at hlt_pow
    linarith
  subst hk0_pred
  refine ⟨rfl, isUpToPermNeg_flatAsymVec_of_k0_eq_pred (by omega) hs₀ (hs₁.trans_le hs₁₂) hx ?_⟩
  intro i
  rw [hform i]
  by_cases hi : i.1 < d - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · have hnot : ¬i.1 + 1 < d := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Lemma 3.10 (`\label{lemma:alpha>1_k2=1_k0=1}`, `flat.tex:242-250`): for `1 < α`, `3 ≤ d`,
any `x ∈ flatSphere d` with `k₀ = 1, k₂ = 1` block form satisfies
`lpPow α x = flatSingleNegBranch d α (s₂ / s₁) ≤ max (2 ^ (1 - α)) (flatAsymBranch d α)` and the
sharp equality characterization away from `(d, α) = (3, 2)`. -/
theorem flat_gt_one_k0_eq_one {α : ℝ} (hα1 : 1 < α) {d : ℕ} (hd : 3 ≤ d)
    {s₀ s₁ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hform : ∀ i : Fin d, x.ofLp i =
      if i.1 < 1 then -s₀ else if i.1 + 1 < d then s₁ else s₂) :
    lpPow α x = flatSingleNegBranch d α (s₂ / s₁) ∧
      lpPow α x ≤ max (2 ^ (1 - α)) (flatAsymBranch d α) ∧
      (lpPow α x = max (2 ^ (1 - α)) (flatAsymBranch d α) ↔
        (d = 3 ∧ α = 2) ∨ (s₂ = s₁ ∧ 2 ^ (1 - α) ≤ flatAsymBranch d α)) ∧
      (s₂ = s₁ → IsUpToPermNeg x (flatAsymVec d (by omega))) := by
  have hbranch := k0_eq_one_lpPow_eq (α := α) hd hs₀ hs₁ hs₁₂ hx hform
  have ht1 : 1 ≤ s₂ / s₁ := (one_le_div hs₁).2 hs₁₂
  refine ⟨hbranch, hbranch ▸ flatSingleNegBranch_le_max hd hα1 ht1, ?_, fun h21 ↦ ?_⟩
  · rw [hbranch, flatSingleNegBranch_eq_max_iff hd hα1 ht1, div_eq_one_iff_eq hs₁.ne']
  · refine isUpToPermNeg_flatAsymVec_of_single_neg (by omega) hs₀ hs₁ hx fun i ↦ ?_
    rw [hform i]
    split_ifs <;> simp [h21]

/-! ### Part 2: Global Bounds, `(3, 2)` Identity, and Theorem 6 -/

/-- Exceptional constancy (`flat.tex:272-278`): every `x ∈ flatSphere 3` satisfies
`lpPow 2 x = 1 / 2`. -/
theorem flat_three_two_lpPow_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ flatSphere 3) :
    lpPow 2 x = 1 / 2 := by
  rw [mem_flatSphere_iff] at hx
  have hx_sum : x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 := by
    have h0 := (realCoordSum_eq x).symm.trans hx.2
    simpa [Fin.sum_univ_three, add_assoc] using h0
  have hx_sq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 = 1 := by
    have h1 := sum_sq_of_norm_eq_one hx.1
    simpa [Fin.sum_univ_three, add_assoc] using h1
  have hpow4 : lpPow 2 x = (x.ofLp 0) ^ 4 + (x.ofLp 1) ^ 4 + (x.ofLp 2) ^ 4 := by
    rw [lpPow_eq, Fin.sum_univ_three]
    have hterm : ∀ r : ℝ, |r| ^ (2 * (2 : ℝ)) = r ^ 4 := fun r ↦ by
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [hterm, hterm, hterm]
  rw [hpow4]
  set x₀ := x.ofLp 0; set x₁ := x.ofLp 1; set x₂ := x.ofLp 2
  have hid : 2 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4) - 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) ^ 2 +
      ((x₀ + x₁ + x₂) ^ 2 - (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2)) ^ 2 -
      8 * x₀ * x₁ * x₂ * (x₀ + x₁ + x₂) = 0 := by ring
  rw [hx_sum, hx_sq] at hid
  linarith

/-- The zero-sum unit sphere `flatSphere d` is compact. -/
theorem isCompact_flatSphere (d : ℕ) : IsCompact (flatSphere d) := by
  rw [show flatSphere d = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = 1} ∩
      {x : EuclideanSpace ℝ (Fin d) | realCoordSum x = 0} by
    ext x; simp [mem_flatSphere_iff]]
  have hsphere : IsCompact {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hcont_sum : Continuous (realCoordSum (m := d)) := by
    rw [realCoordSum_def]
    exact continuous_sum_univ fun j ↦ PiLp.continuous_apply 2 _ j
  have hclosed_sum : IsClosed {x : EuclideanSpace ℝ (Fin d) | realCoordSum x = 0} :=
    isClosed_eq hcont_sum continuous_const
  exact hsphere.inter_right hclosed_sum

/-- For `0 ≤ α`, `lpPow α` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_lpPow {α : ℝ} (hα : 0 ≤ α) (d : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ lpPow α x) := by
  simp_rw [lpPow_eq]
  exact continuous_sum_univ fun j ↦
    (continuous_abs.comp (PiLp.continuous_apply 2 _ j)).rpow_const fun _ ↦ Or.inr (by linarith)

private lemma flat_no_zero_extremizer_bound {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα : 1 / 2 < α)
    (hα1 : α ≠ 1) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hnz : ∀ j : Fin d, x.ofLp j ≠ 0)
    (hextr : (α < 1 ∧ ∀ y ∈ flatSphere d, lpPow α x ≤ lpPow α y) ∨
      (1 < α ∧ ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α x)) :
    (α < 1 → min (2 ^ (1 - α)) (flatAsymBranch d α) ≤ lpPow α x) ∧
      (1 < α → lpPow α x ≤ max (2 ^ (1 - α)) (flatAsymBranch d α)) := by
  obtain ⟨x', hperm, k₀, s₀, s₁, s₂, hk0_ge1, hk0_le, hs₀, hs₁, hs₁₂, hform⟩ :=
    flat_k2_eq_one_of_no_zero hα hα1 hd hx hnz hextr
  have hx' : x' ∈ flatSphere d := mem_flatSphere_of_isUpToPermNeg hx hperm
  have hlp : lpPow α x = lpPow α x' := hperm.lpPow_eq α
  rw [hlp]
  rcases eq_or_lt_of_le hk0_ge1 with rfl | hk0_lt
  · refine ⟨fun hlt ↦ (flat_lt_one_k0_eq_one hα hlt hd hs₀ hs₁ hs₁₂ hx' hform).2.1,
      fun hgt ↦ (flat_gt_one_k0_eq_one hgt hd hs₀ hs₁ hs₁₂ hx' hform).2.1⟩
  · have hk0_ge2 : 2 ≤ k₀ := by omega
    rcases eq_or_lt_of_le hd with rfl | hd4
    · have hk0_2 : k₀ = 2 := by omega
      subst hk0_2
      have hperm3 : IsUpToPermNeg x' (flatAsymVec 3 (by omega)) := by
        refine isUpToPermNeg_flatAsymVec_of_k0_eq_pred (by omega) hs₀ (hs₁.trans_le hs₁₂) hx'
          fun i ↦ ?_
        rw [hform i]
        by_cases hi : i.1 < 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        · have hnot : ¬i.1 + 1 < 3 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hlpa : lpPow α x' = flatAsymBranch 3 α :=
        (hperm3.lpPow_eq α).trans (lpPow_flatAsymVec 3 (by omega))
      rw [hlpa]
      exact ⟨fun _ ↦ min_le_right _ _, fun _ ↦ le_max_right _ _⟩
    · refine ⟨fun hlt ↦ (flat_lt_one_k0_ge_two hα hlt hd4 hk0_ge2 hk0_le hs₀ hs₁ hs₁₂ hx' hform).1,
        fun hgt ↦ (flat_gt_one_k0_ge_two hgt hd4 hk0_ge2 hk0_le hs₀ hs₁ hs₁₂ hx' hform).1⟩

/-- Lower bound in Theorem 6 (`\label{thm:flat-main}`, `main.tex:231`): for `2 ≤ d`, `0 < α < 1`,
and `x ∈ flatSphere d`, `flatOptConst d α ≤ lpPow α x`. -/
theorem flat_main_min_bound {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    flatOptConst d α ≤ lpPow α x := by
  rcases le_or_gt α (1 / 2) with hhalf | hhalf
  · rw [flatOptConst_of_le_half hhalf]; exact flat_le_half_bound hα0 hhalf hx
  · rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [flatOptConst_two, (flat_dim_two_eq hα0.ne' hx).2]
    · rw [flatOptConst_eq_min hd hα0 hα1]
      obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := (isCompact_flatSphere d).exists_isMinOn
        ⟨pairDiffVec d hd, pairDiffVec_mem_flatSphere d hd⟩
        (continuous_lpPow hα0.le d).continuousOn
      have hmin_all : ∀ y ∈ flatSphere d, lpPow α xMin ≤ lpPow α y := fun y hy ↦ hxMin_le hy
      refine le_trans ?_ (hmin_all x hx)
      by_cases hzero : ∃ k : Fin d, xMin.ofLp k = 0
      · rw [(flat_zero_coord_extremizer hhalf hα1.ne hd hxMin_mem hzero (Or.inl ⟨hα1, hmin_all⟩)).2]
        exact min_le_left _ _
      · push Not at hzero
        exact (flat_no_zero_extremizer_bound hd3 hhalf hα1.ne hxMin_mem hzero
          (Or.inl ⟨hα1, hmin_all⟩)).1 hα1

/-- Upper bound in Theorem 6 (`\label{thm:flat-main}`, `main.tex:232`): for `2 ≤ d`, `1 < α`,
and `x ∈ flatSphere d`, `lpPow α x ≤ flatOptConst d α`. -/
theorem flat_main_max_bound {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα1 : 1 < α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    lpPow α x ≤ flatOptConst d α := by
  have hα0 : 0 < α := by linarith
  have hhalf : 1 / 2 < α := by linarith
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [flatOptConst_two, (flat_dim_two_eq hα0.ne' hx).2]
  · rw [flatOptConst_eq_max hd hα1]
    obtain ⟨xMax, hxMax_mem, hxMax_ge⟩ := (isCompact_flatSphere d).exists_isMaxOn
      ⟨pairDiffVec d hd, pairDiffVec_mem_flatSphere d hd⟩
      (continuous_lpPow hα0.le d).continuousOn
    have hmax_all : ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α xMax := fun y hy ↦ hxMax_ge hy
    refine le_trans (hmax_all x hx) ?_
    by_cases hzero : ∃ k : Fin d, xMax.ofLp k = 0
    · rw [(flat_zero_coord_extremizer hhalf hα1.ne' hd hxMax_mem hzero
        (Or.inr ⟨hα1, hmax_all⟩)).2]
      exact le_max_left _ _
    · push Not at hzero
      exact (flat_no_zero_extremizer_bound hd3 hhalf hα1.ne' hxMax_mem hzero
        (Or.inr ⟨hα1, hmax_all⟩)).2 hα1

private lemma exists_flatSphere_lpPow_eq {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) :
    ∃ x ∈ flatSphere d, lpPow α x = flatOptConst d α := by
  rw [flatOptConst_eq]
  split_ifs with h1 h2
  · exact ⟨pairDiffVec d hd, pairDiffVec_mem_flatSphere d hd, lpPow_pairDiffVec hα0.ne' d hd⟩
  · exact ⟨pairDiffVec d hd, pairDiffVec_mem_flatSphere d hd, lpPow_pairDiffVec hα0.ne' d hd⟩
  · exact ⟨flatAsymVec d hd, flatAsymVec_mem_flatSphere d hd, lpPow_flatAsymVec d hd⟩

/-- Infimum formulation of Theorem 6 for `0 < α < 1` and `2 ≤ d`. -/
theorem csInf_lpPow_flatSphere {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sInf (lpPow α '' flatSphere d) = flatOptConst d α := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_flatSphere_lpPow_eq hd hα0
  have hlb : ∀ y ∈ lpPow α '' flatSphere d, flatOptConst d α ≤ y := by
    rintro _ ⟨x, hx, rfl⟩; exact flat_main_min_bound hd hα0 hα1 hx
  exact le_antisymm (csInf_le ⟨flatOptConst d α, hlb⟩ ⟨x₀, hx₀, hx₀_eq⟩)
    (le_csInf ⟨lpPow α x₀, x₀, hx₀, rfl⟩ hlb)

/-- Supremum formulation of Theorem 6 for `1 < α` and `2 ≤ d`. -/
theorem csSup_lpPow_flatSphere {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα1 : 1 < α) :
    sSup (lpPow α '' flatSphere d) = flatOptConst d α := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_flatSphere_lpPow_eq hd (by linarith)
  have hub : ∀ y ∈ lpPow α '' flatSphere d, y ≤ flatOptConst d α := by
    rintro _ ⟨x, hx, rfl⟩; exact flat_main_max_bound hd hα1 hx
  exact le_antisymm (csSup_le ⟨lpPow α x₀, x₀, hx₀, rfl⟩ hub)
    (le_csSup ⟨flatOptConst d α, hub⟩ ⟨x₀, hx₀, hx₀_eq⟩)

/-- Full equality characterization in Theorem 6 (`\label{thm:flat-main}`, `main.tex:234-235`). -/
theorem flat_main_eq_iff {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    lpPow α x = flatOptConst d α ↔
      (d = 3 ∧ α = 2) ∨
        (flatOptConst d α = 2 ^ (1 - α) ∧ IsUpToPermNeg x (pairDiffVec d hd)) ∨
        (flatOptConst d α = flatAsymBranch d α ∧ IsUpToPermNeg x (flatAsymVec d hd)) := by
  constructor
  · intro heq
    rcases le_or_gt α (1 / 2) with hhalf | hhalf
    · rw [flatOptConst_of_le_half hhalf] at heq ⊢
      exact Or.inr (Or.inl ⟨rfl, (flat_le_half_eq_iff hα0 hhalf hd hx).1 heq⟩)
    · rcases eq_or_lt_of_le hd with rfl | hd3
      · exact Or.inr (Or.inl ⟨flatOptConst_two α, (flat_dim_two_eq hα0.ne' hx).1⟩)
      · by_cases h32 : d = 3 ∧ α = 2
        · exact Or.inl h32
        · have hextr : (α < 1 ∧ ∀ y ∈ flatSphere d, lpPow α x ≤ lpPow α y) ∨
              (1 < α ∧ ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α x) := by
            rcases lt_or_gt_of_ne hα1 with hlt | hgt
            · exact Or.inl ⟨hlt, fun y hy ↦ heq ▸ flat_main_min_bound hd hα0 hlt hy⟩
            · exact Or.inr ⟨hgt, fun y hy ↦ heq ▸ flat_main_max_bound hd hgt hy⟩
          by_cases hzero : ∃ k : Fin d, x.ofLp k = 0
          · obtain ⟨hperm, hlp⟩ := flat_zero_coord_extremizer hhalf hα1 hd hx hzero hextr
            exact Or.inr (Or.inl ⟨heq.symm.trans hlp, hperm⟩)
          · push Not at hzero
            obtain ⟨x', hperm, k₀, s₀, s₁, s₂, hk0_ge1, hk0_le, hs₀, hs₁, hs₁₂, hform⟩ :=
              flat_k2_eq_one_of_no_zero hhalf hα1 hd3 hx hzero hextr
            have hx' : x' ∈ flatSphere d := mem_flatSphere_of_isUpToPermNeg hx hperm
            have heq' : lpPow α x' = flatOptConst d α := (hperm.lpPow_eq α).symm.trans heq
            have hperm_asym : IsUpToPermNeg x' (flatAsymVec d hd) := by
              rcases eq_or_lt_of_le hk0_ge1 with rfl | hk0_lt
              · rcases lt_or_gt_of_ne hα1 with hlt | hgt
                · rw [flatOptConst_eq_min hd hα0 hlt] at heq'
                  have hlem := flat_lt_one_k0_eq_one hhalf hlt hd3 hs₀ hs₁ hs₁₂ hx' hform
                  exact hlem.2.2.2 ((hlem.2.2.1.1 heq').1)
                · rw [flatOptConst_eq_max hd hgt] at heq'
                  have hlem := flat_gt_one_k0_eq_one hgt hd3 hs₀ hs₁ hs₁₂ hx' hform
                  rcases hlem.2.2.1.1 heq' with h32' | ⟨h21, _⟩
                  · exact absurd h32' h32
                  · exact hlem.2.2.2 h21
              · have hk0_ge2 : 2 ≤ k₀ := by omega
                rcases eq_or_lt_of_le (by omega : 3 ≤ d) with rfl | hd4
                · have hk0_2 : k₀ = 2 := by omega
                  subst hk0_2
                  refine isUpToPermNeg_flatAsymVec_of_k0_eq_pred hd hs₀ (hs₁.trans_le hs₁₂) hx'
                    fun i ↦ ?_
                  rw [hform i]
                  by_cases hi : i.1 < 2
                  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h,
                      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
                  · have hnot : ¬i.1 + 1 < 3 := by omega
                    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hi,
                      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
                · rcases lt_or_gt_of_ne hα1 with hlt | hgt
                  · rw [flatOptConst_eq_min hd hα0 hlt] at heq'
                    exact ((flat_lt_one_k0_ge_two hhalf hlt hd4 hk0_ge2 hk0_le hs₀ hs₁ hs₁₂
                      hx' hform).2 heq').2
                  · rw [flatOptConst_eq_max hd hgt] at heq'
                    exact ((flat_gt_one_k0_ge_two hgt hd4 hk0_ge2 hk0_le hs₀ hs₁ hs₁₂
                      hx' hform).2 heq').2
            have hperm_x := hperm.trans hperm_asym
            have heq_asym : flatOptConst d α = flatAsymBranch d α :=
              heq.symm.trans ((hperm_x.lpPow_eq α).trans (lpPow_flatAsymVec d hd))
            exact Or.inr (Or.inr ⟨heq_asym, hperm_x⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hopt, hperm⟩ | ⟨hopt, hperm⟩)
    · rw [flat_three_two_lpPow_eq hx, flatOptConst_eq_max (by omega) (by norm_num),
        show ((3 : ℕ) : ℝ) = 3 by norm_num, flatAsymBranch_eq]
      norm_num
    · rw [hopt, hperm.lpPow_eq α, lpPow_pairDiffVec hα0.ne' d hd]
    · rw [hopt, hperm.lpPow_eq α, lpPow_flatAsymVec d hd]

/-- Theorem 6 (`\label{thm:flat-main}`, `main.tex:222-236`): sharp $\ell^{2\alpha}$ extremal
values and full equality characterization on `flatSphere d` for all $d \ge 2$ and
$\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem flat_lp_main {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) :
    (α < 1 → sInf (lpPow α '' flatSphere d) = flatOptConst d α ∧
      ∀ x ∈ flatSphere d, flatOptConst d α ≤ lpPow α x) ∧
    (1 < α → sSup (lpPow α '' flatSphere d) = flatOptConst d α ∧
      ∀ x ∈ flatSphere d, lpPow α x ≤ flatOptConst d α) ∧
    ∀ x ∈ flatSphere d, lpPow α x = flatOptConst d α ↔
      (d = 3 ∧ α = 2) ∨
        (flatOptConst d α = 2 ^ (1 - α) ∧ IsUpToPermNeg x (pairDiffVec d hd)) ∨
        (flatOptConst d α = flatAsymBranch d α ∧ IsUpToPermNeg x (flatAsymVec d hd)) :=
  ⟨fun hlt ↦ ⟨csInf_lpPow_flatSphere hd hα0 hlt, fun _ hx ↦ flat_main_min_bound hd hα0 hlt hx⟩,
    fun hgt ↦ ⟨csSup_lpPow_flatSphere hd hgt, fun _ hx ↦ flat_main_max_bound hd hgt hx⟩,
    fun _ hx ↦ flat_main_eq_iff hd hα0 hα1 hx⟩

/-! ### Part 3: Proposition 7 and Flat Entropy Inequality -/

/-- Sharp flat-pyramid entropy lower bound (`main.tex:214-217`): `1` for `m ≤ 6` and
`log_2 m - ((m - 2) / m) * log_2 (m - 1)` for `m ≥ 7`. -/
def flatEntropyBound (m : ℕ) : ℝ :=
  if m ≤ 6 then 1 else Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1)

/-- Unapplied definitional expansion of `flatEntropyBound`. -/
theorem flatEntropyBound_def : flatEntropyBound = fun m : ℕ ↦
    if m ≤ 6 then 1 else Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  rfl

/-- Pointwise definitional expansion of `flatEntropyBound`. -/
theorem flatEntropyBound_eq (m : ℕ) : flatEntropyBound m =
    if m ≤ 6 then 1 else Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  rfl

/-- Branch value of `flatEntropyBound m` for `m ≤ 6`. -/
@[simp] theorem flatEntropyBound_of_le_six {m : ℕ} (hm : m ≤ 6) : flatEntropyBound m = 1 := by
  rw [flatEntropyBound_eq, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Branch value of `flatEntropyBound m` for `7 ≤ m`. -/
theorem flatEntropyBound_of_ge_seven {m : ℕ} (hm : 7 ≤ m) :
    flatEntropyBound m = Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  rw [flatEntropyBound_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma hasDerivAt_const_rpow_one {c : ℝ} (hc : 0 ≤ c) :
    HasDerivAt (fun α : ℝ ↦ c ^ α) (c * Real.log c) 1 := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · rw [zero_mul]
    exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun α (hα : 0 < α) ↦
        Real.zero_rpow hα.ne')
  · have hfun : (fun α : ℝ ↦ c ^ α) = fun α : ℝ ↦ Real.exp (Real.log c * α) := by
      ext α; exact Real.rpow_def_of_pos hpos α
    rw [hfun]
    have hd := ((hasDerivAt_id' (1 : ℝ)).const_mul (Real.log c)).exp
    convert hd using 1
    rw [mul_one, Real.exp_log hpos]

/-- Rényi entropy limit for `lpPow α x` on the unit sphere as `α → 1⁻` (`main.tex:248`). -/
theorem tendsto_renyi_lpPow {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) :
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.logb 2 (lpPow α x))
      (nhdsWithin 1 (Iio 1)) (𝓝 (realCoordEntropy x / Real.log 2)) := by
  let S : ℝ → ℝ := fun α ↦ ∑ j : Fin m, ((x.ofLp j) ^ 2) ^ α
  have hS1 : S 1 = 1 := by
    dsimp [S]
    simp only [Real.rpow_one]
    exact sum_sq_of_norm_eq_one hx
  have hSd : HasDerivAt S (-realCoordEntropy x) 1 := by
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      hasDerivAt_const_rpow_one (sq_nonneg (x.ofLp j))
    convert hsum using 1
    rw [realCoordEntropy_eq, neg_neg]
  have hlog : HasDerivAt (fun α ↦ Real.logb 2 (S α)) ((-realCoordEntropy x) / Real.log 2) 1 := by
    simp only [Real.logb]
    have hd := (hSd.log (by rw [hS1]; exact one_ne_zero)).div_const (Real.log 2)
    rwa [hS1, div_one] at hd
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hlog).mono_left
    (nhdsWithin_mono 1 fun _ (h : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt h)
  have hneg := hsl.neg
  rw [show -((-realCoordEntropy x) / Real.log 2) = realCoordEntropy x / Real.log 2 by ring] at hneg
  refine hneg.congr' (eventually_nhdsWithin_iff.2
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one)
      fun α (hα0 : 0 < α) (hα1 : α ∈ Iio (1 : ℝ)) ↦ ?_))
  have hS_eq : S α = lpPow α x := by
    rw [lpPow_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq_abs (x.ofLp j), ← Real.rpow_natCast |x.ofLp j| 2, ← Real.rpow_mul (abs_nonneg _)]
    push_cast; rfl
  have hlog1 : Real.logb 2 (S 1) = 0 := by rw [hS1, Real.logb_one]
  dsimp only
  rw [slope_def_field, hlog1, sub_zero, hS_eq]
  have hne : α - 1 ≠ 0 := sub_ne_zero.2 (ne_of_lt hα1)
  have hne1 : 1 - α ≠ 0 := by linarith [hα1.out]
  field_simp [hne, hne1]; ring

/-- Rényi lower bound limit for `flatOptConst m α` as `α → 1⁻` (`main.tex:250-257`). -/
theorem tendsto_renyi_flatOptConst {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.logb 2 (flatOptConst m α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (flatEntropyBound m)) := by
  obtain ⟨δ, ⟨hδ_half, hδ1⟩, hcut⟩ := exists_cutoffDim_mem_Ioo_six_seven
  have hev : ∀ᶠ α : ℝ in nhdsWithin 1 (Iio 1), α ∈ Ioo δ 1 :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hδ1)) self_mem_nhdsWithin
  rcases le_or_gt m 6 with hm6 | hm7
  · rw [flatEntropyBound_of_le_six hm6]
    refine tendsto_const_nhds.congr' (hev.mono fun α hα ↦ ?_)
    have hle : (m : ℝ) ≤ cutoffDim α :=
      (show (m : ℝ) ≤ 6 by exact_mod_cast hm6).trans (hcut α hα).1.le
    dsimp only
    rw [flatOptConst_of_le_cutoffDim hle, Real.logb_rpow zero_lt_two (by norm_num),
      inv_mul_cancel₀ (sub_ne_zero.2 hα.2.ne')]
  · rw [flatEntropyBound_of_ge_seven hm7]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hm0 : (0 : ℝ) < m := by linarith
    have hm_sub : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    let B : ℝ → ℝ := fun α ↦ flatAsymBranch m α
    have hB1 : B 1 = 1 := by
      dsimp [B]; rw [flatAsymBranch_eq, sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
      field_simp [hm0.ne']; ring
    have hd1 : HasDerivAt (fun α : ℝ ↦ (m : ℝ) ^ (-α)) (-Real.log m / m) 1 := by
      have hfun : (fun α : ℝ ↦ (m : ℝ) ^ (-α)) = fun α : ℝ ↦ Real.exp ((-Real.log m) * α) := by
        ext α; rw [Real.rpow_def_of_pos hm0]; ring_nf
      rw [hfun]
      have hd := ((hasDerivAt_id' (1 : ℝ)).const_mul (-Real.log m)).exp
      convert hd using 1
      rw [mul_one, Real.exp_neg, Real.exp_log hm0]; ring
    have hd2 : HasDerivAt (fun α : ℝ ↦ ((m : ℝ) - 1) ^ α)
        (((m : ℝ) - 1) * Real.log ((m : ℝ) - 1)) 1 := by
      simpa [mul_comm] using hasDerivAt_const_rpow_one hm_sub.le
    have hd3 : HasDerivAt (fun α : ℝ ↦ ((m : ℝ) - 1) ^ (1 - α))
        (-Real.log ((m : ℝ) - 1)) 1 := by
      have hfun : (fun α : ℝ ↦ ((m : ℝ) - 1) ^ (1 - α)) =
          fun α : ℝ ↦ ((m : ℝ) - 1) * Real.exp ((-Real.log ((m : ℝ) - 1)) * α) := by
        ext α
        rw [Real.rpow_def_of_pos hm_sub, mul_sub, mul_one, Real.exp_sub, Real.exp_log hm_sub,
          neg_mul, Real.exp_neg]
        ring
      rw [hfun]
      have hd := (((hasDerivAt_id' (1 : ℝ)).const_mul (-Real.log ((m : ℝ) - 1))).exp).const_mul
        ((m : ℝ) - 1)
      convert hd using 1
      rw [mul_one, Real.exp_neg, Real.exp_log hm_sub]
      field_simp [hm_sub.ne']
    have hdB : HasDerivAt B (-Real.log m + ((m : ℝ) - 2) / m * Real.log ((m : ℝ) - 1)) 1 := by
      have hprod := hd1.mul (hd2.add hd3)
      convert hprod using 1
      · ext α; simp [B, flatAsymBranch_eq]
      · simp only [Pi.add_apply, sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
        field_simp [hm0.ne']; ring
    have hlogB : HasDerivAt (fun α ↦ Real.logb 2 (B α))
        ((-Real.log m + ((m : ℝ) - 2) / m * Real.log ((m : ℝ) - 1)) / Real.log 2) 1 := by
      simp only [Real.logb]
      have hd := (hdB.log (by rw [hB1]; exact one_ne_zero)).div_const (Real.log 2)
      rwa [hB1, div_one] at hd
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hlogB).mono_left
      (nhdsWithin_mono 1 fun _ (h : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt h)
    have hneg := hsl.neg
    rw [show -((-Real.log m + ((m : ℝ) - 2) / m * Real.log ((m : ℝ) - 1)) / Real.log 2) =
        Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) by
      simp only [Real.logb]; ring] at hneg
    refine hneg.congr' (hev.mono fun α hα ↦ ?_)
    have hα_half : 1 / 2 < α := hδ_half.trans hα.1
    have hge : cutoffDim α ≤ (m : ℝ) :=
      (hcut α hα).2.le.trans (by exact_mod_cast hm7)
    have hopt := flatOptConst_of_ge_cutoffDim hα_half hα.2.ne hge
    have hlog1 : Real.logb 2 (B 1) = 0 := by rw [hB1, Real.logb_one]
    dsimp only
    rw [slope_def_field, hlog1, sub_zero, show B α = flatOptConst m α from hopt.symm]
    have hne : α - 1 ≠ 0 := sub_ne_zero.2 hα.2.ne
    have hne1 : 1 - α ≠ 0 := sub_ne_zero.2 hα.2.ne'
    field_simp [hne, hne1]; ring

private lemma flat_main_implies_real {m : ℕ}
    (hflat : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ flatSphere m, flatOptConst m α ≤ lpPow α x)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ flatSphere m) :
    flatEntropyBound m ≤ realCoordEntropy x / Real.log 2 := by
  have hx_mem := hx
  rw [mem_flatSphere_iff] at hx
  have hm2 : 2 ≤ m := by
    by_contra! hm1
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · have h0 : ‖x‖ = 0 := by simp [EuclideanSpace.norm_eq]
      linarith [hx.1]
    · have hx0 : x.ofLp 0 = 0 := by simpa [realCoordSum_eq] using hx.2
      have h0 : ‖x‖ = 0 := by simp [EuclideanSpace.norm_eq, hx0]
      linarith [hx.1]
  have hle_ev : ∀ᶠ α : ℝ in nhdsWithin 1 (Iio 1),
      (1 - α)⁻¹ * Real.logb 2 (flatOptConst m α) ≤ (1 - α)⁻¹ * Real.logb 2 (lpPow α x) := by
    refine eventually_nhdsWithin_iff.2 (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one)
      fun α (hα0 : 0 < α) (hα1 : α ∈ Iio (1 : ℝ)) ↦ ?_)
    have hα_oo : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
    have hopt_pos : 0 < flatOptConst m α := by
      rw [flatOptConst_eq]; split_ifs
      · exact Real.rpow_pos_of_pos zero_lt_two _
      · exact Real.rpow_pos_of_pos zero_lt_two _
      · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
        rw [flatAsymBranch_eq]
        exact mul_pos (Real.rpow_pos_of_pos hm0 _)
          (add_pos (Real.rpow_pos_of_pos hm1 _) (Real.rpow_pos_of_pos hm1 _))
    have hle_lp : flatOptConst m α ≤ lpPow α x := hflat α hα_oo x hx_mem
    have hle_logb : Real.logb 2 (flatOptConst m α) ≤ Real.logb 2 (lpPow α x) := by
      simp only [Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hopt_pos hle_lp) (Real.log_pos one_lt_two).le
    exact mul_le_mul_of_nonneg_left hle_logb (inv_nonneg.2 (sub_nonneg.2 hα1.out.le))
  exact le_of_tendsto_of_tendsto (tendsto_renyi_flatOptConst hm2) (tendsto_renyi_lpPow hx.1) hle_ev

/-- Proposition 7 (`main.tex:238-267`): the `α ∈ (0, 1)` bound of Theorem 6 implies the flat
entropy inequality of Theorem 5 on `EuclideanSpace ℂ (Fin m)`. -/
theorem flat_main_implies_flat_ineq {m : ℕ}
    (hflat : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ flatSphere m, flatOptConst m α ≤ lpPow α x)
    {z : EuclideanSpace ℂ (Fin m)} (hz : ‖z‖ = 1) (hsum : complexCoordSum z = 0) :
    flatEntropyBound m ≤ complexCoordEntropyLog2 z := by
  let x := complexReVec z
  let y := complexImVec z
  have hx_sum : realCoordSum x = 0 := by
    have hre : (complexCoordSum z).re = 0 := by rw [hsum, Complex.zero_re]
    simpa [x, realCoordSum_eq, complexCoordSum_eq] using hre
  have hy_sum : realCoordSum y = 0 := by
    have him : (complexCoordSum z).im = 0 := by rw [hsum, Complex.zero_im]
    simpa [y, realCoordSum_eq, complexCoordSum_eq] using him
  have hxy_norm : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    simpa [x, y, hz] using norm_sq_complexReVec_add_complexImVec z
  have hzj : ∀ j : Fin m, ‖z.ofLp j‖ ^ 2 = (x.ofLp j) ^ 2 + (y.ofLp j) ^ 2 := fun j ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y]; ring
  rcases eq_or_ne x 0 with hx0 | hx0
  · have hy1 : ‖y‖ = 1 := by
      have hy2 : ‖y‖ ^ 2 = 1 := by simpa [hx0] using hxy_norm
      nlinarith [norm_nonneg y]
    have hreal := flat_main_implies_real hflat (mem_flatSphere_iff.2 ⟨hy1, hy_sum⟩)
    have hent_eq : complexCoordEntropyLog2 z = realCoordEntropy y / Real.log 2 := by
      rw [complexCoordEntropyLog2_eq, realCoordEntropy_eq, neg_div, Finset.sum_div]
      refine congr_arg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [hzj j, hx0, PiLp.zero_apply, zero_pow two_ne_zero, zero_add, Real.logb, mul_div_assoc]
    rwa [hent_eq]
  · rcases eq_or_ne y 0 with hy0 | hy0
    · have hx1 : ‖x‖ = 1 := by
        have hx2 : ‖x‖ ^ 2 = 1 := by simpa [hy0] using hxy_norm
        nlinarith [norm_nonneg x]
      have hreal := flat_main_implies_real hflat (mem_flatSphere_iff.2 ⟨hx1, hx_sum⟩)
      have hent_eq : complexCoordEntropyLog2 z = realCoordEntropy x / Real.log 2 := by
        rw [complexCoordEntropyLog2_eq, realCoordEntropy_eq, neg_div, Finset.sum_div]
        refine congr_arg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [hzj j, hy0, PiLp.zero_apply, zero_pow two_ne_zero, add_zero, Real.logb, mul_div_assoc]
      rwa [hent_eq]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
      let u : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
      let v : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
      have hu_mem : u ∈ flatSphere m := mem_flatSphere_iff.2
        ⟨by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne'],
          by rw [realCoordSum_smul, hx_sum, mul_zero]⟩
      have hv_mem : v ∈ flatSphere m := mem_flatSphere_iff.2
        ⟨by simp [v, norm_smul, inv_mul_cancel₀ hny.ne'],
          by rw [realCoordSum_smul, hy_sum, mul_zero]⟩
      have hreal_u := flat_main_implies_real hflat hu_mem
      have hreal_v := flat_main_implies_real hflat hv_mem
      have hcoord : ∀ j : Fin m,
          ‖x‖ ^ 2 * Real.negMulLog ((u.ofLp j) ^ 2) +
              ‖y‖ ^ 2 * Real.negMulLog ((v.ofLp j) ^ 2) ≤
            Real.negMulLog (‖z.ofLp j‖ ^ 2) := fun j ↦ by
        have hcomb : ‖z.ofLp j‖ ^ 2 =
            ‖x‖ ^ 2 * (u.ofLp j) ^ 2 + ‖y‖ ^ 2 * (v.ofLp j) ^ 2 := by
          rw [hzj j]
          simp only [u, v, PiLp.smul_apply, smul_eq_mul, mul_pow]
          field_simp [hnx.ne', hny.ne']
        rw [hcomb]
        exact Real.concaveOn_negMulLog.2 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
          hxy_norm
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      have hdiv := div_le_div_of_nonneg_right hsum_le (Real.log_pos one_lt_two).le
      rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
      have h_ent_z : (∑ j : Fin m, Real.negMulLog (‖z.ofLp j‖ ^ 2)) / Real.log 2 =
          complexCoordEntropyLog2 z := by
        rw [complexCoordEntropyLog2_eq_probEntropyLog2, probEntropyLog2_eq_div, probEntropy_eq]
      have h_ent_u : (∑ j : Fin m, Real.negMulLog ((u.ofLp j) ^ 2)) / Real.log 2 =
          realCoordEntropy u / Real.log 2 := by
        rw [realCoordEntropy_eq_probEntropy, probEntropy_eq]
      have h_ent_v : (∑ j : Fin m, Real.negMulLog ((v.ofLp j) ^ 2)) / Real.log 2 =
          realCoordEntropy v / Real.log 2 := by
        rw [realCoordEntropy_eq_probEntropy, probEntropy_eq]
      rw [h_ent_z, h_ent_u, h_ent_v] at hdiv
      have hcomb_bound : ‖x‖ ^ 2 * flatEntropyBound m + ‖y‖ ^ 2 * flatEntropyBound m ≤
          ‖x‖ ^ 2 * (realCoordEntropy u / Real.log 2) +
            ‖y‖ ^ 2 * (realCoordEntropy v / Real.log 2) := by
        gcongr
      have hid : ‖x‖ ^ 2 * flatEntropyBound m + ‖y‖ ^ 2 * flatEntropyBound m =
          flatEntropyBound m := by
        calc ‖x‖ ^ 2 * flatEntropyBound m + ‖y‖ ^ 2 * flatEntropyBound m
            = (‖x‖ ^ 2 + ‖y‖ ^ 2) * flatEntropyBound m := by ring
          _ = flatEntropyBound m := by rw [hxy_norm, one_mul]
      linarith

/-- Theorem 5 (`\label{thm:flat-ineq}`, `main.tex:211-219`): for `3 ≤ m` and `z : ℂ^m` with
`‖z‖ = 1` and `complexCoordSum z = 0`, `flatEntropyBound m ≤ complexCoordEntropyLog2 z`. -/
theorem flat_entropy_ineq {m : ℕ} (hm : 3 ≤ m) {z : EuclideanSpace ℂ (Fin m)}
    (hz : ‖z‖ = 1) (hsum : complexCoordSum z = 0) :
    flatEntropyBound m ≤ complexCoordEntropyLog2 z :=
  flat_main_implies_flat_ineq (fun _ hα _ hx ↦ flat_main_min_bound (by omega) hα.1 hα.2 hx) hz hsum

/-- Exact base-2 entropy of `flatAsymVec m` for `2 ≤ m`. -/
theorem realCoordEntropy_flatAsymVec (m : ℕ) (hm : 2 ≤ m) :
    realCoordEntropy (flatAsymVec m hm) / Real.log 2 =
      Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hsum : (∑ j : Fin m, ((flatAsymVec m hm).ofLp j) ^ 2 *
      Real.log (((flatAsymVec m hm).ofLp j) ^ 2)) =
      (((m : ℝ) - 2) / m) * Real.log ((m : ℝ) - 1) - Real.log m := by
    let i0 : Fin m := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hi0 : ((flatAsymVec m hm).ofLp i0) ^ 2 * Real.log (((flatAsymVec m hm).ofLp i0) ^ 2) =
        (((m : ℝ) - 1) / m) * (Real.log ((m : ℝ) - 1) - Real.log m) := by
      simp only [flatAsymVec_apply, i0, ↓reduceIte, Real.sq_sqrt (div_nonneg hm1.le hm0.le),
        Real.log_div hm1.ne' hm0.ne']
    have hrest : ∀ j ∈ Finset.univ.erase i0,
        ((flatAsymVec m hm).ofLp j) ^ 2 * Real.log (((flatAsymVec m hm).ofLp j) ^ 2) =
          (((m : ℝ) * ((m : ℝ) - 1))⁻¹) * (-Real.log m - Real.log ((m : ℝ) - 1)) := fun j hj ↦ by
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
      simp only [flatAsymVec_apply, hj0, ↓reduceIte, neg_sq, inv_pow,
        Real.sq_sqrt (mul_nonneg hm0.le hm1.le), Real.log_inv,
        Real.log_mul hm0.ne' hm1.ne']
      ring
    rw [hi0, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hm0.ne', hm1.ne']; ring
  rw [realCoordEntropy_eq, hsum]
  simp only [Real.logb]
  ring

/-- Equality attainment in Theorem 5 for `pairDiffVec` (valid for all `2 ≤ m`, saturating
`flatEntropyBound m = 1` when `3 ≤ m ≤ 6`). -/
theorem flat_entropy_eq_one_of_isUpToPermPhase_pairDiffVec {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : IsUpToPermPhase z (pairDiffVec m hm)) :
    ‖z‖ = 1 ∧ complexCoordSum z = 0 ∧ complexCoordEntropyLog2 z = 1 := by
  have hmem := mem_flatSphere_iff.1 (pairDiffVec_mem_flatSphere m hm)
  have hz_norm : ‖z‖ = 1 := hz.norm_eq.trans hmem.1
  have hz_sum : complexCoordSum z = 0 := by
    have hsq := hz.norm_complexCoordSum_sq_eq
    rw [hmem.2, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  have hz_ent : complexCoordEntropyLog2 z = 1 := by
    rw [hz.complexCoordEntropyLog2_eq, realCoordEntropy_pairDiffVec m hm,
      div_self (Real.log_pos one_lt_two).ne']
  exact ⟨hz_norm, hz_sum, hz_ent⟩

/-- The complex embedding of `pairDiffVec m` attains `flatEntropyBound m = 1` for `3 ≤ m ≤ 6`. -/
theorem pairDiffVec_complex_attains_flat_entropy {m : ℕ} (hm : 3 ≤ m) (hm6 : m ≤ 6) :
    let z : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 fun j ↦ ((pairDiffVec m (by omega)).ofLp j : ℂ)
    ‖z‖ = 1 ∧ complexCoordSum z = 0 ∧ complexCoordEntropyLog2 z = flatEntropyBound m := by
  intro z
  have hperm : IsUpToPermPhase z (pairDiffVec m (by omega)) :=
    isUpToPermPhase_iff.2 ⟨Equiv.refl _, 1, norm_one, fun _ ↦ (one_mul _).symm⟩
  obtain ⟨h1, h2, h3⟩ := flat_entropy_eq_one_of_isUpToPermPhase_pairDiffVec (by omega) hperm
  exact ⟨h1, h2, h3.trans (flatEntropyBound_of_le_six hm6).symm⟩

/-- Equality attainment in Theorem 5 for `flatAsymVec` (valid for all `2 ≤ m`, saturating
`flatEntropyBound m` when `7 ≤ m`). -/
theorem flat_entropy_eq_asym_of_isUpToPermPhase_flatAsymVec {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℂ (Fin m)} (hz : IsUpToPermPhase z (flatAsymVec m hm)) :
    ‖z‖ = 1 ∧ complexCoordSum z = 0 ∧
      complexCoordEntropyLog2 z =
        Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) := by
  have hmem := mem_flatSphere_iff.1 (flatAsymVec_mem_flatSphere m hm)
  have hz_norm : ‖z‖ = 1 := hz.norm_eq.trans hmem.1
  have hz_sum : complexCoordSum z = 0 := by
    have hsq := hz.norm_complexCoordSum_sq_eq
    rw [hmem.2, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hsq
  have hz_ent : complexCoordEntropyLog2 z =
      Real.logb 2 m - ((m : ℝ) - 2) / m * Real.logb 2 ((m : ℝ) - 1) :=
    hz.complexCoordEntropyLog2_eq.trans (realCoordEntropy_flatAsymVec m hm)
  exact ⟨hz_norm, hz_sum, hz_ent⟩

/-- The complex embedding of `flatAsymVec m` attains `flatEntropyBound m` for `7 ≤ m`. -/
theorem flatAsymVec_complex_attains_flat_entropy {m : ℕ} (hm : 7 ≤ m) :
    let z : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 fun j ↦ ((flatAsymVec m (by omega)).ofLp j : ℂ)
    ‖z‖ = 1 ∧ complexCoordSum z = 0 ∧ complexCoordEntropyLog2 z = flatEntropyBound m := by
  intro z
  have hperm : IsUpToPermPhase z (flatAsymVec m (by omega)) :=
    isUpToPermPhase_iff.2 ⟨Equiv.refl _, 1, norm_one, fun _ ↦ (one_mul _).symm⟩
  obtain ⟨h1, h2, h3⟩ := flat_entropy_eq_asym_of_isUpToPermPhase_flatAsymVec (by omega) hperm
  exact ⟨h1, h2, h3.trans (flatEntropyBound_of_ge_seven hm).symm⟩

end Papers.arxiv_2606_14698

end

end
