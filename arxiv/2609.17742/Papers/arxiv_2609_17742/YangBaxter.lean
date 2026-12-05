module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.WeightIntertwining

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 3-Site and General n-Site Trigonometric Yang-Baxter Equation

This module formalizes the trigonometric Yang-Baxter equation on weight subspaces
`WeightSpace q μ r` of tensor products of Verma modules:
1. The 3-site Yang-Baxter equation (`rMatrixOnWeight_ybe_three`), proved from adjacent
   `R`-matrix intertwining of `weightVec` (`rMatrixOnWeight_adj_weightVec`) on a generic
   triangular spanning family and extended to all non-singular parameters by polynomiality.
2. The general `n`-site Yang-Baxter equation (`rMatrixOnWeight_ybe`) for arbitrary distinct
   sites `a, b, c : Fin n`, reduced to the 3-site identity on the active triple of sites.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators

section YangBaxterEquation

private theorem ybe3_on_weightVec {q : ℂ} (hq : q ≠ 0) {μ z : Fin 3 → ℂ} (hμ : ∀ j, μ j ≠ 0)
    (hz : ∀ j, z j ≠ 0) {r : ℕ} {t : Fin r → ℂ} (ht0 : ∀ j, t j ≠ 0) (hinj : Function.Injective t)
    (hd01 : rMatrixDenom q (μ 0) (μ 1) (z 0 / z 1) r ≠ 0)
    (hd02 : rMatrixDenom q (μ 0) (μ 2) (z 0 / z 2) r ≠ 0)
    (hd12 : rMatrixDenom q (μ 1) (μ 2) (z 1 / z 2) r ≠ 0) :
    (rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1) *
      rMatrixOnWeight hq hμ r 0 2 (by decide) (z 0 / z 2) *
      rMatrixOnWeight hq hμ r 1 2 (by decide) (z 1 / z 2)) (weightVec q μ t z) =
    (rMatrixOnWeight hq hμ r 1 2 (by decide) (z 1 / z 2) *
      rMatrixOnWeight hq hμ r 0 2 (by decide) (z 0 / z 2) *
      rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1)) (weightVec q μ t z) := by
  let σ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hbraid : σ12 * σ01 * σ12 = σ01 * σ12 * σ01 := by decide
  have hL : (rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1) *
        rMatrixOnWeight hq hμ r 0 2 (by decide) (z 0 / z 2) *
        rMatrixOnWeight hq hμ r 1 2 (by decide) (z 1 / z 2)) (weightVec q μ t z) =
      permWeightSpace hq hμ r (σ12 * σ01 * σ12)
        (weightVec q (μ ∘ ⇑(σ12 * σ01 * σ12)) t (z ∘ ⇑(σ12 * σ01 * σ12))) := by
    simp only [mul_apply_eq_comp]
    have h1 : rMatrixOnWeight hq hμ r 1 2 (by decide) (z 1 / z 2) (weightVec q μ t z) =
        permWeightSpace hq hμ r σ12 (weightVec q (μ ∘ σ12) t (z ∘ σ12)) :=
      rMatrixOnWeight_adj_weightVec hq hμ hz ht0 hinj (1 : Fin 3) (by decide) hd12
    rw [h1]
    have hc1 := (permWeightSpace_conj_rMatrixOnWeight hq hμ r σ12 (a := 0) (b := 1) (by decide)
      (z 0 / z 2) (weightVec q (μ ∘ σ12) t (z ∘ σ12))).symm
    have h02 : σ12 0 = 0 ∧ σ12 1 = 2 := by decide
    simp only [h02.1, h02.2] at hc1
    have h2 : rMatrixOnWeight hq (fun j ↦ hμ (σ12 j)) r 0 1 (by decide)
          ((z ∘ σ12) 0 / (z ∘ σ12) 1) (weightVec q (μ ∘ σ12) t (z ∘ σ12)) =
        permWeightSpace hq (fun j ↦ hμ (σ12 j)) r σ01
          (weightVec q (μ ∘ ⇑(σ12 * σ01)) t (z ∘ ⇑(σ12 * σ01))) :=
      rMatrixOnWeight_adj_weightVec hq (fun j ↦ hμ (σ12 j)) (fun j ↦ hz (σ12 j)) ht0 hinj
        (0 : Fin 3) (by decide) (by simpa [Function.comp_apply, h02.1, h02.2] using hd02)
    rw [hc1, show z 0 / z 2 = (z ∘ σ12) 0 / (z ∘ σ12) 1 by
        simp [Function.comp_apply, h02.1, h02.2], h2, permWeightSpace_trans]
    have hc2 := (permWeightSpace_conj_rMatrixOnWeight hq hμ r (σ12 * σ01) (a := 1) (b := 2)
      (by decide) (z 0 / z 1) (weightVec q (μ ∘ ⇑(σ12 * σ01)) t (z ∘ ⇑(σ12 * σ01)))).symm
    have h01 : (σ12 * σ01) 1 = 0 ∧ (σ12 * σ01) 2 = 1 := by decide
    simp only [h01.1, h01.2] at hc2
    have h3 : rMatrixOnWeight hq (fun j ↦ hμ ((σ12 * σ01) j)) r 1 2 (by decide)
          ((z ∘ ⇑(σ12 * σ01)) 1 / (z ∘ ⇑(σ12 * σ01)) 2)
          (weightVec q (μ ∘ ⇑(σ12 * σ01)) t (z ∘ ⇑(σ12 * σ01))) =
        permWeightSpace hq (fun j ↦ hμ ((σ12 * σ01) j)) r σ12
          (weightVec q (μ ∘ ⇑(σ12 * σ01 * σ12)) t (z ∘ ⇑(σ12 * σ01 * σ12))) :=
      rMatrixOnWeight_adj_weightVec hq (fun j ↦ hμ ((σ12 * σ01) j)) (fun j ↦ hz ((σ12 * σ01) j))
        ht0 hinj (1 : Fin 3) (by decide) (by simpa [Function.comp_apply, h01.1, h01.2] using hd01)
    rw [hc2, show z 0 / z 1 = (z ∘ ⇑(σ12 * σ01)) 1 / (z ∘ ⇑(σ12 * σ01)) 2 by
        rw [Function.comp_apply, Function.comp_apply, h01.1, h01.2], h3, permWeightSpace_trans]
  have hR : (rMatrixOnWeight hq hμ r 1 2 (by decide) (z 1 / z 2) *
        rMatrixOnWeight hq hμ r 0 2 (by decide) (z 0 / z 2) *
        rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1)) (weightVec q μ t z) =
      permWeightSpace hq hμ r (σ01 * σ12 * σ01)
        (weightVec q (μ ∘ ⇑(σ01 * σ12 * σ01)) t (z ∘ ⇑(σ01 * σ12 * σ01))) := by
    simp only [mul_apply_eq_comp]
    have h1 : rMatrixOnWeight hq hμ r 0 1 (by decide) (z 0 / z 1) (weightVec q μ t z) =
        permWeightSpace hq hμ r σ01 (weightVec q (μ ∘ σ01) t (z ∘ σ01)) :=
      rMatrixOnWeight_adj_weightVec hq hμ hz ht0 hinj (0 : Fin 3) (by decide) hd01
    rw [h1]
    have hc1 := (permWeightSpace_conj_rMatrixOnWeight hq hμ r σ01 (a := 1) (b := 2) (by decide)
      (z 0 / z 2) (weightVec q (μ ∘ σ01) t (z ∘ σ01))).symm
    have h02 : σ01 1 = 0 ∧ σ01 2 = 2 := by decide
    simp only [h02.1, h02.2] at hc1
    have h2 : rMatrixOnWeight hq (fun j ↦ hμ (σ01 j)) r 1 2 (by decide)
          ((z ∘ σ01) 1 / (z ∘ σ01) 2) (weightVec q (μ ∘ σ01) t (z ∘ σ01)) =
        permWeightSpace hq (fun j ↦ hμ (σ01 j)) r σ12
          (weightVec q (μ ∘ ⇑(σ01 * σ12)) t (z ∘ ⇑(σ01 * σ12))) :=
      rMatrixOnWeight_adj_weightVec hq (fun j ↦ hμ (σ01 j)) (fun j ↦ hz (σ01 j)) ht0 hinj
        (1 : Fin 3) (by decide) (by simpa [Function.comp_apply, h02.1, h02.2] using hd02)
    rw [hc1, show z 0 / z 2 = (z ∘ σ01) 1 / (z ∘ σ01) 2 by
        simp [Function.comp_apply, h02.1, h02.2], h2, permWeightSpace_trans]
    have hc2 := (permWeightSpace_conj_rMatrixOnWeight hq hμ r (σ01 * σ12) (a := 0) (b := 1)
      (by decide) (z 1 / z 2) (weightVec q (μ ∘ ⇑(σ01 * σ12)) t (z ∘ ⇑(σ01 * σ12)))).symm
    have h12 : (σ01 * σ12) 0 = 1 ∧ (σ01 * σ12) 1 = 2 := by decide
    simp only [h12.1, h12.2] at hc2
    have h3 : rMatrixOnWeight hq (fun j ↦ hμ ((σ01 * σ12) j)) r 0 1 (by decide)
          ((z ∘ ⇑(σ01 * σ12)) 0 / (z ∘ ⇑(σ01 * σ12)) 1)
          (weightVec q (μ ∘ ⇑(σ01 * σ12)) t (z ∘ ⇑(σ01 * σ12))) =
        permWeightSpace hq (fun j ↦ hμ ((σ01 * σ12) j)) r σ01
          (weightVec q (μ ∘ ⇑(σ01 * σ12 * σ01)) t (z ∘ ⇑(σ01 * σ12 * σ01))) :=
      rMatrixOnWeight_adj_weightVec hq (fun j ↦ hμ ((σ01 * σ12) j)) (fun j ↦ hz ((σ01 * σ12) j))
        ht0 hinj (0 : Fin 3) (by decide) (by simpa [Function.comp_apply, h12.1, h12.2] using hd12)
    rw [hc2, show z 1 / z 2 = (z ∘ ⇑(σ01 * σ12)) 0 / (z ∘ ⇑(σ01 * σ12)) 1 by
        rw [Function.comp_apply, Function.comp_apply, h12.1, h12.2], h3, permWeightSpace_trans]
  rw [hL, hR, hbraid]

private noncomputable def tTriang (q : ℂ) (μ z : Fin 3 → ℂ) {r : ℕ} (idx : WeightIdx 3 r)
    (j : Fin r) : ℂ :=
  if j.1 < idx.1 0 then q ^ (2 * j.1) * ((μ 0)⁻¹ * z 0)
  else if j.1 < idx.1 0 + idx.1 1 then q ^ (2 * (j.1 - idx.1 0)) * ((μ 1)⁻¹ * z 1)
  else q ^ (2 * (j.1 - idx.1 0 - idx.1 1)) * ((μ 2)⁻¹ * z 2)

private def fTriang {r : ℕ} (idx : WeightIdx 3 r) (j : Fin r) : Fin 3 :=
  if j.1 < idx.1 0 then 0 else if j.1 < idx.1 0 + idx.1 1 then 1 else 2

private structure TriangGood (q : ℂ) (μ z : Fin 3 → ℂ) (r : ℕ) : Prop where
  hq : q ≠ 0
  hq_pow : ∀ d : ℕ, 0 < d → d < r → (q ^ 2) ^ d ≠ 1
  hμ : ∀ i : Fin 3, μ i ≠ 0
  hz : ∀ i : Fin 3, z i ≠ 0
  hsite : ∀ (i k : Fin 3) (d : ℕ), i ≠ k → d < r →
    1 - μ i * ((q ^ (2 * d) * ((μ k)⁻¹ * z k)) / z i) ≠ 0 ∧
    μ i - (q ^ (2 * d) * ((μ k)⁻¹ * z k)) / z i ≠ 0
  hpair : ∀ (i k : Fin 3) (d₁ d₂ : ℕ), i ≠ k → d₁ < r → d₂ < r →
    q ^ (2 * d₁) * ((μ i)⁻¹ * z i) ≠ q ^ (2 * d₂) * ((μ k)⁻¹ * z k) ∧
    q ^ (2 * d₁ + 2) * ((μ i)⁻¹ * z i) ≠ q ^ (2 * d₂) * ((μ k)⁻¹ * z k)

private theorem tTriang_ne_zero {q : ℂ} {μ z : Fin 3 → ℂ} {r : ℕ} (hg : TriangGood q μ z r)
    (idx : WeightIdx 3 r) (j : Fin r) : tTriang q μ z idx j ≠ 0 := by
  dsimp only [tTriang]
  split_ifs <;> exact mul_ne_zero (pow_ne_zero _ hg.hq)
    (mul_ne_zero (inv_ne_zero (hg.hμ _)) (hg.hz _))

private theorem tTriang_injective {q : ℂ} {μ z : Fin 3 → ℂ} {r : ℕ} (hg : TriangGood q μ z r)
    (idx : WeightIdx 3 r) : Function.Injective (tTriang q μ z idx) := by
  have hsame : ∀ (i : Fin 3) {d₁ d₂ : ℕ}, d₁ < r → d₂ < r →
      q ^ (2 * d₁) * ((μ i)⁻¹ * z i) = q ^ (2 * d₂) * ((μ i)⁻¹ * z i) → d₁ = d₂ := by
    intro i d₁ d₂ h1 h2 heq
    have hc := mul_right_cancel₀ (mul_ne_zero (inv_ne_zero (hg.hμ i)) (hg.hz i)) heq
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q ^ 2) ^ (d₂ - d₁) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * d₁) hg.hq)
        rw [← pow_mul, ← pow_add, show 2 * d₁ + 2 * (d₂ - d₁) = 2 * d₂ by omega, hc, mul_one]
      exact hg.hq_pow (d₂ - d₁) (by omega) (by omega) this
    · have : (q ^ 2) ^ (d₁ - d₂) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (2 * d₂) hg.hq)
        rw [← pow_mul, ← pow_add, show 2 * d₂ + 2 * (d₁ - d₂) = 2 * d₁ by omega, hc, mul_one]
      exact hg.hq_pow (d₁ - d₂) (by omega) (by omega) this
  intro j₁ j₂ heq; dsimp only [tTriang] at heq
  split_ifs at heq with h1 h2 h3 h4 h5 h6
  · exact Fin.ext (hsame 0 j₁.2 j₂.2 heq)
  · exact absurd heq (hg.hpair 0 1 _ _ (by decide) j₁.2 (by omega)).1
  · exact absurd heq (hg.hpair 0 2 _ _ (by decide) j₁.2 (by omega)).1
  · exact absurd heq (hg.hpair 1 0 _ _ (by decide) (by omega) j₂.2).1
  · exact Fin.ext (by have := hsame 1 (by omega) (by omega) heq; omega)
  · exact absurd heq (hg.hpair 1 2 _ _ (by decide) (by omega) (by omega)).1
  · exact absurd heq (hg.hpair 2 0 _ _ (by decide) (by omega) j₂.2).1
  · exact absurd heq (hg.hpair 2 1 _ _ (by decide) (by omega) (by omega)).1
  · exact Fin.ext (by have := hsame 2 (by omega) (by omega) heq; omega)

private theorem triang_assign_forced {q : ℂ} {μ z : Fin 3 → ℂ} {r : ℕ} (hg : TriangGood q μ z r)
    (idx idx' : WeightIdx 3 r) (assign : WeightAssign idx')
    (hne : (∏ j : Fin r, weightSiteFactor μ (assign.1 j) (tTriang q μ z idx j) z) *
      (∏ a : Fin r, ∏ b ∈ Finset.univ.filter (fun b ↦ assign.1 a < assign.1 b),
        (1 - q ^ 2 * (tTriang q μ z idx a / tTriang q μ z idx b)) /
          (1 - tTriang q μ z idx a / tTriang q μ z idx b)) ≠ 0) :
    idx.1 0 ≤ idx'.1 0 ∧ (idx'.1 0 = idx.1 0 → idx.1 1 ≤ idx'.1 1) ∧
      (idx' = idx → assign.1 = fTriang idx) := by
  have hfin3 : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
  have hsum_idx : idx.1 0 + idx.1 1 + idx.1 2 = r := by
    simpa [Fin.sum_univ_three] using idx.2
  have hsum_idx' : idx'.1 0 + idx'.1 1 + idx'.1 2 = r := by
    simpa [Fin.sum_univ_three] using idx'.2
  have hsf_ne : ∀ j : Fin r, weightSiteFactor μ (assign.1 j) (tTriang q μ z idx j) z ≠ 0 :=
    fun j ↦ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hne)) j (Finset.mem_univ j)
  have hpr_ne : ∀ a b : Fin r, assign.1 a < assign.1 b →
      1 - q ^ 2 * (tTriang q μ z idx a / tTriang q μ z idx b) ≠ 0 := fun a b hab h0 ↦ by
    have hdiv := (Finset.prod_ne_zero_iff.mp ((Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul hne)) a (Finset.mem_univ a))) b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    exact hdiv (by rw [h0, zero_div])
  have h0 : ∀ j : Fin r, j.1 < idx.1 0 → assign.1 j = 0 := by
    intro ⟨m, hm⟩ hlt; induction m with
    | zero =>
      by_contra h0ne
      have hpos : (0 : Fin 3) < assign.1 ⟨0, hm⟩ := Fin.pos_of_ne_zero h0ne
      have hws := hsf_ne ⟨0, hm⟩; rw [weightSiteFactor_def] at hws
      have hfac := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hws)))
        0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      have ht0 : tTriang q μ z idx ⟨0, hm⟩ = (μ 0)⁻¹ * z 0 := by simp [tTriang, hlt]
      rw [ht0] at hfac; apply hfac; field_simp [hg.hμ 0, hg.hz 0]; ring
    | succ m ih =>
      have hm' : m < r := Nat.lt_of_succ_lt hm
      have hprev : assign.1 ⟨m, hm'⟩ = 0 := ih hm' (Nat.lt_of_succ_lt hlt)
      by_contra h0ne
      have hlt_a : assign.1 ⟨m, hm'⟩ < assign.1 ⟨m + 1, hm⟩ := by
        rw [hprev]; exact Fin.pos_of_ne_zero h0ne
      have hpr := hpr_ne ⟨m, hm'⟩ ⟨m + 1, hm⟩ hlt_a
      have ht1 : tTriang q μ z idx ⟨m, hm'⟩ = q ^ (2 * m) * ((μ 0)⁻¹ * z 0) := by
        simp [tTriang, Nat.lt_of_succ_lt hlt]
      have ht2 : tTriang q μ z idx ⟨m + 1, hm⟩ = q ^ (2 * (m + 1)) * ((μ 0)⁻¹ * z 0) := by
        simp [tTriang, hlt]
      rw [ht1, ht2] at hpr; apply hpr
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      field_simp [hg.hq, hg.hμ 0, hg.hz 0]; ring
  have hcard0 : (Finset.univ.filter (fun j : Fin r ↦ j.1 < idx.1 0)).card = idx.1 0 := by
    calc (Finset.univ.filter (fun j : Fin r ↦ j.1 < idx.1 0)).card
        = (Finset.range (idx.1 0)).card :=
          Finset.card_bij (fun j _ ↦ j.1)
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      _ = idx.1 0 := Finset.card_range _
  have hsub0 : Finset.univ.filter (fun j : Fin r ↦ j.1 < idx.1 0) ⊆
      Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 0) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 j (Finset.mem_filter.mp hj).2⟩
  have hle0 : idx.1 0 ≤ idx'.1 0 := by
    rw [← assign.2 0, ← hcard0]; exact Finset.card_le_card hsub0
  have h1_of_eq0 : idx'.1 0 = idx.1 0 →
      (∀ j : Fin r, idx.1 0 ≤ j.1 → assign.1 j ≠ 0) ∧
      ∀ d : ℕ, (hd : d < idx.1 1) → assign.1 ⟨idx.1 0 + d, by omega⟩ = 1 := by
    intro heq0
    have hflt0 : Finset.univ.filter (fun j : Fin r ↦ j.1 < idx.1 0) =
        Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 0) :=
      Finset.eq_of_subset_of_card_le hsub0 (by rw [assign.2 0, heq0, hcard0])
    have hne0 : ∀ j : Fin r, idx.1 0 ≤ j.1 → assign.1 j ≠ 0 := fun j hge ha0 ↦ by
      have hm : j ∈ Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha0⟩
      rw [← hflt0] at hm; exact absurd (Finset.mem_filter.mp hm).2 (not_lt.mpr hge)
    refine ⟨hne0, fun d hd ↦ ?_⟩
    induction d with
    | zero =>
      have hne0' := hne0 ⟨idx.1 0, by omega⟩ le_rfl
      by_contra hne1
      have h2 : assign.1 ⟨idx.1 0, by omega⟩ = 2 := hfin3 _ hne0' hne1
      have hws := hsf_ne ⟨idx.1 0, by omega⟩; rw [weightSiteFactor_def, h2] at hws
      have hfac := (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hws)))
        1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      have ht1 : tTriang q μ z idx ⟨idx.1 0, by omega⟩ = (μ 1)⁻¹ * z 1 := by
        simp [tTriang, show idx.1 0 < idx.1 0 + idx.1 1 by omega]
      rw [ht1] at hfac; apply hfac; field_simp [hg.hμ 1, hg.hz 1]; ring
    | succ d ih =>
      have hprev := ih (Nat.lt_of_succ_lt hd)
      have hne0' := hne0 ⟨idx.1 0 + (d + 1), by omega⟩ (by dsimp; omega)
      by_contra hne1
      have h2 : assign.1 ⟨idx.1 0 + (d + 1), by omega⟩ = 2 := hfin3 _ hne0' hne1
      have hlt_a : assign.1 ⟨idx.1 0 + d, by omega⟩ < assign.1 ⟨idx.1 0 + (d + 1), by omega⟩ := by
        rw [hprev, h2]; decide
      have hpr := hpr_ne ⟨idx.1 0 + d, by omega⟩ ⟨idx.1 0 + (d + 1), by omega⟩ hlt_a
      have ht1 : tTriang q μ z idx ⟨idx.1 0 + d, by omega⟩ = q ^ (2 * d) * ((μ 1)⁻¹ * z 1) := by
        simp [tTriang, show ¬ (idx.1 0 + d < idx.1 0) by omega,
          show idx.1 0 + d < idx.1 0 + idx.1 1 by omega]
      have ht2 : tTriang q μ z idx ⟨idx.1 0 + (d + 1), by omega⟩ =
          q ^ (2 * (d + 1)) * ((μ 1)⁻¹ * z 1) := by
        simp [tTriang, show ¬ (idx.1 0 + (d + 1) < idx.1 0) by omega,
          show idx.1 0 + (d + 1) < idx.1 0 + idx.1 1 by omega]
      rw [ht1, ht2] at hpr; apply hpr
      rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]
      field_simp [hg.hq, hg.hμ 1, hg.hz 1]; ring
  have hcard1 : (Finset.univ.filter (fun j : Fin r ↦
      idx.1 0 ≤ j.1 ∧ j.1 < idx.1 0 + idx.1 1)).card = idx.1 1 := by
    calc (Finset.univ.filter (fun j : Fin r ↦ idx.1 0 ≤ j.1 ∧ j.1 < idx.1 0 + idx.1 1)).card
        = (Finset.range (idx.1 1)).card :=
          Finset.card_bij (fun j _ ↦ j.1 - idx.1 0)
            (fun _ hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega))
            (fun d hd ↦ ⟨⟨idx.1 0 + d, by have := Finset.mem_range.mp hd; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hd; dsimp; omega⟩, by dsimp; omega⟩)
      _ = idx.1 1 := Finset.card_range _
  refine ⟨hle0, fun heq0 ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := (h1_of_eq0 heq0).2
    have hsub1 : Finset.univ.filter (fun j : Fin r ↦ idx.1 0 ≤ j.1 ∧ j.1 < idx.1 0 + idx.1 1) ⊆
        Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 1) := fun j hj ↦ by
      obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).2
      have h := h1 (j.1 - idx.1 0) (by omega)
      have hj_eq : (⟨idx.1 0 + (j.1 - idx.1 0), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      rw [hj_eq] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← assign.2 1, ← hcard1]; exact Finset.card_le_card hsub1
  · subst idx'
    obtain ⟨hne0, h1⟩ := h1_of_eq0 rfl
    have hsub1 : Finset.univ.filter (fun j : Fin r ↦ idx.1 0 ≤ j.1 ∧ j.1 < idx.1 0 + idx.1 1) ⊆
        Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 1) := fun j hj ↦ by
      obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).2
      have h := h1 (j.1 - idx.1 0) (by omega)
      have hj_eq : (⟨idx.1 0 + (j.1 - idx.1 0), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      rw [hj_eq] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hflt1 : Finset.univ.filter (fun j : Fin r ↦ idx.1 0 ≤ j.1 ∧ j.1 < idx.1 0 + idx.1 1) =
        Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 1) :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [assign.2 1, hcard1])
    funext j; dsimp only [fTriang]
    by_cases hlt0 : j.1 < idx.1 0
    · simp only [hlt0, ↓reduceIte]; exact h0 j hlt0
    · by_cases hlt1 : j.1 < idx.1 0 + idx.1 1
      · simp only [hlt0, hlt1, ↓reduceIte]
        have h := h1 (j.1 - idx.1 0) (by omega)
        have hj_eq : (⟨idx.1 0 + (j.1 - idx.1 0), by omega⟩ : Fin r) = j :=
          Fin.ext (by dsimp; omega)
        rwa [hj_eq] at h
      · simp only [hlt0, hlt1, ↓reduceIte]
        have h0' := hne0 j (by omega)
        have h1' : assign.1 j ≠ 1 := fun ha1 ↦ by
          have hm : j ∈ Finset.univ.filter (fun j : Fin r ↦ assign.1 j = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha1⟩
          rw [← hflt1] at hm; exact hlt1 (Finset.mem_filter.mp hm).2.2
        exact hfin3 _ h0' h1'

private theorem ybe3_of_triangGood {q : ℂ} {μ z : Fin 3 → ℂ} {r : ℕ} (hg : TriangGood q μ z r)
    (hd01 : rMatrixDenom q (μ 0) (μ 1) (z 0 / z 1) r ≠ 0)
    (hd02 : rMatrixDenom q (μ 0) (μ 2) (z 0 / z 2) r ≠ 0)
    (hd12 : rMatrixDenom q (μ 1) (μ 2) (z 1 / z 2) r ≠ 0) :
    rMatrixOnWeight hg.hq hg.hμ r 0 1 (by decide) (z 0 / z 1) *
      rMatrixOnWeight hg.hq hg.hμ r 0 2 (by decide) (z 0 / z 2) *
      rMatrixOnWeight hg.hq hg.hμ r 1 2 (by decide) (z 1 / z 2) =
    rMatrixOnWeight hg.hq hg.hμ r 1 2 (by decide) (z 1 / z 2) *
      rMatrixOnWeight hg.hq hg.hμ r 0 2 (by decide) (z 0 / z 2) *
      rMatrixOnWeight hg.hq hg.hμ r 0 1 (by decide) (z 0 / z 1) := by
  let fam : WeightIdx 3 r → WeightSpace q μ r := fun idx ↦ weightVec q μ (tTriang q μ z idx) z
  let key : WeightIdx 3 r → ℕ := fun idx ↦ idx.1 0 * (r + 1) + idx.1 1
  have hkey_inj : Function.Injective key := fun idx₁ idx₂ heq ↦ by
    dsimp only [key] at heq
    have hs1 : idx₁.1 0 + idx₁.1 1 + idx₁.1 2 = r := by simpa [Fin.sum_univ_three] using idx₁.2
    have hs2 : idx₂.1 0 + idx₂.1 1 + idx₂.1 2 = r := by simpa [Fin.sum_univ_three] using idx₂.2
    have h0 : idx₁.1 0 = idx₂.1 0 := by nlinarith
    have h1 : idx₁.1 1 = idx₂.1 1 := by nlinarith
    have h2 : idx₁.1 2 = idx₂.1 2 := by omega
    apply Subtype.ext; funext i; fin_cases i <;> assumption
  have hlt_zero : ∀ idx idx' : WeightIdx 3 r, key idx' < key idx →
      weightCoeffPart q μ idx' (tTriang q μ z idx) z = 0 := fun idx idx' hlt ↦ by
    have hs1 : idx.1 0 + idx.1 1 + idx.1 2 = r := by simpa [Fin.sum_univ_three] using idx.2
    have hs2 : idx'.1 0 + idx'.1 1 + idx'.1 2 = r := by simpa [Fin.sum_univ_three] using idx'.2
    rw [weightCoeffPart_def, Finset.sum_eq_zero, mul_zero]
    intro assign _; by_contra hne
    obtain ⟨hle0, hle1, _⟩ := triang_assign_forced hg idx idx' assign hne
    rcases lt_or_eq_of_le hle0 with h0 | h0
    · dsimp only [key] at hlt; nlinarith
    · have := hle1 h0.symm; dsimp only [key] at hlt; nlinarith
  have hdiag_ne : ∀ idx : WeightIdx 3 r, weightCoeffPart q μ idx (tTriang q μ z idx) z ≠ 0 := by
    intro idx
    have hs : idx.1 0 + idx.1 1 + idx.1 2 = r := by simpa [Fin.sum_univ_three] using idx.2
    let f0 : WeightAssign idx := ⟨fTriang idx, fun i ↦ by
      fin_cases i
      · calc (Finset.univ.filter (fun j : Fin r ↦ fTriang idx j = 0)).card
            = (Finset.range (idx.1 0)).card :=
              Finset.card_bij (fun j _ ↦ j.1)
                (fun j hj ↦ Finset.mem_range.mpr (by
                  have h := (Finset.mem_filter.mp hj).2; dsimp only [fTriang] at h
                  split_ifs at h with h1 h2
                  · exact h1
                  · exact absurd h (by decide)
                  · exact absurd h (by decide)))
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp [fTriang, Finset.mem_range.mp hm]⟩, rfl⟩)
          _ = idx.1 0 := Finset.card_range _
      · calc (Finset.univ.filter (fun j : Fin r ↦ fTriang idx j = 1)).card
            = (Finset.range (idx.1 1)).card :=
              Finset.card_bij (fun j _ ↦ j.1 - idx.1 0)
                (fun j hj ↦ Finset.mem_range.mpr (by
                  have h := (Finset.mem_filter.mp hj).2; dsimp only [fTriang] at h
                  split_ifs at h with h1 h2
                  · exact absurd h (by decide)
                  · omega
                  · exact absurd h (by decide)))
                (fun j₁ hj₁ j₂ hj₂ h ↦ by
                  have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
                  dsimp only [fTriang] at h1 h2
                  have h1' : ¬ j₁.1 < idx.1 0 := by
                    split_ifs at h1 with ha _
                    · exact absurd h1 (by decide)
                    · exact ha
                    · exact absurd h1 (by decide)
                  have h2' : ¬ j₂.1 < idx.1 0 := by
                    split_ifs at h2 with hc _
                    · exact absurd h2 (by decide)
                    · exact hc
                    · exact absurd h2 (by decide)
                  exact Fin.ext (by omega))
                (fun d hd ↦ ⟨⟨idx.1 0 + d, by have := Finset.mem_range.mp hd; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have := Finset.mem_range.mp hd
                    simp [fTriang, show ¬ (idx.1 0 + d < idx.1 0) by omega,
                      show idx.1 0 + d < idx.1 0 + idx.1 1 by omega]⟩, by dsimp; omega⟩)
          _ = idx.1 1 := Finset.card_range _
      · calc (Finset.univ.filter (fun j : Fin r ↦ fTriang idx j = 2)).card
            = (Finset.range (idx.1 2)).card :=
              Finset.card_bij (fun j _ ↦ j.1 - idx.1 0 - idx.1 1)
                (fun j hj ↦ Finset.mem_range.mpr (by
                  have h := (Finset.mem_filter.mp hj).2; dsimp only [fTriang] at h
                  split_ifs at h with h1 h2
                  · exact absurd h (by decide)
                  · exact absurd h (by decide)
                  · have := j.2; omega))
                (fun j₁ hj₁ j₂ hj₂ h ↦ by
                  have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
                  dsimp only [fTriang] at h1 h2
                  have h1' : ¬ j₁.1 < idx.1 0 + idx.1 1 := by
                    split_ifs at h1 with _ hb
                    · exact absurd h1 (by decide)
                    · exact absurd h1 (by decide)
                    · exact hb
                  have h2' : ¬ j₂.1 < idx.1 0 + idx.1 1 := by
                    split_ifs at h2 with _ hd
                    · exact absurd h2 (by decide)
                    · exact absurd h2 (by decide)
                    · exact hd
                  exact Fin.ext (by omega))
                (fun d hd ↦ ⟨⟨idx.1 0 + idx.1 1 + d, by have := Finset.mem_range.mp hd; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp [fTriang, show ¬ (idx.1 0 + idx.1 1 + d < idx.1 0) by omega,
                      show ¬ (idx.1 0 + idx.1 1 + d < idx.1 0 + idx.1 1) by omega]⟩,
                  by dsimp; omega⟩)
          _ = idx.1 2 := Finset.card_range _⟩
    rw [weightCoeffPart_def, Finset.sum_eq_single f0]
    · refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hg.hq)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
          (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_))
      · rw [weightSiteFactor_def]
        refine mul_ne_zero (mul_ne_zero (div_ne_zero (tTriang_ne_zero hg idx j) (hg.hz _))
          (Finset.prod_ne_zero_iff.mpr fun i' hi' ↦ ?_))
          (Finset.prod_ne_zero_iff.mpr fun i'' hi'' ↦ ?_)
        · have hne_i : i' ≠ f0.1 j := ne_of_lt (Finset.mem_filter.mp hi').2
          dsimp only [f0, fTriang, tTriang] at hne_i ⊢
          split_ifs at hne_i ⊢
          · exact (hg.hsite i' 0 _ hne_i j.2).1
          · exact (hg.hsite i' 1 _ hne_i (by omega)).1
          · exact (hg.hsite i' 2 _ hne_i (by omega)).1
        · have hne_i : i'' ≠ f0.1 j := (ne_of_lt (Finset.mem_filter.mp hi'').2).symm
          dsimp only [f0, fTriang, tTriang] at hne_i ⊢
          split_ifs at hne_i ⊢
          · exact (hg.hsite i'' 0 _ hne_i j.2).2
          · exact (hg.hsite i'' 1 _ hne_i (by omega)).2
          · exact (hg.hsite i'' 2 _ hne_i (by omega)).2
      · have hlt_f := (Finset.mem_filter.mp hb).2
        have hne_ab : f0.1 a ≠ f0.1 b := ne_of_lt hlt_f
        have htb := tTriang_ne_zero hg idx b
        have hden : 1 - tTriang q μ z idx a / tTriang q μ z idx b ≠ 0 := by
          intro h0; have : tTriang q μ z idx a = tTriang q μ z idx b := by
            rw [sub_eq_zero] at h0; exact (div_eq_one_iff_eq htb).mp h0.symm
          exact hne_ab (congrArg f0.1 (tTriang_injective hg idx this))
        have hnum : 1 - q ^ 2 * (tTriang q μ z idx a / tTriang q μ z idx b) ≠ 0 := by
          intro h0
          have heq : q ^ 2 * tTriang q μ z idx a = tTriang q μ z idx b := by
            rw [sub_eq_zero, ← mul_div_assoc] at h0; exact (div_eq_one_iff_eq htb).mp h0.symm
          have hpow : ∀ (c : ℕ) (w : ℂ), q ^ 2 * (q ^ (2 * c) * w) = q ^ (2 * c + 2) * w :=
            fun c w ↦ by rw [pow_add]; ring
          dsimp only [f0, fTriang, tTriang] at hne_ab heq
          split_ifs at hne_ab heq <;> first
            | exact hne_ab rfl
            | (rw [hpow] at heq; exact (hg.hpair _ _ _ _ hne_ab (by omega) (by omega)).2 heq)
        exact div_ne_zero hnum hden
    · intro assign _ hne; by_contra h0
      exact hne (Subtype.ext ((triang_assign_forced hg idx idx assign h0).2.2 rfl))
    · intro h; exact absurd (Finset.mem_univ f0) h
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum
    by_contra hall; push Not at hall
    let S := Finset.univ.filter (fun idx : WeightIdx 3 r ↦ coeff idx ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨idx, hidx⟩ := hall; exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    obtain ⟨idx₀, hidx₀, hmin⟩ := Finset.exists_min_image S key hS
    have hc0 : coeff idx₀ ≠ 0 := (Finset.mem_filter.mp hidx₀).2
    have hrepr := congrArg (fun v ↦ (weightSpaceBasis hg.hq hg.hμ r).repr v idx₀) hsum
    simp only [map_sum, map_smul, map_zero, Finsupp.zero_apply, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul, fam, weightSpaceBasis_repr_weightVec hg.hq hg.hμ] at hrepr
    rw [Finset.sum_eq_single idx₀] at hrepr
    · exact absurd (mul_eq_zero.mp hrepr) (not_or.mpr ⟨hc0, hdiag_ne idx₀⟩)
    · intro idx _ hne
      by_cases hci : coeff idx = 0
      · simp [hci]
      · have hle := hmin idx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
        have hlt : key idx₀ < key idx := lt_of_le_of_ne hle fun h ↦ hne (hkey_inj h).symm
        rw [hlt_zero idx idx₀ hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ idx₀) h
  have : Module.Finite ℂ (WeightSpace q μ r) :=
    Module.Finite.of_basis (weightSpaceBasis hg.hq hg.hμ r)
  have hspan : Submodule.span ℂ (Set.range fam) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hli, Module.finrank_eq_card_basis (weightSpaceBasis hg.hq hg.hμ r)]
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ Submodule.span ℂ (Set.range fam) := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun _ _ _ ha ↦ by rw [map_smul, map_smul, ha]) hv
  rintro _ ⟨idx, rfl⟩
  exact ybe3_on_weightVec hg.hq hg.hμ hg.hz (tTriang_ne_zero hg idx) (tTriang_injective hg idx)
    hd01 hd02 hd12

private def IsPolyC (f : ℂ → ℂ) : Prop := ∃ P : Polynomial ℂ, ∀ u, f u = P.eval u
private def IsPolyRatC (f : ℂ → ℂ) : Prop :=
  ∃ (N : ℕ) (P : Polynomial ℂ), ∀ u : ℂ, u ≠ 0 → u ^ N * f u = P.eval u

private theorem isPolyC_const (c : ℂ) : IsPolyC (fun _ ↦ c) := ⟨Polynomial.C c, fun _ ↦ by simp⟩
private theorem isPolyC_id : IsPolyC id := ⟨Polynomial.X, fun _ ↦ by simp⟩
private theorem isPolyC_add {f g : ℂ → ℂ} : IsPolyC f → IsPolyC g → IsPolyC (fun u ↦ f u + g u)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, fun u ↦ by simp [hP, hQ]⟩
private theorem isPolyC_sub {f g : ℂ → ℂ} : IsPolyC f → IsPolyC g → IsPolyC (fun u ↦ f u - g u)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P - Q, fun u ↦ by simp [hP, hQ]⟩
private theorem isPolyC_mul {f g : ℂ → ℂ} : IsPolyC f → IsPolyC g → IsPolyC (fun u ↦ f u * g u)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, fun u ↦ by simp [hP, hQ]⟩
private theorem isPolyC_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyC (f i)) : IsPolyC (fun u ↦ ∑ i ∈ s, f i u) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isPolyC_const 0
  | insert a s has ih =>
    simpa [Finset.sum_insert has] using isPolyC_add
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem isPolyC_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyC (f i)) : IsPolyC (fun u ↦ ∏ i ∈ s, f i u) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isPolyC_const 1
  | insert a s has ih =>
    simpa [Finset.prod_insert has] using isPolyC_mul
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem isPolyC_eq_zero_of_finite_compl {f : ℂ → ℂ} (hf : IsPolyC f) {S : Set ℂ}
    (hS : S.Finite) (h0 : ∀ u ∉ S, f u = 0) : ∀ u, f u = 0 := by
  rcases hf with ⟨P, hP⟩
  have hinf : {u : ℂ | P.IsRoot u}.Infinite := (Set.infinite_univ.sdiff hS).mono fun u hu ↦ by
    change P.eval u = 0; rw [← hP u]; exact h0 u hu.2
  have hP0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro u; rw [hP u, hP0, Polynomial.eval_zero]

private theorem isPolyRatC_const (c : ℂ) : IsPolyRatC (fun _ ↦ c) :=
  ⟨0, Polynomial.C c, fun _ _ ↦ by simp⟩
private theorem isPolyRatC_zpow (k : ℤ) : IsPolyRatC (fun u : ℂ ↦ u ^ k) := by
  cases k with
  | ofNat m => exact ⟨0, Polynomial.X ^ m, fun u _ ↦ by simp⟩
  | negSucc m => exact ⟨m + 1, 1, fun u hu ↦ by
      simp [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero (m + 1) hu)]⟩
private theorem isPolyRatC_add {f g : ℂ → ℂ} :
    IsPolyRatC f → IsPolyRatC g → IsPolyRatC (fun u ↦ f u + g u)
  | ⟨N1, P1, h1⟩, ⟨N2, P2, h2⟩ =>
    ⟨N1 + N2, Polynomial.X ^ N2 * P1 + Polynomial.X ^ N1 * P2, fun u hu ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        ← h1 u hu, ← h2 u hu, pow_add]; ring⟩
private theorem isPolyRatC_sub {f g : ℂ → ℂ} :
    IsPolyRatC f → IsPolyRatC g → IsPolyRatC (fun u ↦ f u - g u)
  | ⟨N1, P1, h1⟩, ⟨N2, P2, h2⟩ =>
    ⟨N1 + N2, Polynomial.X ^ N2 * P1 - Polynomial.X ^ N1 * P2, fun u hu ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        ← h1 u hu, ← h2 u hu, pow_add]; ring⟩
private theorem isPolyRatC_mul {f g : ℂ → ℂ} :
    IsPolyRatC f → IsPolyRatC g → IsPolyRatC (fun u ↦ f u * g u)
  | ⟨N1, P1, h1⟩, ⟨N2, P2, h2⟩ =>
    ⟨N1 + N2, P1 * P2, fun u hu ↦ by
      simp only [Polynomial.eval_mul, ← h1 u hu, ← h2 u hu, pow_add]; ring⟩
private theorem isPolyRatC_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyRatC (f i)) : IsPolyRatC (fun u ↦ ∑ i ∈ s, f i u) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isPolyRatC_const 0
  | insert a s has ih =>
    simpa [Finset.sum_insert has] using isPolyRatC_add
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem isPolyRatC_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyRatC (f i)) : IsPolyRatC (fun u ↦ ∏ i ∈ s, f i u) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using isPolyRatC_const 1
  | insert a s has ih =>
    simpa [Finset.prod_insert has] using isPolyRatC_mul
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem isPolyRatC_eq_zero_of_finite_compl {f : ℂ → ℂ} (hf : IsPolyRatC f) {S : Set ℂ}
    (hS : S.Finite) (h0 : ∀ u ∉ S, u ≠ 0 → f u = 0) : ∀ u, u ≠ 0 → f u = 0 := by
  rcases hf with ⟨N, P, hP⟩
  have hinf : {u : ℂ | P.IsRoot u}.Infinite :=
    (Set.infinite_univ.sdiff (hS.union (Set.finite_singleton 0))).mono fun u hu ↦ by
      change P.eval u = 0
      have hu0 : u ≠ 0 := fun h ↦ hu.2 (Or.inr h)
      rw [← hP u hu0, h0 u (fun h ↦ hu.2 (Or.inl h)) hu0, mul_zero]
  have hP0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro u hu; have h := hP u hu; rw [hP0, Polynomial.eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero N hu)

private theorem rMatrixDenom_split (q μ₁ μ₂ x : ℂ) {k r : ℕ} (hkr : k ≤ r) :
    rMatrixDenom q μ₁ μ₂ x r =
      rMatrixDenom q μ₁ μ₂ x k * ∏ s ∈ Finset.Ico k r, (μ₁ * μ₂ - (q ^ 2) ^ s * x) := by
  rw [rMatrixDenom_def, rMatrixDenom_def, Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.prod_Ico_consecutive _ (Nat.zero_le k) hkr]

private noncomputable def rMatrixCleared (q μ₁ μ₂ x : ℂ) (r a b c d : ℕ) : ℂ :=
  rMatrixNumEntry q μ₁ μ₂ x a b c d * ∏ s ∈ Finset.Ico (a + b) r, (μ₁ * μ₂ - (q ^ 2) ^ s * x)

private theorem rMatrixDenom_mul_entry (q μ₁ μ₂ x : ℂ) {r a b : ℕ} (hab : a + b ≤ r)
    (c d : ℕ) (hd : rMatrixDenom q μ₁ μ₂ x r ≠ 0) :
    rMatrixDenom q μ₁ μ₂ x r * rMatrixEntry q μ₁ μ₂ x a b c d =
      rMatrixCleared q μ₁ μ₂ x r a b c d := by
  rw [rMatrixEntry_def, rMatrixDenom_split q μ₁ μ₂ x hab, mul_comm (rMatrixDenom q μ₁ μ₂ x (a + b)),
    mul_assoc, mul_div_cancel₀ _ (rMatrixDenom_ne_zero_of_le hab hd), mul_comm]; rfl

private theorem isPolyC_rMatrixCleared_mul (q μ₁ μ₂ c : ℂ) (r a b c' d' : ℕ) :
    IsPolyC (fun u ↦ rMatrixCleared q μ₁ μ₂ (c * u) r a b c' d') := by
  have hnum : IsPolyC (fun u ↦ rMatrixNumEntry q μ₁ μ₂ (c * u) a b c' d') :=
    ⟨rMatrixNumCoeff (Polynomial.C (q ^ 2)) (Polynomial.C (q⁻¹ ^ 2)) (Polynomial.C μ₁)
      (Polynomial.C μ₂) (Polynomial.C c * Polynomial.X) a b c' d', fun u ↦ by
      have h := (map_rMatrixNumCoeff (Polynomial.evalRingHom u) (Polynomial.C (q ^ 2))
        (Polynomial.C (q⁻¹ ^ 2)) (Polynomial.C μ₁) (Polynomial.C μ₂)
        (Polynomial.C c * Polynomial.X) a b c' d').symm
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, ← rMatrixNumEntry_def] using h⟩
  exact isPolyC_mul hnum (isPolyC_prod _ _ fun s _ ↦
    isPolyC_sub (isPolyC_const _)
      (isPolyC_mul (isPolyC_const _) (isPolyC_mul (isPolyC_const c) isPolyC_id)))

private theorem isPolyRatC_rMatrixCleared_q (μ₁ μ₂ x : ℂ) (r a b c d : ℕ) :
    IsPolyRatC (fun q ↦ rMatrixCleared q μ₁ μ₂ x r a b c d) := by
  have hnum : IsPolyRatC (fun q ↦ rMatrixNumEntry q μ₁ μ₂ x a b c d) := by
    have hL : ∀ F : AddMonoidAlgebra ℤ (Fin 4 → ℤ),
        IsPolyRatC (fun q ↦ laurentEval4 ![x, q, μ₁, μ₂] F) := fun F ↦ by
      induction F using AddMonoidAlgebra.induction_linear with
      | zero => simpa using isPolyRatC_const 0
      | add f g hf hg => simpa [map_add] using isPolyRatC_add hf hg
      | single e k =>
        have h1 : (fun q ↦ laurentEval4 ![x, q, μ₁, μ₂] (AddMonoidAlgebra.single e k)) =
            fun q ↦ ((k : ℂ) * x ^ e 0 * μ₁ ^ e 2 * μ₂ ^ e 3) * q ^ e 1 := by
          funext q; rw [laurentEval4_single, Fin.prod_univ_four]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
          ring
        rw [h1]
        exact isPolyRatC_mul (isPolyRatC_const _) (isPolyRatC_zpow (e 1))
    rcases hL (rMatrixNumLaurent a b c d) with ⟨N, P, hP⟩
    exact ⟨N, P, fun q hq ↦ by
      dsimp only; rw [← laurentEval4_rMatrixNumLaurent hq, hP q hq]⟩
  exact isPolyRatC_mul hnum (isPolyRatC_prod _ _ fun s _ ↦
    isPolyRatC_sub (isPolyRatC_const _) (isPolyRatC_mul
      ⟨0, Polynomial.X ^ (2 * s), fun q _ ↦ by simp [pow_mul]⟩ (isPolyRatC_const x)))

private theorem weightSpaceBasis_repr_triple {q : ℂ} (hq : q ≠ 0) {m : ℕ} {ν : Fin m → ℂ}
    (hν : ∀ j, ν j ≠ 0) (s : ℕ) (A C D : Module.End ℂ (WeightSpace q ν s))
    (u v : WeightIdx m s) :
    (weightSpaceBasis hq hν s).repr ((A * C * D) (weightSpaceBasis hq hν s u)) v =
      ∑ k₁ : WeightIdx m s, ∑ k₂ : WeightIdx m s,
        (weightSpaceBasis hq hν s).repr (D (weightSpaceBasis hq hν s u)) k₁ *
        (weightSpaceBasis hq hν s).repr (C (weightSpaceBasis hq hν s k₁)) k₂ *
        (weightSpaceBasis hq hν s).repr (A (weightSpaceBasis hq hν s k₂)) v := by
  let B' := weightSpaceBasis hq hν s
  have hexp : ∀ (T : Module.End ℂ (WeightSpace q ν s)) (w : WeightSpace q ν s)
      (idx : WeightIdx m s),
      B'.repr (T w) idx = ∑ k : WeightIdx m s, B'.repr w k * B'.repr (T (B' k)) idx :=
    fun T w idx ↦ by
      conv_lhs => rw [← B'.sum_repr w, map_sum, map_sum, Finset.sum_apply']
      exact Finset.sum_congr rfl fun k _ ↦ by simp [map_smul, smul_eq_mul]
  change B'.repr ((A * C * D) (B' u)) v = _
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hexp A]
  simp_rw [hexp C (D (B' u)), Finset.sum_mul]
  rw [Finset.sum_comm]

private noncomputable def ybe3Cleared (q : ℂ) (μ : Fin 3 → ℂ) (x y : ℂ) {r : ℕ}
    (idx idx' : WeightIdx 3 r) : ℂ :=
  (∑ k₁ : WeightIdx 3 r, ∑ k₂ : WeightIdx 3 r,
    (if k₁.1 0 = idx.1 0 then rMatrixCleared q (μ 1) (μ 2) y r (idx.1 1) (idx.1 2) (k₁.1 1) (k₁.1 2)
      else 0) *
    (if k₂.1 1 = k₁.1 1 then
      rMatrixCleared q (μ 0) (μ 2) (x * y) r (k₁.1 0) (k₁.1 2) (k₂.1 0) (k₂.1 2) else 0) *
    (if idx'.1 2 = k₂.1 2 then
      rMatrixCleared q (μ 0) (μ 1) x r (k₂.1 0) (k₂.1 1) (idx'.1 0) (idx'.1 1) else 0)) -
  (∑ k₁ : WeightIdx 3 r, ∑ k₂ : WeightIdx 3 r,
    (if k₁.1 2 = idx.1 2 then rMatrixCleared q (μ 0) (μ 1) x r (idx.1 0) (idx.1 1) (k₁.1 0) (k₁.1 1)
      else 0) *
    (if k₂.1 1 = k₁.1 1 then
      rMatrixCleared q (μ 0) (μ 2) (x * y) r (k₁.1 0) (k₁.1 2) (k₂.1 0) (k₂.1 2) else 0) *
    (if idx'.1 0 = k₂.1 0 then
      rMatrixCleared q (μ 1) (μ 2) y r (k₂.1 1) (k₂.1 2) (idx'.1 1) (idx'.1 2) else 0))

private theorem ybe3Cleared_eq_mul_repr {q : ℂ} (hq : q ≠ 0) {μ : Fin 3 → ℂ} (hμ : ∀ j, μ j ≠ 0)
    (x y : ℂ) {r : ℕ} (hd01 : rMatrixDenom q (μ 0) (μ 1) x r ≠ 0)
    (hd02 : rMatrixDenom q (μ 0) (μ 2) (x * y) r ≠ 0)
    (hd12 : rMatrixDenom q (μ 1) (μ 2) y r ≠ 0) (idx idx' : WeightIdx 3 r) :
    ybe3Cleared q μ x y idx idx' =
      (rMatrixDenom q (μ 0) (μ 1) x r * rMatrixDenom q (μ 0) (μ 2) (x * y) r *
        rMatrixDenom q (μ 1) (μ 2) y r) *
      ((weightSpaceBasis hq hμ r).repr
          ((rMatrixOnWeight hq hμ r 0 1 (by decide) x *
            rMatrixOnWeight hq hμ r 0 2 (by decide) (x * y) *
            rMatrixOnWeight hq hμ r 1 2 (by decide) y) (weightSpaceBasis hq hμ r idx)) idx' -
       (weightSpaceBasis hq hμ r).repr
          ((rMatrixOnWeight hq hμ r 1 2 (by decide) y *
            rMatrixOnWeight hq hμ r 0 2 (by decide) (x * y) *
            rMatrixOnWeight hq hμ r 0 1 (by decide) x) (weightSpaceBasis hq hμ r idx)) idx') := by
  have hcond01 : ∀ k₁ k₂ : WeightIdx 3 r,
      (∀ i : Fin 3, i ≠ 0 → i ≠ 1 → k₂.1 i = k₁.1 i) ↔ k₂.1 2 = k₁.1 2 := fun k₁ k₂ ↦
    ⟨fun h ↦ h 2 (by decide) (by decide), fun h i h0 h1 ↦ by fin_cases i <;> simp_all⟩
  have hcond02 : ∀ k₁ k₂ : WeightIdx 3 r,
      (∀ i : Fin 3, i ≠ 0 → i ≠ 2 → k₂.1 i = k₁.1 i) ↔ k₂.1 1 = k₁.1 1 := fun k₁ k₂ ↦
    ⟨fun h ↦ h 1 (by decide) (by decide), fun h i h0 h2 ↦ by fin_cases i <;> simp_all⟩
  have hcond12 : ∀ k₁ k₂ : WeightIdx 3 r,
      (∀ i : Fin 3, i ≠ 1 → i ≠ 2 → k₂.1 i = k₁.1 i) ↔ k₂.1 0 = k₁.1 0 := fun k₁ k₂ ↦
    ⟨fun h ↦ h 0 (by decide) (by decide), fun h i h1 h2 ↦ by fin_cases i <;> simp_all⟩
  have hle : ∀ (k : WeightIdx 3 r), k.1 0 + k.1 1 ≤ r ∧ k.1 0 + k.1 2 ≤ r ∧ k.1 1 + k.1 2 ≤ r :=
    fun k ↦ by have := k.2; rw [Fin.sum_univ_three] at this; omega
  rw [weightSpaceBasis_repr_triple hq hμ r, weightSpaceBasis_repr_triple hq hμ r, mul_sub,
    Finset.mul_sum, Finset.mul_sum]
  dsimp only [ybe3Cleared]; congr 1
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [weightSpaceBasis_repr_rMatrixOnWeight, hcond01, hcond02, hcond12]
    split_ifs
    · rw [← rMatrixDenom_mul_entry q (μ 0) (μ 1) x (hle k₂).1 _ _ hd01,
        ← rMatrixDenom_mul_entry q (μ 0) (μ 2) (x * y) (hle k₁).2.1 _ _ hd02,
        ← rMatrixDenom_mul_entry q (μ 1) (μ 2) y (hle idx).2.2 _ _ hd12]; ring
    all_goals ring
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [weightSpaceBasis_repr_rMatrixOnWeight, hcond01, hcond02, hcond12]
    split_ifs
    · rw [← rMatrixDenom_mul_entry q (μ 0) (μ 1) x (hle idx).1 _ _ hd01,
        ← rMatrixDenom_mul_entry q (μ 0) (μ 2) (x * y) (hle k₁).2.1 _ _ hd02,
        ← rMatrixDenom_mul_entry q (μ 1) (μ 2) y (hle k₂).2.2 _ _ hd12]; ring
    all_goals ring

private theorem isPolyC_ybe3Cleared_x (q : ℂ) (μ : Fin 3 → ℂ) (y : ℂ) {r : ℕ}
    (idx idx' : WeightIdx 3 r) : IsPolyC (fun x ↦ ybe3Cleared q μ x y idx idx') := by
  refine isPolyC_sub (isPolyC_sum _ _ fun k₁ _ ↦ isPolyC_sum _ _ fun k₂ _ ↦ ?_)
    (isPolyC_sum _ _ fun k₁ _ ↦ isPolyC_sum _ _ fun k₂ _ ↦ ?_)
  · refine isPolyC_mul (isPolyC_mul (isPolyC_const _) ?_) ?_
    · split_ifs
      · simpa [mul_comm y] using isPolyC_rMatrixCleared_mul q (μ 0) (μ 2) y r (k₁.1 0) (k₁.1 2)
          (k₂.1 0) (k₂.1 2)
      · exact isPolyC_const 0
    · split_ifs
      · simpa using isPolyC_rMatrixCleared_mul q (μ 0) (μ 1) 1 r (k₂.1 0) (k₂.1 1)
          (idx'.1 0) (idx'.1 1)
      · exact isPolyC_const 0
  · refine isPolyC_mul (isPolyC_mul ?_ ?_) (isPolyC_const _)
    · split_ifs
      · simpa using isPolyC_rMatrixCleared_mul q (μ 0) (μ 1) 1 r (idx.1 0) (idx.1 1)
          (k₁.1 0) (k₁.1 1)
      · exact isPolyC_const 0
    · split_ifs
      · simpa [mul_comm y] using isPolyC_rMatrixCleared_mul q (μ 0) (μ 2) y r (k₁.1 0) (k₁.1 2)
          (k₂.1 0) (k₂.1 2)
      · exact isPolyC_const 0

private theorem isPolyC_ybe3Cleared_y (q : ℂ) (μ : Fin 3 → ℂ) (x : ℂ) {r : ℕ}
    (idx idx' : WeightIdx 3 r) : IsPolyC (fun y ↦ ybe3Cleared q μ x y idx idx') := by
  refine isPolyC_sub (isPolyC_sum _ _ fun k₁ _ ↦ isPolyC_sum _ _ fun k₂ _ ↦ ?_)
    (isPolyC_sum _ _ fun k₁ _ ↦ isPolyC_sum _ _ fun k₂ _ ↦ ?_)
  · refine isPolyC_mul (isPolyC_mul ?_ ?_) (isPolyC_const _)
    · split_ifs
      · simpa using isPolyC_rMatrixCleared_mul q (μ 1) (μ 2) 1 r (idx.1 1) (idx.1 2)
          (k₁.1 1) (k₁.1 2)
      · exact isPolyC_const 0
    · split_ifs
      · exact isPolyC_rMatrixCleared_mul q (μ 0) (μ 2) x r (k₁.1 0) (k₁.1 2) (k₂.1 0) (k₂.1 2)
      · exact isPolyC_const 0
  · refine isPolyC_mul (isPolyC_mul (isPolyC_const _) ?_) ?_
    · split_ifs
      · exact isPolyC_rMatrixCleared_mul q (μ 0) (μ 2) x r (k₁.1 0) (k₁.1 2) (k₂.1 0) (k₂.1 2)
      · exact isPolyC_const 0
    · split_ifs
      · simpa using isPolyC_rMatrixCleared_mul q (μ 1) (μ 2) 1 r (k₂.1 1) (k₂.1 2)
          (idx'.1 1) (idx'.1 2)
      · exact isPolyC_const 0

private theorem isPolyRatC_ybe3Cleared_q (μ : Fin 3 → ℂ) (x y : ℂ)
    {r : ℕ} (idx idx' : WeightIdx 3 r) :
    IsPolyRatC (fun q ↦ ybe3Cleared q μ x y idx idx') := by
  refine isPolyRatC_sub (isPolyRatC_sum _ _ fun k₁ _ ↦ isPolyRatC_sum _ _ fun k₂ _ ↦ ?_)
    (isPolyRatC_sum _ _ fun k₁ _ ↦ isPolyRatC_sum _ _ fun k₂ _ ↦ ?_)
  · refine isPolyRatC_mul (isPolyRatC_mul ?_ ?_) ?_
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 1) (μ 2) y r _ _ _ _
      · exact isPolyRatC_const 0
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 0) (μ 2) (x * y) r _ _ _ _
      · exact isPolyRatC_const 0
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 0) (μ 1) x r _ _ _ _
      · exact isPolyRatC_const 0
  · refine isPolyRatC_mul (isPolyRatC_mul ?_ ?_) ?_
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 0) (μ 1) x r _ _ _ _
      · exact isPolyRatC_const 0
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 0) (μ 2) (x * y) r _ _ _ _
      · exact isPolyRatC_const 0
    · split_ifs
      · exact isPolyRatC_rMatrixCleared_q (μ 1) (μ 2) y r _ _ _ _
      · exact isPolyRatC_const 0

private theorem finite_eq_mul_C {a b : ℂ} (ha : a ≠ 0) : Set.Finite {u : ℂ | a * u = b} :=
  (Set.finite_singleton (b / a)).subset fun _ h ↦ (eq_div_iff ha).mpr (by rw [mul_comm]; exact h)

private theorem finite_sub_mul_C {a b : ℂ} (ha : a ≠ 0) : Set.Finite {u : ℂ | b - a * u = 0} :=
  (finite_eq_mul_C ha).subset fun _ h ↦ (sub_eq_zero.mp h).symm

private theorem finite_sub_div_C {a b : ℂ} (ha : a ≠ 0) :
    Set.Finite {u : ℂ | u ≠ 0 ∧ b - a / u = 0} :=
  (Set.finite_singleton (a / b)).subset fun u ⟨hu, h0⟩ ↦ by
    have h1 : b * u = a := (eq_div_iff hu).mp (sub_eq_zero.mp h0)
    have hb : b ≠ 0 := fun hb0 ↦ ha (by rw [hb0, zero_mul] at h1; exact h1.symm)
    exact (eq_div_iff hb).mpr (by rw [mul_comm]; exact h1)

private theorem finite_site_div_C {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Set.Finite {u : ℂ | u ≠ 0 ∧ (1 - c * (a / (u * b)) = 0 ∨ c - a / (u * b) = 0)} :=
  ((finite_sub_div_C (a := c * a / b) (b := 1) (div_ne_zero (mul_ne_zero hc ha) hb)).union
    (finite_sub_div_C (a := a / b) (b := c) (div_ne_zero ha hb))).subset fun u ⟨hu, h⟩ ↦ by
    rcases h with h1 | h1
    · exact Or.inl ⟨hu, by convert h1 using 1; field_simp [hu, hb]⟩
    · exact Or.inr ⟨hu, by convert h1 using 1; field_simp [hu, hb]⟩

private theorem finite_site_mul_C {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Set.Finite {u : ℂ | 1 - c * ((a * (u * b)) / d) = 0 ∨ c - (a * (u * b)) / d = 0} :=
  ((finite_sub_mul_C (a := c * a * b / d) (b := 1)
      (div_ne_zero (mul_ne_zero (mul_ne_zero hc ha) hb) hd)).union
    (finite_sub_mul_C (a := a * b / d) (b := c) (div_ne_zero (mul_ne_zero ha hb) hd))).subset
    fun u h ↦ by
      rcases h with h1 | h1
      · exact Or.inl (show 1 - c * a * b / d * u = 0 by convert h1 using 1; field_simp [hd])
      · exact Or.inr (show c - a * b / d * u = 0 by convert h1 using 1; field_simp [hd])

private theorem finite_pair_lhs_C {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Set.Finite {u : ℂ | a * (b * (u * c)) = d} :=
  (finite_eq_mul_C (mul_ne_zero (mul_ne_zero ha hb) hc)).subset fun _ (h : a * (b * (_ * c)) = d) ↦
    show a * b * c * _ = d by linear_combination h

private theorem finite_pair_rhs_C {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Set.Finite {u : ℂ | d = a * (b * (u * c))} :=
  (finite_eq_mul_C (mul_ne_zero (mul_ne_zero ha hb) hc)).subset fun _ (h : d = a * (b * (_ * c))) ↦
    show a * b * c * _ = d by linear_combination -h

private def badYSet (q : ℂ) (μ : Fin 3 → ℂ) (r : ℕ) : Set ℂ :=
  {(0 : ℂ)} ∪
  (⋃ s : Fin r, {v : ℂ | μ 1 * μ 2 - (q ^ 2) ^ s.1 * v = 0}) ∪
  (⋃ d : Fin r, {v : ℂ | v ≠ 0 ∧ (1 - μ 1 * ((q ^ (2 * d.1) * ((μ 2)⁻¹ * 1)) / v) = 0 ∨
    μ 1 - (q ^ (2 * d.1) * ((μ 2)⁻¹ * 1)) / v = 0)}) ∪
  (⋃ d : Fin r, {v : ℂ | 1 - μ 2 * ((q ^ (2 * d.1) * ((μ 1)⁻¹ * v)) / 1) = 0 ∨
    μ 2 - (q ^ (2 * d.1) * ((μ 1)⁻¹ * v)) / 1 = 0}) ∪
  (⋃ d₁ : Fin r, ⋃ d₂ : Fin r,
    {v : ℂ | q ^ (2 * d₁.1) * ((μ 1)⁻¹ * v) = q ^ (2 * d₂.1) * ((μ 2)⁻¹ * 1)} ∪
    {v : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 1)⁻¹ * v) = q ^ (2 * d₂.1) * ((μ 2)⁻¹ * 1)} ∪
    {v : ℂ | q ^ (2 * d₁.1) * ((μ 2)⁻¹ * 1) = q ^ (2 * d₂.1) * ((μ 1)⁻¹ * v)} ∪
    {v : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 2)⁻¹ * 1) = q ^ (2 * d₂.1) * ((μ 1)⁻¹ * v)})

private theorem finite_badYSet {q : ℂ} (hq : q ≠ 0) {μ : Fin 3 → ℂ} (hμ : ∀ j, μ j ≠ 0) (r : ℕ) :
    (badYSet q μ r).Finite := by
  have hqμ : ∀ (i : Fin 3) (m : ℕ), q ^ m * (μ i)⁻¹ ≠ 0 :=
    fun i m ↦ mul_ne_zero (pow_ne_zero m hq) (inv_ne_zero (hμ i))
  have hpL : ∀ (m : ℕ) (c : ℂ), Set.Finite {v : ℂ | q ^ m * ((μ 1)⁻¹ * v) = c} := fun m c ↦ by
    simpa only [mul_one] using finite_pair_lhs_C (d := c) (pow_ne_zero m hq) (inv_ne_zero (hμ 1))
      one_ne_zero
  have hpR : ∀ (m : ℕ) (c : ℂ), Set.Finite {v : ℂ | c = q ^ m * ((μ 1)⁻¹ * v)} := fun m c ↦ by
    simpa only [mul_one] using finite_pair_rhs_C (d := c) (pow_ne_zero m hq) (inv_ne_zero (hμ 1))
      one_ne_zero
  unfold badYSet
  refine ((((Set.finite_singleton 0).union ?_).union ?_).union ?_).union ?_
  · exact Set.finite_iUnion fun s ↦ finite_sub_mul_C (pow_ne_zero s.1 (pow_ne_zero 2 hq))
  · refine Set.finite_iUnion fun d ↦ ?_
    simpa only [mul_one] using finite_site_div_C (a := q ^ (2 * d.1) * (μ 2)⁻¹) (b := 1)
      (c := μ 1) (hqμ 2 _) one_ne_zero (hμ 1)
  · refine Set.finite_iUnion fun d ↦ ?_
    simpa only [mul_one, mul_assoc] using finite_site_mul_C (a := q ^ (2 * d.1) * (μ 1)⁻¹)
      (b := 1) (c := μ 2) (d := 1) (hqμ 1 _) one_ne_zero (hμ 2) one_ne_zero
  · exact Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      (((hpL _ _).union (hpL _ _)).union (hpR _ _)).union (hpR _ _)

private def badXSet (q : ℂ) (μ : Fin 3 → ℂ) (r : ℕ) (y' : ℂ) : Set ℂ :=
  {(0 : ℂ)} ∪
  (⋃ s : Fin r, {u : ℂ | μ 0 * μ 1 - (q ^ 2) ^ s.1 * u = 0} ∪
    {u : ℂ | μ 0 * μ 2 - (q ^ 2) ^ s.1 * (u * y') = 0}) ∪
  (⋃ d : Fin r,
    {u : ℂ | u ≠ 0 ∧ (1 - μ 0 * ((q ^ (2 * d.1) * ((μ 1)⁻¹ * y')) / (u * y')) = 0 ∨
      μ 0 - (q ^ (2 * d.1) * ((μ 1)⁻¹ * y')) / (u * y') = 0)} ∪
    {u : ℂ | u ≠ 0 ∧ (1 - μ 0 * ((q ^ (2 * d.1) * ((μ 2)⁻¹ * 1)) / (u * y')) = 0 ∨
      μ 0 - (q ^ (2 * d.1) * ((μ 2)⁻¹ * 1)) / (u * y') = 0)} ∪
    {u : ℂ | 1 - μ 1 * ((q ^ (2 * d.1) * ((μ 0)⁻¹ * (u * y'))) / y') = 0 ∨
      μ 1 - (q ^ (2 * d.1) * ((μ 0)⁻¹ * (u * y'))) / y' = 0} ∪
    {u : ℂ | 1 - μ 2 * ((q ^ (2 * d.1) * ((μ 0)⁻¹ * (u * y'))) / 1) = 0 ∨
      μ 2 - (q ^ (2 * d.1) * ((μ 0)⁻¹ * (u * y'))) / 1 = 0}) ∪
  (⋃ d₁ : Fin r, ⋃ d₂ : Fin r,
    {u : ℂ | q ^ (2 * d₁.1) * ((μ 0)⁻¹ * (u * y')) = q ^ (2 * d₂.1) * ((μ 1)⁻¹ * y')} ∪
    {u : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 0)⁻¹ * (u * y')) = q ^ (2 * d₂.1) * ((μ 1)⁻¹ * y')} ∪
    {u : ℂ | q ^ (2 * d₁.1) * ((μ 0)⁻¹ * (u * y')) = q ^ (2 * d₂.1) * ((μ 2)⁻¹ * 1)} ∪
    {u : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 0)⁻¹ * (u * y')) = q ^ (2 * d₂.1) * ((μ 2)⁻¹ * 1)} ∪
    {u : ℂ | q ^ (2 * d₁.1) * ((μ 1)⁻¹ * y') = q ^ (2 * d₂.1) * ((μ 0)⁻¹ * (u * y'))} ∪
    {u : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 1)⁻¹ * y') = q ^ (2 * d₂.1) * ((μ 0)⁻¹ * (u * y'))} ∪
    {u : ℂ | q ^ (2 * d₁.1) * ((μ 2)⁻¹ * 1) = q ^ (2 * d₂.1) * ((μ 0)⁻¹ * (u * y'))} ∪
    {u : ℂ | q ^ (2 * d₁.1 + 2) * ((μ 2)⁻¹ * 1) = q ^ (2 * d₂.1) * ((μ 0)⁻¹ * (u * y'))})

private theorem finite_badXSet {q : ℂ} (hq : q ≠ 0) {μ : Fin 3 → ℂ} (hμ : ∀ j, μ j ≠ 0) (r : ℕ)
    {y' : ℂ} (hy0 : y' ≠ 0) : (badXSet q μ r y').Finite := by
  have hqμ : ∀ (i : Fin 3) (m : ℕ), q ^ m * (μ i)⁻¹ ≠ 0 :=
    fun i m ↦ mul_ne_zero (pow_ne_zero m hq) (inv_ne_zero (hμ i))
  have hpL : ∀ (m : ℕ) (c : ℂ), Set.Finite {u : ℂ | q ^ m * ((μ 0)⁻¹ * (u * y')) = c} :=
    fun m _ ↦ finite_pair_lhs_C (pow_ne_zero m hq) (inv_ne_zero (hμ 0)) hy0
  have hpR : ∀ (m : ℕ) (c : ℂ), Set.Finite {u : ℂ | c = q ^ m * ((μ 0)⁻¹ * (u * y'))} :=
    fun m _ ↦ finite_pair_rhs_C (pow_ne_zero m hq) (inv_ne_zero (hμ 0)) hy0
  unfold badXSet
  refine (((Set.finite_singleton 0).union ?_).union ?_).union ?_
  · refine Set.finite_iUnion fun s ↦
      (finite_sub_mul_C (pow_ne_zero s.1 (pow_ne_zero 2 hq))).union ?_
    exact (finite_sub_mul_C (a := (q ^ 2) ^ s.1 * y') (b := μ 0 * μ 2)
      (mul_ne_zero (pow_ne_zero s.1 (pow_ne_zero 2 hq)) hy0)).subset fun u (hu : _ = 0) ↦
        show μ 0 * μ 2 - (q ^ 2) ^ s.1 * y' * u = 0 by convert hu using 1; ring
  · refine Set.finite_iUnion fun d ↦
      Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_
    · exact finite_site_div_C (mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (inv_ne_zero (hμ 1))
        hy0)) hy0 (hμ 0)
    · exact finite_site_div_C (mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (inv_ne_zero (hμ 2))
        one_ne_zero)) hy0 (hμ 0)
    · simpa only [mul_assoc] using finite_site_mul_C (a := q ^ (2 * d.1) * (μ 0)⁻¹) (b := y')
        (c := μ 1) (d := y') (hqμ 0 _) hy0 (hμ 1) hy0
    · simpa only [mul_assoc] using finite_site_mul_C (a := q ^ (2 * d.1) * (μ 0)⁻¹) (b := y')
        (c := μ 2) (d := 1) (hqμ 0 _) hy0 (hμ 2) one_ne_zero
  · exact Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      (((((((hpL _ _).union (hpL _ _)).union (hpL _ _)).union (hpL _ _)).union
        (hpR _ _)).union (hpR _ _)).union (hpR _ _)).union (hpR _ _)

private theorem ybe3Cleared_eq_zero_of_generic_q {q : ℂ} (hq : q ≠ 0) {μ : Fin 3 → ℂ}
    (hμ : ∀ j, μ j ≠ 0) {r : ℕ} (hqpow : ∀ d : ℕ, 0 < d → d < r → (q ^ 2) ^ d ≠ 1)
    (x y : ℂ) (idx idx' : WeightIdx 3 r) : ybe3Cleared q μ x y idx idx' = 0 := by
  refine isPolyC_eq_zero_of_finite_compl (isPolyC_ybe3Cleared_y q μ x idx idx')
    (finite_badYSet hq hμ r) (fun y' hy' ↦ ?_) y
  have hy0 : y' ≠ 0 := fun h ↦ hy' (Or.inl (Or.inl (Or.inl (Or.inl h))))
  let zX (u : ℂ) : Fin 3 → ℂ
    | 0 => u * y'
    | 1 => y'
    | 2 => 1
  refine isPolyC_eq_zero_of_finite_compl (isPolyC_ybe3Cleared_x q μ y' idx idx')
    (finite_badXSet hq hμ r hy0) (fun u hu ↦ ?_) x
  have hu0 : u ≠ 0 := fun h ↦ hu (Or.inl (Or.inl (Or.inl h)))
  have hz' : ∀ i : Fin 3, zX u i ≠ 0 := fun i ↦ by fin_cases i <;> simp [zX, hu0, hy0]
  have hd01' : rMatrixDenom q (μ 0) (μ 1) u r ≠ 0 :=
    (rMatrixDenom_ne_zero_iff ..).mpr fun s hs h0 ↦
      hu (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inl h0⟩))))
  have hd02' : rMatrixDenom q (μ 0) (μ 2) (u * y') r ≠ 0 :=
    (rMatrixDenom_ne_zero_iff ..).mpr fun s hs h0 ↦
      hu (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Or.inr h0⟩))))
  have hd12' : rMatrixDenom q (μ 1) (μ 2) y' r ≠ 0 :=
    (rMatrixDenom_ne_zero_iff ..).mpr fun s hs h0 ↦
      hy' (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, h0⟩)))))
  have hg' : TriangGood q μ (zX u) r :=
    { hq := hq, hq_pow := hqpow, hμ := hμ, hz := hz'
      hsite := fun i k d hik hd ↦ by
        fin_cases i <;> fin_cases k
        · exact absurd rfl hik
        · exact ⟨fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inl (Or.inl ⟨hu0, Or.inl h⟩))⟩))),
            fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inl (Or.inl ⟨hu0, Or.inr h⟩))⟩)))⟩
        · exact ⟨fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inl (Or.inr ⟨hu0, Or.inl h⟩))⟩))),
            fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inl (Or.inr ⟨hu0, Or.inr h⟩))⟩)))⟩
        · exact ⟨fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inr (Or.inl h))⟩))),
            fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, Or.inl (Or.inr (Or.inr h))⟩)))⟩
        · exact absurd rfl hik
        · exact ⟨fun h ↦ hy' (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, hy0, Or.inl h⟩)))),
            fun h ↦ hy' (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨d, hd⟩, hy0, Or.inr h⟩))))⟩
        · exact ⟨fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, Or.inr (Or.inl h)⟩))),
            fun h ↦ hu (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, Or.inr (Or.inr h)⟩)))⟩
        · exact ⟨fun h ↦ hy' (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, Or.inl h⟩))),
            fun h ↦ hy' (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, Or.inr h⟩)))⟩
        · exact absurd rfl hik
      hpair := fun i k d₁ d₂ hik hd₁ hd₂ ↦ by
        fin_cases i <;> fin_cases k
        · exact absurd rfl hik
        · exact ⟨fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))⟩⟩)),
            fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))⟩⟩))⟩
        · exact ⟨fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩⟩)),
            fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩⟩))⟩
        · exact ⟨fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl (Or.inr h)))⟩⟩)),
            fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inr h))⟩⟩))⟩
        · exact absurd rfl hik
        · exact ⟨fun h ↦ hy' (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inl h))⟩⟩)),
            fun h ↦ hy' (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inl (Or.inr h))⟩⟩))⟩
        · exact ⟨fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inr h)⟩⟩)),
            fun h ↦ hu (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inr h⟩⟩))⟩
        · exact ⟨fun h ↦ hy' (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inl (Or.inr h)⟩⟩)),
            fun h ↦ hy' (Or.inr (Set.mem_iUnion.mpr ⟨⟨d₁, hd₁⟩, Set.mem_iUnion.mpr
              ⟨⟨d₂, hd₂⟩, Or.inr h⟩⟩))⟩
        · exact absurd rfl hik }
  have hybe := ybe3_of_triangGood hg' (by simpa [zX, mul_div_cancel_right₀ _ hy0] using hd01')
    (by simpa [zX] using hd02') (by simpa [zX] using hd12')
  simp only [zX, mul_div_cancel_right₀ _ hy0, div_one] at hybe
  rw [ybe3Cleared_eq_mul_repr hq hμ u y' hd01' hd02' hd12' idx idx', hybe, sub_self, mul_zero]

/-- 3-site trigonometric Yang-Baxter equation on `WeightSpace q μ r`. -/
theorem rMatrixOnWeight_ybe_three {q : ℂ} (hq : q ≠ 0) {μ : Fin 3 → ℂ} (hμ : ∀ j, μ j ≠ 0)
    (r : ℕ) (x y : ℂ) (hd01 : rMatrixDenom q (μ 0) (μ 1) x r ≠ 0)
    (hd02 : rMatrixDenom q (μ 0) (μ 2) (x * y) r ≠ 0)
    (hd12 : rMatrixDenom q (μ 1) (μ 2) y r ≠ 0) :
    rMatrixOnWeight hq hμ r 0 1 (by decide) x *
      rMatrixOnWeight hq hμ r 0 2 (by decide) (x * y) *
      rMatrixOnWeight hq hμ r 1 2 (by decide) y =
    rMatrixOnWeight hq hμ r 1 2 (by decide) y *
      rMatrixOnWeight hq hμ r 0 2 (by decide) (x * y) *
      rMatrixOnWeight hq hμ r 0 1 (by decide) x := by
  have hbadQ : Set.Finite (⋃ d ∈ Finset.Ioo 0 r, {q' : ℂ | (q' ^ 2) ^ d = 1}) :=
    (Finset.finite_toSet _).biUnion fun d hd ↦ by
      have hd0 : 0 < d := (Finset.mem_Ioo.mp hd).1
      have hPne : ((Polynomial.X : Polynomial ℂ) ^ (2 * d) - 1) ≠ 0 := by
        intro h0; have := congrArg (fun P : Polynomial ℂ ↦ P.coeff (2 * d)) h0
        simp [Polynomial.coeff_one, show 2 * d ≠ 0 by omega] at this
      exact (Polynomial.finite_setOfPred_isRoot hPne).subset fun q' hq' ↦ by
        change Polynomial.eval q' ((Polynomial.X : Polynomial ℂ) ^ (2 * d) - 1) = 0
        have h1 : (q' ^ 2) ^ d = 1 := hq'
        simp [pow_mul, h1]
  apply (weightSpaceBasis hq hμ r).ext; intro idx
  apply (weightSpaceBasis hq hμ r).repr.injective; ext idx'
  have h0 : ybe3Cleared q μ x y idx idx' = 0 :=
    isPolyC_eq_zero_of_finite_compl (isPolyC_ybe3Cleared_x q μ y idx idx')
      (Set.finite_singleton 0)
      (fun u _ ↦ isPolyC_eq_zero_of_finite_compl (isPolyC_ybe3Cleared_y q μ u idx idx')
        (Set.finite_singleton 0)
        (fun v _ ↦ isPolyRatC_eq_zero_of_finite_compl
          (isPolyRatC_ybe3Cleared_q μ u v idx idx') hbadQ
          (fun w hw hw0 ↦ ybe3Cleared_eq_zero_of_generic_q hw0 hμ (fun d hd0 hdr h1 ↦
            hw (Set.mem_iUnion₂.mpr ⟨d, Finset.mem_Ioo.mpr ⟨hd0, hdr⟩, h1⟩)) u v idx idx')
          q hq) y) x
  rw [ybe3Cleared_eq_mul_repr hq hμ x y hd01 hd02 hd12 idx idx'] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hd01 hd02) hd12))

private theorem triple_sum_eq_of_rest_eq {n : ℕ} {rv₁ rv₂ : Fin n → ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsum : ∑ j, rv₁ j = ∑ j, rv₂ j)
    (hrest : ∀ i, i ≠ a → i ≠ b → i ≠ c → rv₁ i = rv₂ i) :
    rv₁ a + rv₁ b + rv₁ c = rv₂ a + rv₂ b + rv₂ c := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have h1 := Finset.add_sum_erase Finset.univ rv₁ (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) rv₁ hb
  have h3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) rv₁ hc
  have h1' := Finset.add_sum_erase Finset.univ rv₂ (Finset.mem_univ a)
  have h2' := Finset.add_sum_erase (Finset.univ.erase a) rv₂ hb
  have h3' := Finset.add_sum_erase ((Finset.univ.erase a).erase b) rv₂ hc
  have heq : ∑ i ∈ ((Finset.univ.erase a).erase b).erase c, rv₁ i =
      ∑ i ∈ ((Finset.univ.erase a).erase b).erase c, rv₂ i :=
    Finset.sum_congr rfl fun i hi ↦
      hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  omega

private theorem sum_update_triple_eq {n : ℕ} (rv : Fin n → ℕ) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {d₀ d₁ d₂ : ℕ}
    (hd : d₀ + d₁ + d₂ = rv a + rv b + rv c) :
    ∑ i : Fin n, Function.update (Function.update (Function.update rv a d₀) b d₁) c d₂ i =
      ∑ i : Fin n, rv i := by
  let rv' := Function.update (Function.update (Function.update rv a d₀) b d₁) c d₂
  change ∑ i : Fin n, rv' i = ∑ i : Fin n, rv i
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have h1 := Finset.add_sum_erase Finset.univ rv' (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) rv' hb
  have h3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) rv' hc
  have h1' := Finset.add_sum_erase Finset.univ rv (Finset.mem_univ a)
  have h2' := Finset.add_sum_erase (Finset.univ.erase a) rv hb
  have h3' := Finset.add_sum_erase ((Finset.univ.erase a).erase b) rv hc
  have heq : ∑ i ∈ ((Finset.univ.erase a).erase b).erase c, rv' i =
      ∑ i ∈ ((Finset.univ.erase a).erase b).erase c, rv i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [rv', Function.update_of_ne (Finset.mem_erase.mp hi).1,
        Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        Function.update_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1]
  have ha : rv' a = d₀ := by simp [rv', Function.update_of_ne hac, Function.update_of_ne hab]
  have hb' : rv' b = d₁ := by simp [rv', Function.update_of_ne hbc]
  have hc' : rv' c = d₂ := by simp [rv']
  rw [ha] at h1; rw [hb'] at h2; rw [hc'] at h3; omega

private def liftWeightIdx3 {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c)) : WeightIdx n r :=
  ⟨Function.update (Function.update (Function.update idx.1 a (w.1 0)) b (w.1 1)) c (w.1 2),
    (sum_update_triple_eq idx.1 hab hac hbc (by simpa [Fin.sum_univ_three] using w.2)).trans idx.2⟩

private theorem liftWeightIdx3_a {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c)) :
    (liftWeightIdx3 idx hab hac hbc w).1 a = w.1 0 := by
  simp [liftWeightIdx3, Function.update_of_ne hac, Function.update_of_ne hab]

private theorem liftWeightIdx3_b {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c)) :
    (liftWeightIdx3 idx hab hac hbc w).1 b = w.1 1 := by
  simp [liftWeightIdx3, Function.update_of_ne hbc]

private theorem liftWeightIdx3_c {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c)) :
    (liftWeightIdx3 idx hab hac hbc w).1 c = w.1 2 := by
  simp [liftWeightIdx3]

private theorem liftWeightIdx3_other {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c))
    {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) :
    (liftWeightIdx3 idx hab hac hbc w).1 i = idx.1 i := by
  simp [liftWeightIdx3, Function.update_of_ne hic, Function.update_of_ne hib,
    Function.update_of_ne hia]

private theorem liftWeightIdx3_injective {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (liftWeightIdx3 idx hab hac hbc) := fun w₁ w₂ heq ↦ by
  apply Subtype.ext; funext j
  fin_cases j
  · exact (liftWeightIdx3_a idx hab hac hbc w₁).symm.trans
      ((congrFun (congrArg Subtype.val heq) a).trans (liftWeightIdx3_a idx hab hac hbc w₂))
  · exact (liftWeightIdx3_b idx hab hac hbc w₁).symm.trans
      ((congrFun (congrArg Subtype.val heq) b).trans (liftWeightIdx3_b idx hab hac hbc w₂))
  · exact (liftWeightIdx3_c idx hab hac hbc w₁).symm.trans
      ((congrFun (congrArg Subtype.val heq) c).trans (liftWeightIdx3_c idx hab hac hbc w₂))

private theorem sum_filter_liftWeightIdx3 {n r : ℕ} (idx : WeightIdx n r) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (G : WeightIdx n r → ℂ)
    (hG0 : ∀ k, (¬ ∀ i, i ≠ a → i ≠ b → i ≠ c → k.1 i = idx.1 i) → G k = 0) :
    ∑ k : WeightIdx n r, G k =
      ∑ w : WeightIdx 3 (idx.1 a + idx.1 b + idx.1 c), G (liftWeightIdx3 idx hab hac hbc w) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : WeightIdx n r ↦ ∀ i, i ≠ a → i ≠ b → i ≠ c → k.1 i = idx.1 i),
    Finset.sum_eq_zero (fun k hk ↦ hG0 k (Finset.mem_filter.mp hk).2), add_zero]
  refine (Finset.sum_bij (fun w _ ↦ liftWeightIdx3 idx hab hac hbc w)
    (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ hia hib hic ↦ liftWeightIdx3_other idx hab hac hbc w hia hib hic⟩)
    (fun _ _ _ _ h ↦ liftWeightIdx3_injective idx hab hac hbc h)
    (fun k hk ↦ by
      have hkr := (Finset.mem_filter.mp hk).2
      have hsk : k.1 a + k.1 b + k.1 c = idx.1 a + idx.1 b + idx.1 c :=
        triple_sum_eq_of_rest_eq hab hac hbc (k.2.trans idx.2.symm) hkr
      refine ⟨⟨![k.1 a, k.1 b, k.1 c], by simp [Fin.sum_univ_three, hsk]⟩, Finset.mem_univ _,
        Subtype.ext (funext fun i ↦ ?_)⟩
      by_cases hic : i = c
      · subst hic; exact liftWeightIdx3_c idx hab hac hbc _
      · by_cases hib : i = b
        · subst hib; exact liftWeightIdx3_b idx hab hac hbc _
        · by_cases hia : i = a
          · subst hia; exact liftWeightIdx3_a idx hab hac hbc _
          · exact (liftWeightIdx3_other idx hab hac hbc _ hia hib hic).trans
              (hkr i hia hib hic).symm)
    (fun _ _ ↦ rfl)).symm

/-- General `n`-site trigonometric Yang-Baxter equation on `WeightSpace q μ r`. -/
theorem rMatrixOnWeight_ybe {q : ℂ} (hq : q ≠ 0) {n : ℕ} {μ : Fin n → ℂ} (hμ : ∀ j, μ j ≠ 0)
    (r : ℕ) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : ℂ)
    (hdab : rMatrixDenom q (μ a) (μ b) x r ≠ 0)
    (hdac : rMatrixDenom q (μ a) (μ c) (x * y) r ≠ 0)
    (hdbc : rMatrixDenom q (μ b) (μ c) y r ≠ 0) :
    rMatrixOnWeight hq hμ r a b hab x *
      rMatrixOnWeight hq hμ r a c hac (x * y) *
      rMatrixOnWeight hq hμ r b c hbc y =
    rMatrixOnWeight hq hμ r b c hbc y *
      rMatrixOnWeight hq hμ r a c hac (x * y) *
      rMatrixOnWeight hq hμ r a b hab x := by
  apply (weightSpaceBasis hq hμ r).ext; intro idx
  apply (weightSpaceBasis hq hμ r).repr.injective; ext idx'
  rw [weightSpaceBasis_repr_triple hq hμ r, weightSpaceBasis_repr_triple hq hμ r]
  by_cases hrest : ∀ i : Fin n, i ≠ a → i ≠ b → i ≠ c → idx'.1 i = idx.1 i
  · set s := idx.1 a + idx.1 b + idx.1 c
    have hs_le : s ≤ r := by
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      have hc : c ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
      have h1 := Finset.add_sum_erase Finset.univ idx.1 (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase (Finset.univ.erase a) idx.1 hb
      have h3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) idx.1 hc
      have h4 := idx.2; omega
    have hsum' : idx'.1 a + idx'.1 b + idx'.1 c = s :=
      triple_sum_eq_of_rest_eq hab hac hbc (idx'.2.trans idx.2.symm) hrest
    let μ₃ : Fin 3 → ℂ := ![μ a, μ b, μ c]
    have hμ₃ : ∀ j : Fin 3, μ₃ j ≠ 0 := fun j ↦ by fin_cases j <;> simp [μ₃, hμ]
    let idx₃ : WeightIdx 3 s := ⟨![idx.1 a, idx.1 b, idx.1 c], by simp [Fin.sum_univ_three, s]⟩
    let idx₃' : WeightIdx 3 s := ⟨![idx'.1 a, idx'.1 b, idx'.1 c], by
      simp [Fin.sum_univ_three, hsum']⟩
    have hfilt2 : ∀ F : WeightIdx n r → WeightIdx n r → ℂ,
        (∀ k₁ k₂, (¬ ∀ i, i ≠ a → i ≠ b → i ≠ c → k₁.1 i = idx.1 i) ∨
          (¬ ∀ i, i ≠ a → i ≠ b → i ≠ c → k₂.1 i = idx.1 i) → F k₁ k₂ = 0) →
        (∑ k₁ : WeightIdx n r, ∑ k₂ : WeightIdx n r, F k₁ k₂) =
          ∑ w₁ : WeightIdx 3 s, ∑ w₂ : WeightIdx 3 s,
            F (liftWeightIdx3 idx hab hac hbc w₁) (liftWeightIdx3 idx hab hac hbc w₂) := by
      intro F hF0
      rw [sum_filter_liftWeightIdx3 idx hab hac hbc _
        (fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ hF0 k₁ k₂ (Or.inl hk₁))]
      exact Finset.sum_congr rfl fun w₁ _ ↦
        sum_filter_liftWeightIdx3 idx hab hac hbc _ (fun k₂ hk₂ ↦ hF0 _ k₂ (Or.inr hk₂))
    have hybe3 := congrArg (fun T ↦ (weightSpaceBasis hq hμ₃ s).repr
        (T (weightSpaceBasis hq hμ₃ s idx₃)) idx₃')
      (rMatrixOnWeight_ybe_three hq hμ₃ s x y (rMatrixDenom_ne_zero_of_le hs_le hdab)
        (rMatrixDenom_ne_zero_of_le hs_le hdac) (rMatrixDenom_ne_zero_of_le hs_le hdbc))
    rw [weightSpaceBasis_repr_triple hq hμ₃ s, weightSpaceBasis_repr_triple hq hμ₃ s] at hybe3
    let lift := liftWeightIdx3 idx hab hac hbc
    have hlift_idx : lift idx₃ = idx := Subtype.ext <| funext fun i ↦ by
      by_cases hic : i = c
      · subst hic; exact liftWeightIdx3_c idx hab hac hbc idx₃
      · by_cases hib : i = b
        · subst hib; exact liftWeightIdx3_b idx hab hac hbc idx₃
        · by_cases hia : i = a
          · subst hia; exact liftWeightIdx3_a idx hab hac hbc idx₃
          · exact liftWeightIdx3_other idx hab hac hbc idx₃ hia hib hic
    have hlift_idx' : lift idx₃' = idx' := Subtype.ext <| funext fun i ↦ by
      by_cases hic : i = c
      · subst hic; exact liftWeightIdx3_c idx hab hac hbc idx₃'
      · by_cases hib : i = b
        · subst hib; exact liftWeightIdx3_b idx hab hac hbc idx₃'
        · by_cases hia : i = a
          · subst hia; exact liftWeightIdx3_a idx hab hac hbc idx₃'
          · exact (liftWeightIdx3_other idx hab hac hbc idx₃' hia hib hic).trans
              (hrest i hia hib hic).symm
    have hf0 : ∀ j : Fin 3, j ≠ 1 → j ≠ 2 → j = 0 := by decide
    have hf1 : ∀ j : Fin 3, j ≠ 0 → j ≠ 2 → j = 1 := by decide
    have hf2 : ∀ j : Fin 3, j ≠ 0 → j ≠ 1 → j = 2 := by decide
    have hM_bc (w w' : WeightIdx 3 s) :
        (weightSpaceBasis hq hμ r).repr
          (rMatrixOnWeight hq hμ r b c hbc y (weightSpaceBasis hq hμ r (lift w))) (lift w') =
        (weightSpaceBasis hq hμ₃ s).repr
          (rMatrixOnWeight hq hμ₃ s 1 2 (by decide) y (weightSpaceBasis hq hμ₃ s w)) w' := by
      have hiff : (∀ i, i ≠ b → i ≠ c → (lift w').1 i = (lift w).1 i) ↔
          ∀ j : Fin 3, j ≠ 1 → j ≠ 2 → w'.1 j = w.1 j :=
        ⟨fun h j hj1 hj2 ↦ by
          rw [hf0 j hj1 hj2, ← liftWeightIdx3_a idx hab hac hbc w',
            ← liftWeightIdx3_a idx hab hac hbc w]; exact h a hab hac,
         fun h i hib hic ↦ by
          by_cases hia : i = a
          · subst hia; rw [liftWeightIdx3_a, liftWeightIdx3_a]; exact h 0 (by decide) (by decide)
          · rw [liftWeightIdx3_other idx hab hac hbc w' hia hib hic,
              liftWeightIdx3_other idx hab hac hbc w hia hib hic]⟩
      simp only [weightSpaceBasis_repr_rMatrixOnWeight, hiff, lift, liftWeightIdx3_b,
        liftWeightIdx3_c, μ₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    have hM_ac (w w' : WeightIdx 3 s) :
        (weightSpaceBasis hq hμ r).repr
          (rMatrixOnWeight hq hμ r a c hac (x * y) (weightSpaceBasis hq hμ r (lift w))) (lift w') =
        (weightSpaceBasis hq hμ₃ s).repr
          (rMatrixOnWeight hq hμ₃ s 0 2 (by decide) (x * y) (weightSpaceBasis hq hμ₃ s w)) w' := by
      have hiff : (∀ i, i ≠ a → i ≠ c → (lift w').1 i = (lift w).1 i) ↔
          ∀ j : Fin 3, j ≠ 0 → j ≠ 2 → w'.1 j = w.1 j :=
        ⟨fun h j hj0 hj2 ↦ by
          rw [hf1 j hj0 hj2, ← liftWeightIdx3_b idx hab hac hbc w',
            ← liftWeightIdx3_b idx hab hac hbc w]; exact h b hab.symm hbc,
         fun h i hia hic ↦ by
          by_cases hib : i = b
          · subst hib; rw [liftWeightIdx3_b, liftWeightIdx3_b]; exact h 1 (by decide) (by decide)
          · rw [liftWeightIdx3_other idx hab hac hbc w' hia hib hic,
              liftWeightIdx3_other idx hab hac hbc w hia hib hic]⟩
      simp only [weightSpaceBasis_repr_rMatrixOnWeight, hiff, lift, liftWeightIdx3_a,
        liftWeightIdx3_c, μ₃, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    have hM_ab (w w' : WeightIdx 3 s) :
        (weightSpaceBasis hq hμ r).repr
          (rMatrixOnWeight hq hμ r a b hab x (weightSpaceBasis hq hμ r (lift w))) (lift w') =
        (weightSpaceBasis hq hμ₃ s).repr
          (rMatrixOnWeight hq hμ₃ s 0 1 (by decide) x (weightSpaceBasis hq hμ₃ s w)) w' := by
      have hiff : (∀ i, i ≠ a → i ≠ b → (lift w').1 i = (lift w).1 i) ↔
          ∀ j : Fin 3, j ≠ 0 → j ≠ 1 → w'.1 j = w.1 j :=
        ⟨fun h j hj0 hj1 ↦ by
          rw [hf2 j hj0 hj1, ← liftWeightIdx3_c idx hab hac hbc w',
            ← liftWeightIdx3_c idx hab hac hbc w]; exact h c hac.symm hbc.symm,
         fun h i hia hib ↦ by
          by_cases hic : i = c
          · subst hic; rw [liftWeightIdx3_c, liftWeightIdx3_c]; exact h 2 (by decide) (by decide)
          · rw [liftWeightIdx3_other idx hab hac hbc w' hia hib hic,
              liftWeightIdx3_other idx hab hac hbc w hia hib hic]⟩
      simp only [weightSpaceBasis_repr_rMatrixOnWeight, hiff, lift, liftWeightIdx3_a,
        liftWeightIdx3_b, μ₃, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (hfilt2 _ ?_).trans <|
      (Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_).trans <|
      hybe3.trans <|
      (Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_).trans (hfilt2 _ ?_).symm
    · intro k₁ k₂ hnot
      simp only [weightSpaceBasis_repr_rMatrixOnWeight]
      rcases hnot with h1 | h2
      · have hbc0 : ¬ ∀ i, i ≠ b → i ≠ c → k₁.1 i = idx.1 i :=
          fun h ↦ h1 fun i _ hib hic ↦ h i hib hic
        simp [hbc0]
      · by_cases hbc1 : ∀ i, i ≠ b → i ≠ c → k₁.1 i = idx.1 i
        · have hac0 : ¬ ∀ i, i ≠ a → i ≠ c → k₂.1 i = k₁.1 i :=
            fun h ↦ h2 fun i hia hib hic ↦ (h i hia hic).trans (hbc1 i hib hic)
          simp [hac0]
        · simp [hbc1]
    · exact congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (by rw [← hM_bc idx₃ w₁, hlift_idx]) (hM_ac w₁ w₂))
        (by rw [← hM_ab w₂ idx₃', hlift_idx'])
    · exact (congrArg₂ (· * ·)
        (congrArg₂ (· * ·) (by rw [← hM_ab idx₃ w₁, hlift_idx]) (hM_ac w₁ w₂))
        (by rw [← hM_bc w₂ idx₃', hlift_idx'])).symm
    · intro k₁ k₂ hnot
      simp only [weightSpaceBasis_repr_rMatrixOnWeight]
      rcases hnot with h1 | h2
      · have hab0 : ¬ ∀ i, i ≠ a → i ≠ b → k₁.1 i = idx.1 i :=
          fun h ↦ h1 fun i hia hib _ ↦ h i hia hib
        simp [hab0]
      · by_cases hab1 : ∀ i, i ≠ a → i ≠ b → k₁.1 i = idx.1 i
        · have hac0 : ¬ ∀ i, i ≠ a → i ≠ c → k₂.1 i = k₁.1 i :=
            fun h ↦ h2 fun i hia hib hic ↦ (h i hia hic).trans (hab1 i hia hib)
          simp [hac0]
        · simp [hab1]
  · push Not at hrest; obtain ⟨i0, hia, hib, hic, hne⟩ := hrest
    rw [Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_,
      Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_]
    · simp only [weightSpaceBasis_repr_rMatrixOnWeight]
      split_ifs with h1 h2 h3
      · exact absurd ((h3 i0 hib hic).trans ((h2 i0 hia hic).trans (h1 i0 hia hib))) hne
      all_goals ring
    · simp only [weightSpaceBasis_repr_rMatrixOnWeight]
      split_ifs with h1 h2 h3
      · exact absurd ((h3 i0 hia hib).trans ((h2 i0 hia hic).trans (h1 i0 hib hic))) hne
      all_goals ring

end YangBaxterEquation

end

end Papers.arxiv_2609_17742
