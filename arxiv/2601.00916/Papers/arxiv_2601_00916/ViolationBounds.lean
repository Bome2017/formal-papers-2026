module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2601_00916.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_00916.ViolationTopology

/-!
# Boundedness of the Three-Variable Violation Set `I_n^3`

This module formalizes Theorem 5.2 (`\label{3bound}`) in Section 5 (`Non-solutions discussion`)
of `arXiv:2601.00916v4`: for every `n ≥ 4`, the three-variable violation set `I_n^3` is bounded in
`Fin 3 → ℝ` and contained in a box `[c, c⁻¹]^3` for some `c ∈ (0, 1]`.

## Main declarations

- `Papers.«arxiv-2601.00916».exists_box_violationSet_three`
- `Papers.«arxiv-2601.00916».isBounded_violationSet_three`
-/

public section

namespace Papers.arxiv_2601_00916

private lemma vec3_mem_violationSet_iff {n : ℕ} {x y z : ℝ} :
    vec3 x y z ∈ violationSet 3 n ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x * y * z = 1 ∧
      0 < damascusTerm n x + damascusTerm n y + damascusTerm n z := by
  rw [mem_violationSet_iff, vec3_mem_constraintHypersurface_iff, damascusSum_vec3, and_assoc,
    and_assoc, and_assoc]

private lemma linear_fraction_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (a - 1) / (a ^ 2 + 1) ≤ (b - 1) / (b ^ 2 + 1) := by
  have hb0 : 0 ≤ b := ha0.trans hab
  have hd1 : 0 < a ^ 2 + 1 := by positivity
  have hd2 : 0 < b ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hid : (b - 1) * (a ^ 2 + 1) - (a - 1) * (b ^ 2 + 1) =
      (b - a) * (1 - a * b + a + b) := by ring
  have hab_le : a * b ≤ b := mul_le_of_le_one_left hb0 (hab.trans hb1)
  nlinarith

private lemma sorted_triple_mem_violationSet {n : ℕ} {x : Fin 3 → ℝ} (hx : x ∈ violationSet 3 n) :
    ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧ vec3 a b c ∈ violationSet 3 n ∧
      ∀ j : Fin 3, a ≤ x j := by
  obtain ⟨⟨hpos, hprod⟩, hsum⟩ := hx
  rw [Fin.prod_univ_three] at hprod
  rw [damascusSum_def, Fin.sum_univ_three] at hsum
  have hperm : ∀ u v w : ℝ, (u = x 0 ∧ v = x 1 ∧ w = x 2) ∨
      (u = x 0 ∧ v = x 2 ∧ w = x 1) ∨ (u = x 1 ∧ v = x 0 ∧ w = x 2) ∨
      (u = x 1 ∧ v = x 2 ∧ w = x 0) ∨ (u = x 2 ∧ v = x 0 ∧ w = x 1) ∨
      (u = x 2 ∧ v = x 1 ∧ w = x 0) → vec3 u v w ∈ violationSet 3 n := by
    intro u v w hcases
    rw [vec3_mem_violationSet_iff]
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals
      refine ⟨hpos _, hpos _, hpos _, ?_, ?_⟩
      · linear_combination hprod
      · linarith
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · refine ⟨x 0, x 1, x 2, h01, h12, hperm _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
      intro j; fin_cases j <;> simp <;> linarith
    · rcases le_total (x 0) (x 2) with h02 | h20
      · refine ⟨x 0, x 2, x 1, h02, h21, hperm _ _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), ?_⟩
        intro j; fin_cases j <;> simp <;> linarith
      · refine ⟨x 2, x 0, x 1, h20, h01,
          hperm _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))), ?_⟩
        intro j; fin_cases j <;> simp <;> linarith
  · rcases le_total (x 0) (x 2) with h02 | h20
    · refine ⟨x 1, x 0, x 2, h10, h02,
        hperm _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), ?_⟩
      intro j; fin_cases j <;> simp <;> linarith
    · rcases le_total (x 1) (x 2) with h12 | h21
      · refine ⟨x 1, x 2, x 0, h12, h20,
          hperm _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))), ?_⟩
        intro j; fin_cases j <;> simp <;> linarith
      · refine ⟨x 2, x 1, x 0, h21, h10,
          hperm _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))), ?_⟩
        intro j; fin_cases j <;> simp <;> linarith

/-- Theorem 5.2 (`\label{3bound}`, box containment): for every `n ≥ 4`, there exists `c ∈ (0, 1]`
such that `I_n^3 ⊆ [c, c⁻¹]^3`. -/
theorem exists_box_violationSet_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ violationSet 3 n, ∀ j : Fin 3, x j ∈ Set.Icc c c⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨δ, hδ_pos, hδ_lt1, hfar⟩ := exists_delta_disjoint_violationSet_three hn
  have hlim1 : ContinuousAt (fun c : ℝ ↦ (c - 1) / (c ^ 2 + 1) + c) 0 := by
    have hdiv : ContinuousAt (fun c : ℝ ↦ (c - 1) / (c ^ 2 + 1)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact hdiv.add continuousAt_id
  have hval1 : ((0 : ℝ) - 1) / ((0 : ℝ) ^ 2 + 1) + 0 < 0 := by norm_num
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.eventually_nhds_iff.mp
    (hlim1.eventually (gt_mem_nhds hval1))
  have hlim2 : ContinuousAt (fun c : ℝ ↦ (c - 1) / (c ^ 2 + 1) + (1 + δ)⁻¹ + Real.sqrt c) 0 := by
    have hdiv : ContinuousAt (fun c : ℝ ↦ (c - 1) / (c ^ 2 + 1)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact (hdiv.add continuousAt_const).add Real.continuous_sqrt.continuousAt
  have hval2 : ((0 : ℝ) - 1) / ((0 : ℝ) ^ 2 + 1) + (1 + δ)⁻¹ + Real.sqrt 0 < 0 := by
    rw [Real.sqrt_zero]
    have hinv_lt : (1 + δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.eventually_nhds_iff.mp
    (hlim2.eventually (gt_mem_nhds hval2))
  let c₀ : ℝ := min (1 / 2 : ℝ) (min (r₁ / 2) (r₂ / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_lt1 : c₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlower : ∀ x ∈ violationSet 3 n, ∀ j : Fin 3, c₀ ≤ x j := by
    intro x hx j
    obtain ⟨a, b, z, hab, hbz, hvec, hmin⟩ := sorted_triple_mem_violationSet hx
    suffices h_a : c₀ ≤ a from h_a.trans (hmin j)
    by_contra ha_lt
    push Not at ha_lt
    rw [vec3_mem_violationSet_iff] at hvec
    obtain ⟨ha_pos, hb_pos, hz_pos, habz, hsum⟩ := hvec
    have hfar_b : δ < |b - 1| := by
      simpa using hfar (vec3 a b z)
        (vec3_mem_violationSet_iff.mpr ⟨ha_pos, hb_pos, hz_pos, habz, hsum⟩) 1
    have hta : damascusTerm n a ≤ (c₀ - 1) / (c₀ ^ 2 + 1) :=
      (damascusTerm_le_linear_of_le_one hn1 ha_pos.le (ha_lt.le.trans hc₀_lt1.le)).trans
        (linear_fraction_mono ha_pos.le ha_lt.le hc₀_lt1.le)
    have hdist1 : dist c₀ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc₀_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
    have hdist2 : dist c₀ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc₀_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
    by_cases hb_lt1 : b < 1
    · have hb_le : b ≤ 1 - δ := by
        rw [abs_of_neg (by linarith)] at hfar_b
        linarith
      have htb : damascusTerm n b ≤ -δ / ((1 - δ) ^ 2 + 1) := by
        calc
          damascusTerm n b ≤ (b - 1) / (b ^ 2 + 1) :=
            damascusTerm_le_linear_of_le_one hn1 hb_pos.le hb_lt1.le
          _ ≤ ((1 - δ) - 1) / ((1 - δ) ^ 2 + 1) :=
            linear_fraction_mono hb_pos.le hb_le (by linarith)
          _ = -δ / ((1 - δ) ^ 2 + 1) := by ring
      have hz_gt1 : 1 < z := by
        have hab_lt1 : a * b < 1 := by nlinarith
        nlinarith
      have htz : damascusTerm n z ≤ c₀ := by
        have h1 : damascusTerm n z ≤ z⁻¹ := damascusTerm_le_inv_of_one_le hz_gt1.le
        have h2 : z⁻¹ = a * b := by
          rw [inv_eq_one_div, div_eq_iff hz_pos.ne']
          linarith
        have h3 : a * b ≤ c₀ := by nlinarith
        linarith
      have hneg1 : (c₀ - 1) / (c₀ ^ 2 + 1) + c₀ < 0 := hball1 hdist1
      have hneg2 : -δ / ((1 - δ) ^ 2 + 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith
    · push Not at hb_lt1
      have hb_ge : 1 + δ ≤ b := by
        rcases eq_or_lt_of_le hb_lt1 with rfl | hb_gt1
        · simp at hfar_b; linarith
        · rw [abs_of_pos (by linarith)] at hfar_b; linarith
      have hz_ge : 1 + δ ≤ z := hb_ge.trans hbz
      have htb : damascusTerm n b ≤ (1 + δ)⁻¹ :=
        (damascusTerm_le_inv_of_one_le (by linarith)).trans
          (inv_anti₀ (by linarith) hb_ge)
      have htz : damascusTerm n z ≤ Real.sqrt c₀ := by
        have h1 : damascusTerm n z ≤ z⁻¹ := damascusTerm_le_inv_of_one_le (by linarith)
        have h2 : z⁻¹ ≤ Real.sqrt c₀ := by
          have hz_sq : c₀⁻¹ ≤ z ^ 2 := by
            have h1' : 1 ≤ a * z ^ 2 := by
              calc
                1 = a * b * z := habz.symm
                _ ≤ a * z * z :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbz ha_pos.le) hz_pos.le
                _ = a * z ^ 2 := by ring
            rw [inv_le_iff_one_le_mul₀ hc₀_pos]
            nlinarith
          have hsqrt_le : Real.sqrt c₀⁻¹ ≤ z := by
            simpa [Real.sqrt_sq hz_pos.le] using Real.sqrt_le_sqrt hz_sq
          rw [Real.sqrt_inv] at hsqrt_le
          exact inv_le_of_inv_le₀ (Real.sqrt_pos.mpr hc₀_pos) hsqrt_le
        exact h1.trans h2
      have hneg : (c₀ - 1) / (c₀ ^ 2 + 1) + (1 + δ)⁻¹ + Real.sqrt c₀ < 0 := hball2 hdist2
      linarith
  refine ⟨c₀ ^ 2, sq_pos_of_pos hc₀_pos, by nlinarith, ?_⟩
  intro x hx j
  have hprod := hx.1.2
  rw [Fin.prod_univ_three] at hprod
  have h0 : c₀ ≤ x 0 := hlower x hx 0
  have h1 : c₀ ≤ x 1 := hlower x hx 1
  have h2 : c₀ ≤ x 2 := hlower x hx 2
  have hc₀_sq_le : c₀ ^ 2 ≤ c₀ := by nlinarith
  refine ⟨hc₀_sq_le.trans (hlower x hx j), ?_⟩
  rw [le_inv_comm₀ (hx.1.1 j) (sq_pos_of_pos hc₀_pos)]
  fin_cases j
  · calc
      c₀ ^ 2 ≤ x 1 * x 2 := by nlinarith
      _ = (x 0)⁻¹ := by
        rw [inv_eq_one_div, eq_div_iff (hx.1.1 0).ne']
        linarith
  · calc
      c₀ ^ 2 ≤ x 0 * x 2 := by nlinarith
      _ = (x 1)⁻¹ := by
        rw [inv_eq_one_div, eq_div_iff (hx.1.1 1).ne']
        linarith
  · calc
      c₀ ^ 2 ≤ x 0 * x 1 := by nlinarith
      _ = (x 2)⁻¹ := by
        rw [inv_eq_one_div, eq_div_iff (hx.1.1 2).ne']
        linarith

/-- Theorem 5.2 (`\label{3bound}`, boundedness): for every `n ≥ 4`, the violation set `I_n^3` is
bounded in `Fin 3 → ℝ`. -/
theorem isBounded_violationSet_three {n : ℕ} (hn : 4 ≤ n) :
    Bornology.IsBounded (violationSet 3 n) := by
  obtain ⟨c, _, _, hbox⟩ := exists_box_violationSet_three hn
  refine (Bornology.isBounded_pi.mpr (Or.inr fun j ↦ Metric.isBounded_Icc c c⁻¹)).subset ?_
  intro x hx j _
  exact hbox x hx j

end Papers.arxiv_2601_00916
