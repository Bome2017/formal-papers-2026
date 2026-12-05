module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_32140.FourierTable
public import Papers.arxiv_2609_32140.SeparationCount

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Column Lemmas and Minor-Arc Bounds

This module formalizes Section 8 (`sec:tools`, Lemmas `\ref{lem:unique}` and
`\ref{lem:admissible}`) and Section 9 (`sec:minor`, Proposition `\ref{prop:minor}`) of Shisheng Li,
*Unit fractions with semiprime denominators: an elementary proof of Erdős Problem #306*
(`arXiv:2609.32140`).

## Main declarations

- `colWeight_mul_le_eps_sq`, `card_heavy_colLabels_le_one`,
  `colWeight_le_eps_of_forall_nint_testPrimes_le`: single-column separation lemmas showing that two
  distinct column labels satisfy `F_u(ξ, c) * F_u(ξ, c') ≤ ε ^ 2`, at most one label per column
  has weight exceeding `ε`, and any label distinct from one with small test-prime phases has
  weight at most `ε`.
- `deltaA`, `deltaA_def`, `deltaA_pos`, `exists_int_abs_le_of_forall_nint_edgePhase_le`,
  `colWeight_le_exp_of_not_isCoherentRow`: the no-wrap-around threshold `δ_a = 1 / (8 y^2)` and
  coherence deduction showing that if a column label has all phases at most `δ_a` then the row
  labels are coherent with integer witness `|M| ≤ y^7 / 4`, and contrapositively every column entry
  for incoherent rows has weight at most `exp (-2 δ_a^2)`.
- `sum_caseIII_le_quarter`, `sum_caseII_le_quarter`, `sum_minor_arcs_le_half`: upper bounds of
  `1 / 4` each for Cases II and III and `1 / 2` for the total minor-arc sum `∑_{|h| > y^7} |φ(h)|`
  once `y` is sufficiently large in terms of `b`.

## Source correspondence

- Section 8.1 (`\subsection{Separation}`): `colWeight_mul_le_eps_sq`,
  `card_heavy_colLabels_le_one`, and `colWeight_le_eps_of_forall_nint_testPrimes_le` formalize
  Lemma `\ref{lem:unique}` (parts (i) and (ii)).
- Section 8.2 (`\subsection{No wrap-around}`): `deltaA` and
  `exists_int_abs_le_of_forall_nint_edgePhase_le` formalize `\delta_a` and Lemma
  `\ref{lem:admissible}`.
- Section 9 (`sec:minor`): `sum_caseIII_le_quarter`, `sum_caseII_le_quarter`, and
  `sum_minor_arcs_le_half` formalize Proposition `\ref{prop:minor}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Single-column separation of residues -/

private lemma abs_cos_pi_mul_pair_le {x₁ x₂ d : ℝ} (hd : 0 < d) (hsum : d < nint x₁ + nint x₂) :
    |Real.cos (Real.pi * x₁)| * |Real.cos (Real.pi * x₂)| ≤ Real.exp (-d ^ 2 / 2) := by
  have hcos₁ : |Real.cos (Real.pi * x₁)| ≤ Real.exp (-2 * nint x₁ ^ 2) :=
    abs_cos_pi_mul_le_exp x₁
  have hcos₂ : |Real.cos (Real.pi * x₂)| ≤ Real.exp (-2 * nint x₂ ^ 2) :=
    abs_cos_pi_mul_le_exp x₂
  rcases lt_or_ge (d / 2) (nint x₁) with h1 | h1
  · have hsq : (d / 2) ^ 2 ≤ nint x₁ ^ 2 := by nlinarith
    have hexp : Real.exp (-2 * nint x₁ ^ 2) ≤ Real.exp (-d ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      linarith
    calc
      |Real.cos (Real.pi * x₁)| * |Real.cos (Real.pi * x₂)|
          ≤ Real.exp (-2 * nint x₁ ^ 2) * 1 :=
              mul_le_mul hcos₁ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-d ^ 2 / 2) := by simpa using hexp
  · have h2 : d / 2 < nint x₂ := by linarith
    have hsq : (d / 2) ^ 2 ≤ nint x₂ ^ 2 := by nlinarith
    have hexp : Real.exp (-2 * nint x₂ ^ 2) ≤ Real.exp (-d ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      linarith
    calc
      |Real.cos (Real.pi * x₁)| * |Real.cos (Real.pi * x₂)|
          ≤ 1 * Real.exp (-2 * nint x₂ ^ 2) :=
              mul_le_mul (Real.abs_cos_le_one _) hcos₂ (abs_nonneg _) zero_le_one
      _ ≤ Real.exp (-d ^ 2 / 2) := by simpa using hexp

/-- Single-column separation (part (i)): for sufficiently large `y`, any two distinct column
labels `c ≠ c'` at `u ∈ largeSide y Y` (`Y ≤ y ^ 9`) satisfy
`colWeight hy hb u ξ c * colWeight hy hb u ξ c' ≤ eps y ^ 2`. -/
theorem colWeight_mul_le_eps_sq :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ {b Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y),
      Y ≤ y ^ 9 → ∀ (u : largeSide y Y) (ξ : RowLabels b y) (c c' : ZMod u.1),
      c ≠ c' → colWeight hy hb u ξ c * colWeight hy hb u ξ c' ≤ eps y ^ 2 := by
  obtain ⟨y₀, hy₀, hcount⟩ := card_invisible_testPrimes_le
  refine ⟨y₀, hy₀, fun y hy {b Y} hy2 hb hYu u ξ c c' hcc' ↦ ?_⟩
  have hu_prime : u.1.Prime := prime_of_mem_largeSide u.2
  have hu_pos : 0 < u.1 := hu_prime.pos
  set s : ℤ := ((c - c').val : ℤ)
  have hs_cast : (s : ZMod u.1) = c - c' := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hs_ndvd : ¬ ((u.1 : ℤ) ∣ s) := by
    intro hdvd
    have hdvd_nat : u.1 ∣ (c - c').val := Int.natCast_dvd.mp hdvd
    have hzero : c - c' = 0 := by
      rw [← ZMod.natCast_zmod_val (c - c'), ZMod.natCast_eq_zero_iff]
      exact hdvd_nat
    exact sub_ne_zero.mpr hcc' hzero
  have hinv_le := (hcount y hy Y u.1 hYu u.2 s hs_ndvd).2
  have hinv_card := (hcount y hy Y u.1 hYu u.2 s hs_ndvd).1
  set W_inv : Finset ℕ := (testPrimes y).filter
    (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1) ≤ delta y)
  set W_vis : Finset ℕ := (testPrimes y).filter
    (fun w : ℕ ↦ delta y < nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1))
  have hvis_card_real : ((testPrimes y).card : ℝ) / 2 ≤ (W_vis.card : ℝ) := by
    have hsplit : W_inv.card + W_vis.card = (testPrimes y).card := by
      have h := (testPrimes y).card_filter_add_card_filter_not
        (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1) ≤ delta y)
      simpa only [W_inv, W_vis, not_le] using h
    have hsplit_r : (W_inv.card : ℝ) + (W_vis.card : ℝ) = ((testPrimes y).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  let P_vis : smallSide b y → Prop := fun v ↦ v.1 ∈ W_vis
  set V_vis : Finset (smallSide b y) := Finset.univ.filter P_vis
  have hV_card : V_vis.card = W_vis.card := by
    have himg : V_vis.image Subtype.val = W_vis := by
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      · intro hw
        have hw_test : w ∈ testPrimes y := (Finset.mem_filter.mp hw).1
        have hw_small : w ∈ smallSide b y := mem_smallSide_iff.mpr (Or.inr (Or.inr hw_test))
        exact ⟨⟨w, hw_small⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hF1 : colWeight hy2 hb u ξ c ≤
      ∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| :=
    colWeight_le_prod_filter hy2 hb u ξ c P_vis
  have hF2 : colWeight hy2 hb u ξ c' ≤
      ∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c')| :=
    colWeight_le_prod_filter hy2 hb u ξ c' P_vis
  have hdelta_pos : 0 < delta y := delta_pos hy2
  have hterm : ∀ v ∈ V_vis,
      |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| *
        |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c')| ≤
        Real.exp (-delta y ^ 2 / 2) := by
    intro v hv
    have hv_vis : delta y < nint ((s : ℝ) * (((v.1 : ZMod u.1)⁻¹).val : ℝ) / u.1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
    have hdiff : nint (edgePhase hy2 hb v u (ξ v) c - edgePhase hy2 hb v u (ξ v) c') =
        nint ((s : ℝ) * (((v.1 : ZMod u.1)⁻¹).val : ℝ) / u.1) :=
      nint_edgePhase_sub_eq hy2 hb v u (ξ v) c c' s hs_cast
    have htri : delta y <
        nint (edgePhase hy2 hb v u (ξ v) c) + nint (edgePhase hy2 hb v u (ξ v) c') := by
      have hsub := nint_sub_le (edgePhase hy2 hb v u (ξ v) c) (edgePhase hy2 hb v u (ξ v) c')
      linarith
    exact abs_cos_pi_mul_pair_le hdelta_pos htri
  have hprod_le :
      colWeight hy2 hb u ξ c * colWeight hy2 hb u ξ c' ≤
        Real.exp (-delta y ^ 2 / 2) ^ V_vis.card := by
    calc
      colWeight hy2 hb u ξ c * colWeight hy2 hb u ξ c'
          ≤ (∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)|) *
              (∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c')|) :=
              mul_le_mul hF1 hF2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = ∏ v ∈ V_vis,
            (|Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| *
              |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c')|) :=
            (Finset.prod_mul_distrib).symm
      _ ≤ ∏ _v ∈ V_vis, Real.exp (-delta y ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) hterm
      _ = Real.exp (-delta y ^ 2 / 2) ^ V_vis.card := Finset.prod_const _
  have hexp_le : Real.exp (-delta y ^ 2 / 2) ^ V_vis.card ≤ eps y ^ 2 := by
    rw [← Real.exp_nat_mul, eps_def, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hV_real : ((testPrimes y).card : ℝ) / 2 ≤ (V_vis.card : ℝ) := by
      rw [hV_card]
      exact hvis_card_real
    have hneg : -delta y ^ 2 / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    calc
      (V_vis.card : ℝ) * (-delta y ^ 2 / 2)
          ≤ (((testPrimes y).card : ℝ) / 2) * (-delta y ^ 2 / 2) :=
              mul_le_mul_of_nonpos_right hV_real hneg
      _ = (2 : ℕ) * (-(((testPrimes y).card : ℝ) * delta y ^ 2 / 8)) := by
          push_cast
          ring
  exact le_trans hprod_le hexp_le

/-- At most one residue `c : ZMod u.1` in column `u` can have weight strictly exceeding `eps y`. -/
theorem card_heavy_colLabels_le_one :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ {b Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y),
      Y ≤ y ^ 9 → ∀ (u : largeSide y Y) (ξ : RowLabels b y),
      (Finset.univ.filter (fun c : ZMod u.1 ↦ eps y < colWeight hy hb u ξ c)).card ≤ 1 := by
  obtain ⟨y₀, hy₀, hmul⟩ := colWeight_mul_le_eps_sq
  refine ⟨y₀, hy₀, fun y hy {b Y} hy2 hb hYu u ξ ↦ ?_⟩
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  have hw₁ : eps y < colWeight hy2 hb u ξ c₁ := (Finset.mem_filter.mp hc₁).2
  have hw₂ : eps y < colWeight hy2 hb u ξ c₂ := (Finset.mem_filter.mp hc₂).2
  have heps_nonneg : 0 ≤ eps y := (eps_pos y).le
  have hprod_gt : eps y ^ 2 < colWeight hy2 hb u ξ c₁ * colWeight hy2 hb u ξ c₂ := by
    rw [sq]
    exact mul_lt_mul'' hw₁ hw₂ heps_nonneg heps_nonneg
  have hprod_le := hmul y hy hy2 hb hYu u ξ c₁ c₂ hne
  linarith

/-- Single-column separation (part (ii)): if `c'` has nearest-integer phase at most `delta y / 2`
for every test prime `w ∈ testPrimes y`, then every other residue `c ≠ c'` has
`colWeight hy hb u ξ c ≤ eps y`. -/
theorem colWeight_le_eps_of_forall_nint_testPrimes_le :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ {b Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y),
      Y ≤ y ^ 9 → ∀ (u : largeSide y Y) (ξ : RowLabels b y) (c c' : ZMod u.1),
      c ≠ c' →
      (∀ w : ℕ, (hw : w ∈ testPrimes y) →
        nint (edgePhase hy hb ⟨w, mem_smallSide_iff.mpr (Or.inr (Or.inr hw))⟩ u
          (ξ ⟨w, mem_smallSide_iff.mpr (Or.inr (Or.inr hw))⟩) c') ≤ delta y / 2) →
      colWeight hy hb u ξ c ≤ eps y := by
  obtain ⟨y₀, hy₀, hcount⟩ := card_invisible_testPrimes_le
  refine ⟨y₀, hy₀, fun y hy {b Y} hy2 hb hYu u ξ c c' hcc' hc' ↦ ?_⟩
  have hu_prime : u.1.Prime := prime_of_mem_largeSide u.2
  have hu_pos : 0 < u.1 := hu_prime.pos
  set s : ℤ := ((c - c').val : ℤ)
  have hs_cast : (s : ZMod u.1) = c - c' := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hs_ndvd : ¬ ((u.1 : ℤ) ∣ s) := by
    intro hdvd
    have hdvd_nat : u.1 ∣ (c - c').val := Int.natCast_dvd.mp hdvd
    have hzero : c - c' = 0 := by
      rw [← ZMod.natCast_zmod_val (c - c'), ZMod.natCast_eq_zero_iff]
      exact hdvd_nat
    exact sub_ne_zero.mpr hcc' hzero
  have hinv_le := (hcount y hy Y u.1 hYu u.2 s hs_ndvd).2
  have hinv_card := (hcount y hy Y u.1 hYu u.2 s hs_ndvd).1
  set W_inv : Finset ℕ := (testPrimes y).filter
    (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1) ≤ delta y)
  set W_vis : Finset ℕ := (testPrimes y).filter
    (fun w : ℕ ↦ delta y < nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1))
  have hvis_card_real : ((testPrimes y).card : ℝ) / 2 ≤ (W_vis.card : ℝ) := by
    have hsplit : W_inv.card + W_vis.card = (testPrimes y).card := by
      have h := (testPrimes y).card_filter_add_card_filter_not
        (fun w : ℕ ↦ nint ((s : ℝ) * (((w : ZMod u.1)⁻¹).val : ℝ) / u.1) ≤ delta y)
      simpa only [W_inv, W_vis, not_le] using h
    have hsplit_r : (W_inv.card : ℝ) + (W_vis.card : ℝ) = ((testPrimes y).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  let P_vis : smallSide b y → Prop := fun v ↦ v.1 ∈ W_vis
  set V_vis : Finset (smallSide b y) := Finset.univ.filter P_vis
  have hV_card : V_vis.card = W_vis.card := by
    have himg : V_vis.image Subtype.val = W_vis := by
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      · intro hw
        have hw_test : w ∈ testPrimes y := (Finset.mem_filter.mp hw).1
        have hw_small : w ∈ smallSide b y := mem_smallSide_iff.mpr (Or.inr (Or.inr hw_test))
        exact ⟨⟨w, hw_small⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hF1 : colWeight hy2 hb u ξ c ≤
      ∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| :=
    colWeight_le_prod_filter hy2 hb u ξ c P_vis
  have hterm : ∀ v ∈ V_vis,
      |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| ≤ Real.exp (-delta y ^ 2 / 2) := by
    intro v hv
    have hv_W : v.1 ∈ W_vis := (Finset.mem_filter.mp hv).2
    have hv_test : v.1 ∈ testPrimes y := (Finset.mem_filter.mp hv_W).1
    have hv_vis : delta y < nint ((s : ℝ) * (((v.1 : ZMod u.1)⁻¹).val : ℝ) / u.1) :=
      (Finset.mem_filter.mp hv_W).2
    have hdiff : nint (edgePhase hy2 hb v u (ξ v) c - edgePhase hy2 hb v u (ξ v) c') =
        nint ((s : ℝ) * (((v.1 : ZMod u.1)⁻¹).val : ℝ) / u.1) :=
      nint_edgePhase_sub_eq hy2 hb v u (ξ v) c c' s hs_cast
    have htri : delta y <
        nint (edgePhase hy2 hb v u (ξ v) c) + nint (edgePhase hy2 hb v u (ξ v) c') := by
      have hsub := nint_sub_le (edgePhase hy2 hb v u (ξ v) c) (edgePhase hy2 hb v u (ξ v) c')
      linarith
    have hsmall_c' := hc' v.1 hv_test
    have hlarge_c : delta y / 2 < nint (edgePhase hy2 hb v u (ξ v) c) := by
      have hveq : (⟨v.1, mem_smallSide_iff.mpr (Or.inr (Or.inr hv_test))⟩ : smallSide b y) = v :=
        Subtype.ext rfl
      rw [hveq] at hsmall_c'
      linarith
    have hdelta_pos : 0 < delta y := delta_pos hy2
    have hsq : (delta y / 2) ^ 2 ≤ nint (edgePhase hy2 hb v u (ξ v) c) ^ 2 := by nlinarith
    have hexp : Real.exp (-2 * nint (edgePhase hy2 hb v u (ξ v) c) ^ 2) ≤
        Real.exp (-delta y ^ 2 / 2) := by
      rw [Real.exp_le_exp]
      linarith
    exact (abs_cos_pi_mul_le_exp _).trans hexp
  have hprod_le : colWeight hy2 hb u ξ c ≤ Real.exp (-delta y ^ 2 / 2) ^ V_vis.card := by
    calc
      colWeight hy2 hb u ξ c
          ≤ ∏ v ∈ V_vis, |Real.cos (Real.pi * edgePhase hy2 hb v u (ξ v) c)| := hF1
      _ ≤ ∏ _v ∈ V_vis, Real.exp (-delta y ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = Real.exp (-delta y ^ 2 / 2) ^ V_vis.card := Finset.prod_const _
  have hexp_le : Real.exp (-delta y ^ 2 / 2) ^ V_vis.card ≤ eps y ^ 2 := by
    rw [← Real.exp_nat_mul, eps_def, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hV_real : ((testPrimes y).card : ℝ) / 2 ≤ (V_vis.card : ℝ) := by
      rw [hV_card]
      exact hvis_card_real
    have hneg : -delta y ^ 2 / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    calc
      (V_vis.card : ℝ) * (-delta y ^ 2 / 2)
          ≤ (((testPrimes y).card : ℝ) / 2) * (-delta y ^ 2 / 2) :=
              mul_le_mul_of_nonpos_right hV_real hneg
      _ = (2 : ℕ) * (-(((testPrimes y).card : ℝ) * delta y ^ 2 / 8)) := by
          push_cast
          ring
  have heps_sq : eps y ^ 2 ≤ eps y := by
    rw [sq]
    exact mul_le_of_le_one_right (eps_pos y).le (eps_le_one y)
  exact le_trans (le_trans hprod_le hexp_le) heps_sq

/-! ### No wrap-around lemma for a single column -/

/-- Coherence phase threshold `δ_a = 1 / (8 y ^ 2)`. -/
noncomputable def deltaA (y : ℕ) : ℝ := 1 / (8 * (y : ℝ) ^ 2)

/-- Definitional unfolding lemma for `deltaA`. -/
theorem deltaA_def (y : ℕ) : deltaA y = 1 / (8 * (y : ℝ) ^ 2) := rfl

/-- Positivity of `deltaA y` for `y ≥ 2`. -/
theorem deltaA_pos {y : ℕ} (hy : 2 ≤ y) : 0 < deltaA y := by
  rw [deltaA_def]
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  positivity

/-- No wrap-around lemma: if for some column `u ∈ largeSide y Y` (`Y ≤ y ^ 9`) and column label
`c : ZMod u.1` every row phase satisfies `nint (edgePhase hy hb v u (ξ v) c) ≤ deltaA y`, then
there exists an integer `M` with `|M| ≤ y ^ 7 / 4` and `ξ v = (M : ZMod v.1)` for all
`v : smallSide b y` (in particular `IsCoherentRow b y ξ`). -/
theorem exists_int_abs_le_of_forall_nint_edgePhase_le {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hYu : Y ≤ y ^ 9)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1)
    (hphase : ∀ v : smallSide b y, nint (edgePhase hy hb v u (ξ v) c) ≤ deltaA y) :
    ∃ M : ℤ, |M| ≤ (y : ℤ) ^ 7 / 4 ∧ ∀ v : smallSide b y, ξ v = (M : ZMod v.1) := by
  have hu_prime : u.1.Prime := prime_of_mem_largeSide u.2
  have hu_pos : (0 : ℝ) < u.1 := Nat.cast_pos.mpr hu_prime.pos
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  let J : smallSide b y → ℤ := fun v ↦
    balancedCrtRep v.1 u.1 (prime_of_mem_smallSide v.2) hu_prime
      (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne (ξ v) c
  have hJ_abs : ∀ v : smallSide b y, |(J v : ℝ)| ≤ (u.1 : ℝ) / 4 := by
    intro v
    have hv_pos : (0 : ℝ) < v.1 := Nat.cast_pos.mpr (prime_of_mem_smallSide v.2).pos
    have hvu_pos : (0 : ℝ) < (v.1 : ℝ) * u.1 := mul_pos hv_pos hu_pos
    have hnint_eq : nint (edgePhase hy hb v u (ξ v) c) = |(J v : ℝ)| / ((v.1 : ℝ) * u.1) := by
      rw [edgePhase_def]
      exact nint_tablePhase_eq v.1 u.1 (prime_of_mem_smallSide v.2) hu_prime
        (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne (ξ v) c
    have hv_le : (v.1 : ℝ) ≤ 2 * (y : ℝ) ^ 2 := by
      exact_mod_cast le_two_mul_sq_of_mem_smallSide (by omega : 1 ≤ y) hb v.2
    have hle_prod : |(J v : ℝ)| ≤ deltaA y * ((v.1 : ℝ) * u.1) := by
      rw [← div_le_iff₀ hvu_pos, ← hnint_eq]
      exact hphase v
    calc
      |(J v : ℝ)| ≤ deltaA y * ((v.1 : ℝ) * u.1) := hle_prod
      _ ≤ deltaA y * (2 * (y : ℝ) ^ 2 * u.1) := by
          gcongr
          exact (deltaA_pos hy).le
      _ = (u.1 : ℝ) / 4 := by
          rw [deltaA_def]
          field_simp
          ring
  let v₂ : smallSide b y := ⟨2, two_mem_smallSide b y⟩
  refine ⟨J v₂, ?_, fun v ↦ ?_⟩
  · have h2_pos : (0 : ℝ) < 2 * (u.1 : ℝ) := by positivity
    have hnint_2 : nint (edgePhase hy hb v₂ u (ξ v₂) c) =
        |(J v₂ : ℝ)| / ((2 : ℝ) * u.1) := by
      rw [edgePhase_def]
      exact nint_tablePhase_eq 2 u.1 Nat.prime_two hu_prime
        (lt_of_mem_smallSide_of_mem_largeSide hy hb v₂.2 u.2).ne (ξ v₂) c
    have hu_le_y9 : (u.1 : ℝ) ≤ (y : ℝ) ^ 9 := by
      exact_mod_cast le_trans (mem_largeSide_iff.mp u.2).2.1 hYu
    have hM_real : |(J v₂ : ℝ)| ≤ (y : ℝ) ^ 7 / 4 := by
      calc
        |(J v₂ : ℝ)| ≤ deltaA y * ((2 : ℝ) * u.1) := by
            rw [← div_le_iff₀ h2_pos, ← hnint_2]
            exact hphase v₂
        _ = (u.1 : ℝ) / (4 * (y : ℝ) ^ 2) := by
            rw [deltaA_def]
            field_simp
            ring
        _ ≤ (y : ℝ) ^ 9 / (4 * (y : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hu_le_y9 (by positivity)
        _ = (y : ℝ) ^ 7 / 4 := by
            field_simp
    have h4M : 4 * |J v₂| ≤ (y : ℤ) ^ 7 := by
      have h4M_r : ((4 * |J v₂| : ℤ) : ℝ) ≤ (((y : ℤ) ^ 7 : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h4M_r
    omega
  · have hdvd : (u.1 : ℤ) ∣ J v₂ - J v := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      have h1 : (J v₂ : ZMod u.1) = c := balancedCrtRep_cast_right _ _ _ _ _ _ _
      have h2 : (J v : ZMod u.1) = c := balancedCrtRep_cast_right _ _ _ _ _ _ _
      rw [h1, h2, sub_self]
    have hlt_real : |(J v₂ - J v : ℝ)| < (u.1 : ℝ) := by
      calc
        |(J v₂ - J v : ℝ)| ≤ |(J v₂ : ℝ)| + |(J v : ℝ)| := abs_sub _ _
        _ ≤ (u.1 : ℝ) / 4 + (u.1 : ℝ) / 4 := add_le_add (hJ_abs v₂) (hJ_abs v)
        _ = (u.1 : ℝ) / 2 := by ring
        _ < (u.1 : ℝ) := by linarith
    have hlt_int : |J v₂ - J v| < (u.1 : ℤ) := by
      have hlt_r : ((|J v₂ - J v| : ℤ) : ℝ) < ((u.1 : ℤ) : ℝ) := by
        push_cast
        exact hlt_real
      exact_mod_cast hlt_r
    have hzero : J v₂ - J v = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, abs_mul, abs_of_pos (by exact_mod_cast hu_prime.pos)] at hlt_int
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hq1 : 1 ≤ |q| := Int.one_le_abs hq_ne
        have hu1 : (1 : ℤ) ≤ (u.1 : ℤ) := by exact_mod_cast hu_prime.pos
        nlinarith
      simp [hq, hq0]
    have heq : J v₂ = J v := sub_eq_zero.mp hzero
    rw [heq]
    exact (balancedCrtRep_cast_left v.1 u.1 (prime_of_mem_smallSide v.2) hu_prime
      (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne (ξ v) c).symm

/-- Contrapositive of the no-wrap-around lemma: if `¬ IsCoherentRow b y ξ`, then every column
entry `colWeight hy hb u ξ c` is at most `exp (-2 * deltaA y ^ 2)`. -/
theorem colWeight_le_exp_of_not_isCoherentRow {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hYu : Y ≤ y ^ 9)
    {ξ : RowLabels b y} (hξ : ¬ IsCoherentRow b y ξ)
    (u : largeSide y Y) (c : ZMod u.1) :
    colWeight hy hb u ξ c ≤ Real.exp (-2 * deltaA y ^ 2) := by
  have hex : ∃ v : smallSide b y, deltaA y < nint (edgePhase hy hb v u (ξ v) c) := by
    by_contra hall
    push Not at hall
    obtain ⟨M, hM, hV⟩ :=
      exists_int_abs_le_of_forall_nint_edgePhase_le hy hb hYu u ξ c hall
    have hy7_nn : 0 ≤ (y : ℤ) ^ 7 := by positivity
    have hM7 : |M| ≤ (y : ℤ) ^ 7 := by omega
    exact hξ ⟨M, hM7, hV⟩
  obtain ⟨v, hv⟩ := hex
  have hda : 0 < deltaA y := deltaA_pos hy
  have hsq : deltaA y ^ 2 ≤ nint (edgePhase hy hb v u (ξ v) c) ^ 2 := by nlinarith
  have hexp : Real.exp (-2 * nint (edgePhase hy hb v u (ξ v) c) ^ 2) ≤
      Real.exp (-2 * deltaA y ^ 2) := by
    rw [Real.exp_le_exp]
    linarith
  exact (colWeight_le_factor hy hb u ξ c v).trans ((abs_cos_pi_mul_le_exp _).trans hexp)

/-! ### Minor-arc upper bounds (Cases II and III) -/

private lemma exp_neg_sub_exp_neg_two_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    t / 2 ≤ Real.exp (-t) - Real.exp (-2 * t) := by
  have h1 : 1 - 2 * t ≤ Real.exp (-2 * t) := by
    linarith [Real.add_one_le_exp (-2 * t)]
  have h2 : t ≤ Real.exp t - 1 := by
    linarith [Real.add_one_le_exp t]
  have hhalf : 1 / 2 ≤ Real.exp (-2 * t) := by linarith
  have hfac : Real.exp (-t) - Real.exp (-2 * t) = Real.exp (-2 * t) * (Real.exp t - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  rw [hfac]
  calc
    t / 2 = (1 / 2) * t := by ring
    _ ≤ Real.exp (-2 * t) * (Real.exp t - 1) := mul_le_mul hhalf h2 ht0 (by positivity)

private lemma one_add_pow_sub_one_le {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (1 + z) ^ n - 1 ≤ (n : ℝ) * z * Real.exp ((n : ℝ) * z) := by
  have hexp1 : (1 + z) ^ n ≤ Real.exp ((n : ℝ) * z) := by
    calc
      (1 + z) ^ n ≤ Real.exp z ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp z]) n
      _ = Real.exp ((n : ℝ) * z) := by rw [← Real.exp_nat_mul]
  set x : ℝ := (n : ℝ) * z
  have hsub : Real.exp x - 1 ≤ x * Real.exp x := by
    have hneg : 1 - x ≤ Real.exp (-x) := by
      linarith [Real.add_one_le_exp (-x)]
    have hmul : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  linarith

/-- Case III minor-arc bound: for all sufficiently large `y` (in terms of `b`), the sum of
`‖fourierCoeff b y Y h‖` over frequencies with incoherent row labels is at most `1 / 4`. -/
theorem sum_caseIII_le_quarter {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ Y : ℕ, Y ≤ y ^ 9 →
      ((a : ℝ) / b) * (y : ℝ) ^ 8 / smallRecipSum b y ≤ ((largeSide y Y).card : ℝ) →
      2 ≤ y → (∀ r ∈ b.primeFactors, r < y) →
      ∑ h ∈ (freqRange (graphMod b y Y)).filter
          (fun h ↦ ¬ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))),
        ‖fourierCoeff b y Y h‖ ≤ 1 / 4 := by
  obtain ⟨y₁, hy₁, hheavy⟩ := card_heavy_colLabels_le_one
  obtain ⟨y₂, hy₂_ge, heps13⟩ := exists_pow_mul_eps_le (1 / 128 : ℝ) (by norm_num) 13
  let U_b : ℝ := 3 / 2 + b
  have hUb_pos : 0 < U_b := by
    dsimp only [U_b]
    positivity
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hb_r_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  let c_b : ℝ := 1 / (64 * (b : ℝ) * U_b)
  have hcb_pos : 0 < c_b := by positivity
  let K₁ : ℕ := Nat.ceil ((Real.log 16 + 1) / c_b)
  let K₂ : ℕ := Nat.ceil (8 * (b : ℝ))
  refine ⟨max (max y₁ y₂) (max K₁ K₂),
    le_trans hy₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun y hy Y hYu hcardU hy2 hbf ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy_y2 : y₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_K1 : K₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy_K2 : K₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy12 : 12 ≤ y := le_trans hy₁ hy_y1
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  rw [sum_caseIII_eq hy2 hbf]
  have hcol_sum_le : ∀ ξ : RowLabels b y, ¬ IsCoherentRow b y ξ →
      ∀ u : largeSide y Y, colWeightSum hy2 hbf u ξ ≤ Real.exp (-deltaA y ^ 2) := by
    intro ξ hξ u
    set heavy : Finset (ZMod u.1) :=
      Finset.univ.filter (fun c : ZMod u.1 ↦ eps y < colWeight hy2 hbf u ξ c)
    have hheavy_card : heavy.card ≤ 1 := hheavy y hy_y1 hy2 hbf hYu u ξ
    have hsplit : colWeightSum hy2 hbf u ξ =
        (∑ c ∈ heavy, colWeight hy2 hbf u ξ c) +
          (∑ c ∈ Finset.univ.filter (fun c : ZMod u.1 ↦ ¬ (eps y < colWeight hy2 hbf u ξ c)),
            colWeight hy2 hbf u ξ c) := by
      rw [colWeightSum_def]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : ZMod u.1 ↦ eps y < colWeight hy2 hbf u ξ c) _).symm
    have hsum1 : ∑ c ∈ heavy, colWeight hy2 hbf u ξ c ≤ Real.exp (-2 * deltaA y ^ 2) := by
      calc
        ∑ c ∈ heavy, colWeight hy2 hbf u ξ c
            ≤ ∑ _c ∈ heavy, Real.exp (-2 * deltaA y ^ 2) :=
                Finset.sum_le_sum fun c _ ↦
                  colWeight_le_exp_of_not_isCoherentRow hy2 hbf hYu hξ u c
        _ = (heavy.card : ℝ) * Real.exp (-2 * deltaA y ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * Real.exp (-2 * deltaA y ^ 2) := by
            gcongr
            exact_mod_cast hheavy_card
        _ = Real.exp (-2 * deltaA y ^ 2) := one_mul _
    have hsum2 :
        (∑ c ∈ Finset.univ.filter (fun c : ZMod u.1 ↦ ¬ (eps y < colWeight hy2 hbf u ξ c)),
          colWeight hy2 hbf u ξ c) ≤ (Y : ℝ) * eps y := by
      set light := Finset.univ.filter (fun c : ZMod u.1 ↦ ¬ (eps y < colWeight hy2 hbf u ξ c))
      have hlight_card : (light.card : ℝ) ≤ (Y : ℝ) := by
        have hle1 : light.card ≤ Fintype.card (ZMod u.1) := Finset.card_filter_le _ _
        have hle2 : Fintype.card (ZMod u.1) = u.1 := ZMod.card u.1
        have hle3 : u.1 ≤ Y := (mem_largeSide_iff.mp u.2).2.1
        exact_mod_cast le_trans hle1 (hle2 ▸ hle3)
      calc
        ∑ c ∈ light, colWeight hy2 hbf u ξ c
            ≤ ∑ _c ∈ light, eps y := Finset.sum_le_sum fun c hc ↦
                le_of_not_gt (Finset.mem_filter.mp hc).2
        _ = (light.card : ℝ) * eps y := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Y : ℝ) * eps y := mul_le_mul_of_nonneg_right hlight_card (eps_pos y).le
    have hdiff_exp : (Y : ℝ) * eps y ≤ Real.exp (-deltaA y ^ 2) - Real.exp (-2 * deltaA y ^ 2) := by
      have ht0 : 0 ≤ deltaA y ^ 2 := sq_nonneg _
      have ht1 : deltaA y ^ 2 ≤ 1 / 4 := by
        rw [deltaA_def, one_div_pow]
        have hy1_r : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
        have hsq : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
        have hden : (4 : ℝ) ≤ (8 * (y : ℝ) ^ 2) ^ 2 := by nlinarith
        exact one_div_le_one_div_of_le (by positivity) hden
      have hexp_gap := exp_neg_sub_exp_neg_two_ge ht0 ht1
      have hY_r : (Y : ℝ) ≤ (y : ℝ) ^ 9 := by exact_mod_cast hYu
      have heps_bound : (y : ℝ) ^ 13 * eps y ≤ 1 / 128 := heps13 y hy_y2
      have hYeps : (Y : ℝ) * eps y ≤ deltaA y ^ 2 / 2 := by
        calc
          (Y : ℝ) * eps y ≤ (y : ℝ) ^ 9 * eps y :=
              mul_le_mul_of_nonneg_right hY_r (eps_pos y).le
          _ = ((y : ℝ) ^ 13 * eps y) / (y : ℝ) ^ 4 := by field_simp
          _ ≤ (1 / 128 : ℝ) / (y : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right heps_bound (by positivity)
          _ = deltaA y ^ 2 / 2 := by
              rw [deltaA_def]
              ring
      linarith
    linarith
  have hprod_ξ : ∀ ξ : RowLabels b y, ¬ IsCoherentRow b y ξ →
      ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ ≤
        Real.exp (-c_b * (y : ℝ) ^ 4) := by
    intro ξ hξ
    have h1 : ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ ≤
        Real.exp (-deltaA y ^ 2) ^ (largeSide y Y).card := by
      calc
        ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ
            ≤ ∏ _u : largeSide y Y, Real.exp (-deltaA y ^ 2) :=
                Finset.prod_le_prod₀ (fun u _ ↦ colWeightSum_nonneg hy2 hbf u ξ)
                  fun u _ ↦ hcol_sum_le ξ hξ u
        _ = Real.exp (-deltaA y ^ 2) ^ (largeSide y Y).card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hsmall_le_Ub : smallRecipSum b y ≤ U_b := by
      have hbase := smallRecipSum_le b y
      have hsub_Icc : b.primeFactors ⊆ Finset.Icc 1 b := fun r hr ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).pos,
          Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hr)⟩
      have hsum_b : ∑ r ∈ b.primeFactors, (1 : ℝ) / r ≤ (b : ℝ) := by
        calc
          ∑ r ∈ b.primeFactors, (1 : ℝ) / r
              ≤ ∑ _r ∈ b.primeFactors, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
                  exact div_le_one_of_le₀ hr1 (by positivity)
          _ = (b.primeFactors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (b : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub_Icc).trans_eq (Nat.card_Icc 1 b)
      dsimp only [U_b]
      linarith
    have hsmall_pos : 0 < smallRecipSum b y :=
      lt_of_lt_of_le (by norm_num) (half_le_smallRecipSum b y)
    have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hcardU_cb : 64 * c_b * (y : ℝ) ^ 8 ≤ ((largeSide y Y).card : ℝ) := by
      have hne : (b : ℝ) ≠ 0 := hb_r_pos.ne'
      have hneU : U_b ≠ 0 := hUb_pos.ne'
      calc
        64 * c_b * (y : ℝ) ^ 8
            = ((1 : ℝ) / b) * (y : ℝ) ^ 8 / U_b := by
                dsimp only [c_b]
                field_simp
        _ ≤ ((a : ℝ) / b) * (y : ℝ) ^ 8 / smallRecipSum b y := by
            gcongr
        _ ≤ ((largeSide y Y).card : ℝ) := hcardU
    have hneg : -deltaA y ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
    calc
      ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ
          ≤ Real.exp (-deltaA y ^ 2) ^ (largeSide y Y).card := h1
      _ = Real.exp (((largeSide y Y).card : ℝ) * (-deltaA y ^ 2)) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-c_b * (y : ℝ) ^ 4) := by
          rw [Real.exp_le_exp]
          calc
            ((largeSide y Y).card : ℝ) * (-deltaA y ^ 2)
                ≤ (64 * c_b * (y : ℝ) ^ 8) * (-deltaA y ^ 2) :=
                    mul_le_mul_of_nonpos_right hcardU_cb hneg
            _ = -c_b * (y : ℝ) ^ 4 := by
                rw [deltaA_def]
                field_simp
                norm_num
  have hrow_card : (Fintype.card (RowLabels b y) : ℝ) ≤ 2 * (b : ℝ) * (16 : ℝ) ^ (y ^ 2) := by
    rw [card_rowLabels]
    exact_mod_cast prod_smallSide_le hb hy2
  have hsum_le_all :
      (∑ ξ : RowLabels b y with ¬ IsCoherentRow b y ξ,
        ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ) ≤
        2 * (b : ℝ) * (16 : ℝ) ^ (y ^ 2) * Real.exp (-c_b * (y : ℝ) ^ 4) := by
    calc
      (∑ ξ : RowLabels b y with ¬ IsCoherentRow b y ξ,
        ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ)
          ≤ ∑ ξ : RowLabels b y with ¬ IsCoherentRow b y ξ,
              Real.exp (-c_b * (y : ℝ) ^ 4) :=
              Finset.sum_le_sum fun ξ hξ ↦ hprod_ξ ξ (Finset.mem_filter.mp hξ).2
      _ = ((Finset.univ.filter (fun ξ : RowLabels b y ↦ ¬ IsCoherentRow b y ξ)).card : ℝ) *
            Real.exp (-c_b * (y : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (RowLabels b y) : ℝ) * Real.exp (-c_b * (y : ℝ) ^ 4) := by
          gcongr
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ (2 * (b : ℝ) * (16 : ℝ) ^ (y ^ 2)) * Real.exp (-c_b * (y : ℝ) ^ 4) := by
          gcongr
      _ = 2 * (b : ℝ) * (16 : ℝ) ^ (y ^ 2) * Real.exp (-c_b * (y : ℝ) ^ 4) := by ring
  have h16_eq : (16 : ℝ) ^ (y ^ 2) = Real.exp ((y : ℝ) ^ 2 * Real.log 16) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast
    ring_nf
  have hK1_le : (Real.log 16 + 1) / c_b ≤ (y : ℝ) := Nat.ceil_le.mp hy_K1
  have hy_sq_ge : (Real.log 16 + 1) / c_b ≤ (y : ℝ) ^ 2 := by
    have hy1_r : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
    have hysq : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
    exact le_trans hK1_le hysq
  have hcb_ysq : Real.log 16 + 1 ≤ c_b * (y : ℝ) ^ 2 := by
    rw [div_le_iff₀ hcb_pos] at hy_sq_ge
    linarith
  have hexp_arg : (y : ℝ) ^ 2 * Real.log 16 + (-c_b * (y : ℝ) ^ 4) ≤ -(y : ℝ) ^ 2 := by
    have hfac : (y : ℝ) ^ 2 * Real.log 16 + (-c_b * (y : ℝ) ^ 4) =
        (y : ℝ) ^ 2 * (Real.log 16 - c_b * (y : ℝ) ^ 2) := by ring
    rw [hfac]
    have hdiff : Real.log 16 - c_b * (y : ℝ) ^ 2 ≤ -1 := by linarith
    calc
      (y : ℝ) ^ 2 * (Real.log 16 - c_b * (y : ℝ) ^ 2)
          ≤ (y : ℝ) ^ 2 * (-1) := mul_le_mul_of_nonneg_left hdiff (sq_nonneg _)
      _ = -(y : ℝ) ^ 2 := by ring
  have h8b_le : 8 * (b : ℝ) ≤ (y : ℝ) ^ 2 := by
    have hK2_le : 8 * (b : ℝ) ≤ (y : ℝ) := Nat.ceil_le.mp hy_K2
    have hy1_r : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
    have hysq : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
    exact le_trans hK2_le hysq
  have hexp_neg_ysq : Real.exp (-(y : ℝ) ^ 2) ≤ 1 / (8 * (b : ℝ)) := by
    have h1 : 8 * (b : ℝ) ≤ Real.exp ((y : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((y : ℝ) ^ 2)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  calc
    (∑ ξ : RowLabels b y with ¬ IsCoherentRow b y ξ,
      ∏ u : largeSide y Y, colWeightSum hy2 hbf u ξ)
        ≤ 2 * (b : ℝ) * (16 : ℝ) ^ (y ^ 2) * Real.exp (-c_b * (y : ℝ) ^ 4) := hsum_le_all
    _ = 2 * (b : ℝ) * Real.exp ((y : ℝ) ^ 2 * Real.log 16 + (-c_b * (y : ℝ) ^ 4)) := by
        rw [h16_eq, mul_assoc, ← Real.exp_add]
    _ ≤ 2 * (b : ℝ) * Real.exp (-(y : ℝ) ^ 2) := by
        gcongr
    _ ≤ 2 * (b : ℝ) * (1 / (8 * (b : ℝ))) := by
        gcongr
    _ = 1 / 4 := by
        field_simp
        ring

/-- Case II minor-arc bound: for all sufficiently large `y`, the sum of `‖fourierCoeff b y Y h‖`
over frequencies with coherent row labels and at least one mismatched column label is at most
`1 / 4`. -/
theorem sum_caseII_le_quarter :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ {b Y : ℕ}, 2 ≤ y → (∀ r ∈ b.primeFactors, r < y) →
      Y ≤ y ^ 9 →
      ∑ h ∈ (freqRange (graphMod b y Y)).filter
          (fun h ↦ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
            ∃ u : largeSide y Y,
              (Int.cast h : ZMod u.1) ≠
                (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) :
                  ZMod u.1)),
        ‖fourierCoeff b y Y h‖ ≤ 1 / 4 := by
  obtain ⟨y₁, hy₁, hsep⟩ := colWeight_le_eps_of_forall_nint_testPrimes_le
  obtain ⟨y₂, hy₂_ge, hprod_small⟩ := exists_two_mul_pow_seven_lt_prod_smallSide
  obtain ⟨y₃, hy₃_ge, heps18⟩ := exists_pow_mul_eps_le (1 : ℝ) zero_lt_one 18
  obtain ⟨y₄, hy₄_ge, heps25⟩ := exists_pow_mul_eps_le (1 / 36 : ℝ) (by norm_num) 25
  refine ⟨max (max y₁ y₂) (max (max y₃ y₄) 29),
    le_trans hy₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun y hy {b Y} hy2 hb hYu ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy_y2 : y₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_y3 : y₃ ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hy)
  have hy_y4 : y₄ ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hy)
  have hy29 : 29 ≤ y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy)
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
  have hy1_gt : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos hy1_gt
  have hlog_le : Real.log (y : ℝ) ≤ y :=
    (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have heps_nn : 0 ≤ eps y := (eps_pos y).le
  have hinv3_le_delta : (1 : ℝ) / (y : ℝ) ^ 3 ≤ delta y / 2 := by
    rw [delta_def, show (1 / (400 * Real.log (y : ℝ))) / 2 = 1 / (800 * Real.log (y : ℝ)) by ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h800 : (800 : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hy29_r : (29 : ℝ) ≤ y := by exact_mod_cast hy29
      nlinarith
    calc
      800 * Real.log (y : ℝ) ≤ 800 * (y : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ ≤ (y : ℝ) ^ 2 * (y : ℝ) := mul_le_mul_of_nonneg_right h800 hy_pos.le
      _ = (y : ℝ) ^ 3 := by ring
  have hterm_ξ : ∀ ξ : RowLabels b y, IsCoherentRow b y ξ →
      (∏ u : largeSide y Y, colWeightSum hy2 hb u ξ) -
        ∏ u : largeSide y Y, colWeight hy2 hb u ξ (coherentInt ξ : ZMod u.1) ≤
        (y : ℝ) ^ 18 * eps y * Real.exp ((y : ℝ) ^ 18 * eps y) := by
    intro ξ hξ
    obtain ⟨hM_abs, hM_row⟩ := coherentInt_spec hξ
    set M := coherentInt ξ
    let f : largeSide y Y → ℝ := fun u ↦ colWeight hy2 hb u ξ (M : ZMod u.1)
    let R : largeSide y Y → ℝ := fun u ↦
      ∑ c ∈ Finset.univ.erase (M : ZMod u.1), colWeight hy2 hb u ξ c
    have hf_bounds : ∀ u : largeSide y Y, 0 ≤ f u ∧ f u ≤ 1 := fun u ↦
      ⟨colWeight_nonneg hy2 hb u ξ (M : ZMod u.1), colWeight_le_one hy2 hb u ξ (M : ZMod u.1)⟩
    have hR_bounds : ∀ u : largeSide y Y, 0 ≤ R u ∧ R u ≤ (Y : ℝ) * eps y := by
      intro u
      refine ⟨Finset.sum_nonneg fun c _ ↦ colWeight_nonneg hy2 hb u ξ c, ?_⟩
      have hcard_erase : ((Finset.univ.erase (M : ZMod u.1)).card : ℝ) ≤ (Y : ℝ) := by
        have h1 : (Finset.univ.erase (M : ZMod u.1)).card ≤ Fintype.card (ZMod u.1) :=
          Finset.card_erase_le.trans_eq Finset.card_univ
        have h2 : Fintype.card (ZMod u.1) = u.1 := ZMod.card u.1
        have h3 : u.1 ≤ Y := (mem_largeSide_iff.mp u.2).2.1
        exact_mod_cast le_trans h1 (h2 ▸ h3)
      have hle_eps : ∀ c ∈ Finset.univ.erase (M : ZMod u.1), colWeight hy2 hb u ξ c ≤ eps y := by
        intro c hc
        have hne : c ≠ (M : ZMod u.1) := (Finset.mem_erase.mp hc).1
        refine hsep y hy_y1 hy2 hb hYu u ξ c (M : ZMod u.1) hne fun w hw ↦ ?_
        have hw_mem : w ∈ smallSide b y := mem_smallSide_iff.mpr (Or.inr (Or.inr hw))
        have hJw : (M : ZMod w) = ξ ⟨w, hw_mem⟩ := (hM_row ⟨w, hw_mem⟩).symm
        rw [← nint_div_eq_nint_edgePhase hy2 hb ⟨w, hw_mem⟩ u (ξ ⟨w, hw_mem⟩) (M : ZMod u.1)
          hJw rfl]
        have hw_gt : (y : ℝ) ^ 2 < (w : ℝ) := by
          exact_mod_cast (mem_testPrimes_iff.mp hw).1
        have hu_gt : (y : ℝ) ^ 8 < (u.1 : ℝ) := by
          exact_mod_cast (mem_largeSide_iff.mp u.2).1
        have hM_r : |(M : ℝ)| ≤ (y : ℝ) ^ 7 := by exact_mod_cast hM_abs
        have hw_pos : (0 : ℝ) < w := by linarith [pow_pos hy_pos 2]
        have hu_pos : (0 : ℝ) < u.1 := by linarith [pow_pos hy_pos 8]
        have hwu_pos : (0 : ℝ) < (w : ℝ) * u.1 := mul_pos hw_pos hu_pos
        calc
          nint ((M : ℝ) / ((w : ℝ) * u.1))
              ≤ |(M : ℝ) / ((w : ℝ) * u.1) - ((0 : ℤ) : ℝ)| := nint_le_abs_sub_int _ 0
          _ = |(M : ℝ)| / ((w : ℝ) * u.1) := by
              rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hwu_pos]
          _ ≤ (y : ℝ) ^ 7 / ((y : ℝ) ^ 2 * (y : ℝ) ^ 8) := by
              gcongr
          _ = (1 : ℝ) / (y : ℝ) ^ 3 := by
              field_simp
          _ ≤ delta y / 2 := hinv3_le_delta
      calc
        R u ≤ ∑ _c ∈ Finset.univ.erase (M : ZMod u.1), eps y := Finset.sum_le_sum hle_eps
        _ = ((Finset.univ.erase (M : ZMod u.1)).card : ℝ) * eps y := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Y : ℝ) * eps y := mul_le_mul_of_nonneg_right hcard_erase heps_nn
    have hsum_eq : ∀ u : largeSide y Y, colWeightSum hy2 hb u ξ = R u + f u := by
      intro u
      rw [colWeightSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (M : ZMod u.1))]
      ring
    simp_rw [hsum_eq]
    have hempty : (∅ : Finset (largeSide y Y)) ∈ (Finset.univ : Finset (largeSide y Y)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hdiff_prod :
        (∏ u : largeSide y Y, (R u + f u)) - ∏ u : largeSide y Y, f u =
          ∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅,
            (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u := by
      rw [Finset.prod_add R f Finset.univ, ← Finset.add_sum_erase _ _ hempty]
      have h0 : (∏ u ∈ (∅ : Finset (largeSide y Y)), R u) *
          ∏ u ∈ (Finset.univ : Finset (largeSide y Y)) \ ∅, f u = ∏ u : largeSide y Y, f u := by
        simp
      rw [h0, add_sub_cancel_left]
    set z : ℝ := (Y : ℝ) * eps y
    have hz_nn : 0 ≤ z := mul_nonneg (Nat.cast_nonneg Y) heps_nn
    have hsub_sum :
        (∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅,
          (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u) ≤
          (1 + z) ^ (largeSide y Y).card - 1 := by
      have hterm_D : ∀ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅,
          (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u ≤ z ^ D.card := by
        intro D _
        have hR_prod : ∏ u ∈ D, R u ≤ z ^ D.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun u _ ↦ (hR_bounds u).1) fun u _ ↦ (hR_bounds u).2
        have hf_prod : ∏ u ∈ Finset.univ \ D, f u ≤ 1 :=
          Finset.prod_le_one₀ (fun u _ ↦ (hf_bounds u).1) fun u _ ↦ (hf_bounds u).2
        calc
          (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u
              ≤ z ^ D.card * 1 :=
                  mul_le_mul hR_prod hf_prod (Finset.prod_nonneg fun u _ ↦ (hf_bounds u).1)
                    (pow_nonneg hz_nn _)
          _ = z ^ D.card := mul_one _
      calc
        (∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅,
          (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u)
            ≤ ∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅, z ^ D.card :=
                Finset.sum_le_sum hterm_D
        _ = (∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset, z ^ D.card) - z ^ 0 := by
            have h := Finset.add_sum_erase (Finset.univ : Finset (largeSide y Y)).powerset
              (fun D : Finset (largeSide y Y) ↦ z ^ D.card) hempty
            simp only [Finset.card_empty] at h
            linarith
        _ = (1 + z) ^ (largeSide y Y).card - 1 := by
            have hprod :=
              @Finset.prod_add_one (largeSide y Y) ℝ _ (fun _ ↦ z) Finset.univ
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hprod
            rw [← hprod, add_comm z 1]
            simp
    have hpow_le : (1 + z) ^ (largeSide y Y).card - 1 ≤
        ((largeSide y Y).card : ℝ) * z * Real.exp (((largeSide y Y).card : ℝ) * z) :=
      one_add_pow_sub_one_le hz_nn (largeSide y Y).card
    have hU_le_Y : ((largeSide y Y).card : ℝ) ≤ (Y : ℝ) := by
      have hsub : largeSide y Y ⊆ Finset.Icc 1 Y := fun u hu ↦
        Finset.mem_Icc.mpr ⟨(prime_of_mem_largeSide hu).pos, (mem_largeSide_iff.mp hu).2.1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 Y)
    have hY_le_y9 : (Y : ℝ) ≤ (y : ℝ) ^ 9 := by exact_mod_cast hYu
    have hUz_le : ((largeSide y Y).card : ℝ) * z ≤ (y : ℝ) ^ 18 * eps y := by
      calc
        ((largeSide y Y).card : ℝ) * ((Y : ℝ) * eps y)
            ≤ (y : ℝ) ^ 9 * ((y : ℝ) ^ 9 * eps y) := by
                have hcard_y9 : ((largeSide y Y).card : ℝ) ≤ (y : ℝ) ^ 9 :=
                  le_trans hU_le_Y hY_le_y9
                exact mul_le_mul hcard_y9
                  (mul_le_mul_of_nonneg_right hY_le_y9 heps_nn)
                  (mul_nonneg (Nat.cast_nonneg Y) heps_nn) (by positivity)
        _ = (y : ℝ) ^ 18 * eps y := by ring
    have hexp_mono : Real.exp (((largeSide y Y).card : ℝ) * z) ≤
        Real.exp ((y : ℝ) ^ 18 * eps y) :=
      Real.exp_le_exp.mpr hUz_le
    have hUz_nn : 0 ≤ (y : ℝ) ^ 18 * eps y := mul_nonneg (by positivity) heps_nn
    calc
      (∏ u : largeSide y Y, (R u + f u)) - ∏ u : largeSide y Y, f u
          = ∑ D ∈ (Finset.univ : Finset (largeSide y Y)).powerset.erase ∅,
              (∏ u ∈ D, R u) * ∏ u ∈ Finset.univ \ D, f u := hdiff_prod
      _ ≤ (1 + z) ^ (largeSide y Y).card - 1 := hsub_sum
      _ ≤ ((largeSide y Y).card : ℝ) * z * Real.exp (((largeSide y Y).card : ℝ) * z) := hpow_le
      _ ≤ (y : ℝ) ^ 18 * eps y * Real.exp ((y : ℝ) ^ 18 * eps y) :=
          mul_le_mul hUz_le hexp_mono (Real.exp_pos _).le hUz_nn
  have hcoh_card :
      ((Finset.univ.filter (fun ξ : RowLabels b y ↦ IsCoherentRow b y ξ)).card : ℝ) ≤
        3 * (y : ℝ) ^ 7 := by
    set S_coh := Finset.univ.filter (fun ξ : RowLabels b y ↦ IsCoherentRow b y ξ)
    have himg : S_coh.image coherentInt ⊆ Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7) := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨ξ, hξ, rfl⟩
      exact Finset.mem_Icc.mpr (abs_le.mp (coherentInt_spec (Finset.mem_filter.mp hξ).2).1)
    have hinj : Set.InjOn coherentInt (S_coh : Set (RowLabels b y)) := by
      intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      have h1 := coherentInt_spec (Finset.mem_filter.mp hξ₁).2
      have h2 := coherentInt_spec (Finset.mem_filter.mp hξ₂).2
      ext v
      rw [h1.2 v, h2.2 v, heq]
    have hcard_le : S_coh.card ≤ (Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have hIcc_r : ((Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7)).card : ℝ) ≤ 3 * (y : ℝ) ^ 7 := by
      rw [Int.card_Icc]
      have hy7_nn : (0 : ℤ) ≤ (y : ℤ) ^ 7 := by positivity
      have hnn : 0 ≤ (y : ℤ) ^ 7 + 1 - -(y : ℤ) ^ 7 := by omega
      have htoNat : (((y : ℤ) ^ 7 + 1 - -(y : ℤ) ^ 7).toNat : ℤ) =
          (y : ℤ) ^ 7 + 1 - -(y : ℤ) ^ 7 := Int.toNat_of_nonneg hnn
      have hcast : ((((y : ℤ) ^ 7 + 1 - -(y : ℤ) ^ 7).toNat : ℕ) : ℝ) =
          (((y : ℤ) ^ 7 + 1 - -(y : ℤ) ^ 7 : ℤ) : ℝ) := by exact_mod_cast htoNat
      rw [hcast]
      push_cast
      have hy7 : (1 : ℝ) ≤ (y : ℝ) ^ 7 := by
        have hy1_r : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
        exact one_le_pow₀ hy1_r
      linarith
    have hS_r : (S_coh.card : ℝ) ≤ ((Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7)).card : ℝ) := by
      exact_mod_cast hcard_le
    exact le_trans hS_r hIcc_r
  have hexp1 : Real.exp ((y : ℝ) ^ 18 * eps y) ≤ 3 := by
    have h1 : Real.exp ((y : ℝ) ^ 18 * eps y) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (heps18 y hy_y3)
    exact h1.trans (by linarith [Real.exp_one_lt_d9])
  have h25 : (y : ℝ) ^ 25 * eps y ≤ 1 / 36 := heps25 y hy_y4
  have h18_nn : 0 ≤ (y : ℝ) ^ 18 * eps y := mul_nonneg (by positivity) heps_nn
  calc
    ∑ h ∈ (freqRange (graphMod b y Y)).filter
        (fun h ↦ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
          ∃ u : largeSide y Y,
            (Int.cast h : ZMod u.1) ≠
              (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) :
                ZMod u.1)),
      ‖fourierCoeff b y Y h‖
        ≤ ∑ ξ : RowLabels b y with IsCoherentRow b y ξ,
            ((∏ u : largeSide y Y, colWeightSum hy2 hb u ξ) -
              ∏ u : largeSide y Y, colWeight hy2 hb u ξ (coherentInt ξ : ZMod u.1)) :=
            sum_caseII_le hy2 hb
    _ ≤ ∑ _ξ : RowLabels b y with IsCoherentRow b y _ξ,
          ((y : ℝ) ^ 18 * eps y * Real.exp ((y : ℝ) ^ 18 * eps y)) :=
          Finset.sum_le_sum fun ξ hξ ↦ hterm_ξ ξ (Finset.mem_filter.mp hξ).2
    _ = ((Finset.univ.filter (fun ξ : RowLabels b y ↦ IsCoherentRow b y ξ)).card : ℝ) *
          ((y : ℝ) ^ 18 * eps y * Real.exp ((y : ℝ) ^ 18 * eps y)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (y : ℝ) ^ 7) * ((y : ℝ) ^ 18 * eps y * 3) :=
          mul_le_mul hcoh_card (mul_le_mul_of_nonneg_left hexp1 h18_nn)
            (mul_nonneg h18_nn (Real.exp_pos _).le) (by positivity)
    _ = 9 * ((y : ℝ) ^ 25 * eps y) := by ring
    _ ≤ 9 * (1 / 36 : ℝ) := by gcongr
    _ = 1 / 4 := by ring

/-- Total minor-arc bound (Proposition `\ref{prop:minor}`): for all sufficiently large `y` (in
terms of `b`), `∑_{|h| > y ^ 7} ‖fourierCoeff b y Y h‖ ≤ 1 / 2`. -/
theorem sum_minor_arcs_le_half {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ Y : ℕ, Y ≤ y ^ 9 →
      ((a : ℝ) / b) * (y : ℝ) ^ 8 / smallRecipSum b y ≤ ((largeSide y Y).card : ℝ) →
      2 ≤ y → (∀ r ∈ b.primeFactors, r < y) →
      ∑ h ∈ (freqRange (graphMod b y Y)).filter (fun h ↦ (y : ℤ) ^ 7 < |h|),
        ‖fourierCoeff b y Y h‖ ≤ 1 / 2 := by
  obtain ⟨y₁, hy₁, hprod_small⟩ := exists_two_mul_pow_seven_lt_prod_smallSide
  obtain ⟨y₂, hy₂_ge, hcaseII⟩ := sum_caseII_le_quarter
  obtain ⟨y₃, hy₃_ge, hcaseIII⟩ := sum_caseIII_le_quarter ha hb
  refine ⟨max y₁ (max y₂ y₃), le_trans hy₁ (le_max_left _ _),
    fun y hy Y hYu hcardU hy2 hbf ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy_y2 : y₂ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy_y3 : y₃ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hprod : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v := hprod_small y hy_y1 b
  have hsplit := sum_freqRange_split_cases (Y := Y) hy2 hbf hprod (fun h ↦ ‖fourierCoeff b y Y h‖)
  have hmaj_min :
      ∑ h ∈ freqRange (graphMod b y Y), ‖fourierCoeff b y Y h‖ =
        (∑ h ∈ (freqRange (graphMod b y Y)).filter (fun h ↦ |h| ≤ (y : ℤ) ^ 7),
          ‖fourierCoeff b y Y h‖) +
          (∑ h ∈ (freqRange (graphMod b y Y)).filter (fun h ↦ (y : ℤ) ^ 7 < |h|),
            ‖fourierCoeff b y Y h‖) := by
    have h := Finset.sum_filter_add_sum_filter_not (freqRange (graphMod b y Y))
      (fun h : ℤ ↦ |h| ≤ (y : ℤ) ^ 7) (fun h ↦ ‖fourierCoeff b y Y h‖)
    simpa only [not_le] using h.symm
  have hmin_eq :
      (∑ h ∈ (freqRange (graphMod b y Y)).filter (fun h ↦ (y : ℤ) ^ 7 < |h|),
        ‖fourierCoeff b y Y h‖) =
        (∑ h ∈ (freqRange (graphMod b y Y)).filter
            (fun h ↦ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
              ∃ u : largeSide y Y,
                (Int.cast h : ZMod u.1) ≠
                  (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) :
                    ZMod u.1)),
          ‖fourierCoeff b y Y h‖) +
          (∑ h ∈ (freqRange (graphMod b y Y)).filter
              (fun h ↦ ¬ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))),
            ‖fourierCoeff b y Y h‖) := by
    linarith
  rw [hmin_eq]
  have hII := hcaseII y hy_y2 hy2 hbf hYu
  have hIII := hcaseIII y hy_y3 Y hYu hcardU hy2 hbf
  linarith

end Papers.arxiv_2609_32140
