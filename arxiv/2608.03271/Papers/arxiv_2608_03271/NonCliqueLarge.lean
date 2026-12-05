module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.AlgebraicReduction
public import Papers.arxiv_2608_03271.Defs
public import Papers.arxiv_2608_03271.NonCliqueCut
public import Papers.arxiv_2608_03271.NonCliqueThree
public import Papers.arxiv_2608_03271.Preliminaries

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic

/-!
# Case 2.2 (`χ ≥ 4`, `ω(G) < χ`) for `arXiv:2608.03271`

This module formalizes Cases 2.2.1 (`s ≥ L_χ`) and 2.2.2 (`s < L_χ`) of Section 3 in
`proofte.tex` (`arXiv:2608.03271`), proving the strict bound
`λ(G)^2 < U_χ(s)` for every finite simple graph `G` with `4 ≤ χ(G)` and `ω(G) < χ(G)`.

## Main declarations

- `Papers.arxiv_2608_03271.nonClique_large_ge_threshL`: strict bound `λ(G)^2 < U_χ(s)` in
  Case 2.2.1 (`L_χ ≤ s`), combining Claim 2 with divisibility ruling out equality `s = L_χ`.
- `Papers.arxiv_2608_03271.nonClique_large_lt_threshL`: strict bound `λ(G)^2 < U_χ(s)` in
  Case 2.2.2 (`s < L_χ`), handling `χ ∈ {4, 5, 6}`, `χ = 7`, and `χ ≥ 8` via `quadraticP`.
- `Papers.arxiv_2608_03271.nonClique_four_le_bound`: unified strict bound `λ(G)^2 < U_χ(s)`
  whenever `4 ≤ χ(G)` and `ω(G) < χ(G)`.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`), Section 3,
Case 2.2.1 (lines 457--475) and Case 2.2.2 (lines 478--528).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03271

section ThresholdIdentities

private lemma cutDeficiencyB_even {h : ℕ} (hh : 1 ≤ h) :
    cutDeficiencyB (2 * h) = h ^ 2 - 1 := by
  rw [cutDeficiencyB_def]
  have hnum : (2 * h - 1) ^ 2 = 4 * (h ^ 2 - h) + 1 := by
    zify [show 1 ≤ 2 * h by omega, show h ≤ h ^ 2 by nlinarith]; ring
  rw [hnum, Nat.mul_add_div (by positivity : 0 < 4)]
  have hdiv : 1 / 4 = 0 := by decide
  have hhalf : 2 * h / 2 = h := by omega
  have hle : h ≤ h ^ 2 := by nlinarith
  omega

private lemma cutDeficiencyB_odd (h : ℕ) :
    cutDeficiencyB (2 * h + 1) = h ^ 2 + h - 1 := by
  rw [cutDeficiencyB_def]
  have hnum : (2 * h + 1 - 1) ^ 2 = 4 * h ^ 2 := by
    rw [show 2 * h + 1 - 1 = 2 * h by omega]; ring
  rw [hnum, Nat.mul_div_right _ (by positivity : 0 < 4)]
  omega

private lemma choose_two_even (h : ℕ) :
    (2 * h).choose 2 = 2 * h ^ 2 - h := by
  have hnat : 2 * (2 * h).choose 2 = (2 * h) * (2 * h - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * h)).two_dvd]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · zify [show 1 ≤ 2 * h by omega, show h ≤ 2 * h ^ 2 by nlinarith] at hnat ⊢
    linarith

private lemma choose_two_odd (h : ℕ) :
    (2 * h + 1).choose 2 = 2 * h ^ 2 + h := by
  have hnat : 2 * (2 * h + 1).choose 2 = (2 * h + 1) * (2 * h) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * h + 1)).two_dvd]
    simp
  zify at hnat ⊢
  linarith

private lemma nonCliqueGapD_even {h : ℕ} (hh : 1 ≤ h) :
    nonCliqueGapD (2 * h) = h ^ 2 - h + 1 := by
  rw [nonCliqueGapD_def, choose_two_even, cutDeficiencyB_even hh]
  have hle1 : 1 ≤ h ^ 2 := by nlinarith
  have hle2 : h ≤ h ^ 2 := by nlinarith
  omega

private lemma nonCliqueGapD_odd {h : ℕ} (hh : 1 ≤ h) :
    nonCliqueGapD (2 * h + 1) = h ^ 2 + 1 := by
  rw [nonCliqueGapD_def, choose_two_odd, cutDeficiencyB_odd]
  have hle : 1 ≤ h ^ 2 + h := by nlinarith
  omega

private lemma cutDeficiencyB_pos {χ : ℕ} (hχ : 4 ≤ χ) : 0 < cutDeficiencyB χ := by
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 2 ≤ h := by omega
    rw [cutDeficiencyB_even (by omega)]
    have hsq : 4 ≤ h ^ 2 := by nlinarith
    omega
  · have hh : 2 ≤ h := by omega
    rw [cutDeficiencyB_odd]
    have hsq : 4 ≤ h ^ 2 := by nlinarith
    omega

private lemma nonCliqueGapD_ge_three {χ : ℕ} (hχ : 4 ≤ χ) : 3 ≤ nonCliqueGapD χ := by
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 2 ≤ h := by omega
    rw [nonCliqueGapD_even (by omega)]
    have hle : h ≤ h ^ 2 := by nlinarith
    zify [hle]
    nlinarith
  · have hh : 2 ≤ h := by omega
    rw [nonCliqueGapD_odd (by omega)]
    nlinarith

private lemma cutDeficiencyB_add_nonCliqueGapD {χ : ℕ} (hχ : 4 ≤ χ) :
    cutDeficiencyB χ + nonCliqueGapD χ = χ.choose 2 := by
  rw [nonCliqueGapD_def]
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 2 ≤ h := by omega
    rw [choose_two_even, cutDeficiencyB_even (by omega)]
    have hle1 : 1 ≤ h ^ 2 := by nlinarith
    have hle2 : h ≤ h ^ 2 := by nlinarith
    omega
  · have hh : 2 ≤ h := by omega
    rw [choose_two_odd, cutDeficiencyB_odd]
    have hle : 1 ≤ h ^ 2 := by nlinarith
    omega

private lemma nonCliqueThreshL_even {h : ℕ} (hh : 2 ≤ h) :
    nonCliqueThreshL (2 * h) =
      (h : ℝ) * ((h : ℝ) ^ 2 - (h : ℝ) + 1) / ((h : ℝ) + 1) := by
  rw [nonCliqueThreshL_apply, nonCliqueGapD_even (by omega), cutDeficiencyB_even (by omega)]
  have hle1 : 1 ≤ h ^ 2 := by nlinarith
  have hle2 : h ≤ h ^ 2 := by nlinarith
  push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
  have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hm1 : (h : ℝ) - 1 ≠ 0 := by linarith
  have hp1 : (h : ℝ) + 1 ≠ 0 := by linarith
  have hden : (h : ℝ) ^ 2 - 1 = ((h : ℝ) - 1) * ((h : ℝ) + 1) := by ring
  rw [hden]
  field_simp
  ring

private lemma nonCliqueThreshL_odd {h : ℕ} (hh : 2 ≤ h) :
    nonCliqueThreshL (2 * h + 1) =
      (h : ℝ) ^ 2 * ((h : ℝ) ^ 2 + 1) / ((h : ℝ) ^ 2 + (h : ℝ) - 1) := by
  rw [nonCliqueThreshL_apply, nonCliqueGapD_odd (by omega), cutDeficiencyB_odd]
  have hle : 1 ≤ h ^ 2 + h := by nlinarith
  push_cast [Nat.cast_sub hle]
  ring

private lemma cast_choose_two_real {χ : ℕ} (hχ : 1 ≤ χ) :
    ((χ.choose 2 : ℕ) : ℝ) = (χ : ℝ) * ((χ : ℝ) - 1) / 2 := by
  have hnat : 2 * χ.choose 2 = χ * (χ - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self χ).two_dvd]
  have hreal : (2 : ℝ) * (χ.choose 2 : ℝ) = (χ : ℝ) * ((χ : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub hχ] at this
    exact this
  linarith

private lemma radicand_sub_sq_eq {χ : ℕ} (hχ : 4 ≤ χ) (s : ℝ) :
    (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s - (s + 2 * (nonCliqueGapD χ : ℝ) - 1) ^ 2 =
      4 * ((cutDeficiencyB χ : ℝ) * s -
        (nonCliqueGapD χ : ℝ) * ((nonCliqueGapD χ : ℝ) - 1)) := by
  have hsum : (cutDeficiencyB χ : ℝ) + (nonCliqueGapD χ : ℝ) =
      (χ : ℝ) * ((χ : ℝ) - 1) / 2 := by
    have := congrArg (Nat.cast (R := ℝ)) (cutDeficiencyB_add_nonCliqueGapD hχ)
    rw [Nat.cast_add, cast_choose_two_real (by omega)] at this
    exact this
  linear_combination -4 * s * hsum

end ThresholdIdentities

section Case221

private lemma add_nonCliqueGapD_le_upperEigenSqBound {χ : ℕ} (hχ : 4 ≤ χ) {s : ℝ}
    (hsL : nonCliqueThreshL χ ≤ s) :
    s + (nonCliqueGapD χ : ℝ) ≤ upperEigenSqBound χ s := by
  rw [nonCliqueThreshL_apply] at hsL
  have hBpos : (0 : ℝ) < (cutDeficiencyB χ : ℝ) := Nat.cast_pos.mpr (cutDeficiencyB_pos hχ)
  have hmul : (nonCliqueGapD χ : ℝ) * ((nonCliqueGapD χ : ℝ) - 1) ≤
      (cutDeficiencyB χ : ℝ) * s := by
    have := (div_le_iff₀ hBpos).mp hsL
    linarith
  have hid := radicand_sub_sq_eq hχ s
  have hsq_le : (s + 2 * (nonCliqueGapD χ : ℝ) - 1) ^ 2 ≤
      (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s := by linarith
  have hsqrt := Real.le_sqrt_of_sq_le hsq_le
  rw [upperEigenSqBound_apply]
  linarith

private lemma eq_nonCliqueThreshL_of_add_nonCliqueGapD_eq {χ : ℕ} (hχ : 4 ≤ χ) {s : ℝ}
    (hs : 0 ≤ s) (heq : s + (nonCliqueGapD χ : ℝ) = upperEigenSqBound χ s) :
    s = nonCliqueThreshL χ := by
  rw [upperEigenSqBound_apply] at heq
  have hd3 : (3 : ℝ) ≤ (nonCliqueGapD χ : ℝ) := by exact_mod_cast nonCliqueGapD_ge_three hχ
  have hrad_nn : 0 ≤ s + 2 * (nonCliqueGapD χ : ℝ) - 1 := by linarith
  have hsqrt_eq : Real.sqrt ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s) =
      s + 2 * (nonCliqueGapD χ : ℝ) - 1 := by linarith
  have hχ_real : (4 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hrad_nonneg : 0 ≤ (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s := by
    have h1 : 0 ≤ (χ : ℝ) * ((χ : ℝ) - 1) := by nlinarith
    have h2 : 0 ≤ 2 * ((χ : ℝ) * ((χ : ℝ) - 1)) * s := mul_nonneg (by linarith) hs
    nlinarith [sq_nonneg (s - 1)]
  have hsq_eq : (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s =
      (s + 2 * (nonCliqueGapD χ : ℝ) - 1) ^ 2 := by
    rw [← hsqrt_eq, Real.sq_sqrt hrad_nonneg]
  have hid := radicand_sub_sq_eq hχ s
  have hBpos : (0 : ℝ) < (cutDeficiencyB χ : ℝ) := Nat.cast_pos.mpr (cutDeficiencyB_pos hχ)
  have hmul : (cutDeficiencyB χ : ℝ) * s =
      (nonCliqueGapD χ : ℝ) * ((nonCliqueGapD χ : ℝ) - 1) := by linarith
  rw [nonCliqueThreshL_apply, eq_div_iff hBpos.ne']
  linarith

private lemma contradiction_of_threshL_eq_nat {χ s : ℕ} (hχ : 4 ≤ χ)
    (hsL : (s : ℝ) = nonCliqueThreshL χ)
    (hcrit : ∃ a : ℕ, 2 ≤ a ∧ (χ - 1) * a + (χ - 3) ≤ 2 * s) : False := by
  obtain ⟨a, ha, has⟩ := hcrit
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 2 ≤ h := by omega
    rw [nonCliqueThreshL_even hh] at hsL
    have hp1 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hmul_r : ((h : ℝ) + 1) * (s : ℝ) = (h : ℝ) * ((h : ℝ) ^ 2 - (h : ℝ) + 1) := by
      rw [hsL, mul_div_cancel₀ _ hp1.ne']
    have hmul_z : ((h : ℤ) + 1) * (s : ℤ) = (h : ℤ) * ((h : ℤ) ^ 2 - (h : ℤ) + 1) := by
      exact_mod_cast hmul_r
    have hrem : (h : ℤ) * ((h : ℤ) ^ 2 - (h : ℤ) + 1) =
        ((h : ℤ) + 1) * ((h : ℤ) ^ 2 - 2 * (h : ℤ) + 3) - 3 := by ring
    have hdvd : ((h : ℤ) + 1) ∣ 3 := by
      refine ⟨((h : ℤ) ^ 2 - 2 * (h : ℤ) + 3) - (s : ℤ), ?_⟩
      linarith
    have hle3 : (h : ℤ) + 1 ≤ 3 := Int.le_of_dvd (by norm_num) hdvd
    have hh2 : h = 2 := by omega
    subst hh2
    have hs2 : (3 : ℤ) * (s : ℤ) = 6 := by norm_num at hmul_z; exact hmul_z
    omega
  · have hh : 2 ≤ h := by omega
    rw [nonCliqueThreshL_odd hh] at hsL
    have hden_pos : (0 : ℝ) < (h : ℝ) ^ 2 + (h : ℝ) - 1 := by
      have hr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith
    have hmul_r : ((h : ℝ) ^ 2 + (h : ℝ) - 1) * (s : ℝ) = (h : ℝ) ^ 2 * ((h : ℝ) ^ 2 + 1) := by
      rw [hsL, mul_div_cancel₀ _ hden_pos.ne']
    have hmul_z : ((h : ℤ) ^ 2 + (h : ℤ) - 1) * (s : ℤ) =
        (h : ℤ) ^ 2 * ((h : ℤ) ^ 2 + 1) := by
      exact_mod_cast hmul_r
    have hrem : (h : ℤ) ^ 2 * ((h : ℤ) ^ 2 + 1) =
        ((h : ℤ) ^ 2 + (h : ℤ) - 1) * ((h : ℤ) ^ 2 - (h : ℤ) + 3) - (4 * (h : ℤ) - 3) := by
      ring
    have hdvd : ((h : ℤ) ^ 2 + (h : ℤ) - 1) ∣ (4 * (h : ℤ) - 3) := by
      refine ⟨((h : ℤ) ^ 2 - (h : ℤ) + 3) - (s : ℤ), ?_⟩
      linarith
    have hpos4 : 0 < 4 * (h : ℤ) - 3 := by omega
    have hle4 : (h : ℤ) ^ 2 + (h : ℤ) - 1 ≤ 4 * (h : ℤ) - 3 := Int.le_of_dvd hpos4 hdvd
    have hfac : ((h : ℤ) - 1) * ((h : ℤ) - 2) ≤ 0 := by linarith
    have hh2 : h = 2 := by nlinarith
    subst hh2
    have hs4 : (5 : ℤ) * (s : ℤ) = 20 := by norm_num at hmul_z; exact hmul_z
    omega

/-- **Case 2.2.1 (`L_χ ≤ s`)**: for any finite simple graph `G` with `4 ≤ χ(G)`, `ω(G) < χ(G)`,
and `nonCliqueThreshL χ ≤ |E(G)| - C(χ, 2)`, we have `λ(G)^2 < U_χ(s)`. -/
theorem nonClique_large_ge_threshL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat)
    (hsL : nonCliqueThreshL G.chromaticNumber.toNat ≤
      ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ)) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound G.chromaticNumber.toNat
        ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ) := by
  classical
  set χ : ℕ := G.chromaticNumber.toNat
  set s : ℕ := G.edgeFinset.card - χ.choose 2
  have hchoose : χ.choose 2 ≤ G.edgeFinset.card := choose_two_le_card_edgeFinset G
  have hm_eq : G.edgeFinset.card = s + χ.choose 2 := by omega
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by
    have := chromaticNumber_toNat_le_card G; omega)
  obtain ⟨x, hx, heig⟩ := G.exists_eigenvector_leastAdjEigenvalue
  let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
  obtain ⟨_, hHle, _, hsq, hpart⟩ := leastAdjEigenvalue_sq_le_bipartite_cut G hx heig
  have hdef : cutDeficiencyB χ ≤
      (G.induce (X : Set V)).edgeFinset.card +
        (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card :=
    cutDeficiencyB_le_edgeFinset_induce_add G hχ hω X
  have hsum_Bd : cutDeficiencyB χ + nonCliqueGapD χ = χ.choose 2 :=
    cutDeficiencyB_add_nonCliqueGapD hχ
  have hH_le_sd : (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card ≤
      s + nonCliqueGapD χ := by
    change G.edgeFinset.card = (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card +
      (G.induce (X : Set V)).edgeFinset.card +
      (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card at hpart
    omega
  have hlam_le_sd : G.leastAdjEigenvalue ^ 2 ≤ (s : ℝ) + (nonCliqueGapD χ : ℝ) := by
    have hcast : ((G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card : ℝ) ≤
        (s : ℝ) + (nonCliqueGapD χ : ℝ) := by
      exact_mod_cast hH_le_sd
    exact hsq.trans hcast
  have hsd_le_U : (s : ℝ) + (nonCliqueGapD χ : ℝ) ≤ upperEigenSqBound χ (s : ℝ) :=
    add_nonCliqueGapD_le_upperEigenSqBound hχ hsL
  refine lt_of_le_of_ne (hlam_le_sd.trans hsd_le_U) fun heq ↦ ?_
  have heq_sd : (s : ℝ) + (nonCliqueGapD χ : ℝ) = upperEigenSqBound χ (s : ℝ) := by linarith
  have hs_eq_L : (s : ℝ) = nonCliqueThreshL χ :=
    eq_nonCliqueThreshL_of_add_nonCliqueGapD_eq hχ (Nat.cast_nonneg s) heq_sd
  obtain ⟨a, ha, has, _⟩ := exists_critical_estimates G hχ hω
  exact contradiction_of_threshL_eq_nat hχ hs_eq_L ⟨a, ha, has⟩

end Case221

section Case222

private lemma nonCliqueThreshL_four : nonCliqueThreshL 4 = 2 := by
  rw [nonCliqueThreshL_even (h := 2) le_rfl]
  norm_num

private lemma nonCliqueThreshL_five : nonCliqueThreshL 5 = 4 := by
  rw [nonCliqueThreshL_odd (h := 2) le_rfl]
  norm_num

private lemma nonCliqueThreshL_six : nonCliqueThreshL 6 = 21 / 4 := by
  rw [nonCliqueThreshL_even (h := 3) (by decide)]
  norm_num

private lemma nonCliqueThreshL_seven : nonCliqueThreshL 7 = 90 / 11 := by
  rw [nonCliqueThreshL_odd (h := 3) (by decide)]
  norm_num

private lemma nonCliqueThreshL_lt_sq_div_four {χ : ℕ} (hχ : 8 ≤ χ) :
    nonCliqueThreshL χ < (χ : ℝ) ^ 2 / 4 := by
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · have hh : 4 ≤ h := by omega
    rw [nonCliqueThreshL_even (by omega)]
    have hr : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hp1 : (0 : ℝ) < (h : ℝ) + 1 := by linarith
    push_cast
    rw [div_lt_div_iff₀ hp1 (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  · have hh : 4 ≤ h := by omega
    rw [nonCliqueThreshL_odd (by omega)]
    have hr : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hden : (0 : ℝ) < (h : ℝ) ^ 2 + (h : ℝ) - 1 := by nlinarith
    push_cast
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith

private lemma quadraticP_eval_left {χ : ℕ} (hχ : 8 ≤ χ) :
    quadraticP χ ((3 * (χ : ℝ) - 5) / 2) < 0 := by
  rw [quadraticP_apply]
  have hχ8 : (8 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  set t : ℝ := (χ : ℝ) - 8
  have ht : 0 ≤ t := sub_nonneg.mpr hχ8
  have hχt : (χ : ℝ) = t + 8 := by ring
  rw [hχt]
  have hid :
      324 * ((3 * (t + 8) - 5) / 2) ^ 2 -
          (81 * (t + 8) ^ 2 - 243 * (t + 8) + 378) * ((3 * (t + 8) - 5) / 2) +
          (18 * (t + 8) ^ 2 - 102 * (t + 8) + 104) =
        -(243 * t ^ 3 + 3204 * t ^ 2 + 12021 * t + 9380) / 2 := by
    ring
  rw [hid]
  have hpos : 0 < 243 * t ^ 3 + 3204 * t ^ 2 + 12021 * t + 9380 := by positivity
  linarith

private lemma quadraticP_eval_right_even {h : ℕ} (hh : 4 ≤ h) :
    quadraticP (2 * h) (nonCliqueThreshL (2 * h)) < 0 := by
  rw [nonCliqueThreshL_even (by omega), quadraticP_apply]
  have hr : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  set k : ℝ := (h : ℝ) - 4
  have hk : 0 ≤ k := sub_nonneg.mpr hr
  have hhk : (h : ℝ) = k + 4 := by ring
  have hp : (k + 4) + 1 ≠ 0 := by linarith
  push_cast
  rw [hhk]
  have hid :
      324 * ((k + 4) * ((k + 4) ^ 2 - (k + 4) + 1) / (k + 4 + 1)) ^ 2 -
          (81 * (2 * (k + 4)) ^ 2 - 243 * (2 * (k + 4)) + 378) *
            ((k + 4) * ((k + 4) ^ 2 - (k + 4) + 1) / (k + 4 + 1)) +
          (18 * (2 * (k + 4)) ^ 2 - 102 * (2 * (k + 4)) + 104) =
        -(2 * (3 * k ^ 2 + 13 * k + 17) *
            (27 * k ^ 3 + 312 * k ^ 2 + 1211 * k + 1576)) / (k + 5) ^ 2 := by
    field_simp
    ring
  rw [hid]
  have hnum : 0 < 2 * (3 * k ^ 2 + 13 * k + 17) *
      (27 * k ^ 3 + 312 * k ^ 2 + 1211 * k + 1576) := by
    have h1 : 0 < 3 * k ^ 2 + 13 * k + 17 := by positivity
    have h2 : 0 < 27 * k ^ 3 + 312 * k ^ 2 + 1211 * k + 1576 := by positivity
    positivity
  have hden : 0 < (k + 5) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

private lemma quadraticP_eval_right_odd {h : ℕ} (hh : 4 ≤ h) :
    quadraticP (2 * h + 1) (nonCliqueThreshL (2 * h + 1)) < 0 := by
  rw [nonCliqueThreshL_odd (by omega), quadraticP_apply]
  have hr : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  set k : ℝ := (h : ℝ) - 4
  have hk : 0 ≤ k := sub_nonneg.mpr hr
  have hhk : (h : ℝ) = k + 4 := by ring
  set d : ℝ := (k + 4) ^ 2 + (k + 4) - 1
  have hd_pos : 0 < d := by dsimp [d]; nlinarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  push_cast
  rw [hhk]
  change 324 * ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) ^ 2 -
      (81 * (2 * (k + 4) + 1) ^ 2 - 243 * (2 * (k + 4) + 1) + 378) *
        ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) +
      (18 * (2 * (k + 4) + 1) ^ 2 - 102 * (2 * (k + 4) + 1) + 104) < 0
  have hid :
      324 * ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) ^ 2 -
          (81 * (2 * (k + 4) + 1) ^ 2 - 243 * (2 * (k + 4) + 1) + 378) *
            ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) +
          (18 * (2 * (k + 4) + 1) ^ 2 - 102 * (2 * (k + 4) + 1) + 104) =
        -(2 * (3 * k ^ 3 + 22 * k ^ 2 + 48 * k + 22) *
            (27 * k ^ 4 + 447 * k ^ 3 + 2786 * k ^ 2 + 7737 * k + 8069)) / d ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd_ne)]
    have hdiv1 : ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) ^ 2 * d ^ 2 =
        ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1)) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hdiv2 : ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) * d ^ 2 =
        ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1)) * d := by
      rw [show d ^ 2 = d * d by ring, ← mul_assoc, div_mul_cancel₀ _ hd_ne]
    calc
      (324 * ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) ^ 2 -
          (81 * (2 * (k + 4) + 1) ^ 2 - 243 * (2 * (k + 4) + 1) + 378) *
            ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1) / d) +
          (18 * (2 * (k + 4) + 1) ^ 2 - 102 * (2 * (k + 4) + 1) + 104)) * d ^ 2 =
        324 * ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1)) ^ 2 -
          (81 * (2 * (k + 4) + 1) ^ 2 - 243 * (2 * (k + 4) + 1) + 378) *
            ((k + 4) ^ 2 * ((k + 4) ^ 2 + 1)) * d +
          (18 * (2 * (k + 4) + 1) ^ 2 - 102 * (2 * (k + 4) + 1) + 104) * d ^ 2 := by
        linear_combination 324 * hdiv1 -
          (81 * (2 * (k + 4) + 1) ^ 2 - 243 * (2 * (k + 4) + 1) + 378) * hdiv2
      _ = -(2 * (3 * k ^ 3 + 22 * k ^ 2 + 48 * k + 22) *
            (27 * k ^ 4 + 447 * k ^ 3 + 2786 * k ^ 2 + 7737 * k + 8069)) := by
        dsimp [d]
        ring
  rw [hid]
  have hnum : 0 < 2 * (3 * k ^ 3 + 22 * k ^ 2 + 48 * k + 22) *
      (27 * k ^ 4 + 447 * k ^ 3 + 2786 * k ^ 2 + 7737 * k + 8069) := by
    have h1 : 0 < 3 * k ^ 3 + 22 * k ^ 2 + 48 * k + 22 := by positivity
    have h2 : 0 < 27 * k ^ 4 + 447 * k ^ 3 + 2786 * k ^ 2 + 7737 * k + 8069 := by positivity
    positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (pow_pos hd_pos 2)

private lemma quadraticP_eval_right {χ : ℕ} (hχ : 8 ≤ χ) :
    quadraticP χ (nonCliqueThreshL χ) < 0 := by
  rcases Nat.even_or_odd' χ with ⟨h, rfl | rfl⟩
  · exact quadraticP_eval_right_even (by omega)
  · exact quadraticP_eval_right_odd (by omega)

private lemma quadraticP_neg_of_mem_Icc {χ : ℕ} {a b s : ℝ}
    (ha : quadraticP χ a < 0) (hb : quadraticP χ b < 0) (has : a ≤ s) (hsb : s ≤ b) :
    quadraticP χ s < 0 := by
  rcases eq_or_lt_of_le has with rfl | hlt_a
  · exact ha
  rcases eq_or_lt_of_le hsb with rfl | hlt_b
  · exact hb
  have hba : 0 < b - a := by linarith
  have hid : (b - a) * quadraticP χ s =
      (b - s) * quadraticP χ a + (s - a) * quadraticP χ b -
        324 * (b - a) * (s - a) * (b - s) := by
    simp only [quadraticP_apply]
    ring
  have h1 : (b - s) * quadraticP χ a < 0 := mul_neg_of_pos_of_neg (by linarith) ha
  have h2 : (s - a) * quadraticP χ b < 0 := mul_neg_of_pos_of_neg (by linarith) hb
  have h3 : 0 < 324 * (b - a) * (s - a) * (b - s) := by
    have : 0 < s - a := by linarith
    have : 0 < b - s := by linarith
    positivity
  have hprod_neg : (b - a) * quadraticP χ s < 0 := by linarith
  nlinarith

private lemma bound_lt_upperEigenSqBound_of_quadraticP_neg {χ : ℕ} {s : ℝ}
    (hP : quadraticP χ s < 0) :
    2 * s + (χ : ℝ) / 3 - 4 / 9 < upperEigenSqBound χ s := by
  rw [upperEigenSqBound_apply]
  have hid : 81 * ((3 * s + 2 * (χ : ℝ) / 3 - 17 / 9) ^ 2 -
      ((s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s)) = 2 * quadraticP χ s := by
    rw [quadraticP_apply]
    ring
  have hsq_lt : (3 * s + 2 * (χ : ℝ) / 3 - 17 / 9) ^ 2 <
      (s - 1) ^ 2 + 2 * (χ : ℝ) * ((χ : ℝ) - 1) * s := by linarith
  have hsqrt_lt := Real.lt_sqrt_of_sq_lt hsq_lt
  linarith

/-- **Case 2.2.2 (`s < L_χ`)**: for any finite simple graph `G` with `4 ≤ χ(G)`, `ω(G) < χ(G)`,
and `|E(G)| - C(χ, 2) < nonCliqueThreshL χ`, we have `λ(G)^2 < U_χ(s)`. -/
theorem nonClique_large_lt_threshL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat)
    (hsL : ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ) <
      nonCliqueThreshL G.chromaticNumber.toNat) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound G.chromaticNumber.toNat
        ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ) := by
  set χ : ℕ := G.chromaticNumber.toNat
  set s : ℕ := G.edgeFinset.card - χ.choose 2
  obtain ⟨a, ha, has', hlam1'⟩ := exists_critical_estimates G hχ hω
  have has : (χ - 1) * a + (χ - 3) ≤ 2 * s := has'
  have hlam1 : (χ : ℝ) - 1 + ((χ : ℝ) - 3) / ((χ : ℝ) + (a : ℝ)) ≤ G.adjSpectralRadius := hlam1'
  have hchoose : χ.choose 2 ≤ G.edgeFinset.card := choose_two_le_card_edgeFinset G
  have h35 : 3 * χ - 5 ≤ 2 * s := by
    have h1 : (χ - 1) * 2 + (χ - 3) ≤ (χ - 1) * a + (χ - 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (χ - 1) ha) (χ - 3)
    omega
  have hχ_cases : χ = 4 ∨ χ = 5 ∨ χ = 6 ∨ χ = 7 ∨ 8 ≤ χ := by omega
  rcases hχ_cases with h4 | h5 | h6 | h7 | h8
  · rw [h4, nonCliqueThreshL_four] at hsL
    have hs4 : 4 ≤ s := by omega
    have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    linarith
  · rw [h5, nonCliqueThreshL_five] at hsL
    have hs5 : 5 ≤ s := by omega
    have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs5
    linarith
  · rw [h6, nonCliqueThreshL_six] at hsL
    have hs7 : 7 ≤ s := by omega
    have hs_real : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs7
    linarith
  · rw [h7, nonCliqueThreshL_seven] at hsL
    have hs_ge8 : 8 ≤ s := by omega
    have hs_lt9 : (s : ℝ) < 9 := by linarith
    have hs_lt9_nat : s < 9 := by exact_mod_cast hs_lt9
    have hs8 : s = 8 := by omega
    have ha2 : a = 2 := by
      have : 6 * a + 4 ≤ 16 := by rw [h7, hs8] at has; omega
      omega
    have hm29 : G.edgeFinset.card = 29 := by
      have hm_eq : G.edgeFinset.card = s + χ.choose 2 := by omega
      have hc7 : (7 : ℕ).choose 2 = 21 := by decide
      rw [h7, hs8, hc7] at hm_eq
      exact hm_eq
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hsec := adjSpectralRadius_sq_add_leastAdjEigenvalue_sq_le hne
    have hlam1_7 : (58 / 9 : ℝ) ≤ G.adjSpectralRadius := by
      rw [h7, ha2] at hlam1
      norm_num at hlam1
      exact hlam1
    have hlam1_sq : (58 / 9 : ℝ) ^ 2 ≤ G.adjSpectralRadius ^ 2 := by nlinarith
    have hsq_lt17 : G.leastAdjEigenvalue ^ 2 < 17 := by
      have hm_real : (G.edgeFinset.card : ℝ) = 29 := by exact_mod_cast hm29
      linarith
    have h17_lt_U : (17 : ℝ) < upperEigenSqBound 7 8 := by
      rw [upperEigenSqBound_apply]
      have hrad : ((8 : ℝ) - 1) ^ 2 + 2 * ((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) - 1) * 8 = 721 := by
        norm_num
      have hsqrt25 : (25 : ℝ) < Real.sqrt 721 := Real.lt_sqrt_of_sq_lt (by norm_num)
      rw [hrad]
      linarith
    rw [h7, hs8]
    push_cast
    exact hsq_lt17.trans h17_lt_U
  · have hL_lt : nonCliqueThreshL χ < (χ : ℝ) ^ 2 / 4 := nonCliqueThreshL_lt_sq_div_four h8
    have hs_lt_sq : (s : ℝ) < (χ : ℝ) ^ 2 / 4 := hsL.trans hL_lt
    have ha_lt_χ : a < χ := by
      by_contra! hle
      have hmul : (χ - 1) * χ + (χ - 3) ≤ 2 * s :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left (χ - 1) hle) (χ - 3)).trans has
      have hχ_real : (8 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast h8
      have hreal : (χ : ℝ) ^ 2 - 3 ≤ 2 * (s : ℝ) := by
        have hnat : χ ^ 2 - 3 ≤ 2 * s := by
          have : (χ - 1) * χ + (χ - 3) = χ ^ 2 - 3 := by
            zify [show 1 ≤ χ by omega, show 3 ≤ χ by omega, show 3 ≤ χ ^ 2 by nlinarith]
            ring
          omega
        have hle3 : 3 ≤ χ ^ 2 := by nlinarith
        exact_mod_cast hnat
      nlinarith
    have ha_sum : (χ : ℝ) + (a : ℝ) ≤ 2 * (χ : ℝ) - 1 := by
      have hnat : χ + a ≤ 2 * χ - 1 := by omega
      have hle1 : 1 ≤ 2 * χ := by omega
      exact_mod_cast hnat
    have hχ_real : (8 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast h8
    have hden1 : (0 : ℝ) < (χ : ℝ) + (a : ℝ) := by positivity
    have hden2 : (0 : ℝ) < 2 * (χ : ℝ) - 1 := by linarith
    have hfrac1 : ((χ : ℝ) - 3) / (2 * (χ : ℝ) - 1) ≤ ((χ : ℝ) - 3) / ((χ : ℝ) + (a : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) hden1 ha_sum
    have hfrac2 : (1 / 3 : ℝ) ≤ ((χ : ℝ) - 3) / (2 * (χ : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by norm_num) hden2]
      linarith
    have hlam1_ge : (χ : ℝ) - 2 / 3 ≤ G.adjSpectralRadius := by linarith
    have hlam1_sq : ((χ : ℝ) - 2 / 3) ^ 2 ≤ G.adjSpectralRadius ^ 2 := by nlinarith
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by
      have hch : 6 ≤ χ.choose 2 := by
        simpa [show Nat.choose 4 2 = 6 by decide] using
          Nat.choose_le_choose 2 (show 4 ≤ χ by omega)
      omega)
    have hsec := adjSpectralRadius_sq_add_leastAdjEigenvalue_sq_le hne
    have hm_real : (G.edgeFinset.card : ℝ) = (χ : ℝ) * ((χ : ℝ) - 1) / 2 + (s : ℝ) := by
      have hnat : G.edgeFinset.card = χ.choose 2 + s := by omega
      rw [hnat, Nat.cast_add, cast_choose_two_real (by omega)]
    have hlam_le : G.leastAdjEigenvalue ^ 2 ≤ 2 * (s : ℝ) + (χ : ℝ) / 3 - 4 / 9 := by
      nlinarith [hm_real, hsec, hlam1_sq]
    have hs_ge_left : (3 * (χ : ℝ) - 5) / 2 ≤ (s : ℝ) := by
      have hnat : 3 * χ ≤ 2 * s + 5 := by omega
      have hreal : 3 * (χ : ℝ) ≤ 2 * (s : ℝ) + 5 := by exact_mod_cast hnat
      linarith
    have hP_neg : quadraticP χ (s : ℝ) < 0 :=
      quadraticP_neg_of_mem_Icc (quadraticP_eval_left h8) (quadraticP_eval_right h8)
        hs_ge_left hsL.le
    exact hlam_le.trans_lt (bound_lt_upperEigenSqBound_of_quadraticP_neg hP_neg)

end Case222

section Assembly

/-- **Case 2.2 (`4 ≤ χ`, `ω < χ`)**: for every finite simple graph `G` with `4 ≤ χ(G)` and
`ω(G) < χ(G)`, `G.leastAdjEigenvalue ^ 2 < upperEigenSqBound χ(G) (|E(G)| - C(χ(G), 2))`. -/
theorem nonClique_four_le_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hχ : 4 ≤ G.chromaticNumber.toNat)
    (hω : G.cliqueNum < G.chromaticNumber.toNat) :
    G.leastAdjEigenvalue ^ 2 <
      upperEigenSqBound G.chromaticNumber.toNat
        ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ) := by
  by_cases hsL : nonCliqueThreshL G.chromaticNumber.toNat ≤
      ((G.edgeFinset.card - G.chromaticNumber.toNat.choose 2 : ℕ) : ℝ)
  · exact nonClique_large_ge_threshL G hχ hω hsL
  · exact nonClique_large_lt_threshL G hχ hω (lt_of_not_ge hsL)

end Assembly

end Papers.arxiv_2608_03271
