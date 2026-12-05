module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.ComponentAux
import Mathlib.Tactic.Zify

/-!
# Path-Joining Tail Estimates, Cost Tables, and Rebuilding Algebra (`arXiv:2610.09648`)

Formalizes the algebraic tail-restoration bounds, initial and rebuilt joining estimates,
9-entry even-diameter cost table, and farthest-extraction parameter inequalities from
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_09648.paramGamma`, `paramBeta`, `eq_gamma_bounds`,
  `core_vertex_tail_bounds`: saving parameters `γ = (2t - 11)_+`, `β = (2t - 9)_+`, and bounds
  for endpoints inside `H`.
* `Papers.arxiv_2610_09648.tail_estimate_source_partX`, `tail_estimate_target_partX`,
  `tail_estimate_source_partY`, `tail_estimate_target_partY`: restored tail-path bounds in terms
  of the partition potential `φ`.
* `Papers.arxiv_2610_09648.odd_join_no_zero`, `odd_join_zeroX_only`, `odd_join_zeroY_only`,
  `odd_join_double_zero_noncrit`, `odd_join_critPair_initial`, `odd_initial_diam_le_of_saving`,
  `odd_rebuilt_noncrit_excess_le`, `odd_rebuilt_critPair_le`: odd-diameter joining bounds.
* `Papers.arxiv_2610_09648.even_cost_posX_X` through `even_cost_Y_zeroY`,
  `even_initial_table_le`, `even_initial_bound_le_of_saving`, `even_rebuilt_table_le`,
  `even_rebuilt_bound_le`: even-diameter 9-entry cost table and initial/rebuilt reductions.
* `Papers.arxiv_2610_09648.deficit_range_params`, `odd_first_descent_bounds`,
  `even_first_descent_bounds`, `extraction_branch_bounds`, `extraction_step_bounds`,
  `extraction_positive_att_step`: parameter and descent inequalities for farthest extraction.

## Source correspondence

* `new.tex`, Section 4 (`\label{sec:joining-paths}`, `\eqref{eq:gamma-bounds}`,
  `\eqref{eq:even-path-costs}`, lines 350–427) and Section 5 (`\eqref{eq:deficit-range}`,
  `\label{lem:farthest-extraction}` arithmetic, `\label{lem:rebuilt-estimate}` arithmetic,
  lines 435–471 and 553–572).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09648

section GammaBetaAndCoreBounds

/-- Saving parameter `γ = (2t - 11)_+`. -/
@[expose] def paramGamma (t : ℕ) : ℕ := 2 * t - 11

/-- Saving parameter `β = (2t - 9)_+`. -/
@[expose] def paramBeta (t : ℕ) : ℕ := 2 * t - 9

/-- Definitional unfolding of `paramGamma`. -/
lemma paramGamma_def (t : ℕ) : paramGamma t = 2 * t - 11 := rfl

/-- Definitional unfolding of `paramBeta`. -/
lemma paramBeta_def (t : ℕ) : paramBeta t = 2 * t - 9 := rfl

/-- Integer form `paramGamma t = max (2t - 11) 0`. -/
lemma coe_paramGamma (t : ℕ) : (paramGamma t : ℤ) = max (2 * (t : ℤ) - 11) 0 := by
  simp only [paramGamma_def]; omega

/-- Integer form `paramBeta t = max (2t - 9) 0`. -/
lemma coe_paramBeta (t : ℕ) : (paramBeta t : ℤ) = max (2 * (t : ℤ) - 9) 0 := by
  simp only [paramBeta_def]; omega

/-- For `t ≤ 5`, `paramGamma t = 0`. -/
lemma paramGamma_eq_zero_of_le {t : ℕ} (ht : t ≤ 5) : paramGamma t = 0 := by
  simp only [paramGamma_def]; omega

/-- For `t ≤ 4`, `paramBeta t = 0`. -/
lemma paramBeta_eq_zero_of_le {t : ℕ} (ht : t ≤ 4) : paramBeta t = 0 := by
  simp only [paramBeta_def]; omega

/-- Monotonicity `paramGamma t ≤ paramBeta t`. -/
lemma paramGamma_le_paramBeta (t : ℕ) : paramGamma t ≤ paramBeta t := by
  simp only [paramGamma_def, paramBeta_def]; omega

/-- Comparison `paramBeta t ≤ 2 * t - 7`. -/
lemma paramBeta_le_two_sub_seven (t : ℕ) : paramBeta t ≤ 2 * t - 7 := by
  simp only [paramBeta_def]; omega

/-- Comparison `paramGamma t ≤ 2 * t - 7`. -/
lemma paramGamma_le_two_sub_seven (t : ℕ) : paramGamma t ≤ 2 * t - 7 :=
  (paramGamma_le_paramBeta t).trans (paramBeta_le_two_sub_seven t)

/-- Integer bounds `t - γ ≤ 5`, `2t - γ ≤ 11`, and `2t - 2γ ≤ 10`. -/
theorem eq_gamma_bounds (t : ℕ) :
    (t : ℤ) - paramGamma t ≤ 5 ∧ (2 * t : ℤ) - paramGamma t ≤ 11 ∧
      (2 * t : ℤ) - 2 * paramGamma t ≤ 10 := by
  simp only [paramGamma_def]; omega

/-- Natural-number bounds `t - γ ≤ 5`, `2t - γ ≤ 11`, and `2t - 2γ ≤ 10`. -/
theorem eq_gamma_bounds_nat (t : ℕ) :
    t - paramGamma t ≤ 5 ∧ 2 * t - paramGamma t ≤ 11 ∧ 2 * t - 2 * paramGamma t ≤ 10 := by
  simp only [paramGamma_def]; omega

/-- For `w ≤ R`, `w ≤ A_R`, `w ≤ W_R(w)`, and `F_R - w ≥ (2R - 7)_+` (and `≥ 2R - 7`). -/
theorem core_vertex_tail_bounds {w R : ℕ} (hw : w ≤ R) :
    w ≤ boundA R ∧ w ≤ boundW R w ∧ R ≤ boundF R - (2 * R - 7) ∧
      w ≤ boundF R - (2 * R - 7) ∧ w ≤ boundA R - (2 * R - 7) ∧
      2 * (R : ℤ) - 7 ≤ (boundF R : ℤ) - (w : ℤ) := by
  have hF_nat : R ≤ boundF R - (2 * R - 7) := by
    rw [boundF_def]
    by_cases hR : R ≤ 3
    · have hz : 2 * R - 7 = 0 := by omega
      rw [hz, Nat.sub_zero]
      rcases (by omega : R = 0 ∨ R = 1 ∨ R = 2 ∨ R = 3) with rfl | rfl | rfl | rfl <;> decide
    · have hRR : R ≤ R * R := by nlinarith
      have h7 : 7 ≤ 2 * R := by omega
      have hsub : 2 * R - 7 ≤ R * R - R + 1 := by zify [hRR, h7]; nlinarith
      zify [hRR, h7, hsub]; nlinarith
  have hwF : w ≤ boundF R - (2 * R - 7) := hw.trans hF_nat
  have hwA_sub : w ≤ boundA R - (2 * R - 7) := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · rw [boundA_def] at *; omega
    · exact hwF.trans (Nat.sub_le_sub_right (boundF_le_boundA hR) _)
  exact ⟨hwA_sub.trans (Nat.sub_le _ _), le_boundW hw, hF_nat, hwF, hwA_sub, by omega⟩

/-- Endpoints with `w ≤ R` satisfy `A_R - g`, `F_R - g`, and `W_R(w)` for any `g ≤ 2R - 7`. -/
theorem core_vertex_tail_bounds_of_le {w R g : ℕ} (hw : w ≤ R) (hg : g ≤ 2 * R - 7) :
    w ≤ boundA R - g ∧ w ≤ boundF R - g ∧ w ≤ boundW R w := by
  obtain ⟨_, hW, _, hwF, hwA, _⟩ := core_vertex_tail_bounds hw
  exact ⟨hwA.trans (Nat.sub_le_sub_left hg _), hwF.trans (Nat.sub_le_sub_left hg _), hW⟩

/-- Comparison `paramBeta t ≤ 2 * r - 7` when `t ≤ r`. -/
lemma paramBeta_le_two_mul_sub_seven {r t : ℕ} (htr : t ≤ r) : paramBeta t ≤ 2 * r - 7 := by
  simp only [paramBeta_def]; omega

/-- Comparison `paramGamma t ≤ 2 * (r - 1) - 7` when `t ≤ r`. -/
lemma paramGamma_le_two_mul_pred_sub_seven {r t : ℕ} (htr : t ≤ r) :
    paramGamma t ≤ 2 * (r - 1) - 7 := by
  simp only [paramGamma_def]; omega

/-- Bound `paramGamma t ≤ boundF r` when `t ≤ r`. -/
lemma paramGamma_le_boundF {r t : ℕ} (htr : t ≤ r) : paramGamma t ≤ boundF r := by
  have h1 : paramGamma t ≤ 2 * r - 7 := (paramGamma_le_two_sub_seven t).trans (by omega)
  have h2 := (core_vertex_tail_bounds (w := 0) (R := r) (Nat.zero_le _)).2.2.1
  omega

/-- Bound `paramGamma t ≤ boundA r` when `t ≤ r`. -/
lemma paramGamma_le_boundA {r t : ℕ} (htr : t ≤ r) : paramGamma t ≤ boundA r := by
  have h1 : paramGamma t ≤ 2 * r - 7 := (paramGamma_le_two_sub_seven t).trans (by omega)
  have h2 := (core_vertex_tail_bounds (w := 0) (R := r) (Nat.zero_le _)).2.2.2.2.1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [paramGamma_def]; omega
  · exact (paramGamma_le_boundF htr).trans (boundF_le_boundA hr)

/-- Bound `paramGamma t ≤ boundF (r - 1)` when `t ≤ r`. -/
lemma paramGamma_le_boundF_pred {r t : ℕ} (htr : t ≤ r) : paramGamma t ≤ boundF (r - 1) := by
  have h1 := paramGamma_le_two_mul_pred_sub_seven htr
  have h2 := (core_vertex_tail_bounds (w := 0) (R := r - 1) (Nat.zero_le _)).2.2.1
  omega

/-- Bound `paramGamma t ≤ boundA (r - 1)` when `t ≤ r`. -/
lemma paramGamma_le_boundA_pred {r t : ℕ} (htr : t ≤ r) : paramGamma t ≤ boundA (r - 1) := by
  rcases (by omega : r ≤ 5 ∨ 6 ≤ r) with hr5 | hr6
  · rw [paramGamma_eq_zero_of_le (by omega)]; exact Nat.zero_le _
  · exact (paramGamma_le_boundF_pred htr).trans (boundF_le_boundA (by omega))

/-- Bound `paramBeta t ≤ boundF r` when `t ≤ r`. -/
lemma paramBeta_le_boundF {r t : ℕ} (htr : t ≤ r) : paramBeta t ≤ boundF r := by
  have h1 := paramBeta_le_two_mul_sub_seven htr
  have h2 := (core_vertex_tail_bounds (w := 0) (R := r) (Nat.zero_le _)).2.2.1
  omega

/-- Bound `paramBeta t ≤ boundA r` when `t ≤ r`. -/
lemma paramBeta_le_boundA {r t : ℕ} (htr : t ≤ r) : paramBeta t ≤ boundA r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [paramBeta_def]; omega
  · exact (paramBeta_le_boundF htr).trans (boundF_le_boundA hr)

end GammaBetaAndCoreBounds

section TailEstimates

variable {V : Type*} {G : SimpleGraph V}

/-- Restored `X`-source tail bound with inequality `l + w(s) ≤ m`. -/
theorem tail_estimate_source_partX_le [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) {l m : ℕ}
    (hl : l + attWeight G p q s ≤ m) :
    (l : ℤ) - potential G p q s ≤
      (m : ℤ) - (excessRad G.diam (radNat G) : ℤ) + 1 - (diamParity G.diam : ℤ) := by
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have htri : (radNat G : ℤ) ≤ (G.dist p s : ℤ) + (G.dist q s : ℤ) := by
    exact_mod_cast radNat_le_dist_add_dist hG hpq s
  have hbx := halfDiam_add_one_le_dist_of_mem_partX hG hpq hs
  rw [potential_of_mem_partX hs]
  rw [attWeight_of_mem_partX hs] at hl
  omega

/-- Restored `X`-source tail bound `(l : ℤ) - φ(s) ≤ m - t + 1 - ε`. -/
theorem tail_estimate_source_partX [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) {l m : ℕ}
    (hl : l + attWeight G p q s = m) :
    (l : ℤ) - potential G p q s ≤
      (m : ℤ) - (excessRad G.diam (radNat G) : ℤ) + 1 - (diamParity G.diam : ℤ) :=
  tail_estimate_source_partX_le hG hpq hs hl.le

/-- Core-endpoint `X`-source tail bound (`l = 0, m = w(s)`). -/
theorem tail_estimate_core_source_partX [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) :
    -potential G p q s ≤ (attWeight G p q s : ℤ) -
      (excessRad G.diam (radNat G) : ℤ) + 1 - (diamParity G.diam : ℤ) := by
  simpa using tail_estimate_source_partX hG hpq hs (l := 0) (zero_add _)

/-- Restored `X`-target tail bound with inequality `l + w(s) ≤ m`. -/
theorem tail_estimate_target_partX_le [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) {l m : ℕ}
    (hl : l + attWeight G p q s ≤ m) :
    (l : ℤ) + potential G p q s ≤
      (m : ℤ) + (excessRad G.diam (radNat G) : ℤ) - 1 + 2 * (diamParity G.diam : ℤ) := by
  have hbx := halfDiam_add_one_le_dist_of_mem_partX hG hpq hs
  have hpart := mem_partX_iff.mp hs
  rw [partThreshold_def] at hpart
  rw [potential_of_mem_partX hs]
  rw [attWeight_of_mem_partX hs] at hl
  omega

/-- Restored `X`-target tail bound `(l : ℤ) + φ(s) ≤ m + t - 1 + 2ε`. -/
theorem tail_estimate_target_partX [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) {l m : ℕ}
    (hl : l + attWeight G p q s = m) :
    (l : ℤ) + potential G p q s ≤
      (m : ℤ) + (excessRad G.diam (radNat G) : ℤ) - 1 + 2 * (diamParity G.diam : ℤ) :=
  tail_estimate_target_partX_le hG hpq hs hl.le

/-- Core-endpoint `X`-target tail bound (`l = 0, m = w(s)`). -/
theorem tail_estimate_core_target_partX [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partX G p q) :
    potential G p q s ≤ (attWeight G p q s : ℤ) +
      (excessRad G.diam (radNat G) : ℤ) - 1 + 2 * (diamParity G.diam : ℤ) := by
  simpa using tail_estimate_target_partX hG hpq hs (l := 0) (zero_add _)

private lemma excessRad_add_diamParity_le_dist_of_mem_partY [Finite V] (hG : G.Connected)
    {p q s : V} (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) :
    excessRad G.diam (radNat G) + diamParity G.diam ≤ G.dist p s := by
  have hpart := mem_partY_iff.mp hs
  rw [partThreshold_def] at hpart
  have htri : (radNat G : ℤ) ≤ (G.dist p s : ℤ) + (G.dist q s : ℤ) := by
    exact_mod_cast radNat_le_dist_add_dist hG hpq s
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  rcases hpar with h0 | h1 <;> omega

/-- Restored `Y`-source tail bound with inequality `l + w(s) ≤ m`. -/
theorem tail_estimate_source_partY_le [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) {l m : ℕ}
    (hl : l + attWeight G p q s ≤ m) :
    (l : ℤ) - potential G p q s ≤ (m : ℤ) - (G.diam : ℤ) -
      (excessRad G.diam (radNat G) : ℤ) + 1 - 2 * (diamParity G.diam : ℤ) := by
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hay := excessRad_add_diamParity_le_dist_of_mem_partY hG hpq hs
  have hpart := mem_partY_iff.mp hs
  rw [partThreshold_def] at hpart
  rw [potential_of_mem_partY hs]
  rw [attWeight_of_mem_partY hs] at hl
  omega

/-- Restored `Y`-source tail bound `(l : ℤ) - φ(s) ≤ m - d - t + 1 - 2ε`. -/
theorem tail_estimate_source_partY [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) {l m : ℕ}
    (hl : l + attWeight G p q s = m) :
    (l : ℤ) - potential G p q s ≤ (m : ℤ) - (G.diam : ℤ) -
      (excessRad G.diam (radNat G) : ℤ) + 1 - 2 * (diamParity G.diam : ℤ) :=
  tail_estimate_source_partY_le hG hpq hs hl.le

/-- Core-endpoint `Y`-source tail bound (`l = 0, m = w(s)`). -/
theorem tail_estimate_core_source_partY [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) :
    -potential G p q s ≤ (attWeight G p q s : ℤ) - (G.diam : ℤ) -
      (excessRad G.diam (radNat G) : ℤ) + 1 - 2 * (diamParity G.diam : ℤ) := by
  simpa using tail_estimate_source_partY hG hpq hs (l := 0) (zero_add _)

/-- Restored `Y`-target tail bound with inequality `l + w(s) ≤ m`. -/
theorem tail_estimate_target_partY_le [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) {l m : ℕ}
    (hl : l + attWeight G p q s ≤ m) :
    (l : ℤ) + potential G p q s ≤ (m : ℤ) + (G.diam : ℤ) +
      (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
  have htri : (radNat G : ℤ) ≤ (G.dist p s : ℤ) + (G.dist q s : ℤ) := by
    exact_mod_cast radNat_le_dist_add_dist hG hpq s
  have hay := excessRad_add_diamParity_le_dist_of_mem_partY hG hpq hs
  rw [potential_of_mem_partY hs]
  rw [attWeight_of_mem_partY hs] at hl
  omega

/-- Restored `Y`-target tail bound `(l : ℤ) + φ(s) ≤ m + d + t + ε`. -/
theorem tail_estimate_target_partY [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) {l m : ℕ}
    (hl : l + attWeight G p q s = m) :
    (l : ℤ) + potential G p q s ≤ (m : ℤ) + (G.diam : ℤ) +
      (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) :=
  tail_estimate_target_partY_le hG hpq hs hl.le

/-- Core-endpoint `Y`-target tail bound (`l = 0, m = w(s)`). -/
theorem tail_estimate_core_target_partY [Finite V] (hG : G.Connected) {p q s : V}
    (hpq : G.dist p q = radNat G) (hs : s ∈ partY G p q) :
    potential G p q s ≤ (attWeight G p q s : ℤ) + (G.diam : ℤ) +
      (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
  simpa using tail_estimate_target_partY hG hpq hs (l := 0) (zero_add _)

end TailEstimates

section BoundIdentities

/-- Integer expansion `boundA R = R * (R + 1)`. -/
lemma coe_boundA (R : ℕ) : (boundA R : ℤ) = (R : ℤ) * ((R : ℤ) + 1) := by
  rw [boundA_def]; push_cast; ring

/-- Integer expansion `boundF R = R^2 - R + 1`. -/
lemma coe_boundF (R : ℕ) : (boundF R : ℤ) = (R : ℤ) ^ 2 - (R : ℤ) + 1 := by
  rw [boundF_def]
  zify [show R ≤ R * R by nlinarith]
  ring

/-- Integer expansion `boundA (r - 1) = r^2 - r`. -/
lemma coe_boundA_pred (r : ℕ) : (boundA (r - 1) : ℤ) = (r : ℤ) ^ 2 - (r : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [boundA_def]; simp
  · rw [boundA_def]; zify [hr]; ring

/-- Integer expansion `boundF (r - 1) = r^2 - 3r + 3` for `1 ≤ r`. -/
lemma coe_boundF_pred {r : ℕ} (hr : 1 ≤ r) :
    (boundF (r - 1) : ℤ) = (r : ℤ) ^ 2 - 3 * (r : ℤ) + 3 := by
  rw [boundF_def]
  zify [hr, show r - 1 ≤ (r - 1) * (r - 1) by nlinarith]
  ring

/-- Odd quadratic bound `quadBound (2r + 1) = 2r(r + 1) + 1`. -/
lemma quadBound_odd (r : ℕ) : quadBound (2 * r + 1) = 2 * r * (r + 1) + 1 := by
  have h1 : (2 * r + 1) ^ 2 + 1 = 2 * (2 * r * (r + 1) + 1) := by ring
  rw [quadBound_def, h1, Nat.mul_div_right _ zero_lt_two]

/-- Even quadratic bound `quadBound (2r) = 2r^2`. -/
lemma quadBound_even (r : ℕ) : quadBound (2 * r) = 2 * r * r := by
  have h1 : (2 * r) ^ 2 + 1 = 1 + 2 * (2 * r * r) := by ring
  rw [quadBound_def, h1, Nat.add_mul_div_left _ _ zero_lt_two]
  norm_num

/-- Odd identity `2 * boundA r = quadBound (2r + 1) - 1`. -/
lemma two_mul_boundA_eq_quadBound_odd_sub_one (r : ℕ) :
    2 * boundA r = quadBound (2 * r + 1) - 1 := by
  rw [boundA_def, quadBound_odd]
  ring_nf
  omega

/-- Even identity `boundA (r - 1) + boundA r = quadBound (2r)`. -/
lemma boundA_pred_add_boundA_eq_quadBound_even (r : ℕ) :
    boundA (r - 1) + boundA r = quadBound (2 * r) :=
  Nat.cast_injective (R := ℤ) (by
    rw [Nat.cast_add, coe_boundA_pred, coe_boundA, quadBound_even]; push_cast; ring)

end BoundIdentities

section OddDiameterJoining

/-- Odd-diameter positive `X`-source term bound `r^2 - ρ - γ + 2`. -/
lemma odd_source_posX_le {r t : ℕ} {m : ℕ} {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundF r : ℤ) - (paramGamma t : ℤ)) (h : lhs ≤ (m : ℤ) - t) :
    lhs ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t + 2 := by
  rw [coe_boundF] at hm; linarith

/-- Odd-diameter zero `X`-source term bound `r^2 - ρ - γ + (2r + 1)`. -/
lemma odd_source_zeroX_le {r t : ℕ} {m : ℕ} {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - (paramGamma t : ℤ)) (h : lhs ≤ (m : ℤ) - t) :
    lhs ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t + (2 * r + 1) := by
  rw [coe_boundA] at hm; linarith

/-- Odd-diameter `Y`-source term bound `r^2 - ρ - γ - 1`. -/
lemma odd_source_Y_le {r t : ℕ} {m : ℕ} {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - (paramGamma t : ℤ))
    (h : lhs ≤ (m : ℤ) - (2 * r + 1) - t - 1) :
    lhs ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t - 1 := by
  rw [coe_boundA] at hm; linarith

/-- Odd-diameter `X`-target term bound `r^2 + ρ - γ`. -/
lemma odd_target_X_le {r t : ℕ} {m : ℕ} {rhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - (paramGamma t : ℤ)) (h : rhs ≤ (m : ℤ) + t + 1) :
    rhs ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - paramGamma t := by
  rw [coe_boundA] at hm; linarith

/-- Odd-diameter positive `Y`-target term bound `r^2 + ρ - γ + 2`. -/
lemma odd_target_posY_le {r t : ℕ} {m : ℕ} {rhs : ℤ}
    (hm : (m : ℤ) ≤ (boundF r : ℤ) - (paramGamma t : ℤ))
    (h : rhs ≤ (m : ℤ) + (2 * r + 1) + t + 1) :
    rhs ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - paramGamma t + 2 := by
  rw [coe_boundF] at hm; linarith

/-- Odd-diameter zero `Y`-target term bound `r^2 + ρ - δ' + (2r + 1)`. -/
lemma odd_target_zeroY_le {r t : ℕ} {m : ℕ} {δ' rhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - δ')
    (h : rhs ≤ (m : ℤ) + (2 * r + 1) + t + 1) :
    rhs ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - δ' + (2 * r + 1) := by
  rw [coe_boundA] at hm; linarith

private lemma coe_quadBound_odd (r : ℕ) :
    (quadBound (2 * r + 1) : ℤ) = 2 * (r : ℤ) ^ 2 + 2 * (r : ℤ) + 1 := by
  rw [quadBound_odd]; push_cast; ring

private lemma two_mul_coe_boundA (r : ℕ) :
    2 * (boundA r : ℤ) = (quadBound (2 * r + 1) : ℤ) - 1 := by
  rw [coe_boundA, coe_quadBound_odd]; ring

/-- Odd noncritical joining when neither endpoint uses a zero attachment
(`X+`/`Y` to `X`/`Y+`). -/
theorem odd_join_no_zero {r t T : ℕ} {φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t + 2)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - paramGamma t + 2)
    (hH : lH ≤ φv - φu + (2 * (r : ℤ) + 1 + T)) :
    lSrc + lH + lTgt ≤ (quadBound (2 * r + 1) : ℤ) + T + 4 - 2 * paramGamma t := by
  have hL := coe_quadBound_odd r; linarith

/-- Odd noncritical joining when only the source uses a zero `X` attachment. -/
theorem odd_join_zeroX_only {r t T : ℕ} {φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t + (2 * r + 1))
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - paramGamma t + 2)
    (hH : lH ≤ φv - φu + (T + 1)) :
    lSrc + lH + lTgt ≤ (quadBound (2 * r + 1) : ℤ) + T + 3 - 2 * paramGamma t := by
  have hL := coe_quadBound_odd r; linarith

/-- Odd noncritical joining when only the target uses a zero `Y` attachment. -/
theorem odd_join_zeroY_only {r t T : ℕ} {φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - ((r : ℤ) + t + 1) - paramGamma t + 2)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + ((r : ℤ) + t + 1) - paramGamma t + (2 * r + 1))
    (hH : lH ≤ φv - φu + T) :
    lSrc + lH + lTgt ≤ (quadBound (2 * r + 1) : ℤ) + T + 2 - 2 * paramGamma t := by
  have hL := coe_quadBound_odd r; linarith

/-- Odd noncritical double-zero joining (`2h - 2γ` in initial, `2P + K - 2γ` in rebuilt). -/
theorem odd_join_double_zero_noncrit {r t T lSrc lH lTgt : ℕ}
    (hsrc : (lSrc : ℤ) ≤ (boundA r : ℤ) - paramGamma t)
    (htgt : (lTgt : ℤ) ≤ (boundA r : ℤ) - paramGamma t)
    (hH : lH ≤ T + 1) :
    (lSrc : ℤ) + lH + lTgt ≤ (quadBound (2 * r + 1) : ℤ) + T - 2 * paramGamma t := by
  have h2A := two_mul_coe_boundA r; omega

/-- Odd critical-pair joining in the initial orientation (`3r + 2t + 1 - γ - δ`). -/
theorem odd_join_critPair_initial {r t h δ lSrc lH lTgt : ℕ}
    (hsrc : (lSrc : ℤ) ≤ (boundA r : ℤ) - paramGamma t)
    (htgt : (lTgt : ℤ) ≤ (boundA r : ℤ) - δ)
    (hH : lH ≤ 2 * h + r) (hh : h ≤ r + t + 1) :
    (lSrc : ℤ) + lH + lTgt ≤
      (quadBound (2 * r + 1) : ℤ) + (3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ) := by
  have h2A := two_mul_coe_boundA r; omega

/-- When `δ ≥ r + t - 8`, both terms of the odd initial bound are at most `(2r + 1) + 18`. -/
theorem odd_initial_diam_le_of_saving {r t δ : ℕ} (hδ : (r : ℤ) + t - 8 ≤ δ) :
    2 * (r : ℤ) + 2 * t + 6 - 2 * paramGamma t ≤ (2 * (r : ℤ) + 1) + 18 ∧
      3 * (r : ℤ) + 2 * t + 1 - paramGamma t - δ ≤ (2 * (r : ℤ) + 1) + 18 := by
  have hg := eq_gamma_bounds t; omega

/-- Excess bound for odd rebuilt noncritical paths (`≤ (2r + 1) + 12`). -/
theorem odd_rebuilt_noncrit_excess_le {r t δ : ℕ} (h2r : δ + 9 ≤ 2 * r) :
    2 * ((t : ℤ) + 2) + 2 * ((δ / 2 : ℤ) + 2) + 4 - 2 * paramGamma t ≤
      (2 * (r : ℤ) + 1) + 12 := by
  have hg := eq_gamma_bounds t; omega

/-- Odd rebuilt critical-pair joining (`≤ L + (2r + 2t + 3 + K - γ - δ') ≤ L + d + 13`). -/
theorem odd_rebuilt_critPair_le {r t δ δ' lSrc lH lTgt : ℕ}
    (hlo : paramBeta t ≤ δ) (hδ : δ ≤ δ')
    (hsrc : (lSrc : ℤ) ≤ (boundA r : ℤ) - paramGamma t)
    (htgt : (lTgt : ℤ) ≤ (boundA r : ℤ) - δ')
    (hH : lH ≤ (2 * r + 1) + (2 * (t + 2) + (δ / 2 + 2)) - 1) :
    (lSrc : ℤ) + lH + lTgt ≤ (quadBound (2 * r + 1) : ℤ) + (2 * (r : ℤ) + 1) + 13 := by
  have h2A := two_mul_coe_boundA r; have hg := eq_gamma_bounds t
  simp only [paramBeta_def] at hlo; omega

end OddDiameterJoining

section EvenDiameterJoining

/-- Even-diameter positive `X`-source bound `r^2 - 3r - t + 4 - γ`. -/
lemma even_source_posX_le {r t m : ℕ} (hr : 1 ≤ r) {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundF (r - 1) : ℤ) - paramGamma t) (h : lhs ≤ (m : ℤ) - t + 1) :
    lhs ≤ (r : ℤ) ^ 2 - 3 * (r : ℤ) - t + 4 - paramGamma t := by
  rw [coe_boundF_pred hr] at hm; linarith

/-- Even-diameter zero `X`-source bound `r^2 - r - t + 1 - γ`. -/
lemma even_source_zeroX_le {r t m : ℕ} {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t) (h : lhs ≤ (m : ℤ) - t + 1) :
    lhs ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - paramGamma t := by
  rw [coe_boundA_pred] at hm; linarith

/-- Even-diameter `Y`-source bound `r^2 - r - t + 1 - b₀`. -/
lemma even_source_Y_le {r t m : ℕ} {b₀ lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - b₀) (h : lhs ≤ (m : ℤ) - 2 * r - t + 1) :
    lhs ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - b₀ := by
  rw [coe_boundA] at hm; linarith

/-- Even-diameter `X`-target bound `r^2 - r + t - 1 - γ`. -/
lemma even_target_X_le {r t m : ℕ} {lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t) (h : lhs ≤ (m : ℤ) + t - 1) :
    lhs ≤ (r : ℤ) ^ 2 - (r : ℤ) + t - 1 - paramGamma t := by
  rw [coe_boundA_pred] at hm; linarith

/-- Even-diameter positive `Y`-target bound `r^2 + r + t + 1 - b₀`. -/
lemma even_target_posY_le {r t m : ℕ} {b₀ lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundF r : ℤ) - b₀) (h : lhs ≤ (m : ℤ) + 2 * r + t) :
    lhs ≤ (r : ℤ) ^ 2 + (r : ℤ) + t + 1 - b₀ := by
  rw [coe_boundF] at hm; linarith

/-- Even-diameter zero `Y`-target bound `r^2 + 3r + t - b₀`. -/
lemma even_target_zeroY_le {r t m : ℕ} {b₀ lhs : ℤ}
    (hm : (m : ℤ) ≤ (boundA r : ℤ) - b₀) (h : lhs ≤ (m : ℤ) + 2 * r + t) :
    lhs ≤ (r : ℤ) ^ 2 + 3 * (r : ℤ) + t - b₀ := by
  rw [coe_boundA] at hm; linarith

private lemma coe_quadBound_even (r : ℕ) : (quadBound (2 * r) : ℤ) = 2 * (r : ℤ) ^ 2 := by
  rw [quadBound_even]; push_cast; ring

/-- Even cost table entry `(X+, X)`: `-2r + 3 + T + K - 2γ`. -/
theorem even_cost_posX_X {r t T K : ℕ} {φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - 3 * (r : ℤ) - t + 4 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 - (r : ℤ) + t - 1 - paramGamma t)
    (hH : lH ≤ φv - φu + (2 * (r : ℤ) + T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (-2 * (r : ℤ) + 3 + T + K - 2 * paramGamma t) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(X+, Y+)`: `5 + T + K - γ - b₀`. -/
theorem even_cost_posX_posY {r t T K : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - 3 * (r : ℤ) - t + 4 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + (r : ℤ) + t + 1 - b₀)
    (hH : lH ≤ φv - φu + (2 * (r : ℤ) + T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (5 + (T : ℤ) + K - paramGamma t - b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(X+, Y0)`: `5 + T - γ - b₀`. -/
theorem even_cost_posX_zeroY {r t T : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - 3 * (r : ℤ) - t + 4 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + 3 * (r : ℤ) + t - b₀)
    (hH : lH ≤ φv - φu + (T + 1)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (5 + (T : ℤ) - paramGamma t - b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(X0, X)`: `-2r + T + K - 2γ`. -/
theorem even_cost_zeroX_X {r t T K : ℕ} {φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 - (r : ℤ) + t - 1 - paramGamma t)
    (hH : lH ≤ φv - φu + (T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (-2 * (r : ℤ) + T + K - 2 * paramGamma t) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(X0, Y+)`: `2 + T + K - γ - b₀`. -/
theorem even_cost_zeroX_posY {r t T K : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + (r : ℤ) + t + 1 - b₀)
    (hH : lH ≤ φv - φu + (T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (2 + (T : ℤ) + K - paramGamma t - b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(X0, Y0)`: `2r + T + 2 - γ - b₀`. -/
theorem even_cost_zeroX_zeroY {r t T : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - paramGamma t)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + 3 * (r : ℤ) + t - b₀)
    (hH : lH ≤ φv - φu + (T + 1)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (2 * (r : ℤ) + T + 2 - paramGamma t - b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(Y, X)`: `T + K - b₀ - γ`. -/
theorem even_cost_Y_X {r t T K : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - b₀)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 - (r : ℤ) + t - 1 - paramGamma t)
    (hH : lH ≤ φv - φu + (2 * (r : ℤ) + T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + ((T : ℤ) + K - b₀ - paramGamma t) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(Y, Y+)`: `2r + 2 + T + K - 2b₀`. -/
theorem even_cost_Y_posY {r t T K : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - b₀)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + (r : ℤ) + t + 1 - b₀)
    (hH : lH ≤ φv - φu + (2 * (r : ℤ) + T + K)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (2 * (r : ℤ) + 2 + T + K - 2 * b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Even cost table entry `(Y, Y0)`: `2r + 2 + T - 2b₀`. -/
theorem even_cost_Y_zeroY {r t T : ℕ} {b₀ φu φv lSrc lH lTgt : ℤ}
    (hsrc : lSrc - φu ≤ (r : ℤ) ^ 2 - (r : ℤ) - t + 1 - b₀)
    (htgt : lTgt + φv ≤ (r : ℤ) ^ 2 + 3 * (r : ℤ) + t - b₀)
    (hH : lH ≤ φv - φu + (T + 1)) :
    lSrc + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (2 * (r : ℤ) + 2 + T - 2 * b₀) := by
  rw [coe_quadBound_even]; linarith

/-- Improved initial double-zero bound for even diameter: `L + 2h + r - 1 - γ - b₀`. -/
theorem even_cost_zeroX_zeroY_initial {r t h : ℕ} {b₀ : ℤ} {lSrc lH lTgt : ℕ}
    (hsrc : (lSrc : ℤ) ≤ (boundA (r - 1) : ℤ) - paramGamma t)
    (htgt : (lTgt : ℤ) ≤ (boundA r : ℤ) - b₀) (hH : lH ≤ 2 * h + r - 1) (hr : 1 ≤ r) :
    (lSrc : ℤ) + lH + lTgt ≤
      (quadBound (2 * r) : ℤ) + (2 * (h : ℤ) + r - 1 - paramGamma t - b₀) := by
  have hsum : (boundA (r - 1) : ℤ) + boundA r = quadBound (2 * r) := by
    exact_mod_cast boundA_pred_add_boundA_eq_quadBound_even r
  omega

/-- All initial even-diameter cost entries (`T = 2h, K = 0, h ≤ r + t`) lie below the
4-term maximum. -/
theorem even_initial_table_le {r t h : ℕ} {b₀ : ℤ} (hh : h ≤ r + t) :
    let M := max (2 * (t : ℤ) + 3 - 2 * paramGamma t)
      (max (2 * (r : ℤ) + 2 * t + 5 - paramGamma t - b₀)
        (max (4 * (r : ℤ) + 2 * t + 2 - 2 * b₀)
          (3 * (r : ℤ) + 2 * t - paramGamma t - b₀ - 1)))
    (-2 * (r : ℤ) + 3 + (2 * h) + (0 : ℕ) - 2 * paramGamma t ≤ M) ∧
    (5 + (2 * (h : ℤ)) + (0 : ℕ) - paramGamma t - b₀ ≤ M) ∧
    (5 + (2 * (h : ℤ)) - paramGamma t - b₀ ≤ M) ∧
    (-2 * (r : ℤ) + (2 * h) + (0 : ℕ) - 2 * paramGamma t ≤ M) ∧
    (2 + (2 * (h : ℤ)) + (0 : ℕ) - paramGamma t - b₀ ≤ M) ∧
    (2 * (h : ℤ) + r - 1 - paramGamma t - b₀ ≤ M) ∧
    ((2 * (h : ℤ)) + (0 : ℕ) - b₀ - paramGamma t ≤ M) ∧
    (2 * (r : ℤ) + 2 + (2 * h) + (0 : ℕ) - 2 * b₀ ≤ M) ∧
    (2 * (r : ℤ) + 2 + (2 * h) - 2 * b₀ ≤ M) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- When `b₀ = r + t - 8` (possibly negative), all 4 initial even-diameter terms are
`≤ 2r + 18`. -/
theorem even_initial_bound_le_of_saving (r t : ℕ) :
    let b₀ : ℤ := (r : ℤ) + t - 8
    2 * (t : ℤ) + 3 - 2 * paramGamma t ≤ 2 * r + 18 ∧
      2 * (r : ℤ) + 2 * t + 5 - paramGamma t - b₀ ≤ 2 * r + 18 ∧
      4 * (r : ℤ) + 2 * t + 2 - 2 * b₀ ≤ 2 * r + 18 ∧
      3 * (r : ℤ) + 2 * t - paramGamma t - b₀ - 1 ≤ 2 * r + 18 := by
  have hg := eq_gamma_bounds t
  omega

/-- In the rebuilt even-diameter table (`b₀ = δ' ≥ δ`, `δ + 9 ≤ 2r`), all 9 entries are bounded
by `max (2r + T + 2 - γ - δ) (2r + 2 + T + K - 2δ)`. -/
theorem even_rebuilt_table_le {r t T δ δ' : ℕ} (h2r : δ + 9 ≤ 2 * r) (hδ : δ ≤ δ') :
    let K := δ / 2 + 2
    let b₀ : ℤ := δ'
    let M := max (2 * (r : ℤ) + T + 2 - paramGamma t - δ)
      (2 * (r : ℤ) + 2 + T + K - 2 * (δ : ℤ))
    (-2 * (r : ℤ) + 3 + T + K - 2 * paramGamma t ≤ M) ∧
    (5 + (T : ℤ) + K - paramGamma t - b₀ ≤ M) ∧
    (5 + (T : ℤ) - paramGamma t - b₀ ≤ M) ∧
    (-2 * (r : ℤ) + T + K - 2 * paramGamma t ≤ M) ∧
    (2 + (T : ℤ) + K - paramGamma t - b₀ ≤ M) ∧
    (2 * (r : ℤ) + T + 2 - paramGamma t - b₀ ≤ M) ∧
    ((T : ℤ) + K - b₀ - paramGamma t ≤ M) ∧
    (2 * (r : ℤ) + 2 + T + K - 2 * b₀ ≤ M) ∧
    (2 * (r : ℤ) + 2 + T - 2 * b₀ ≤ M) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Rebuilt even-diameter maximum bound: both branches are at most `2r + 18`. -/
theorem even_rebuilt_bound_le {r t δ : ℕ} (hlo : paramBeta t ≤ δ) :
    let K := δ / 2 + 2
    let T := 2 * (t + 2) + K
    2 * (r : ℤ) + T + 2 - paramGamma t - δ ≤ 2 * r + 17 ∧
      2 * (r : ℤ) + 2 + T + K - 2 * (δ : ℤ) ≤ 2 * r + 18 := by
  have hg := eq_gamma_bounds t
  simp only [paramBeta_def] at hlo
  omega

end EvenDiameterJoining

section DeficitRangeAndExtraction

/-- Parameter inequalities in the deficit range `δ + 9 ≤ r + t` with `t ≤ r`. -/
theorem deficit_range_params {r ε t δ : ℕ} (htr : t ≤ r) (hhi : δ + 9 ≤ r + t) :
    9 ≤ r + t ∧ 5 ≤ r ∧ δ + 9 ≤ 2 * r ∧ 2 ≤ δ / 2 + 2 ∧ δ / 2 + 2 ≤ r - 3 ∧
      3 ≤ r + ε - 2 ∧ δ / 2 + 3 ≤ r + ε - 2 ∧ δ ≤ 2 * (δ / 2 + 2) - 3 ∧
      δ ≤ 2 * (r + ε - 2) - 5 := by
  omega

/-- First-descent inequalities in `r`: `F_r + 8 ≤ A_r - δ`, `A_{r-1} + 9 ≤ A_r - δ`, and
`2r < A_r - δ`. -/
theorem odd_first_descent_bounds {r δ : ℕ} (hr : 5 ≤ r) (h2r : δ + 9 ≤ 2 * r) :
    boundF r + 8 ≤ boundA r - δ ∧ boundA (r - 1) + 9 ≤ boundA r - δ ∧
      2 * r < boundA r - δ := by
  have hF := coe_boundF r; have hAp := coe_boundA_pred r
  have hA : (boundA r : ℤ) = (r : ℤ) ^ 2 + r := by rw [coe_boundA]; ring
  have hsq : 3 * (r : ℤ) - 2 ≤ (r : ℤ) ^ 2 := by nlinarith
  omega

/-- Even-diameter first-descent inequalities in `r` and `r - 1`. -/
theorem even_first_descent_bounds {r δ : ℕ} (hr : 5 ≤ r) (h2r : δ + 9 ≤ 2 * r) :
    r + 6 ≤ boundF r - δ ∧ boundW r 2 + 6 ≤ boundF r - δ ∧
      boundF (r - 1) + 7 ≤ boundF r - δ ∧ boundF r - δ - 1 = boundA (r - 1) - δ ∧
      boundF (r - 1) + 6 ≤ boundA (r - 1) - δ ∧ boundA (r - 2) + 7 ≤ boundA (r - 1) - δ ∧
      2 * (r - 1) < boundA (r - 1) - δ := by
  have hW : (boundW r 2 : ℤ) = (r : ℤ) ^ 2 - 3 * (r : ℤ) + 4 := by
    rw [boundW_def]; zify [show 2 ≤ r by omega]; ring
  have hA2 : (boundA (r - 2) : ℤ) = (r : ℤ) ^ 2 - 3 * (r : ℤ) + 2 := by
    rw [boundA_def]; zify [show 2 ≤ r by omega]; ring
  have hF := coe_boundF r; have hAp := coe_boundA_pred r
  have hFp := coe_boundF_pred (r := r) (by omega)
  have hsq1 : 4 * (r : ℤ) - 4 ≤ (r : ℤ) ^ 2 := by nlinarith
  have hsq2 : 5 * (r : ℤ) - 6 ≤ (r : ℤ) ^ 2 := by nlinarith
  omega

/-- Branch-length descent inequalities at `ℓ = r + ε - 2`. -/
theorem extraction_branch_bounds {ℓ δ : ℕ} (hℓ : 3 ≤ ℓ) (hδ : δ ≤ 2 * ℓ - 5) :
    boundF ℓ + 4 ≤ boundA ℓ - δ ∧ boundA (ℓ - 1) + 5 ≤ boundA ℓ - δ ∧
      boundA (ℓ + 1) - δ - 2 * (ℓ + 1) = boundA ℓ - δ := by
  have hF := coe_boundF ℓ; have hAp := coe_boundA_pred ℓ
  have hA : (boundA ℓ : ℤ) = (ℓ : ℤ) ^ 2 + ℓ := by rw [coe_boundA]; ring
  have hstep := boundA_pred_add_two_mul (R := ℓ + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  have hsq : 3 * (ℓ : ℤ) - 2 ≤ (ℓ : ℤ) ^ 2 := by nlinarith
  refine ⟨by omega, by omega, ?_⟩
  rw [← hstep]; omega

/-- Inductive descent inequalities at eccentricity `R ≥ s` (`2 ≤ s ≤ R`, `δ ≤ 2s - 3`). -/
theorem extraction_step_bounds {s R δ : ℕ} (hs : 2 ≤ s) (hsR : s ≤ R)
    (hδ : δ ≤ 2 * s - 3) :
    boundF R < boundA R - δ ∧ boundA (R - 1) < boundA R - δ ∧
      2 * R < boundA R - δ ∧ boundA (R - 2) + 2 * R < boundA R - δ ∧
      boundA R - δ - 2 * R = boundA (R - 1) - δ ∧
      boundA (R + 1) - δ - 2 * (R + 1) = boundA R - δ := by
  have hR : 2 ≤ R := hs.trans hsR
  have hF := coe_boundF R; have hAp := coe_boundA_pred R
  have hA : (boundA R : ℤ) = (R : ℤ) ^ 2 + R := by rw [coe_boundA]; ring
  have hA2 : (boundA (R - 2) : ℤ) = (R : ℤ) ^ 2 - 3 * (R : ℤ) + 2 := by
    rw [boundA_def]; zify [hR]; ring
  have hstep1 := boundA_pred_add_two_mul (R := R) (by omega)
  have hstep2 := boundA_pred_add_two_mul (R := R + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep2
  have hsq : ((R : ℤ) - 1) * ((R : ℤ) - 2) ≥ 0 := by nlinarith
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Positive-attachment distance step: `A_M - δ ≤ I_M(z) + 2l` implies `M - (δ + 1) / 2 ≤ l`
and `(M - 1) + l ≥ 2M - (δ / 2 + 2)`. -/
theorem extraction_positive_att_step {M z l δ : ℕ} (hz : 1 ≤ z) (hzM : z ≤ M)
    (hQ : (boundA M : ℤ) - δ ≤ boundI M z + 2 * l) :
    M - (δ + 1) / 2 ≤ l ∧ 2 * M - (δ / 2 + 2) ≤ (M - 1) + l := by
  have hIF : (boundI M z : ℤ) ≤ boundF M := by exact_mod_cast boundI_le_boundF hz hzM
  have hdiff : (boundA M : ℤ) - boundF M = 2 * (M : ℤ) - 1 := by
    rw [coe_boundA, coe_boundF]; ring
  omega

/-- Natural-number version of `extraction_positive_att_step`. -/
theorem extraction_positive_att_step_nat {M z l δ : ℕ} (hz : 1 ≤ z) (hzM : z ≤ M)
    (hQ : boundA M - δ ≤ boundI M z + 2 * l) :
    M - (δ + 1) / 2 ≤ l ∧ 2 * M - (δ / 2 + 2) ≤ (M - 1) + l :=
  extraction_positive_att_step hz hzM (by omega)

end DeficitRangeAndExtraction

end Papers.arxiv_2610_09648
