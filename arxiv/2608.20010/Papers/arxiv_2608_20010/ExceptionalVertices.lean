module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20010.Defs
public import Papers.arxiv_2608_20010.Clustering
public import Papers.arxiv_2608_20010.ExceptionalIdeal
public import Papers.arxiv_2608_20010.BulkEstimate

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Elimination of Exceptional Vertices and Bulk Perturbations

Uniform negative second-variation test estimates at exceptional vertices and elimination of both
exceptional vertices and bulk phase perturbations for Kuramoto local minima near connectivity
$3 / 4$.

## Main declarations

- `Papers.arxiv_2608_20010.exceptional_vertex_main`: for small clustering tolerances, every
  exceptional vertex $u \in E$ admits a unit complex test value $z_u$ making the cross-term
  quadratic form over $B$ strictly negative ($\le -\kappa n / 2$).
- `Papers.arxiv_2608_20010.eliminate_exceptional_vtx_and_perturbation`: combining the bulk and
  exceptional estimates with second-order stability forces $E = \emptyset$ and $t_v = 0$ for all
  $v \in B$.

## Source correspondence

Corresponds to Section 5 (`\label{sec:exceptional}`, lines 903--1034) of
`main.tex` (`arXiv:2608.20010`):
- `\label{lem:exceptional-vertex-main}`: `exceptional_vertex_main`.
- `\label{prop:eliminate-exceptional-vtx-and-perturbation}`:
  `eliminate_exceptional_vtx_and_perturbation`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2608_20010

/-! ### Trigonometric, norm, and weight-balancing helpers -/

private lemma sum_zmod4_eq (f : ZMod 4 → ℝ) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sin_quarterTurn_sub_angle (φ : Real.Angle) :
    Real.Angle.sin (quarterTurn 0 - φ) = -Real.Angle.sin φ ∧
      Real.Angle.sin (quarterTurn 1 - φ) = Real.Angle.cos φ ∧
      Real.Angle.sin (quarterTurn 2 - φ) = Real.Angle.sin φ ∧
      Real.Angle.sin (quarterTurn 3 - φ) = -Real.Angle.cos φ := by
  set x : ℝ := φ.toReal
  have hx : (x : Real.Angle) = φ := Real.Angle.coe_toReal φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · nth_rw 1 [← hx]
    rw [quarterTurn_zero, zero_sub, Real.Angle.sin_neg, Real.Angle.sin_coe,
      Real.Angle.sin_toReal]
  · nth_rw 1 [← hx]
    rw [quarterTurn_one, ← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.sin_pi_div_two_sub,
      Real.Angle.cos_toReal]
  · nth_rw 1 [← hx]
    rw [quarterTurn_two, ← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.sin_pi_sub,
      Real.Angle.sin_toReal]
  · nth_rw 1 [← hx]
    rw [quarterTurn_three, ← Real.Angle.coe_sub, Real.Angle.sin_coe,
      show (-Real.pi / 2 - x : ℝ) = -(Real.pi / 2 + x) by ring,
      Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.Angle.cos_toReal]
    ring

private lemma sum_sin_quarterTurn_sub_angle (W : ZMod 4 → ℝ) (φ : Real.Angle) :
    ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) =
      (W 2 - W 0) * Real.Angle.sin φ + (W 1 - W 3) * Real.Angle.cos φ := by
  obtain ⟨h0, h1, h2, h3⟩ := sin_quarterTurn_sub_angle φ
  rw [sum_zmod4_eq, h0, h1, h2, h3]
  ring

private lemma abs_sin_add_coe_sub_le (ψ : Real.Angle) (t : ℝ) :
    |Real.Angle.sin (ψ + (t : Real.Angle)) - Real.Angle.sin ψ| ≤ |t| := by
  have h1 : Real.Angle.sin (ψ + (t : Real.Angle)) = Real.sin (ψ.toReal + t) := by
    nth_rw 1 [← Real.Angle.coe_toReal ψ]
    rw [← Real.Angle.coe_add, Real.Angle.sin_coe]
  have h2 : Real.Angle.sin ψ = Real.sin ψ.toReal := (Real.Angle.sin_toReal ψ).symm
  rw [h1, h2]
  simpa using Real.abs_sin_sub_sin_le (ψ.toReal + t) ψ.toReal

private lemma abs_cos_add_coe_sub_le (ψ : Real.Angle) (t : ℝ) :
    |Real.Angle.cos (ψ + (t : Real.Angle)) - Real.Angle.cos ψ| ≤ |t| := by
  have h1 : Real.Angle.cos (ψ + (t : Real.Angle)) = Real.cos (ψ.toReal + t) := by
    nth_rw 1 [← Real.Angle.coe_toReal ψ]
    rw [← Real.Angle.coe_add, Real.Angle.cos_coe]
  have h2 : Real.Angle.cos ψ = Real.cos ψ.toReal := (Real.Angle.cos_toReal ψ).symm
  rw [h1, h2]
  simpa using Real.abs_cos_sub_cos_le (ψ.toReal + t) ψ.toReal

private lemma norm_coe_angle_eq_abs {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖(t : Real.Angle)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa [abs_of_pos Real.two_pi_pos] using ht)

private lemma norm_z_sub_iPow_sq_le {z : ℂ} (hz : ‖z‖ = 1) (j : ZMod 4) :
    ‖z - iPow j‖ ^ 2 ≤ 4 := by
  have h1 : ‖z - iPow j‖ ≤ 2 := by
    calc ‖z - iPow j‖ ≤ ‖z‖ + ‖iPow j‖ := norm_sub_le z (iPow j)
      _ = 1 + 1 := by rw [hz, norm_iPow]
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (z - iPow j)]

private lemma norm_z_sub_iPow_pert_sq_le {z : ℂ} (hz : ‖z‖ = 1) (j : ZMod 4) {t : ℝ}
    (ht : |t| ≤ 1) :
    ‖z - iPow j * (1 + Complex.I * (t : ℂ))‖ ^ 2 ≤ 9 := by
  have hpert : ‖1 + Complex.I * (t : ℂ)‖ ≤ 2 := by
    calc ‖1 + Complex.I * (t : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
      _ = 1 + |t| := by
          rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 := by linarith
  have h1 : ‖z - iPow j * (1 + Complex.I * (t : ℂ))‖ ≤ 3 := by
    calc ‖z - iPow j * (1 + Complex.I * (t : ℂ))‖
        ≤ ‖z‖ + ‖iPow j * (1 + Complex.I * (t : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ‖1 + Complex.I * (t : ℂ)‖ := by rw [hz, norm_mul, norm_iPow, one_mul]
      _ ≤ 3 := by linarith
  nlinarith [norm_nonneg (z - iPow j * (1 + Complex.I * (t : ℂ)))]

private lemma abs_norm_z_sub_iPow_pert_sq_sub_le {z : ℂ} (hz : ‖z‖ = 1) (j : ZMod 4) {t : ℝ}
    (ht : |t| ≤ 1) :
    |‖z - iPow j * (1 + Complex.I * (t : ℂ))‖ ^ 2 - ‖z - iPow j‖ ^ 2| ≤ 5 * |t| := by
  set w₁ : ℂ := z - iPow j * (1 + Complex.I * (t : ℂ))
  set w₂ : ℂ := z - iPow j
  have hw_diff : ‖w₁ - w₂‖ = |t| := by
    have heq : w₁ - w₂ = -(iPow j * (Complex.I * (t : ℂ))) := by
      dsimp only [w₁, w₂]
      ring
    rw [heq, norm_neg, norm_mul, norm_iPow, one_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have hw1 : ‖w₁‖ ≤ 3 := by
    have hsq := norm_z_sub_iPow_pert_sq_le hz j ht
    change ‖w₁‖ ^ 2 ≤ 9 at hsq
    nlinarith [norm_nonneg w₁]
  have hw2 : ‖w₂‖ ≤ 2 := by
    have hsq := norm_z_sub_iPow_sq_le hz j
    change ‖w₂‖ ^ 2 ≤ 4 at hsq
    nlinarith [norm_nonneg w₂]
  have habs_sub : |‖w₁‖ - ‖w₂‖| ≤ |t| := by
    rw [← hw_diff]
    exact abs_norm_sub_norm_le w₁ w₂
  have hsum_nonneg : 0 ≤ ‖w₁‖ + ‖w₂‖ := by positivity
  calc |‖w₁‖ ^ 2 - ‖w₂‖ ^ 2|
      = |(‖w₁‖ - ‖w₂‖) * (‖w₁‖ + ‖w₂‖)| := by ring_nf
    _ = |‖w₁‖ - ‖w₂‖| * (‖w₁‖ + ‖w₂‖) := by rw [abs_mul, abs_of_nonneg hsum_nonneg]
    _ ≤ |t| * (3 + 2) := mul_le_mul habs_sub (by linarith) hsum_nonneg (abs_nonneg t)
    _ = 5 * |t| := by ring

private lemma adjust_pair_to_diff {a b δ : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hδ : |δ| ≤ 1 / 4) :
    ∃ a' b' : ℝ,
      a' ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      b' ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      b' - a' = δ ∧
      |a - a'| + |b - b'| = |b - a - δ| := by
  have hδ_lo : -(1 / 4 : ℝ) ≤ δ := (abs_le.mp hδ).1
  have hδ_hi : δ ≤ 1 / 4 := (abs_le.mp hδ).2
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · refine ⟨min a (1 / 4 - δ), min a (1 / 4 - δ) + δ, ?_, ?_, by ring, ?_⟩
    · exact ⟨le_min ha.1 (by linarith), (min_le_left _ _).trans ha.2⟩
    · have h0 : 0 ≤ min a (1 / 4 - δ) := le_min ha.1 (by linarith)
      have h1 : min a (1 / 4 - δ) ≤ 1 / 4 - δ := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt a (1 / 4 - δ) with hcase | hcase
      · rw [min_eq_left hcase, sub_self, abs_zero, zero_add]
        congr 1; ring
      · rw [min_eq_right hcase.le, sub_add_cancel]
        rw [abs_of_pos (by linarith [hcase]), abs_of_nonpos (by linarith [hb.2]),
          abs_of_neg (by linarith [hb.2, hcase])]
        ring
  · refine ⟨min b (1 / 4 + δ) - δ, min b (1 / 4 + δ), ?_, ?_, by ring, ?_⟩
    · have h0 : 0 ≤ min b (1 / 4 + δ) := le_min hb.1 (by linarith)
      have h1 : min b (1 / 4 + δ) ≤ 1 / 4 + δ := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_min hb.1 (by linarith), (min_le_left _ _).trans hb.2⟩
    · rcases le_or_gt b (1 / 4 + δ) with hcase | hcase
      · rw [min_eq_left hcase, sub_self, abs_zero, add_zero, ← abs_neg]
        congr 1; ring
      · rw [min_eq_right hcase.le, show a - (1 / 4 + δ - δ) = a - 1 / 4 by ring]
        rw [abs_of_nonpos (by linarith [ha.2]), abs_of_pos (by linarith [hcase]),
          abs_of_pos (by linarith [ha.2, hcase])]
        ring

private lemma balance_major_axis {a₀ a₂ b₁ b₃ s c : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) (1 / 4)) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) (1 / 4)) (hb₃ : b₃ ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hsc : c ^ 2 + s ^ 2 = 1) (hcs : |c| ≤ |s|) :
    ∃ a'₀ a'₂ : ℝ,
      a'₀ ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      a'₂ ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      (a'₂ - a'₀) * s + (b₁ - b₃) * c = 0 ∧
      |a₀ - a'₀| + |a₂ - a'₂| ≤ 2 * |(a₂ - a₀) * s + (b₁ - b₃) * c| := by
  have hs_gt : (1 / 2 : ℝ) < |s| := by
    by_contra hle; push Not at hle
    have hs2 : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hc2 : c ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg c, abs_nonneg s]
    linarith
  have hs_ne : s ≠ 0 := abs_pos.mp (by linarith)
  let δ : ℝ := -c * (b₁ - b₃) / s
  have hδ_le : |δ| ≤ 1 / 4 := by
    have h13 : |b₁ - b₃| ≤ 1 / 4 :=
      abs_le.mpr ⟨by linarith [hb₁.1, hb₃.2], by linarith [hb₁.2, hb₃.1]⟩
    have hdiv : |c| / |s| ≤ 1 := (div_le_one (by linarith)).mpr hcs
    dsimp [δ]; rw [abs_div, abs_mul, abs_neg]
    calc |c| * |b₁ - b₃| / |s| = (|c| / |s|) * |b₁ - b₃| := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hdiv h13 (abs_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  obtain ⟨a'₀, a'₂, ha'₀, ha'₂, hdiff, hcost⟩ := adjust_pair_to_diff ha₀ ha₂ hδ_le
  refine ⟨a'₀, a'₂, ha'₀, ha'₂, ?_, ?_⟩
  · rw [hdiff]; dsimp [δ]; field_simp [hs_ne]; ring
  · have hD : a₂ - a₀ - δ = ((a₂ - a₀) * s + (b₁ - b₃) * c) / s := by
      dsimp [δ]; field_simp [hs_ne]; ring
    rw [hcost, hD, abs_div]
    have h1 : |(a₂ - a₀) * s + (b₁ - b₃) * c| / |s| ≤
        |(a₂ - a₀) * s + (b₁ - b₃) * c| / (1 / 2) :=
      div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hs_gt.le
    linarith

private lemma exists_balanced_weights (φ : Real.Angle) (W : ZMod 4 → ℝ) {ρ α β : ℝ}
    (hρ : 0 ≤ ρ)
    (hW : ∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4 + ρ))
    (hbal : |∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ)| ≤ α + β) :
    ∃ W' : ZMod 4 → ℝ,
      (∀ j : ZMod 4, W' j ∈ Set.Icc (0 : ℝ) (1 / 4)) ∧
      ∑ j : ZMod 4, W' j * Real.Angle.sin (quarterTurn j - φ) = 0 ∧
      ∑ j : ZMod 4, |W j - W' j| ≤ 4 * ρ + 2 * (α + β) := by
  have h14ρ_pos : 0 < 1 + 4 * ρ := by linarith
  let lam : ℝ := (1 + 4 * ρ)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr h14ρ_pos
  have hlam_le_one : lam ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let W₁ : ZMod 4 → ℝ := fun j ↦ lam * W j
  have hW₁_mem : ∀ j : ZMod 4, W₁ j ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    intro j
    refine ⟨mul_nonneg hlam_pos.le (hW j).1, ?_⟩
    calc lam * W j ≤ lam * (1 / 4 + ρ) := mul_le_mul_of_nonneg_left (hW j).2 hlam_pos.le
      _ = (1 + 4 * ρ)⁻¹ * ((1 + 4 * ρ) * (1 / 4)) := by dsimp [lam]; ring
      _ = 1 / 4 := by rw [← mul_assoc, inv_mul_cancel₀ h14ρ_pos.ne', one_mul]
  have hW₁_diff : ∀ j : ZMod 4, |W j - W₁ j| ≤ ρ := by
    intro j
    have hge : 0 ≤ W j - W₁ j := by dsimp [W₁]; nlinarith [(hW j).1]
    rw [abs_of_nonneg hge]
    have heq : W j - W₁ j = (4 * ρ * lam) * W j := by
      dsimp [W₁, lam]; field_simp [h14ρ_pos.ne']; ring
    rw [heq]
    calc (4 * ρ * lam) * W j ≤ (4 * ρ * lam) * (1 / 4 + ρ) :=
          mul_le_mul_of_nonneg_left (hW j).2 (by positivity)
      _ = ρ * (lam * (1 + 4 * ρ)) := by ring
      _ = ρ := by dsimp [lam]; rw [inv_mul_cancel₀ h14ρ_pos.ne', mul_one]
  have hD_W₁ : |(W₁ 2 - W₁ 0) * Real.Angle.sin φ + (W₁ 1 - W₁ 3) * Real.Angle.cos φ| ≤ α + β := by
    have heq : (W₁ 2 - W₁ 0) * Real.Angle.sin φ + (W₁ 1 - W₁ 3) * Real.Angle.cos φ =
        lam * ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) := by
      rw [sum_sin_quarterTurn_sub_angle]; dsimp [W₁]; ring
    rw [heq, abs_mul, abs_of_pos hlam_pos]
    calc lam * |∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ)|
        ≤ 1 * (α + β) := mul_le_mul hlam_le_one hbal (abs_nonneg _) zero_le_one
      _ = α + β := one_mul _
  set s : ℝ := Real.Angle.sin φ
  set c : ℝ := Real.Angle.cos φ
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq φ
  by_cases hcs : |c| ≤ |s|
  · obtain ⟨w₀, w₂, hw₀, hw₂, hbal', hcost⟩ :=
      balance_major_axis (hW₁_mem 0) (hW₁_mem 2) (hW₁_mem 1) (hW₁_mem 3) hsc hcs
    let W' : ZMod 4 → ℝ := fun j ↦
      if j = 0 then w₀ else if j = 1 then W₁ 1 else if j = 2 then w₂ else W₁ 3
    refine ⟨W', ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> dsimp [W'] <;> first | exact hw₀ | exact hw₂ | exact hW₁_mem _
    · rw [sum_sin_quarterTurn_sub_angle]; exact hbal'
    · rw [sum_zmod4_eq]
      change |W 0 - w₀| + |W 1 - W₁ 1| + |W 2 - w₂| + |W 3 - W₁ 3| ≤ 4 * ρ + 2 * (α + β)
      have htri0 : |W 0 - w₀| ≤ |W 0 - W₁ 0| + |W₁ 0 - w₀| := abs_sub_le _ _ _
      have htri2 : |W 2 - w₂| ≤ |W 2 - W₁ 2| + |W₁ 2 - w₂| := abs_sub_le _ _ _
      linarith [hW₁_diff 0, hW₁_diff 1, hW₁_diff 2, hW₁_diff 3, htri0, htri2, hcost, hD_W₁]
  · push Not at hcs
    have hsc' : s ^ 2 + c ^ 2 = 1 := by linarith
    obtain ⟨w₃, w₁, hw₃, hw₁, hbal', hcost⟩ :=
      balance_major_axis (hW₁_mem 3) (hW₁_mem 1) (hW₁_mem 2) (hW₁_mem 0) hsc' hcs.le
    let W' : ZMod 4 → ℝ := fun j ↦
      if j = 0 then W₁ 0 else if j = 1 then w₁ else if j = 2 then W₁ 2 else w₃
    refine ⟨W', ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> dsimp [W'] <;> first | exact hw₁ | exact hw₃ | exact hW₁_mem _
    · rw [sum_sin_quarterTurn_sub_angle]
      change (W₁ 2 - W₁ 0) * s + (w₁ - w₃) * c = 0
      linarith
    · rw [sum_zmod4_eq]
      change |W 0 - W₁ 0| + |W 1 - w₁| + |W 2 - W₁ 2| + |W 3 - w₃| ≤ 4 * ρ + 2 * (α + β)
      have htri1 : |W 1 - w₁| ≤ |W 1 - W₁ 1| + |W₁ 1 - w₁| := abs_sub_le _ _ _
      have htri3 : |W 3 - w₃| ≤ |W 3 - W₁ 3| + |W₁ 3 - w₃| := abs_sub_le _ _ _
      have hcomm : |(W₁ 1 - W₁ 3) * c + (W₁ 2 - W₁ 0) * s| =
          |(W₁ 2 - W₁ 0) * s + (W₁ 1 - W₁ 3) * c| := by ring_nf
      rw [hcomm] at hcost
      linarith [hW₁_diff 0, hW₁_diff 1, hW₁_diff 2, hW₁_diff 3, htri1, htri3, hcost, hD_W₁]

/-! ### Main exceptional-vertex estimate and elimination theorem -/

/-- Uniform negative cross-term quadratic form bound at every exceptional vertex. -/
theorem exceptional_vertex_main.{u} {q₀ h : ℝ} (hq₀ : q₀ ∈ Set.Ioo (1 / Real.sqrt 2) (3 / 4))
    (hh : h ∈ Set.Ioo 0 (Real.pi / 4)) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {θ : V → Real.Angle} {ρ α β η : ℝ},
      IsEquilibrium G θ → IsClustered θ h ρ α β → 3 / 4 - η ≤ connectivity G →
        η ∈ Set.Icc 0 τ₀ → ρ ∈ Set.Icc 0 τ₀ → α ∈ Set.Icc 0 τ₀ → β ∈ Set.Icc 0 τ₀ →
        ∀ u ∈ exceptionalSet θ h, ∃ z : ℂ, ‖z‖ = 1 ∧
          ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
            adjWeight G u v * Real.Angle.cos (θ v - θ u) *
              ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 ≤
            -(idealKappa q₀ h * (Fintype.card V : ℝ)) / 2 := by
  have hh_pos : 0 < h := hh.1
  have hh_pi : h < Real.pi / 4 := hh.2
  have hh_lt_one : h < 1 := lt_trans hh_pi (by linarith [Real.pi_lt_four])
  have hκ_pos : 0 < idealKappa q₀ h := idealKappa_pos
  let τ₀ : ℝ :=
    min (h / 2) (min ((3 / 4 - q₀) / 10) (min (1 - h) (idealKappa q₀ h / 92)))
  have hτ₀_pos : 0 < τ₀ :=
    lt_min (half_pos hh_pos) (lt_min (by linarith [hq₀.2])
      (lt_min (by linarith) (by positivity)))
  refine ⟨τ₀, hτ₀_pos, ?_⟩
  intro V _ G _ θ ρ α β η heq hclust hμ hη hρ hα hβ u hu
  classical
  have : Nonempty V := ⟨u⟩
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hτ₀_h2 : τ₀ ≤ h / 2 := min_le_left _ _
  have hτ₀_q0 : τ₀ ≤ (3 / 4 - q₀) / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀_1h : τ₀ ≤ 1 - h :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₀_κ : τ₀ ≤ idealKappa q₀ h / 92 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let φ : Real.Angle := θ u - ((bulkMeanOffset θ h : ℝ) : Real.Angle)
  have hφ_sep : ∀ j : ZMod 4, h / 2 ≤ ‖φ - quarterTurn j‖ := by
    intro j
    have hu_j : h < ‖θ u - quarterTurn j‖ := mem_exceptionalSet.mp hu j
    have htbar : |bulkMeanOffset θ h| ≤ h / 2 :=
      (isClustered_abs_bulkMeanOffset_le hclust).trans (hα.2.trans hτ₀_h2)
    have hdecomp : θ u - quarterTurn j =
        (φ - quarterTurn j) + ((bulkMeanOffset θ h : ℝ) : Real.Angle) := by
      dsimp [φ]; abel
    have htri : ‖θ u - quarterTurn j‖ ≤
        ‖φ - quarterTurn j‖ + ‖((bulkMeanOffset θ h : ℝ) : Real.Angle)‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    have hcoe := norm_coe_angle_eq_abs (htbar.trans (by linarith [Real.pi_pos]))
    linarith
  let W : ZMod 4 → ℝ := fun j ↦ n⁻¹ * ∑ v ∈ clusterSet θ h j, adjWeight G u v
  have hW_mem : ∀ j : ZMod 4, W j ∈ Set.Icc (0 : ℝ) (1 / 4 + ρ) := by
    intro j
    refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun v _ ↦ adjWeight_nonneg G u v), ?_⟩
    have hsum_le : ∑ v ∈ clusterSet θ h j, adjWeight G u v ≤ ((clusterSet θ h j).card : ℝ) := by
      calc ∑ v ∈ clusterSet θ h j, adjWeight G u v
          ≤ ∑ _v ∈ clusterSet θ h j, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ adjWeight_le_one G u v
        _ = ((clusterSet θ h j).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : ((clusterSet θ h j).card : ℝ) ≤ (1 / 4 + ρ) * n :=
      isClustered_clusterSet_card_le hclust j
    calc n⁻¹ * ∑ v ∈ clusterSet θ h j, adjWeight G u v
        ≤ n⁻¹ * ((1 / 4 + ρ) * n) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hcard_le) (inv_nonneg.mpr hn_pos.le)
      _ = 1 / 4 + ρ := by rw [← mul_assoc, mul_comm n⁻¹, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
  have hW_sum_lb : 3 / 4 - η - β ≤ ∑ j : ZMod 4, W j := by
    have hW_bulk : ∑ j : ZMod 4, W j = n⁻¹ * ∑ v ∈ bulkSet θ h, adjWeight G u v := by
      dsimp [W]; rw [← Finset.mul_sum, ← sum_over_bulkSet hh_pi]
    have hu_not_B : u ∉ bulkSet θ h := mem_exceptionalSet_iff_not_mem_bulkSet.mp hu
    have hbulk_loop : ∑ v ∈ bulkSet θ h, adjWeight G u v =
        ∑ v ∈ bulkSet θ h, loopAdjWeight G u v := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : u ≠ v := fun h_eq ↦ hu_not_B (h_eq ▸ hv)
      exact (loopAdjWeight_eq_adjWeight_of_ne G huv).symm
    have huniv_loop : (3 / 4 - η) * n ≤ ∑ v : V, loopAdjWeight G u v := by
      have h1 := sum_one_sub_loopAdjWeight_le G hμ u
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      change n - ∑ v : V, loopAdjWeight G u v ≤ (1 - (3 / 4 - η)) * n at h1
      linarith
    have hexc_loop : ∑ v ∈ exceptionalSet θ h, loopAdjWeight G u v ≤ β * n := by
      calc ∑ v ∈ exceptionalSet θ h, loopAdjWeight G u v
          ≤ ∑ _v ∈ exceptionalSet θ h, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ loopAdjWeight_le_one G u v
        _ = ((exceptionalSet θ h).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ β * n := isClustered_exceptionalSet_card_le hclust
    have hsplit := sum_univ_eq_bulkSet_add_exceptionalSet θ h (fun v ↦ loopAdjWeight G u v)
    have hbulk_lb : (3 / 4 - η - β) * n ≤ ∑ v ∈ bulkSet θ h, adjWeight G u v := by linarith
    rw [hW_bulk]
    calc 3 / 4 - η - β
        = n⁻¹ * ((3 / 4 - η - β) * n) := by
            rw [← mul_assoc, mul_comm n⁻¹, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
      _ ≤ n⁻¹ * ∑ v ∈ bulkSet θ h, adjWeight G u v :=
            mul_le_mul_of_nonneg_left hbulk_lb (inv_nonneg.mpr hn_pos.le)
  have hW_bal : |∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ)| ≤ α + β := by
    have heq0 : ∑ v : V, adjWeight G u v * Real.Angle.sin (θ v - θ u) = 0 := by
      have h0 := (isEquilibrium_def G θ).mp heq u
      have hneg : ∑ v : V, adjWeight G u v * Real.Angle.sin (θ v - θ u) =
          -(∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [show θ v - θ u = -(θ u - θ v) by abel, Real.Angle.sin_neg]; ring
      linarith
    have hsplit_eq := sum_univ_eq_bulkSet_add_exceptionalSet θ h
      (fun v ↦ adjWeight G u v * Real.Angle.sin (θ v - θ u))
    rw [sum_over_bulkSet hh_pi] at hsplit_eq
    have hdiff_id : ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.sin (quarterTurn j - φ) =
        (∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * (Real.Angle.sin (quarterTurn j - φ) - Real.Angle.sin (θ v - θ u))) -
        ∑ v ∈ exceptionalSet θ h, adjWeight G u v * Real.Angle.sin (θ v - θ u) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    have herr1 : |∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * (Real.Angle.sin (quarterTurn j - φ) - Real.Angle.sin (θ v - θ u))| ≤
        α * n := by
      calc |∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
            adjWeight G u v * (Real.Angle.sin (quarterTurn j - φ) - Real.Angle.sin (θ v - θ u))|
          ≤ ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
              |adjWeight G u v *
                (Real.Angle.sin (quarterTurn j - φ) - Real.Angle.sin (θ v - θ u))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j, |centeredOffset θ h v| := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
            rw [abs_mul, abs_of_nonneg (adjWeight_nonneg G u v)]
            have hrel : θ v - θ u =
                (quarterTurn j - φ) + ((centeredOffset θ h v : ℝ) : Real.Angle) := by
              rw [theta_eq_quarterTurn_add_centeredOffset hh_pi hv]; dsimp [φ]; abel
            have hsin_d : |Real.Angle.sin (quarterTurn j - φ) - Real.Angle.sin (θ v - θ u)| ≤
                |centeredOffset θ h v| := by
              rw [hrel, abs_sub_comm]; exact abs_sin_add_coe_sub_le _ _
            nlinarith [adjWeight_nonneg G u v, adjWeight_le_one G u v,
              abs_nonneg (centeredOffset θ h v)]
        _ = ∑ v ∈ bulkSet θ h, |centeredOffset θ h v| := (sum_over_bulkSet hh_pi _).symm
        _ ≤ α * ((bulkSet θ h).card : ℝ) := isClustered_sum_abs_centeredOffset_le hclust
        _ ≤ α * n := mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.card_le_univ _)) hα.1
    have herr2 : |∑ v ∈ exceptionalSet θ h, adjWeight G u v * Real.Angle.sin (θ v - θ u)| ≤
        β * n := by
      calc |∑ v ∈ exceptionalSet θ h, adjWeight G u v * Real.Angle.sin (θ v - θ u)|
          ≤ ∑ v ∈ exceptionalSet θ h, |adjWeight G u v * Real.Angle.sin (θ v - θ u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ exceptionalSet θ h, (1 : ℝ) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (adjWeight_nonneg G u v)]
            have hsin1 : |Real.Angle.sin (θ v - θ u)| ≤ 1 := by
              rw [← Real.Angle.sin_toReal]; exact Real.abs_sin_le_one _
            nlinarith [adjWeight_nonneg G u v, adjWeight_le_one G u v,
              abs_nonneg (Real.Angle.sin (θ v - θ u))]
        _ = ((exceptionalSet θ h).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ β * n := isClustered_exceptionalSet_card_le hclust
    have hsum_abs : |∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.sin (quarterTurn j - φ)| ≤ (α + β) * n := by
      rw [hdiff_id]; exact (abs_sub _ _).trans (by linarith)
    have hfactor : ∑ j : ZMod 4, W j * Real.Angle.sin (quarterTurn j - φ) =
        n⁻¹ * ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.sin (quarterTurn j - φ) := by
      dsimp [W]
      simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc n⁻¹ * |∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.sin (quarterTurn j - φ)|
        ≤ n⁻¹ * ((α + β) * n) := mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hn_pos.le)
      _ = α + β := by rw [← mul_assoc, mul_comm n⁻¹, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
  obtain ⟨W', hW'_mem, hW'_bal, hW'_cost⟩ :=
    exists_balanced_weights φ W hρ.1 hW_mem hW_bal
  have hW'_sum : q₀ ≤ ∑ j : ZMod 4, W' j := by
    have hdiff_sum : ∑ j : ZMod 4, W j - ∑ j : ZMod 4, W' j ≤ ∑ j : ZMod 4, |W j - W' j| := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
    linarith [hW_sum_lb, hW'_cost, hdiff_sum, hη.2, hρ.2, hα.2, hβ.2, hτ₀_q0]
  obtain ⟨z, hz_norm, hz_ideal⟩ :=
    idealKappa_spec hq₀.1 hh_pos φ W' hφ_sep hW'_mem hW'_sum hW'_bal
  refine ⟨z, hz_norm, ?_⟩
  let S_act : ℝ := n⁻¹ * ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
    adjWeight G u v * Real.Angle.cos (θ v - θ u) *
      ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2
  let S_mid : ℝ := ∑ j : ZMod 4, W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2
  let S_id : ℝ := ∑ j : ZMod 4, W' j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2
  have hdiff_id : |S_mid - S_id| ≤ 16 * ρ + 8 * α + 8 * β := by
    dsimp [S_mid, S_id]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : ZMod 4, (W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 -
            W' j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2)|
        ≤ ∑ j : ZMod 4, |W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 -
            W' j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ZMod 4, 4 * |W j - W' j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hfac : W j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 -
              W' j * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 =
              (W j - W' j) * (Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖z - iPow j‖)]
          have hcos1 : |Real.Angle.cos (quarterTurn j - φ)| ≤ 1 := by
            rw [← Real.Angle.cos_toReal]; exact Real.abs_cos_le_one _
          have hnsq4 := norm_z_sub_iPow_sq_le hz_norm j
          have hprod : |Real.Angle.cos (quarterTurn j - φ)| * ‖z - iPow j‖ ^ 2 ≤ 4 := by
            nlinarith [abs_nonneg (Real.Angle.cos (quarterTurn j - φ)), sq_nonneg ‖z - iPow j‖]
          nlinarith [abs_nonneg (W j - W' j)]
      _ = 4 * ∑ j : ZMod 4, |W j - W' j| := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (4 * ρ + 2 * (α + β)) := mul_le_mul_of_nonneg_left hW'_cost (by norm_num)
      _ = 16 * ρ + 8 * α + 8 * β := by ring
  have hS_mid_eq : S_mid = n⁻¹ * ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
      adjWeight G u v * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2 := by
    dsimp [S_mid, W]
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  have hdiff_act : |S_act - S_mid| ≤ 14 * α := by
    rw [hS_mid_eq]; dsimp [S_act]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← Finset.sum_sub_distrib]
    have hsum_le : |∑ j : ZMod 4, (∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.cos (θ v - θ u) *
            ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 -
          ∑ v ∈ clusterSet θ h j,
            adjWeight G u v * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2)| ≤
        14 * (α * n) := by
      calc |∑ j : ZMod 4, (∑ v ∈ clusterSet θ h j,
              adjWeight G u v * Real.Angle.cos (θ v - θ u) *
                ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 -
              ∑ v ∈ clusterSet θ h j,
                adjWeight G u v * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2)|
          ≤ ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
              |adjWeight G u v * Real.Angle.cos (θ v - θ u) *
                ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 -
              adjWeight G u v * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j, 14 * |centeredOffset θ h v| := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
            have htv_le : |centeredOffset θ h v| ≤ 1 := by
              rw [centeredOffset_def]
              have hxv := abs_clusterOffset_le_of_mem_bulkSet (clusterSet_subset_bulkSet θ h j hv)
              have htb := (isClustered_abs_bulkMeanOffset_le hclust).trans (hα.2.trans hτ₀_1h)
              exact (abs_sub _ _).trans (by linarith)
            have hrel : θ v - θ u =
                (quarterTurn j - φ) + ((centeredOffset θ h v : ℝ) : Real.Angle) := by
              rw [theta_eq_quarterTurn_add_centeredOffset hh_pi hv]; dsimp [φ]; abel
            have hcos_d : |Real.Angle.cos (θ v - θ u) - Real.Angle.cos (quarterTurn j - φ)| ≤
                |centeredOffset θ h v| := by
              rw [hrel]; exact abs_cos_add_coe_sub_le _ _
            have hnorm_d := abs_norm_z_sub_iPow_pert_sq_sub_le hz_norm j htv_le
            have hnorm_a1 := norm_z_sub_iPow_pert_sq_le hz_norm j htv_le
            have hcos2 : |Real.Angle.cos (quarterTurn j - φ)| ≤ 1 := by
              rw [← Real.Angle.cos_toReal]; exact Real.abs_cos_le_one _
            set c₁ := Real.Angle.cos (θ v - θ u)
            set c₂ := Real.Angle.cos (quarterTurn j - φ)
            set a₁ := ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2
            set a₂ := ‖z - iPow j‖ ^ 2
            have ha1_nonneg : 0 ≤ a₁ := sq_nonneg _
            have hsplit : adjWeight G u v * c₁ * a₁ - adjWeight G u v * c₂ * a₂ =
                adjWeight G u v * ((c₁ - c₂) * a₁ + c₂ * (a₁ - a₂)) := by ring
            rw [hsplit, abs_mul, abs_of_nonneg (adjWeight_nonneg G u v)]
            have hinner : |(c₁ - c₂) * a₁ + c₂ * (a₁ - a₂)| ≤ 14 * |centeredOffset θ h v| := by
              calc |(c₁ - c₂) * a₁ + c₂ * (a₁ - a₂)|
                  ≤ |(c₁ - c₂) * a₁| + |c₂ * (a₁ - a₂)| := abs_add_le _ _
                _ = |c₁ - c₂| * a₁ + |c₂| * |a₁ - a₂| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg ha1_nonneg]
                _ ≤ |centeredOffset θ h v| * 9 + 1 * (5 * |centeredOffset θ h v|) :=
                    add_le_add
                      (mul_le_mul hcos_d hnorm_a1 ha1_nonneg (abs_nonneg _))
                      (mul_le_mul hcos2 hnorm_d (abs_nonneg _) zero_le_one)
                _ = 14 * |centeredOffset θ h v| := by ring
            nlinarith [adjWeight_nonneg G u v, adjWeight_le_one G u v,
              abs_nonneg (centeredOffset θ h v)]
        _ = 14 * ∑ v ∈ bulkSet θ h, |centeredOffset θ h v| := by
            rw [← sum_over_bulkSet hh_pi, ← Finset.mul_sum]
        _ ≤ 14 * (α * ((bulkSet θ h).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (isClustered_sum_abs_centeredOffset_le hclust) (by norm_num)
        _ ≤ 14 * (α * n) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ _)) hα.1)
            (by norm_num)
    calc n⁻¹ * |∑ j : ZMod 4, (∑ v ∈ clusterSet θ h j,
            adjWeight G u v * Real.Angle.cos (θ v - θ u) *
              ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 -
            ∑ v ∈ clusterSet θ h j,
              adjWeight G u v * Real.Angle.cos (quarterTurn j - φ) * ‖z - iPow j‖ ^ 2)|
        ≤ n⁻¹ * (14 * (α * n)) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = 14 * α := by
          rw [show 14 * (α * n) = (14 * α) * n by ring, ← mul_assoc, mul_comm n⁻¹, mul_assoc,
            inv_mul_cancel₀ hn_ne, mul_one]
  have hS_act_le : S_act ≤ -(idealKappa q₀ h) / 2 := by
    have htri : S_act ≤ S_id + |S_act - S_mid| + |S_mid - S_id| := by
      linarith [le_abs_self (S_act - S_mid), le_abs_self (S_mid - S_id)]
    have hid : S_id ≤ -(idealKappa q₀ h) := hz_ideal
    linarith [hρ.2, hα.2, hβ.2, hτ₀_κ]
  have hmul := mul_le_mul_of_nonneg_left hS_act_le hn_pos.le
  have hcancel : n * S_act = ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
      adjWeight G u v * Real.Angle.cos (θ v - θ u) *
        ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 := by
    dsimp [S_act]; rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  rw [hcancel] at hmul
  linarith

/-- Elimination of exceptional vertices and bulk phase perturbations for Kuramoto local minima
near connectivity `3 / 4`. -/
theorem eliminate_exceptional_vtx_and_perturbation.{u} :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ Real.pi / 4 ∧ ∀ {h : ℝ}, h ∈ Set.Ioo 0 h₀ →
      ∃ τ : ℝ, 0 < τ ∧ ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {θ : V → Real.Angle} {ρ α β η : ℝ},
        IsLocalMin (kuramotoEnergy G) θ → IsClustered θ h ρ α β → 3 / 4 - η ≤ connectivity G →
          η ∈ Set.Icc 0 τ → ρ ∈ Set.Icc 0 τ → α ∈ Set.Icc 0 τ → β ∈ Set.Icc 0 τ →
          exceptionalSet θ h = ∅ ∧ ∀ v ∈ bulkSet θ h, centeredOffset θ h v = 0 := by
  obtain ⟨h₀, c, C, hh₀_pos, hh₀_le, hc_pos, hC_pos, hbulk⟩ := bulk_bound_main.{u}
  let q₀ : ℝ := (1 / Real.sqrt 2 + 3 / 4) / 2
  have hq₀ : q₀ ∈ Set.Ioo (1 / Real.sqrt 2) (3 / 4) := by
    have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq : (1 / Real.sqrt 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [div_pow, one_pow, hr2_sq]; norm_num
    have hlt : 1 / Real.sqrt 2 < 3 / 4 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    exact ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩
  refine ⟨h₀, hh₀_pos, hh₀_le, ?_⟩
  intro h hh
  have hh_pi : h < Real.pi / 4 := lt_of_lt_of_le hh.2 hh₀_le
  obtain ⟨τ₀, hτ₀_pos, hexcept⟩ := exceptional_vertex_main.{u} hq₀ ⟨hh.1, hh_pi⟩
  let κ : ℝ := idealKappa q₀ h
  have hκ_pos : 0 < κ := idealKappa_pos
  let τ : ℝ := min τ₀ (min (c / (4 * C)) (κ / (2 * (C + 4))))
  have hτ_pos : 0 < τ :=
    lt_min hτ₀_pos (lt_min (by positivity) (by positivity))
  refine ⟨τ, hτ_pos, ?_⟩
  intro V _ G _ θ ρ α β η hmin hclust hμ hη hρ hα hβ
  classical
  by_cases hemp : IsEmpty V
  · exact ⟨Finset.eq_empty_of_isEmpty _, fun v hv ↦ False.elim (hemp.false v)⟩
  · have : Nonempty V := not_isEmpty_iff.mp hemp
    let n : ℝ := Fintype.card V
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hτ_τ₀ : τ ≤ τ₀ := min_le_left _ _
    have hτ_c : τ ≤ c / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
    have hτ_κ : τ ≤ κ / (2 * (C + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    let E : Finset V := exceptionalSet θ h
    let B : Finset V := bulkSet θ h
    let β_act : ℝ := (E.card : ℝ) / n
    have hβ_act_nonneg : 0 ≤ β_act := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hβ_act_le_β : β_act ≤ β := by
      rw [div_le_iff₀ hn_pos]; exact isClustered_exceptionalSet_card_le hclust
    have hβ_act_mem : β_act ∈ Set.Icc 0 τ₀ :=
      ⟨hβ_act_nonneg, hβ_act_le_β.trans (hβ.2.trans hτ_τ₀)⟩
    have hE_card : (E.card : ℝ) = β_act * n := by
      dsimp [β_act]; rw [div_mul_cancel₀ _ hn_ne]
    have hclust_act : IsClustered θ h ρ α β_act :=
      ⟨hclust.1, hclust.2.1, hclust.2.2.1, hβ_act_nonneg, hclust.2.2.2.2.1,
        hclust.2.2.2.2.2.1, by change (E.card : ℝ) ≤ β_act * n; linarith [hE_card]⟩
    have heq : IsEquilibrium G θ := isEquilibrium_of_isLocalMin G hmin
    have h2nd : IsSecondOrderStable G θ := isSecondOrderStable_of_isLocalMin G hmin
    have hexcept_choice : ∀ u : V, u ∈ E → ∃ z : ℂ, ‖z‖ = 1 ∧
        ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.cos (θ v - θ u) *
            ‖z - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 ≤
          -(κ * n) / 2 :=
      fun u hu ↦ hexcept heq hclust_act hμ
        ⟨hη.1, hη.2.trans hτ_τ₀⟩ ⟨hρ.1, hρ.2.trans hτ_τ₀⟩
        ⟨hα.1, hα.2.trans hτ_τ₀⟩ hβ_act_mem u hu
    let F : V → ℂ := fun v ↦
      if hv : v ∈ E then Classical.choose (hexcept_choice v hv) else bulkTestFunc θ h v
    have hF_E_norm : ∀ u ∈ E, ‖F u‖ = 1 := by
      intro u hu; dsimp [F]; rw [dite_eq_left hu]
      exact (Classical.choose_spec (hexcept_choice u hu)).1
    have hF_E_bound : ∀ u ∈ E,
        ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
          adjWeight G u v * Real.Angle.cos (θ v - θ u) *
            ‖F u - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 ≤
          -(κ * n) / 2 := by
      intro u hu; dsimp [F]; rw [dite_eq_left hu]
      exact (Classical.choose_spec (hexcept_choice u hu)).2
    have hF_B : ∀ v ∈ B, F v = bulkTestFunc θ h v := by
      intro v hv
      have hvE : v ∉ E :=
        fun hmem ↦ Finset.disjoint_left.mp (disjoint_bulkSet_exceptionalSet θ h) hv hmem
      dsimp [F]; rw [dite_eq_right hvE]
    have hQ_BB : quadForm G θ B B F ≤
        (-c + C * ρ + C * η) * n ^ 2 * bulkSigma θ h ^ 2 + C * n ^ 2 * α * β_act := by
      have heq_BB : quadForm G θ B B F = quadForm G θ B B (bulkTestFunc θ h) := by
        rw [quadForm_def, quadForm_def]
        exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
          rw [hF_B u hu, hF_B v hv]
      rw [heq_BB]; exact hbulk hh heq hclust_act hη.1 hμ
    have hQ_EB : quadForm G θ E B F ≤ -((κ / 2) * β_act * n ^ 2) := by
      rw [quadForm_def]
      calc ∑ u ∈ E, ∑ v ∈ B, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2
          = ∑ u ∈ E, ∑ j : ZMod 4, ∑ v ∈ clusterSet θ h j,
              adjWeight G u v * Real.Angle.cos (θ v - θ u) *
                ‖F u - iPow j * (1 + Complex.I * (centeredOffset θ h v : ℂ))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [sum_over_bulkSet hh_pi]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
            rw [hF_B v (clusterSet_subset_bulkSet θ h j hv),
              bulkTestFunc_eq_of_mem_clusterSet hh_pi hv,
              show θ u - θ v = -(θ v - θ u) by abel, Real.Angle.cos_neg]
        _ ≤ ∑ _u ∈ E, (-(κ * n) / 2) := Finset.sum_le_sum hF_E_bound
        _ = (E.card : ℝ) * (-(κ * n) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = -((κ / 2) * β_act * n ^ 2) := by rw [hE_card]; ring
    have hQ_EE : quadForm G θ E E F ≤ 4 * β_act ^ 2 * n ^ 2 := by
      rw [quadForm_def]
      calc ∑ u ∈ E, ∑ v ∈ E, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2
          ≤ ∑ _u ∈ E, ∑ _v ∈ E, (4 : ℝ) := by
            refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
            have hcos : Real.Angle.cos (θ u - θ v) ≤ 1 := by
              rw [← Real.Angle.cos_toReal]; exact Real.cos_le_one _
            have hnorm : ‖F u - F v‖ ≤ 2 := by
              calc ‖F u - F v‖ ≤ ‖F u‖ + ‖F v‖ := norm_sub_le _ _
                _ = 1 + 1 := by rw [hF_E_norm u hu, hF_E_norm v hv]
                _ = 2 := by norm_num
            have hnsq : ‖F u - F v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (F u - F v)]
            have hw0 := adjWeight_nonneg G u v
            have hw1 := adjWeight_le_one G u v
            have h1 : adjWeight G u v * Real.Angle.cos (θ u - θ v) ≤ 1 := by
              nlinarith [Real.Angle.cos_toReal (θ u - θ v),
                Real.neg_one_le_cos (θ u - θ v).toReal]
            nlinarith [sq_nonneg ‖F u - F v‖]
        _ = (E.card : ℝ) * ((E.card : ℝ) * 4) := by simp_rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * β_act ^ 2 * n ^ 2 := by rw [hE_card]; ring
    have hQ_decomp : quadForm G θ Finset.univ Finset.univ F =
        quadForm G θ B B F + 2 * quadForm G θ B E F + quadForm G θ E E F := by
      have hunion : (Finset.univ : Finset V) = B ∪ E := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_union, true_iff, B, E]
        by_cases hv : v ∈ bulkSet θ h
        · exact Or.inl hv
        · exact Or.inr (mem_exceptionalSet_iff_not_mem_bulkSet.mpr hv)
      have hdisj : Disjoint B E := disjoint_bulkSet_exceptionalSet θ h
      rw [hunion, quadForm_union_left G θ hdisj F, quadForm_union_right G θ hdisj F,
        quadForm_union_right G θ hdisj F, quadForm_symm G θ E B F]
      ring
    have hQ_nonneg : 0 ≤ quadForm G θ Finset.univ Finset.univ F :=
      quadForm_univ_nonneg_of_isSecondOrderStable G h2nd F
    have hQ_BE : quadForm G θ B E F = quadForm G θ E B F := quadForm_symm G θ B E F
    have hQ_ub : 0 ≤ (-c + C * ρ + C * η) * n ^ 2 * bulkSigma θ h ^ 2 +
        (C * α - κ + 4 * β_act) * β_act * n ^ 2 := by
      linarith [hQ_nonneg, hQ_decomp, hQ_BB, hQ_BE, hQ_EB, hQ_EE]
    have hcoef1_neg : -c + C * ρ + C * η < 0 := by
      have h1 : C * ρ ≤ C * (c / (4 * C)) := mul_le_mul_of_nonneg_left (hρ.2.trans hτ_c) hC_pos.le
      have h2 : C * η ≤ C * (c / (4 * C)) := mul_le_mul_of_nonneg_left (hη.2.trans hτ_c) hC_pos.le
      have h3 : C * (c / (4 * C)) = c / 4 := by field_simp [hC_pos.ne']
      linarith
    have hcoef2_neg : C * α - κ + 4 * β_act < 0 := by
      have hC4_pos : 0 < C + 4 := by linarith
      have h1 : C * α ≤ C * (κ / (2 * (C + 4))) :=
        mul_le_mul_of_nonneg_left (hα.2.trans hτ_κ) hC_pos.le
      have h2 : 4 * β_act ≤ 4 * (κ / (2 * (C + 4))) :=
        mul_le_mul_of_nonneg_left (hβ_act_le_β.trans (hβ.2.trans hτ_κ)) (by norm_num)
      have h3 : (C + 4) * (κ / (2 * (C + 4))) = κ / 2 := by field_simp [hC4_pos.ne']
      linarith
    have hterm1_nonpos : (-c + C * ρ + C * η) * n ^ 2 * bulkSigma θ h ^ 2 ≤ 0 := by
      have hpos : 0 ≤ n ^ 2 * bulkSigma θ h ^ 2 := mul_nonneg (sq_nonneg n) (sq_nonneg _)
      nlinarith
    have hterm2_nonpos : (C * α - κ + 4 * β_act) * β_act * n ^ 2 ≤ 0 := by
      have hpos : 0 ≤ β_act * n ^ 2 := mul_nonneg hβ_act_nonneg (sq_nonneg n)
      nlinarith
    have hσ_zero : bulkSigma θ h = 0 := by
      have hprod : ((-c + C * ρ + C * η) * n ^ 2) * bulkSigma θ h ^ 2 = 0 := by linarith
      have hne1 : (-c + C * ρ + C * η) * n ^ 2 ≠ 0 :=
        mul_ne_zero hcoef1_neg.ne (pow_ne_zero 2 hn_ne)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hne1)
    have hβ_zero : β_act = 0 := by
      have hprod : ((C * α - κ + 4 * β_act) * n ^ 2) * β_act = 0 := by linarith
      have hne2 : (C * α - κ + 4 * β_act) * n ^ 2 ≠ 0 :=
        mul_ne_zero hcoef2_neg.ne (pow_ne_zero 2 hn_ne)
      exact (mul_eq_zero.mp hprod).resolve_left hne2
    refine ⟨?_, (bulkSigma_eq_zero_iff θ h).mp hσ_zero⟩
    rw [hβ_zero, zero_mul] at hE_card
    exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hE_card)

end Papers.arxiv_2608_20010
