module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.GallaiUpper
public import Papers.arxiv_2604_23330.GallaiLowerBase
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gallai-Type Lower Bound (Theorem 3.3, Claim 3.5 Disproof, and Case-1 Repair)

This module proves:
* Exact incidence identities `wPt_affine_eq`, `wPt_mem_edges`, `uPt_mem_greens` for `w_k`, `u_k`.
* The first half of Claim 3.5 (`not_one_line_pierces_green`, `main.tex:379`) and the explicit
  disproof of its literal second half (`paperNineGonFamily_pierceable_by_two`,
  `not_claim_2missing_literal`, `main.tex:378-380`).
* Non-2-pierceability (`repairedNineGonFamily_not_pierceable_by_two`) and 3-pierceability
  (`repairedNineGonFamily_pierceable_by_three`) of the Case-1 repaired family
  `repairedNineGonFamily`, establishing **Theorem 3.3** (`thm_3lines_necessary`,
  `main.tex:281-284`).

## Main results

* `wPt_affine_eq`, `wPt_mem_edges`, `uPt_mem_greens`: incidence identities (`main.tex:352`).
* `not_one_line_pierces_green`: no single line pierces all 9 green segments (`main.tex:379`).
* `paperNineGonFamily_pierceable_by_two`, `not_claim_2missing_literal`: disproof of literal
  Claim 3.5 (`lem:2missing`, `main.tex:378-380`).
* `repairedNineGonFamily_not_pierceable_by_two`, `repairedNineGonFamily_pierceable_by_three`:
  repaired Claim 3.5 and 3-line upper bound for `repairedNineGonFamily`.
* `thm_3lines_necessary`: Theorem 3.3 (`thm:3lines_necessary`, `main.tex:281-284`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_23330

/-! ### Exact incidence identities for `wPt` and `uPt` (`main.tex:352`) -/

/-- Exact affine combinations expressing `wPt k` on both supporting lines
`line(p_{k-1}, p_k)` and `line(p_{k+1}, p_{k+2})`. -/
theorem wPt_affine_eq (k : Fin 9) :
    wPt k = (1 + ngLam) • ngPt k - ngLam • ngPt (k - 1) ∧
    wPt k = (1 + ngLam) • ngPt (k + 1) - ngLam • ngPt (k + 2) := by
  have hrel : ∀ m : Fin 9,
      ngPt (m - 1) + ngPt (m + 1) = (2 * Real.cos (2 * Real.pi / 9)) • ngPt m := by
    intro m
    set α : ℝ := 2 * Real.pi / 9 * (m.val : ℝ)
    set θ : ℝ := 2 * Real.pi / 9
    have hm_sub : ngPt (m - 1) = circlePt (α - θ) := by
      have heq : 2 * Real.pi / 9 * ((m.val + 8 : ℕ) : ℝ) = α - θ + 2 * Real.pi := by
        dsimp [α, θ]; push_cast; ring
      have hmod : (m - 1 : Fin 9) = ⟨(m.val + 8) % 9, Nat.mod_lt _ (by decide)⟩ := by
        fin_cases m <;> decide
      rw [hmod, ← ngPt_angle_eq, heq]
      apply pt_ext <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hm_add : ngPt (m + 1) = circlePt (α + θ) := by
      have heq : 2 * Real.pi / 9 * ((m.val + 1 : ℕ) : ℝ) = α + θ := by
        dsimp [α, θ]; push_cast; ring
      have hmod : (m + 1 : Fin 9) = ⟨(m.val + 1) % 9, Nat.mod_lt _ (by decide)⟩ := by
        fin_cases m <;> decide
      rw [hmod, ← ngPt_angle_eq, heq]
    rw [hm_sub, hm_add]
    apply pt_ext <;> simp only [ngPt_eq_circlePt, circlePt_coord0, circlePt_coord1,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, α, θ] <;> ring
  have hc : 2 * Real.cos (2 * Real.pi / 9) ≠ 0 := by
    have := cos_two_pi_div_nine_pos; linarith
  have hlam : ngLam * (2 * Real.cos (2 * Real.pi / 9)) = 1 := by
    rw [ngLam_eq, one_div_mul_cancel hc]
  constructor
  · have h1 := hrel k
    have h2 : ngPt (k + 1) = (2 * Real.cos (2 * Real.pi / 9)) • ngPt k - ngPt (k - 1) :=
      eq_sub_of_add_eq' h1
    rw [wPt_eq, h2, smul_add, smul_sub, smul_smul, hlam, one_smul, add_smul, one_smul]
    abel
  · have h1 := hrel (k + 1)
    have hsub : (k + 1 : Fin 9) - 1 = k := (by decide : ∀ x : Fin 9, x + 1 - 1 = x) k
    have hadd : (k + 1 : Fin 9) + 1 = k + 2 := (by decide : ∀ x : Fin 9, x + 1 + 1 = x + 2) k
    rw [hsub, hadd] at h1
    have h2 : ngPt k = (2 * Real.cos (2 * Real.pi / 9)) • ngPt (k + 1) - ngPt (k + 2) :=
      eq_sub_of_add_eq h1
    rw [wPt_eq, h2, smul_add, smul_sub, smul_smul, hlam, one_smul, add_smul, one_smul]
    abel

/-- `wPt k` lies on both supporting lines `line(p_{k-1}, p_k)` and `line(p_{k+1}, p_{k+2})`
(`main.tex:352`). -/
theorem wPt_mem_edges (k : Fin 9) :
    wPt k ∈ (Line2D.ofPoints (ngPt (k - 1)) (ngPt k)
      (fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide))).toSet ∧
    wPt k ∈ (Line2D.ofPoints (ngPt (k + 1)) (ngPt (k + 2))
      (fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide))).toSet := by
  obtain ⟨hw1, hw2⟩ := wPt_affine_eq k
  let ℓ₁ := Line2D.ofPoints (ngPt (k - 1)) (ngPt k)
    (fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide))
  let ℓ₂ := Line2D.ofPoints (ngPt (k + 1)) (ngPt (k + 2))
    (fun h ↦ absurd (ngPt_injective h) (by fin_cases k <;> decide))
  change wPt k ∈ ℓ₁.toSet ∧ wPt k ∈ ℓ₂.toSet
  constructor
  · rw [Line2D.mem_toSet_iff_eval]
    have hcomb : wPt k = (1 - (1 + ngLam)) • ngPt (k - 1) + (1 + ngLam) • ngPt k := by
      rw [hw1]; module
    rw [hcomb, Line2D.eval_affine_comb]
    have hL : ℓ₁.eval (ngPt (k - 1)) = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints _)
    have hR : ℓ₁.eval (ngPt k) = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring
  · rw [Line2D.mem_toSet_iff_eval]
    have hcomb : wPt k = (1 - (-ngLam)) • ngPt (k + 1) + (-ngLam) • ngPt (k + 2) := by
      rw [hw2]; module
    rw [hcomb, Line2D.eval_affine_comb]
    have hL : ℓ₂.eval (ngPt (k + 1)) = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.left_mem_ofPoints _)
    have hR : ℓ₂.eval (ngPt (k + 2)) = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring

/-- `uPt k` lies in the open interiors of both green segments `g_{k+2}` and `g_{k+4}`
(`main.tex:352`). -/
theorem uPt_mem_greens (k : Fin 9) :
    uPt k ∈ (greenSeg (k + 2)).toOpenSet ∧ uPt k ∈ (greenSeg (k + 4)).toOpenSet := by
  have hpi := Real.pi_pos
  have hs1 : 0 < Real.sin (Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs5 : 0 < Real.sin (5 * Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsum_pos : 0 < Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9) := by linarith
  have hsum_eq : Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9) =
      2 * Real.sin (Real.pi / 3) * Real.cos (2 * Real.pi / 9) := by
    have h5 : 5 * Real.pi / 9 = Real.pi / 3 + 2 * Real.pi / 9 := by ring
    have h1 : Real.pi / 9 = Real.pi / 3 - 2 * Real.pi / 9 := by ring
    rw [h5, h1, Real.sin_add, Real.sin_sub]; ring
  have hsin_prod : Real.sin (Real.pi / 9) * Real.cos (5 * Real.pi / 9) +
      Real.sin (5 * Real.pi / 9) * Real.cos (Real.pi / 9) = Real.sin (Real.pi / 3) := by
    have hadd : Real.sin (5 * Real.pi / 9 + Real.pi / 9) = Real.sin (Real.pi / 3) := by
      have : 5 * Real.pi / 9 + Real.pi / 9 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub]
    rw [← hadd, Real.sin_add]; ring
  have hsin3 : Real.sin (Real.pi / 3) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hc2 : 2 * Real.cos (2 * Real.pi / 9) ≠ 0 := by
    have := cos_two_pi_div_nine_pos; linarith
  set φ : ℝ := 2 * Real.pi / 9 * ((k.val : ℝ) + 9 / 2)
  have hng_shift : ∀ d : ℕ, ngPt (k + ⟨d % 9, Nat.mod_lt d (by decide)⟩) =
      circlePt (2 * Real.pi / 9 * ((k.val : ℝ) + (d : ℝ))) := by
    intro d
    have hmod : (k + ⟨d % 9, Nat.mod_lt d (by decide)⟩ : Fin 9) =
        ⟨(k.val + d) % 9, Nat.mod_lt _ (by decide)⟩ := by
      ext; simp [Fin.val_add]
    rw [hmod, ← ngPt_angle_eq]; push_cast; rfl
  have hseg_helper : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      let a := Real.sin (Real.pi / 9) / (Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9))
      let b := Real.sin (5 * Real.pi / 9) / (Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9))
      a • circlePt (φ - sgn * (5 * Real.pi / 9)) + b • circlePt (φ + sgn * (Real.pi / 9)) =
        uPt k := by
    intro sgn hsgn a b
    have hcos_sgn : ∀ x : ℝ, Real.cos (sgn * x) = Real.cos x := by
      intro x; rcases sq_eq_one_iff.1 hsgn with rfl | rfl <;> simp
    have hsin_sgn : ∀ x : ℝ, Real.sin (sgn * x) = sgn * Real.sin x := by
      intro x; rcases sq_eq_one_iff.1 hsgn with rfl | rfl <;> simp
    have hcoeff_x : a * Real.cos (5 * Real.pi / 9) + b * Real.cos (Real.pi / 9) = ngLam := by
      dsimp [a, b]; rw [ngLam_eq]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hsum_eq, hsin_prod]
      field_simp [hsin3, hc2]
    have hcoeff_y : a * Real.sin (5 * Real.pi / 9) - b * Real.sin (Real.pi / 9) = 0 := by
      dsimp [a, b]; ring
    apply pt_ext
    · simp only [uPt_eq, circlePt_coord0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.cos_sub, Real.cos_add, hcos_sgn, hsin_sgn, φ]
      linear_combination Real.cos φ * hcoeff_x + sgn * Real.sin φ * hcoeff_y
    · simp only [uPt_eq, circlePt_coord1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Real.sin_sub, Real.sin_add, hcos_sgn, hsin_sgn, φ]
      linear_combination Real.sin φ * hcoeff_x - sgn * Real.cos φ * hcoeff_y
  let t : ℝ := Real.sin (5 * Real.pi / 9) / (Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9))
  have ht0 : 0 < t := div_pos hs5 hsum_pos
  have ht1 : t < 1 := by rw [div_lt_one hsum_pos]; linarith
  have h1t : 1 - t =
      Real.sin (Real.pi / 9) / (Real.sin (5 * Real.pi / 9) + Real.sin (Real.pi / 9)) := by
    dsimp [t]; field_simp [hsum_pos.ne']; ring
  constructor
  · rw [Segment2D.toOpenSet_eq_openSegment, openSegment_eq_image]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    dsimp only
    have hp2 : (greenSeg (k + 2)).p = circlePt (φ - 1 * (5 * Real.pi / 9)) := by
      have h := hng_shift 2
      have harg : 2 * Real.pi / 9 * ((k.val : ℝ) + ((2 : ℕ) : ℝ)) =
          φ - 1 * (5 * Real.pi / 9) := by dsimp [φ]; ring
      rw [harg] at h; exact h
    have hp5 : (greenSeg (k + 2)).q = circlePt (φ + 1 * (Real.pi / 9)) := by
      have h := hng_shift 5
      have harg : 2 * Real.pi / 9 * ((k.val : ℝ) + ((5 : ℕ) : ℝ)) =
          φ + 1 * (Real.pi / 9) := by dsimp [φ]; ring
      have hk5 : k + 2 + 3 = k + ⟨5 % 9, by decide⟩ :=
        (by decide : ∀ x : Fin 9, x + 2 + 3 = x + ⟨5 % 9, by decide⟩) k
      rw [harg] at h; rw [greenSeg_q, hk5]; exact h
    rw [hp2, hp5, h1t]
    exact hseg_helper 1 (by norm_num)
  · rw [Segment2D.toOpenSet_eq_openSegment, openSegment_eq_image]
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only
    have hp4 : (greenSeg (k + 4)).p = circlePt (φ + (-1) * (Real.pi / 9)) := by
      have h := hng_shift 4
      have harg : 2 * Real.pi / 9 * ((k.val : ℝ) + ((4 : ℕ) : ℝ)) =
          φ + (-1) * (Real.pi / 9) := by dsimp [φ]; ring
      rw [harg] at h; exact h
    have hp7 : (greenSeg (k + 4)).q = circlePt (φ - (-1) * (5 * Real.pi / 9)) := by
      have h := hng_shift 7
      have harg : 2 * Real.pi / 9 * ((k.val : ℝ) + ((7 : ℕ) : ℝ)) =
          φ - (-1) * (5 * Real.pi / 9) := by dsimp [φ]; ring
      have hk7 : k + 4 + 3 = k + ⟨7 % 9, by decide⟩ :=
        (by decide : ∀ x : Fin 9, x + 4 + 3 = x + ⟨7 % 9, by decide⟩) k
      rw [harg] at h; rw [greenSeg_q, hk7]; exact h
    have h11t : 1 - (1 - t) = t := by ring
    rw [h11t, hp4, hp7, h1t, add_comm]
    exact hseg_helper (-1) (by norm_num)

/-! ### Claim 3.5: first half and disproof of the literal second half (`main.tex:378-380`) -/

private theorem line_not_three_ngPt (ℓ : Line2D) {a b c : Fin 9} (hab : a < b) (hbc : b < c)
    (ha : ℓ.eval (ngPt a) = 0) (hb : ℓ.eval (ngPt b) = 0) (hc : ℓ.eval (ngPt c) = 0) : False := by
  have hdet : (ngPt b 0 - ngPt a 0) * (ngPt c 1 - ngPt a 1) -
      (ngPt b 1 - ngPt a 1) * (ngPt c 0 - ngPt a 0) = 0 := by
    simp only [Line2D.eval_coords] at ha hb hc
    have hba : ℓ.a * (ngPt b 0 - ngPt a 0) + ℓ.b * (ngPt b 1 - ngPt a 1) = 0 := by linarith
    have hca : ℓ.a * (ngPt c 0 - ngPt a 0) + ℓ.b * (ngPt c 1 - ngPt a 1) = 0 := by linarith
    rcases ℓ.nondegenerate with hA | hB
    · exact (mul_eq_zero.1 (show ℓ.a * _ = 0 by
        linear_combination (ngPt c 1 - ngPt a 1) * hba - (ngPt b 1 - ngPt a 1) * hca)).resolve_left
          hA
    · exact (mul_eq_zero.1 (show ℓ.b * _ = 0 by
        linear_combination -(ngPt c 0 - ngPt a 0) * hba + (ngPt b 0 - ngPt a 0) * hca)).resolve_left
          hB
  linarith [ngPt_det_pos hab hbc]

/-- No single line can pierce all 9 green segments (first sentence of Claim 3.5, `main.tex:379`). -/
theorem not_one_line_pierces_green :
    ¬PierceableBy 1 (Set.range fun k : Fin 9 ↦ (greenSeg k).toClosedSet) := by
  intro ⟨L, hcard, hpierce⟩
  obtain ⟨ℓ, hℓL, -⟩ := hpierce (greenSeg 0).toClosedSet ⟨0, rfl⟩
  have hall : ∀ k : Fin 9, ℓ.Pierces (greenSeg k).toClosedSet := by
    intro k
    obtain ⟨ℓ', hℓ'L, hp⟩ := hpierce (greenSeg k).toClosedSet ⟨k, rfl⟩
    have hcard1 : L.card = 1 := le_antisymm hcard (Finset.one_le_card.2 ⟨ℓ, hℓL⟩)
    obtain ⟨ℓ₀, hL0⟩ := Finset.card_eq_one.1 hcard1
    rw [hL0] at hℓL hℓ'L
    exact (Finset.mem_singleton.1 hℓ'L).trans (Finset.mem_singleton.1 hℓL).symm ▸ hp
  have hzero_tri : ∀ j : Fin 3, ∃ m : Fin 3, ℓ.eval (ngPt ⟨j.val + 3 * m.val, by omega⟩) = 0 := by
    intro j
    let a : Fin 9 := ⟨j.val, by omega⟩
    let b : Fin 9 := ⟨j.val + 3, by omega⟩
    let c : Fin 9 := ⟨j.val + 6, by omega⟩
    have hab : ℓ.eval (ngPt a) * ℓ.eval (ngPt b) ≤ 0 := by
      have := (Line2D.pierces_segment_iff ℓ _ _).1 (hall a)
      have hb : a + 3 = b := Fin.ext (by simp [a, b, Fin.val_add]; omega)
      simpa [hb] using this
    have hbc : ℓ.eval (ngPt b) * ℓ.eval (ngPt c) ≤ 0 := by
      have := (Line2D.pierces_segment_iff ℓ _ _).1 (hall b)
      have hc : b + 3 = c := Fin.ext (by simp [b, c, Fin.val_add]; omega)
      simpa [hc] using this
    have hca : ℓ.eval (ngPt c) * ℓ.eval (ngPt a) ≤ 0 := by
      have := (Line2D.pierces_segment_iff ℓ _ _).1 (hall c)
      have ha : c + 3 = a := Fin.ext (by simp [c, a, Fin.val_add]; omega)
      simpa [ha] using this
    by_contra hnone; push Not at hnone
    have ha0 : ℓ.eval (ngPt a) ≠ 0 := by simpa [a] using hnone 0
    have hb0 : ℓ.eval (ngPt b) ≠ 0 := by simpa [b] using hnone 1
    have hc0 : ℓ.eval (ngPt c) ≠ 0 := by simpa [c] using hnone 2
    rcases lt_or_gt_of_ne ha0 with ha' | ha' <;>
      rcases lt_or_gt_of_ne hb0 with hb' | hb' <;>
      rcases lt_or_gt_of_ne hc0 with hc' | hc' <;> nlinarith
  obtain ⟨m0, hm0⟩ := hzero_tri 0
  obtain ⟨m1, hm1⟩ := hzero_tri 1
  obtain ⟨m2, hm2⟩ := hzero_tri 2
  let i0 : Fin 9 := ⟨0 + 3 * m0.val, by omega⟩
  let i1 : Fin 9 := ⟨1 + 3 * m1.val, by omega⟩
  let i2 : Fin 9 := ⟨2 + 3 * m2.val, by omega⟩
  have h12 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h23 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h13 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  rcases lt_or_gt_of_ne h12 with h01 | h10 <;>
    rcases lt_or_gt_of_ne h23 with h12' | h21 <;>
    rcases lt_or_gt_of_ne h13 with h02 | h20
  · exact line_not_three_ngPt ℓ h01 h12' hm0 hm1 hm2
  · exact lt_asymm (h01.trans h12') h20
  · exact line_not_three_ngPt ℓ h02 h21 hm0 hm2 hm1
  · exact line_not_three_ngPt ℓ h20 h01 hm2 hm0 hm1
  · exact line_not_three_ngPt ℓ h10 h02 hm1 hm0 hm2
  · exact line_not_three_ngPt ℓ h12' h20 hm1 hm2 hm0
  · exact lt_asymm (h21.trans h10) h02
  · exact line_not_three_ngPt ℓ h21 h10 hm2 hm1 hm0

/-- Literal `paperNineGonFamily` (`main.tex:287-354`) IS pierceable by two lines. -/
theorem paperNineGonFamily_pierceable_by_two :
    PierceableBy 2 (GeoObj.toSet '' (paperNineGonFamily : Set GeoObj)) := by
  classical
  let L₁ : Line2D := Line2D.ofPoints (ngPt 0) (ngPt 2)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  let L₂ : Line2D := Line2D.ofPoints (ngPt 3) (ngPt 5)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  obtain ⟨hg, hr, hp⟩ := paperNineGonFamily_prolonged_pierceable_by_two
  refine ⟨{L₁, L₂}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
  rintro _ ⟨g, hgF, rfl⟩
  rw [Finset.mem_coe, mem_paperNineGonFamily] at hgF
  rcases hgF with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases hg k with h1 | h2
    · exact ⟨L₁, by simp, h1⟩
    · exact ⟨L₂, by simp, h2⟩
  · rcases hr k with h1 | h2
    · exact ⟨L₁, by simp, h1⟩
    · exact ⟨L₂, by simp, h2⟩
  · obtain ⟨_, -, hx⟩ := (hp k).1
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact ⟨L₁, by simp, _, hx1, hx2⟩
    · exact ⟨L₂, by simp, _, hx1, hx2⟩
  · obtain ⟨_, -, hx⟩ := (hp k).2
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact ⟨L₁, by simp, _, hx1, hx2⟩
    · exact ⟨L₂, by simp, _, hx1, hx2⟩

/-- Explicit disproof of the literal second statement of Claim 3.5 (`lem:2missing`,
`main.tex:378-380`). -/
theorem not_claim_2missing_literal :
    ¬(∀ L₁ L₂ : Line2D,
      (∀ k : Fin 9, L₁.Pierces (greenSeg k).toClosedSet ∨ L₂.Pierces (greenSeg k).toClosedSet) →
      ∃ k : Fin 9,
        (¬L₁.Pierces (redAntiSeg k).toSet ∧ ¬L₂.Pierces (redAntiSeg k).toSet) ∨
        (¬L₁.Pierces (purpleAntiSeg k).toSet ∧ ¬L₂.Pierces (purpleAntiSeg k).toSet) ∨
        (¬L₁.Pierces (purpleTildeAntiSeg k).toSet ∧
          ¬L₂.Pierces (purpleTildeAntiSeg k).toSet)) := by
  intro hclaim
  let L₁ : Line2D := Line2D.ofPoints (ngPt 0) (ngPt 2)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  let L₂ : Line2D := Line2D.ofPoints (ngPt 3) (ngPt 5)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  obtain ⟨hg, hr, hp⟩ := paperNineGonFamily_prolonged_pierceable_by_two
  obtain ⟨k, hk⟩ := hclaim L₁ L₂ hg
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hr k with h | h <;> contradiction
  · obtain ⟨_, -, hx⟩ := (hp k).1
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact h1 ⟨_, hx1, hx2⟩
    · exact h2 ⟨_, hx1, hx2⟩
  · obtain ⟨_, -, hx⟩ := (hp k).2
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact h1 ⟨_, hx1, hx2⟩
    · exact h2 ⟨_, hx1, hx2⟩

/-! ### Sign-vector algebra and 17-orbit kernel verification -/

private inductive Sign3
  | neg
  | zero
  | pos
  deriving DecidableEq

private def signOfReal (x : ℝ) : Sign3 :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

private def Sign3.negate : Sign3 → Sign3
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

private def Sign3.mulNonpos : Sign3 → Sign3 → Bool
  | .pos, .pos => false
  | .neg, .neg => false
  | _, _ => true

private def Sign3.mulNeg : Sign3 → Sign3 → Bool
  | .pos, .neg => true
  | .neg, .pos => true
  | _, _ => false

private def openSegSign : Sign3 → Sign3 → Option Sign3
  | .zero, .zero => some .zero
  | .pos, .pos | .pos, .zero | .zero, .pos => some .pos
  | .neg, .neg | .neg, .zero | .zero, .neg => some .neg
  | .pos, .neg | .neg, .pos => none

private def raySign (sa sb : Sign3) : Option Sign3 :=
  match sa, sb with
  | .zero, .zero => some .zero
  | .pos, .neg | .pos, .zero | .zero, .neg => some .pos
  | .neg, .pos | .neg, .zero | .zero, .pos => some .neg
  | .pos, .pos | .neg, .neg => none

private def combineOpt : Option Sign3 → Option Sign3 → Option Sign3
  | some s, _ => some s
  | none, o => o

private def wForcedSign (s : Fin 9 → Sign3) (k : Fin 9) : Option Sign3 :=
  combineOpt (raySign (s k) (s (k - 1))) (raySign (s (k + 1)) (s (k + 2)))

private def uForcedSign (s : Fin 9 → Sign3) (k : Fin 9) : Option Sign3 :=
  combineOpt (openSegSign (s (k + 2)) (s (k + 5))) (openSegSign (s (k + 4)) (s (k + 7)))

private def forcesClosedAntiMiss (ow ou : Option Sign3) : Bool :=
  match ow, ou with
  | some sw, some su => sw.mulNonpos su && !(sw == .zero && su == .zero)
  | _, _ => false

private def pairSurvives (s₁ s₂ : Fin 9 → Sign3) : Bool :=
  (List.finRange 9).all fun k ↦
    ((s₁ k).mulNonpos (s₁ (k + 3)) || (s₂ k).mulNonpos (s₂ (k + 3))) &&
    !((s₁ k).mulNeg (s₁ (k + 4)) && (s₂ k).mulNeg (s₂ (k + 4))) &&
    !((s₁ k).mulNeg (s₁ (k + 3)) && (s₂ k).mulNeg (s₂ (k + 3))) &&
    !(forcesClosedAntiMiss (wForcedSign s₁ k) (uForcedSign s₁ k) &&
      forcesClosedAntiMiss (wForcedSign s₂ k) (uForcedSign s₂ k)) &&
    !(forcesClosedAntiMiss (wForcedSign s₁ k) (uForcedSign s₁ (k + 1)) &&
      forcesClosedAntiMiss (wForcedSign s₂ k) (uForcedSign s₂ (k + 1)))

private def rotSign (r : Fin 9) (s : Fin 9 → Sign3) : Fin 9 → Sign3 := fun i ↦ s (i + r)

private def vecOfList (l : List Sign3) : Fin 9 → Sign3 :=
  fun i ↦ l.getD i.val .zero

private def orbitRep (t : Fin 17) : Fin 9 → Sign3 :=
  vecOfList <| match t.val with
  | 0 => [.zero, .zero, .pos, .pos, .pos, .pos, .pos, .pos, .pos]
  | 1 => [.zero, .pos, .zero, .neg, .neg, .neg, .neg, .neg, .neg]
  | 2 => [.zero, .pos, .pos, .zero, .neg, .neg, .neg, .neg, .neg]
  | 3 => [.zero, .pos, .pos, .pos, .zero, .neg, .neg, .neg, .neg]
  | 4 => [.zero, .pos, .neg, .neg, .neg, .neg, .neg, .neg, .neg]
  | 5 => [.zero, .pos, .pos, .neg, .neg, .neg, .neg, .neg, .neg]
  | 6 => [.zero, .pos, .pos, .pos, .neg, .neg, .neg, .neg, .neg]
  | 7 => [.zero, .pos, .pos, .pos, .pos, .neg, .neg, .neg, .neg]
  | 8 => [.zero, .pos, .pos, .pos, .pos, .pos, .neg, .neg, .neg]
  | 9 => [.zero, .pos, .pos, .pos, .pos, .pos, .pos, .neg, .neg]
  | 10 => [.zero, .pos, .pos, .pos, .pos, .pos, .pos, .pos, .neg]
  | 11 => [.zero, .pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos]
  | 12 => [.pos, .neg, .neg, .neg, .neg, .neg, .neg, .neg, .neg]
  | 13 => [.pos, .pos, .neg, .neg, .neg, .neg, .neg, .neg, .neg]
  | 14 => [.pos, .pos, .pos, .neg, .neg, .neg, .neg, .neg, .neg]
  | 15 => [.pos, .pos, .pos, .pos, .neg, .neg, .neg, .neg, .neg]
  | _ => [.pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos, .pos]

private theorem no_orbit_pair_survives :
    ∀ (t₁ : Fin 17) (r₂ : Fin 9) (t₂ : Fin 17),
      pairSurvives (orbitRep t₁) (rotSign r₂ (orbitRep t₂)) = false := by decide

private theorem orbitRep_one_zero_spec :
    ∀ (m : Fin 9) (i : Fin 9), 1 ≤ m.val →
      orbitRep ⟨m.val + 3, by omega⟩ i =
        if i.val = 0 then .zero else if i.val ≤ m.val then .pos else .neg := by decide

private theorem orbitRep_zero_zero_spec :
    ∀ (q : Fin 5) (i : Fin 9), 1 ≤ q.val →
      orbitRep ⟨q.val + 11, by omega⟩ i =
        if i.val < q.val then .pos else .neg := by decide

private theorem orbitRep_d1_spec :
    ∀ i : Fin 9, orbitRep 0 i = if i.val < 2 then .zero else .pos := by decide

private theorem orbitRep_two_zero_spec :
    ∀ (d : Fin 5) (i : Fin 9), 2 ≤ d.val →
      orbitRep ⟨d.val - 1, by omega⟩ i =
        if i.val = 0 ∨ i.val = d.val then .zero
        else if i.val < d.val then .pos else .neg := by decide

/-! ### Convex-quadrilateral diagonal intersection and 17-orbit classification -/

private theorem ngPt_diag_inter {i j k l : Fin 9} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (openSegment ℝ (ngPt i) (ngPt k) ∩ openSegment ℝ (ngPt j) (ngPt l)).Nonempty := by
  let ℓ₁ := Line2D.ofPoints (ngPt i) (ngPt k)
    (fun h ↦ absurd (ngPt_injective h) (hij.trans hjk).ne)
  let ℓ₂ := Line2D.ofPoints (ngPt j) (ngPt l)
    (fun h ↦ absurd (ngPt_injective h) (hjk.trans hkl).ne)
  have he1j : ℓ₁.eval (ngPt j) < 0 := by
    simp only [ℓ₁, Line2D.eval_ofPoints]; linarith [ngPt_det_pos hij hjk]
  have he1l : 0 < ℓ₁.eval (ngPt l) := by
    simp only [ℓ₁, Line2D.eval_ofPoints]; linarith [ngPt_det_pos (hij.trans hjk) hkl]
  have he2i : 0 < ℓ₂.eval (ngPt i) := by
    simp only [ℓ₂, Line2D.eval_ofPoints]; linarith [ngPt_det_pos hij (hjk.trans hkl)]
  have he2k : ℓ₂.eval (ngPt k) < 0 := by
    simp only [ℓ₂, Line2D.eval_ofPoints]; linarith [ngPt_det_pos hjk hkl]
  let t : ℝ := ℓ₂.eval (ngPt i) / (ℓ₂.eval (ngPt i) - ℓ₂.eval (ngPt k))
  let u : ℝ := ℓ₁.eval (ngPt j) / (ℓ₁.eval (ngPt j) - ℓ₁.eval (ngPt l))
  have ht0 : 0 < t := div_pos he2i (by linarith)
  have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hu0 : 0 < u := div_pos_of_neg_of_neg he1j (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one_of_neg (by linarith)]; linarith
  let p := (1 - t) • ngPt i + t • ngPt k
  let q := (1 - u) • ngPt j + u • ngPt l
  have hp1 : ℓ₁.eval p = 0 := by
    rw [Line2D.eval_affine_comb]
    have hL := (Line2D.mem_toSet_iff_eval ℓ₁ _).1 (Line2D.left_mem_ofPoints _)
    have hR := (Line2D.mem_toSet_iff_eval ℓ₁ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring
  have hp2 : ℓ₂.eval p = 0 := by
    have hne : ℓ₂.eval (ngPt i) - ℓ₂.eval (ngPt k) ≠ 0 := by linarith
    rw [Line2D.eval_affine_comb]; dsimp [t]; field_simp [hne]; ring
  have hq1 : ℓ₁.eval q = 0 := by
    have hne : ℓ₁.eval (ngPt j) - ℓ₁.eval (ngPt l) ≠ 0 := by linarith
    rw [Line2D.eval_affine_comb]; dsimp [u]; field_simp [hne]; ring
  have hq2 : ℓ₂.eval q = 0 := by
    rw [Line2D.eval_affine_comb]
    have hL := (Line2D.mem_toSet_iff_eval ℓ₂ _).1 (Line2D.left_mem_ofPoints _)
    have hR := (Line2D.mem_toSet_iff_eval ℓ₂ _).1 (Line2D.right_mem_ofPoints _)
    rw [hL, hR]; ring
  have hdet_ne : ℓ₁.a * ℓ₂.b - ℓ₁.b * ℓ₂.a ≠ 0 := by
    intro hpar
    have hdir : ℓ₁.eval (ngPt l) - ℓ₁.eval (ngPt j) = ℓ₁.a * ℓ₂.b - ℓ₁.b * ℓ₂.a := by
      simp only [ℓ₁, ℓ₂, Line2D.eval_coords, Line2D.ofPoints_a, Line2D.ofPoints_b]; ring
    linarith
  have hpq : p = q := by
    have h1 : ℓ₁.a * (p 0 - q 0) + ℓ₁.b * (p 1 - q 1) = 0 := by
      simp only [Line2D.eval_coords] at hp1 hq1; linarith
    have h2 : ℓ₂.a * (p 0 - q 0) + ℓ₂.b * (p 1 - q 1) = 0 := by
      simp only [Line2D.eval_coords] at hp2 hq2; linarith
    have hx : (ℓ₁.a * ℓ₂.b - ℓ₁.b * ℓ₂.a) * (p 0 - q 0) = 0 := by
      linear_combination ℓ₂.b * h1 - ℓ₁.b * h2
    have hy : (ℓ₁.a * ℓ₂.b - ℓ₁.b * ℓ₂.a) * (p 1 - q 1) = 0 := by
      linear_combination -ℓ₂.a * h1 + ℓ₁.a * h2
    exact pt_ext (sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left hdet_ne))
      (sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_left hdet_ne))
  exact ⟨p, by rw [openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩,
    by rw [hpq, openSegment_eq_image]; exact ⟨u, ⟨hu0, hu1⟩, rfl⟩⟩

private theorem classify_one_zero (v : Fin 9 → Sign3)
    (hv0 : v 0 = .zero) (hv1 : v 1 = .pos) (hnz : ∀ i : Fin 9, i ≠ 0 → v i ≠ .zero)
    (hquad : ∀ i j k l : Fin 9, i < j → j < k → k < l →
      ∀ c1 c2 : Sign3, openSegSign (v i) (v k) = some c1 →
        openSegSign (v j) (v l) = some c2 → c1 = c2) :
    ∃ t : Fin 17, ∀ i, v i = orbitRep t i := by
  have hmono : ∀ a b : Fin 9, 1 ≤ a.val → a < b → v a = .neg → v b = .pos → False := by
    intro a b ha1 hab hva hvb
    by_cases ha_eq : a.val = 1
    · have : a = 1 := Fin.ext ha_eq; rw [this, hv1] at hva; cases hva
    · have h1a : (1 : Fin 9) < a := by change 1 < a.val; omega
      cases hquad 0 1 a b (by decide) h1a hab .neg .pos
        (by rw [hv0, hva]; rfl) (by rw [hv1, hvb]; rfl)
  let Pset := Finset.univ.filter fun i : Fin 9 ↦ v i = .pos
  have hP1 : 1 ≤ Pset.card := Finset.one_le_card.2 ⟨1, by simp [Pset, hv1]⟩
  have hP8 : Pset.card ≤ 8 := by
    have hsub : Pset ⊆ Finset.univ.erase 0 := fun i hi ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; simp [Pset, hv0] at hi
    exact (Finset.card_le_card hsub).trans (by decide)
  have hPeq : ∀ i : Fin 9, i ∈ Pset ↔ 1 ≤ i.val ∧ i.val ≤ Pset.card := by
    intro i; constructor
    · intro hi
      have hip : v i = .pos := (Finset.mem_filter.1 hi).2
      have hi1 : 1 ≤ i.val := by
        by_contra h0; have : i = 0 := Fin.ext (by omega); rw [this, hv0] at hip; cases hip
      refine ⟨hi1, ?_⟩
      have hsub : (Finset.univ.filter fun j : Fin 9 ↦ 1 ≤ j.val ∧ j.val ≤ i.val) ⊆ Pset := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pset] at hj ⊢
        rcases eq_or_lt_of_le hj.2 with hEq | hLt
        · exact Fin.ext hEq ▸ hip
        · cases hvj : v j
          · exact absurd hip (hmono j i hj.1 hLt hvj)
          · exact absurd hvj (hnz j (fun h ↦ by subst h; simp at hj))
          · rfl
      have hci : (Finset.univ.filter fun j : Fin 9 ↦ 1 ≤ j.val ∧ j.val ≤ i.val).card = i.val := by
        fin_cases i <;> decide
      linarith [Finset.card_le_card hsub]
    · rintro ⟨hi1, hile⟩
      by_contra hnot
      have hin : v i = .neg := by
        cases hvi : v i
        · rfl
        · exact absurd hvi (hnz i (fun h ↦ by subst h; simp at hi1))
        · exact absurd (by simp [Pset, hvi] : i ∈ Pset) hnot
      have hsub : Pset ⊆ Finset.univ.filter fun j : Fin 9 ↦ 1 ≤ j.val ∧ j.val < i.val := by
        intro j hj; have hjp : v j = .pos := (Finset.mem_filter.1 hj).2
        have hj1 : 1 ≤ j.val := by
          by_contra h0; have : j = 0 := Fin.ext (by omega); rw [this, hv0] at hjp; cases hjp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hj1, ?_⟩; by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hLt
        · rw [Fin.ext hEq.symm, hin] at hjp; cases hjp
        · exact hmono i j hi1 hLt hin hjp
      have hci : (Finset.univ.filter fun j : Fin 9 ↦ 1 ≤ j.val ∧ j.val < i.val).card =
          i.val - 1 := by fin_cases i <;> decide
      have := Finset.card_le_card hsub; omega
  refine ⟨⟨Pset.card + 3, by omega⟩, fun i ↦ ?_⟩
  rw [orbitRep_one_zero_spec ⟨Pset.card, by omega⟩ i hP1]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq; simp [hv0]
  · simp only [hi0, ↓reduceIte]
    have hi1 : 1 ≤ i.val := by omega
    by_cases hle : i.val ≤ Pset.card
    · simp only [hle, ↓reduceIte]; exact (Finset.mem_filter.1 ((hPeq i).2 ⟨hi1, hle⟩)).2
    · simp only [hle, ↓reduceIte]
      cases hvi : v i
      · rfl
      · exact absurd hvi (hnz i (fun h ↦ hi0 (by rw [h]; rfl)))
      · have := ((hPeq i).1 (by simp [Pset, hvi] : i ∈ Pset)).2; omega

private theorem line_sign_in_orbit (ℓ : Line2D) :
    ∃ (r : Fin 9) (neg : Bool) (t : Fin 17),
      (fun i : Fin 9 ↦ signOfReal (ℓ.eval (ngPt i))) =
        (fun i ↦ if neg then (rotSign r (orbitRep t) i).negate else rotSign r (orbitRep t) i) := by
  let s : Fin 9 → Sign3 := fun i ↦ signOfReal (ℓ.eval (ngPt i))
  have hno3 : ∀ a b c : Fin 9, a < b → b < c → s a = .zero → s b = .zero → s c = .zero → False := by
    intro a b c hab hbc ha hb hc
    have hzero : ∀ i, s i = .zero → ℓ.eval (ngPt i) = 0 := by
      intro i hi; dsimp [s, signOfReal] at hi; split_ifs at hi; linarith
    exact line_not_three_ngPt ℓ hab hbc (hzero a ha) (hzero b hb) (hzero c hc)
  have hopen_sound : ∀ (a b : Fin 9) (p : Pt) (sig : Sign3),
      p ∈ openSegment ℝ (ngPt a) (ngPt b) → openSegSign (s a) (s b) = some sig →
      signOfReal (ℓ.eval p) = sig := by
    intro a b p sig hp hsig
    rw [openSegment_eq_image] at hp; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hp
    dsimp only; rw [Line2D.eval_affine_comb]
    have h1t : 0 < 1 - t := by linarith
    dsimp [s, signOfReal] at hsig ⊢
    split_ifs at hsig ⊢ <;> first | contradiction | (cases hsig; rfl) | (exfalso; nlinarith)
  have hquad_rot : ∀ (r : Fin 9) (neg : Bool),
      let v : Fin 9 → Sign3 := fun i ↦ if neg then (s (i + r)).negate else s (i + r)
      ∀ i j k l : Fin 9, i < j → j < k → k < l →
      ∀ c1 c2 : Sign3, openSegSign (v i) (v k) = some c1 → openSegSign (v j) (v l) = some c2 →
      c1 = c2 := by
    intro r neg v i j k l hij hjk hkl c1 c2 hc1 hc2
    have hdiag : (openSegment ℝ (ngPt (i + r)) (ngPt (k + r)) ∩
        openSegment ℝ (ngPt (j + r)) (ngPt (l + r))).Nonempty := by
      obtain ⟨p, hp1, hp2⟩ := ngPt_diag_inter hij hjk hkl
      refine ⟨rot9 r p, ?_, ?_⟩
      · rw [openSegment_eq_image] at hp1 ⊢
        obtain ⟨t, ht, rfl⟩ := hp1
        exact ⟨t, ht, by dsimp only; rw [rot9_add, rot9_smul, rot9_smul, rot9_ngPt, rot9_ngPt]⟩
      · rw [openSegment_eq_image] at hp2 ⊢
        obtain ⟨t, ht, rfl⟩ := hp2
        exact ⟨t, ht, by dsimp only; rw [rot9_add, rot9_smul, rot9_smul, rot9_ngPt, rot9_ngPt]⟩
    obtain ⟨p, hp1, hp2⟩ := hdiag
    cases neg
    · dsimp [v] at hc1 hc2
      rw [← hopen_sound (i + r) (k + r) p c1 hp1 hc1, hopen_sound (j + r) (l + r) p c2 hp2 hc2]
    · dsimp [v] at hc1 hc2
      have hneg_open : ∀ a b c : Sign3,
          openSegSign a.negate b.negate = some c → openSegSign a b = some c.negate := by
        intro a b c h; cases a <;> cases b <;> cases c <;> simp [Sign3.negate, openSegSign] at h ⊢
      have heq : c1.negate = c2.negate := by
        rw [← hopen_sound (i + r) (k + r) p c1.negate hp1 (hneg_open _ _ _ hc1),
          hopen_sound (j + r) (l + r) p c2.negate hp2 (hneg_open _ _ _ hc2)]
      cases c1 <;> cases c2 <;> simp [Sign3.negate] at heq ⊢
  let zeros : Finset (Fin 9) := Finset.univ.filter fun i ↦ s i = .zero
  have hcard_le : zeros.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
    have hlen : (T.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hTcard]
    match hsort : T.sort (· ≤ ·) with
    | [a, b, c] =>
      have hpw := Finset.pairwise_sort T (· ≤ ·); rw [hsort] at hpw
      have hnd := Finset.sort_nodup T (· ≤ ·); rw [hsort] at hnd
      have hab : a < b := lt_of_le_of_ne ((List.pairwise_cons.1 hpw).1 b (by simp))
        (fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ by simp))
      have hbc : b < c := lt_of_le_of_ne
        ((List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 c (by simp))
        (fun h ↦ (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (h ▸ by simp))
      have hmem : ∀ x ∈ [a, b, c], s x = .zero := fun x hx ↦
        (Finset.mem_filter.1 (hTsub ((Finset.mem_sort (· ≤ ·)).1 (hsort ▸ hx)))).2
      exact hno3 a b c hab hbc (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen
  have hflip_orbit : ∀ (r : Fin 9) (neg : Bool) (t : Fin 17),
      (∀ i, s (i + r) = if neg then (orbitRep t i).negate else orbitRep t i) →
      ∃ (r' : Fin 9) (neg' : Bool) (t' : Fin 17),
        s = fun i ↦ if neg' then (rotSign r' (orbitRep t') i).negate
          else rotSign r' (orbitRep t') i := by
    intro r neg t h
    refine ⟨-r, neg, t, funext fun i ↦ ?_⟩
    have := h (i - r)
    rw [(by decide : ∀ a b : Fin 9, a - b + b = a) i r] at this
    simpa [rotSign, sub_eq_add_neg] using this
  have hzc : zeros.card = 0 ∨ zeros.card = 1 ∨ zeros.card = 2 := by omega
  rcases hzc with hz0 | hz1 | hz2
  · have hnz : ∀ i : Fin 9, s i ≠ .zero := fun i hi ↦ by
      have : i ∈ zeros := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.1 hz0] at this; exact Finset.notMem_empty _ this
    let Pset := Finset.univ.filter fun i : Fin 9 ↦ s i = .pos
    by_cases hAllP : Pset.card = 9
    · refine hflip_orbit 0 false 16 fun i ↦ ?_
      have hi : i ∈ Pset := Finset.eq_univ_of_card Pset (by simpa using hAllP) ▸ Finset.mem_univ i
      have hp := (Finset.mem_filter.1 hi).2
      have hrep : orbitRep 16 i = .pos := by fin_cases i <;> rfl
      simpa [hrep] using hp
    · by_cases hAllN : Pset.card = 0
      · refine hflip_orbit 0 true 16 fun i ↦ ?_
        have hnot : i ∉ Pset := by rw [Finset.card_eq_zero.1 hAllN]; exact Finset.notMem_empty _
        have hn : s i = .neg := by
          cases hsi : s i
          · rfl
          · exact absurd hsi (hnz i)
          · exact absurd (by simp [Pset, hsi] : i ∈ Pset) hnot
        have hrep : (orbitRep 16 i).negate = .neg := by fin_cases i <;> rfl
        simpa [hrep] using hn
      · have htr : ∀ (want : Sign3), (∃ i, s i = want) → (∃ i, s i ≠ want) →
            ∃ r : Fin 9, s r = want ∧ s (r - 1) ≠ want := by
          intro want ⟨i, hi⟩ ⟨j, hj⟩
          by_contra hnone; push Not at hnone
          have hall : ∀ n : ℕ, s (i - Fin.ofNat 9 n) = want := by
            intro n; induction n with
            | zero => simpa using hi
            | succ n ih =>
              have := hnone (i - Fin.ofNat 9 n) ih
              have hsub : i - Fin.ofNat 9 n - 1 = i - Fin.ofNat 9 (n + 1) := by
                have hof : Fin.ofNat 9 (n + 1) = Fin.ofNat 9 n + 1 := by
                  ext; simp [Fin.val_add]
                rw [hof]
                exact (by decide : ∀ a b : Fin 9, a - b - 1 = a - (b + 1)) i (Fin.ofNat 9 n)
              rwa [hsub] at this
          have := hall (i - j).val
          have hfin : Fin.ofNat 9 (i - j).val = i - j := by ext; simp
          rw [hfin, (by decide : ∀ a b : Fin 9, a - (a - b) = b) i j] at this
          exact hj this
        have hexP : ∃ i, s i = .pos := by
          obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hAllN)
          exact ⟨i, (Finset.mem_filter.1 hi).2⟩
        have hexN : ∃ i, s i = .neg := by
          have hle9 : Pset.card ≤ 9 := (Finset.card_le_univ Pset).trans (by simp)
          have hlt : Pset.card < (Finset.univ : Finset (Fin 9)).card := by simp; omega
          obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          refine ⟨i, ?_⟩
          cases hsi : s i
          · rfl
          · exact absurd hsi (hnz i)
          · exact absurd (by simp [Pset, hsi] : i ∈ Pset) hi
        have hmin : ∃ (neg : Bool) (r : Fin 9),
            let v : Fin 9 → Sign3 := fun i ↦ if neg then (s (i + r)).negate else s (i + r)
            v 0 = .pos ∧ v 8 = .neg ∧ (Finset.univ.filter fun i : Fin 9 ↦ v i = .pos).card ≤ 4 := by
          by_cases hle4 : Pset.card ≤ 4
          · obtain ⟨r, hr1, hr2⟩ :=
              htr .pos hexP (by obtain ⟨j, hj⟩ := hexN; exact ⟨j, by rw [hj]; decide⟩)
            refine ⟨false, r, by simpa using hr1, ?_, ?_⟩
            · have h8 : (8 : Fin 9) + r = r - 1 := (by decide : ∀ x : Fin 9, 8 + x = x - 1) r
              simp only [Bool.false_eq_true, ↓reduceIte, h8]
              cases hs : s (r - 1)
              · rfl
              · exact absurd hs (hnz _)
              · exact absurd hs hr2
            · have hbi : (Finset.univ.filter fun i : Fin 9 ↦ s (i + r) = .pos).card =
                  Pset.card := by
                refine Finset.card_bij (fun i _ ↦ i + r) ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pset] at hi ⊢; exact hi
                · intro a _ b _ h; exact add_right_cancel h
                · intro j hj
                  have hjr : j - r + r = j := (by decide : ∀ a b : Fin 9, a - b + b = a) j r
                  refine ⟨j - r, ?_, hjr⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pset] at hj ⊢
                  rwa [hjr]
              simpa [hbi] using hle4
          · have hNle4 : (Finset.univ.filter fun i : Fin 9 ↦ s i = .neg).card ≤ 4 := by
              have hdisj : Disjoint Pset (Finset.univ.filter fun i : Fin 9 ↦ s i = .neg) :=
                Finset.disjoint_filter.2 fun i _ hp hn ↦ by rw [hp] at hn; cases hn
              have hunion : Pset ∪ (Finset.univ.filter fun i : Fin 9 ↦ s i = .neg) =
                  Finset.univ := by
                ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  iff_true, Pset]
                cases hsi : s i
                · exact Or.inr rfl
                · exact absurd hsi (hnz i)
                · exact Or.inl rfl
              have hsum := Finset.card_union_of_disjoint hdisj
              rw [hunion] at hsum; simp at hsum; omega
            obtain ⟨r, hr1, hr2⟩ :=
              htr .neg hexN (by obtain ⟨j, hj⟩ := hexP; exact ⟨j, by rw [hj]; decide⟩)
            refine ⟨true, r, by simp [hr1, Sign3.negate], ?_, ?_⟩
            · have h8 : (8 : Fin 9) + r = r - 1 := (by decide : ∀ x : Fin 9, 8 + x = x - 1) r
              simp only [↓reduceIte, h8]
              cases hs : s (r - 1)
              · exact absurd hs hr2
              · exact absurd hs (hnz _)
              · rfl
            · have hbi : (Finset.univ.filter fun i : Fin 9 ↦ (s (i + r)).negate = .pos).card =
                  (Finset.univ.filter fun i : Fin 9 ↦ s i = .neg).card := by
                refine Finset.card_bij (fun i _ ↦ i + r) ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  cases hs : s (i + r) <;> simp [hs, Sign3.negate] at hi ⊢
                · intro a _ b _ h; exact add_right_cancel h
                · intro j hj
                  have hjr : j - r + r = j := (by decide : ∀ a b : Fin 9, a - b + b = a) j r
                  refine ⟨j - r, ?_, hjr⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  rw [hjr, hj]; rfl
              simpa [hbi] using hNle4
        obtain ⟨neg, r, hv0, hv8, hcard4⟩ := hmin
        let v : Fin 9 → Sign3 := fun i ↦ if neg then (s (i + r)).negate else s (i + r)
        change v 0 = .pos at hv0
        change v 8 = .neg at hv8
        have hvnz : ∀ i, v i ≠ .zero := fun i ↦ by
          dsimp [v]; split_ifs
          · cases hs : s (i + r)
            · simp [Sign3.negate]
            · exact absurd hs (hnz (i + r))
            · simp [Sign3.negate]
          · exact hnz (i + r)
        have hmono : ∀ a b : Fin 9, a < b → v a = .neg → v b = .pos → False := by
          intro a b hab hva hvb
          have ha0 : (0 : Fin 9) < a := by
            by_contra h; have : a = 0 := Fin.ext (by omega); rw [this, hv0] at hva; cases hva
          have hb8 : b < 8 := by
            by_contra h; have : b = 8 := Fin.ext (by omega); rw [this, hv8] at hvb; cases hvb
          cases hquad_rot r neg 0 a b 8 ha0 hab hb8 .pos .neg
            (by change openSegSign (v 0) (v b) = some .pos; rw [hv0, hvb]; rfl)
            (by change openSegSign (v a) (v 8) = some .neg; rw [hva, hv8]; rfl)
        let Qset := Finset.univ.filter fun i : Fin 9 ↦ v i = .pos
        have hQ1 : 1 ≤ Qset.card := Finset.one_le_card.2 ⟨0, by simp [Qset, hv0]⟩
        have hQeq : ∀ i : Fin 9, i ∈ Qset ↔ i.val < Qset.card := by
          intro i; constructor
          · intro hi
            have hi_pos : v i = .pos := (Finset.mem_filter.1 hi).2
            have hsub : (Finset.univ.filter fun j : Fin 9 ↦ j.val ≤ i.val) ⊆ Qset := by
              intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qset] at hj ⊢
              rcases eq_or_lt_of_le hj with hEq | hLt
              · exact Fin.ext hEq ▸ hi_pos
              · cases hvj : v j
                · exact absurd hi_pos (hmono j i hLt hvj)
                · exact absurd hvj (hvnz j)
                · rfl
            have hci : (Finset.univ.filter fun j : Fin 9 ↦ j.val ≤ i.val).card = i.val + 1 := by
              fin_cases i <;> decide
            have := Finset.card_le_card hsub; omega
          · intro hlt; by_contra hnot
            have hi_neg : v i = .neg := by
              cases hvi : v i
              · rfl
              · exact absurd hvi (hvnz i)
              · exact absurd (by simp [Qset, hvi] : i ∈ Qset) hnot
            have hsub : Qset ⊆ Finset.univ.filter fun j : Fin 9 ↦ j.val < i.val := by
              intro j hj; have hj_pos : v j = .pos := (Finset.mem_filter.1 hj).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with hEq | hLt
              · rw [Fin.ext hEq.symm, hi_neg] at hj_pos; cases hj_pos
              · exact hmono i j hLt hi_neg hj_pos
            have hci : (Finset.univ.filter fun j : Fin 9 ↦ j.val < i.val).card = i.val := by
              fin_cases i <;> decide
            have := Finset.card_le_card hsub; omega
        have hQ4 : Qset.card ≤ 4 := hcard4
        refine hflip_orbit r neg ⟨Qset.card + 11, by omega⟩ fun i ↦ ?_
        have hv_eq : v i = orbitRep ⟨Qset.card + 11, by omega⟩ i := by
          rw [orbitRep_zero_zero_spec ⟨Qset.card, by omega⟩ i hQ1]
          by_cases hi : i.val < Qset.card
          · simp only [hi, ↓reduceIte]; exact (Finset.mem_filter.1 ((hQeq i).2 hi)).2
          · simp only [hi, ↓reduceIte]
            cases hvi : v i
            · rfl
            · exact absurd hvi (hvnz i)
            · exact absurd ((hQeq i).1 (by simp [Qset, hvi] : i ∈ Qset)) hi
        cases neg
        · simpa [v] using hv_eq
        · have h1 : (s (i + r)).negate = orbitRep ⟨Qset.card + 11, by omega⟩ i := by
            simpa [v] using hv_eq
          simp only [↓reduceIte]
          cases hs : s (i + r) <;> cases ho : orbitRep ⟨Qset.card + 11, by omega⟩ i <;>
            simp [hs, ho, Sign3.negate] at h1 ⊢
  · obtain ⟨r, hrz⟩ := Finset.card_eq_one.1 hz1
    have hr0 : s r = .zero := (Finset.mem_filter.1 (show r ∈ zeros by rw [hrz]; simp)).2
    have hr_nz : ∀ i : Fin 9, i ≠ 0 → s (i + r) ≠ .zero := by
      intro i hi h0
      have hmem : i + r ∈ zeros := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
      rw [hrz, Finset.mem_singleton] at hmem
      exact hi (by simpa using hmem)
    cases hs1 : s (1 + r)
    · obtain ⟨t, ht⟩ := classify_one_zero (fun i ↦ (s (i + r)).negate)
        (by simp [hr0, Sign3.negate]) (by rw [hs1]; rfl)
        (fun i hi h0 ↦ hr_nz i hi (by cases hs : s (i + r) <;> simp [hs, Sign3.negate] at h0 ⊢))
        (hquad_rot r true)
      refine hflip_orbit r true t fun i ↦ ?_
      have h1 := ht i
      simp only [↓reduceIte]
      cases hs : s (i + r) <;> cases ho : orbitRep t i <;>
        simp [hs, ho, Sign3.negate] at h1 ⊢
    · exact absurd hs1 (hr_nz 1 (by decide))
    · obtain ⟨t, ht⟩ := classify_one_zero (fun i ↦ s (i + r))
        (by simpa using hr0) hs1 hr_nz (hquad_rot r false)
      exact hflip_orbit r false t (by simpa using ht)
  · obtain ⟨a, b, hab, hzab⟩ := Finset.card_eq_two.1 hz2
    have hza : s a = .zero := (Finset.mem_filter.1 (show a ∈ zeros by rw [hzab]; simp)).2
    have hzb : s b = .zero := (Finset.mem_filter.1 (show b ∈ zeros by rw [hzab]; simp)).2
    have hchoose : ∃ (r d : Fin 9), 1 ≤ d.val ∧ d.val ≤ 4 ∧
        s r = .zero ∧ s (d + r) = .zero ∧
        ∀ i : Fin 9, i ≠ 0 → i ≠ d → s (i + r) ≠ .zero := by
      let d1 : Fin 9 := b - a
      have hd1_ne : d1.val ≠ 0 := fun h ↦ hab (sub_eq_zero.1 (Fin.ext h)).symm
      by_cases hle : d1.val ≤ 4
      · refine ⟨a, d1, by omega, hle, hza, ?_, fun i hi0 hid h0 ↦ ?_⟩
        · have hba : d1 + a = b := (by decide : ∀ x y : Fin 9, (y - x) + x = y) a b
          rwa [hba]
        · have hmem : i + a ∈ zeros := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
          rw [hzab, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hi0 (by simpa using h)
          · exact hid (by
              dsimp [d1]; rw [← h]
              exact (by decide : ∀ x y : Fin 9, x = x + y - y) i a)
      · let d2 : Fin 9 := a - b
        have hsum : d1 + d2 = 0 := (by decide : ∀ x y : Fin 9, (y - x) + (x - y) = 0) a b
        have hval : (d1.val + d2.val) % 9 = 0 := congrArg Fin.val hsum
        refine ⟨b, d2, by omega, by omega, hzb, ?_, fun i hi0 hid h0 ↦ ?_⟩
        · have hab' : d2 + b = a := (by decide : ∀ x y : Fin 9, (x - y) + y = x) a b
          rwa [hab']
        · have hmem : i + b ∈ zeros := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
          rw [hzab, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hid (by
              dsimp [d2]; rw [← h]
              exact (by decide : ∀ x y : Fin 9, x = x + y - y) i b)
          · exact hi0 (by simpa using h)
    obtain ⟨r, d, hd1, hd4, hzr, hzd, hnz⟩ := hchoose
    let v : Fin 9 → Sign3 := fun i ↦ s (i + r)
    have hv0 : v 0 = .zero := by simpa [v] using hzr
    have hvd : v d = .zero := hzd
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hsame : ∀ i : Fin 9, 2 ≤ i.val → v i = v 2 := by
        intro i hi; by_contra hne
        have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
        have hi1 : i ≠ 1 := fun h ↦ by subst h; simp at hi
        have h2gt : (2 : Fin 9) < i := by
          have : i.val ≠ 2 := fun h ↦ hne (congrArg v (Fin.ext h))
          change 2 < i.val; omega
        cases hv2 : v 2 <;> cases hvi : v i
        · exact hne (by rw [hv2, hvi])
        · exact hnz i hi0 hi1 hvi
        · cases hquad_rot r false 0 1 2 i (by decide) (by decide) h2gt .neg .pos
            (by change openSegSign (v 0) (v 2) = some .neg; rw [hv0, hv2]; rfl)
            (by change openSegSign (v 1) (v i) = some .pos; rw [hvd, hvi]; rfl)
        · exact hnz 2 (by decide) (by decide) hv2
        · exact hnz 2 (by decide) (by decide) hv2
        · exact hnz 2 (by decide) (by decide) hv2
        · cases hquad_rot r false 0 1 2 i (by decide) (by decide) h2gt .pos .neg
            (by change openSegSign (v 0) (v 2) = some .pos; rw [hv0, hv2]; rfl)
            (by change openSegSign (v 1) (v i) = some .neg; rw [hvd, hvi]; rfl)
        · exact hnz i hi0 hi1 hvi
        · exact hne (by rw [hv2, hvi])
      cases hv2 : v 2
      · refine hflip_orbit r true 0 fun i ↦ ?_
        simp only [↓reduceIte, orbitRep_d1_spec i]
        by_cases hi2 : i.val < 2
        · simp only [hi2, ↓reduceIte, Sign3.negate]
          have : i = 0 ∨ i = 1 := by
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl
          · exact hv0
          · exact hvd
        · simp only [hi2, ↓reduceIte, Sign3.negate]
          have := hsame i (by omega); rw [hv2] at this; exact this
      · exact absurd hv2 (hnz 2 (by decide) (by decide))
      · refine hflip_orbit r false 0 fun i ↦ ?_
        simp only [Bool.false_eq_true, ↓reduceIte, orbitRep_d1_spec i]
        by_cases hi2 : i.val < 2
        · simp only [hi2, ↓reduceIte]
          have : i = 0 ∨ i = 1 := by
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl
          · exact hv0
          · exact hvd
        · simp only [hi2, ↓reduceIte]
          have := hsame i (by omega); rw [hv2] at this; exact this
    · have hopp : ∀ (i j : Fin 9), 0 < i.val → i.val < d.val → d.val < j.val →
          v j = (v i).negate := by
        intro i j hi0 hid hdj
        have hi_ne0 : i ≠ 0 := fun h ↦ by subst h; simp at hi0
        have hi_ned : i ≠ d := fun h ↦ by subst h; omega
        have hj_ne0 : j ≠ 0 := fun h ↦ by subst h; simp at hdj
        have hj_ned : j ≠ d := fun h ↦ by subst h; omega
        cases hvi : v i <;> cases hvj : v j
        · cases hquad_rot r false 0 i d j hi0 hid hdj .zero .neg
            (by change openSegSign (v 0) (v d) = some .zero; rw [hv0, hvd]; rfl)
            (by change openSegSign (v i) (v j) = some .neg; rw [hvi, hvj]; rfl)
        · exact absurd hvj (hnz j hj_ne0 hj_ned)
        · rfl
        · exact absurd hvi (hnz i hi_ne0 hi_ned)
        · exact absurd hvi (hnz i hi_ne0 hi_ned)
        · exact absurd hvi (hnz i hi_ne0 hi_ned)
        · rfl
        · exact absurd hvj (hnz j hj_ne0 hj_ned)
        · cases hquad_rot r false 0 i d j hi0 hid hdj .zero .pos
            (by change openSegSign (v 0) (v d) = some .zero; rw [hv0, hvd]; rfl)
            (by change openSegSign (v i) (v j) = some .pos; rw [hvi, hvj]; rfl)
      have h1_lt_d : 1 < d.val := by
        have : d.val ≠ 1 := fun h ↦ hd_eq1 (Fin.ext h)
        omega
      have hv_in : ∀ i : Fin 9, 0 < i.val → i.val < d.val → v i = v 1 := by
        intro i hi0 hid
        have h1 := hopp 1 5 (by decide) h1_lt_d (by omega)
        have h2 := hopp i 5 hi0 hid (by omega)
        rw [h1] at h2
        cases h1' : v 1 <;> cases h2' : v i <;> simp [h1', h2', Sign3.negate] at h2 ⊢
      have hd_lt5 : d.val < 5 := by omega
      have hd_ge2 : 2 ≤ d.val := by omega
      cases hv1 : v 1
      · refine hflip_orbit r true ⟨d.val - 1, by omega⟩ fun i ↦ ?_
        simp only [↓reduceIte, orbitRep_two_zero_spec ⟨d.val, hd_lt5⟩ i hd_ge2]
        by_cases h0d : i.val = 0 ∨ i.val = d.val
        · simp only [h0d, ↓reduceIte, Sign3.negate]
          rcases h0d with h0 | hd'
          · have : i = 0 := Fin.ext h0; exact this ▸ hv0
          · have : i = d := Fin.ext hd'; exact this ▸ hvd
        · simp only [h0d, ↓reduceIte]
          by_cases hlt : i.val < d.val
          · simp only [hlt, ↓reduceIte, Sign3.negate]
            have := hv_in i (by omega) hlt; rw [hv1] at this; exact this
          · simp only [hlt, ↓reduceIte, Sign3.negate]
            have := hopp 1 i (by decide) h1_lt_d (by omega); rw [hv1] at this; exact this
      · exact absurd hv1 (hnz 1 (by decide) (fun h ↦ hd_eq1 h.symm))
      · refine hflip_orbit r false ⟨d.val - 1, by omega⟩ fun i ↦ ?_
        simp only [Bool.false_eq_true, ↓reduceIte, orbitRep_two_zero_spec ⟨d.val, hd_lt5⟩ i hd_ge2]
        by_cases h0d : i.val = 0 ∨ i.val = d.val
        · simp only [h0d, ↓reduceIte]
          rcases h0d with h0 | hd'
          · have : i = 0 := Fin.ext h0; exact this ▸ hv0
          · have : i = d := Fin.ext hd'; exact this ▸ hvd
        · simp only [h0d, ↓reduceIte]
          by_cases hlt : i.val < d.val
          · simp only [hlt, ↓reduceIte]
            have := hv_in i (by omega) hlt; rw [hv1] at this; exact this
          · simp only [hlt, ↓reduceIte]
            have := hopp 1 i (by decide) h1_lt_d (by omega); rw [hv1] at this; exact this

/-! ### Non-2-pierceability, 3-pierceability, and Theorem 3.3 -/

/-- **Repaired Claim 3.5**: no two lines can pierce all 45 elements of `repairedNineGonFamily`. -/
theorem repairedNineGonFamily_not_pierceable_by_two :
    ¬PierceableBy 2 (GeoObj.toSet '' (repairedNineGonFamily : Set GeoObj)) := by
  intro ⟨L, hcard, hpierce⟩
  have hex2 : ∃ L₁ L₂ : Line2D, ∀ g ∈ repairedNineGonFamily,
      L₁.Pierces g.toSet ∨ L₂.Pierces g.toSet := by
    have hlen : L.toList.length ≤ 2 := by rwa [Finset.length_toList]
    have hmem : ∀ ℓ, ℓ ∈ L ↔ ℓ ∈ L.toList := fun ℓ ↦ Finset.mem_toList.symm
    match hL : L.toList with
    | [] =>
      obtain ⟨ℓ, hℓL, -⟩ := hpierce (GeoObj.seg (greenSeg 0)).toSet
        ⟨.seg (greenSeg 0),
          Finset.mem_coe.2 (mem_repairedNineGonFamily.2
            (Or.inl (mem_paperNineGonFamily.2 (Or.inl ⟨0, rfl⟩)))), rfl⟩
      simp [hmem, hL] at hℓL
    | [ℓ₁] =>
      refine ⟨ℓ₁, ℓ₁, fun g hg ↦ ?_⟩
      obtain ⟨ℓ, hℓL, hp⟩ := hpierce g.toSet ⟨g, hg, rfl⟩
      rw [hmem, hL, List.mem_singleton] at hℓL; exact Or.inl (hℓL ▸ hp)
    | [ℓ₁, ℓ₂] =>
      refine ⟨ℓ₁, ℓ₂, fun g hg ↦ ?_⟩
      obtain ⟨ℓ, hℓL, hp⟩ := hpierce g.toSet ⟨g, hg, rfl⟩
      rw [hmem, hL] at hℓL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓL
      rcases hℓL with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    | _ :: _ :: _ :: _ => simp [hL] at hlen
  obtain ⟨L₁, L₂, hcov⟩ := hex2
  let s₁ : Fin 9 → Sign3 := fun i ↦ signOfReal (L₁.eval (ngPt i))
  let s₂ : Fin 9 → Sign3 := fun i ↦ signOfReal (L₂.eval (ngPt i))
  have hmulNonpos_of_pierces : ∀ (ℓ : Line2D) (u v : Pt), ℓ.Pierces (segment ℝ u v) →
      (signOfReal (ℓ.eval u)).mulNonpos (signOfReal (ℓ.eval v)) = true := by
    intro ℓ u v hp
    have hle := (Line2D.pierces_segment_iff ℓ u v).1 hp
    dsimp [signOfReal, Sign3.mulNonpos]; split_ifs <;> first | rfl | (exfalso; nlinarith)
  have hmiss_open_anti : ∀ (ℓ : Line2D) (a : AntiSegment2D), a.openComplement = true →
      (signOfReal (ℓ.eval a.comp.p)).mulNeg (signOfReal (ℓ.eval a.comp.q)) = true →
      ¬ℓ.Pierces a.toSet := by
    intro ℓ a ho hneg ⟨x, hxℓ, hxa⟩
    rw [AntiSegment2D.toSet_openComplement_true ho] at hxa
    have hprod : ℓ.eval a.comp.p * ℓ.eval a.comp.q < 0 := by
      dsimp [signOfReal, Sign3.mulNeg] at hneg; split_ifs at hneg <;> nlinarith
    have hne : ℓ.eval a.comp.p - ℓ.eval a.comp.q ≠ 0 := by
      intro h; have heq : ℓ.eval a.comp.p = ℓ.eval a.comp.q := sub_eq_zero.1 h
      rw [heq] at hprod; nlinarith [sq_nonneg (ℓ.eval a.comp.q)]
    obtain ⟨t, rfl⟩ := mem_supportingLine_affine a.comp hxa.1
    have hev : (1 - t) * ℓ.eval a.comp.p + t * ℓ.eval a.comp.q = 0 := by
      rw [← Line2D.eval_affine_comb, ← Line2D.mem_toSet_iff_eval]; exact hxℓ
    have ht_eq : t = ℓ.eval a.comp.p / (ℓ.eval a.comp.p - ℓ.eval a.comp.q) := by
      rw [eq_div_iff hne]; linarith
    have hp_ne : ℓ.eval a.comp.p ≠ 0 := fun h ↦ by rw [h, zero_mul] at hprod; linarith
    have ht0 : 0 < t := by
      rw [ht_eq]; rcases lt_or_gt_of_ne hp_ne with hp | hp
      · exact div_pos_of_neg_of_neg hp (by nlinarith)
      · exact div_pos hp (by nlinarith)
    have ht1 : t < 1 := by
      rw [ht_eq]; rcases lt_or_gt_of_ne hp_ne with hp | hp
      · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
      · rw [div_lt_one (by nlinarith)]; nlinarith
    exact hxa.2 (by
      rw [Segment2D.toOpenSet_eq_openSegment, openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have hmiss_closed_anti : ∀ (ℓ : Line2D) (a : AntiSegment2D), a.openComplement = false →
      forcesClosedAntiMiss (some (signOfReal (ℓ.eval a.comp.p)))
        (some (signOfReal (ℓ.eval a.comp.q))) = true →
      ¬ℓ.Pierces a.toSet := by
    intro ℓ a hc hfor ⟨x, hxℓ, hxa⟩
    rw [AntiSegment2D.toSet_openComplement_false hc] at hxa
    have hprod_le : ℓ.eval a.comp.p * ℓ.eval a.comp.q ≤ 0 ∧
        ¬(ℓ.eval a.comp.p = 0 ∧ ℓ.eval a.comp.q = 0) := by
      simp only [forcesClosedAntiMiss, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hfor
      dsimp [signOfReal, Sign3.mulNonpos] at hfor
      split_ifs at hfor
      · exact absurd hfor.1 (by decide)
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact absurd hfor.1 (by decide)
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact ⟨by nlinarith, by intro h; linarith⟩
      · exact absurd hfor.2 (by decide)
    have hne : ℓ.eval a.comp.p - ℓ.eval a.comp.q ≠ 0 := by
      intro h; have heq : ℓ.eval a.comp.p = ℓ.eval a.comp.q := sub_eq_zero.1 h
      rw [heq] at hprod_le
      have hq0 : ℓ.eval a.comp.q = 0 := by nlinarith [sq_nonneg (ℓ.eval a.comp.q)]
      exact hprod_le.2 ⟨by linarith, hq0⟩
    obtain ⟨t, rfl⟩ := mem_supportingLine_affine a.comp hxa.1
    have hev : (1 - t) * ℓ.eval a.comp.p + t * ℓ.eval a.comp.q = 0 := by
      rw [← Line2D.eval_affine_comb, ← Line2D.mem_toSet_iff_eval]; exact hxℓ
    have ht_eq : t = ℓ.eval a.comp.p / (ℓ.eval a.comp.p - ℓ.eval a.comp.q) := by
      rw [eq_div_iff hne]; linarith
    have ht0 : 0 ≤ t := by
      rw [ht_eq]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact div_nonneg_of_nonpos (by nlinarith) hlt.le
      · exact div_nonneg (by nlinarith) hgt.le
    have ht1 : t ≤ 1 := by
      rw [ht_eq]; rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [div_le_one_of_neg hlt]; nlinarith
      · rw [div_le_one hgt]; nlinarith
    exact hxa.2 (by
      rw [Segment2D.toClosedSet_eq_segment, segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
  have hw_sound : ∀ (ℓ : Line2D) (k : Fin 9) (sw : Sign3),
      wForcedSign (fun i ↦ signOfReal (ℓ.eval (ngPt i))) k = some sw →
      signOfReal (ℓ.eval (wPt k)) = sw := by
    intro ℓ k sw hfor
    obtain ⟨hw1, hw2⟩ := wPt_affine_eq k
    have hlam := ngLam_pos
    have hray : ∀ (u v : Pt) (sig : Sign3),
        raySign (signOfReal (ℓ.eval u)) (signOfReal (ℓ.eval v)) = some sig →
        signOfReal (ℓ.eval ((1 + ngLam) • u - ngLam • v)) = sig := by
      intro u v sig hr
      have hev : ℓ.eval ((1 + ngLam) • u - ngLam • v) =
          (1 + ngLam) * ℓ.eval u - ngLam * ℓ.eval v := by
        have hcomb : (1 + ngLam) • u - ngLam • v = (1 - (-ngLam)) • u + (-ngLam) • v := by
          module
        rw [hcomb, Line2D.eval_affine_comb]; ring
      rw [hev]; dsimp [signOfReal, raySign] at hr ⊢
      split_ifs at hr ⊢ <;> first | (cases hr; rfl) | (exfalso; nlinarith)
    dsimp [wForcedSign, combineOpt] at hfor
    split at hfor
    · rename_i s' hs'; cases hfor; rw [hw1]; exact hray _ _ _ hs'
    · rw [hw2]; exact hray _ _ _ hfor
  have hu_sound : ∀ (ℓ : Line2D) (k : Fin 9) (su : Sign3),
      uForcedSign (fun i ↦ signOfReal (ℓ.eval (ngPt i))) k = some su →
      signOfReal (ℓ.eval (uPt k)) = su := by
    intro ℓ k su hfor
    obtain ⟨hu1, hu2⟩ := uPt_mem_greens k
    have hopen : ∀ (a b : Fin 9) (sig : Sign3),
        uPt k ∈ openSegment ℝ (ngPt a) (ngPt b) →
        openSegSign (signOfReal (ℓ.eval (ngPt a))) (signOfReal (ℓ.eval (ngPt b))) = some sig →
        signOfReal (ℓ.eval (uPt k)) = sig := by
      intro a b sig hmem ho
      rw [openSegment_eq_image] at hmem; obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hmem
      dsimp only at hteq
      rw [← hteq, Line2D.eval_affine_comb]
      have h1t : 0 < 1 - t := by linarith
      dsimp [signOfReal, openSegSign] at ho ⊢
      split_ifs at ho ⊢ <;> first | (cases ho; rfl) | (exfalso; nlinarith)
    dsimp [uForcedSign, combineOpt] at hfor
    split at hfor
    · rename_i s' hs'; cases hfor
      have h5 : k + 2 + 3 = k + 5 := (by decide : ∀ x : Fin 9, x + 2 + 3 = x + 5) k
      exact hopen (k + 2) (k + 5) _
        (by simpa [Segment2D.toOpenSet_eq_openSegment, h5] using hu1) hs'
    · have h7 : k + 4 + 3 = k + 7 := (by decide : ∀ x : Fin 9, x + 4 + 3 = x + 7) k
      exact hopen (k + 4) (k + 7) _
        (by simpa [Segment2D.toOpenSet_eq_openSegment, h7] using hu2) hfor
  have hsurv : pairSurvives s₁ s₂ = true := by
    rw [pairSurvives, List.all_eq_true]
    intro k _
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    have hmemG : GeoObj.seg (greenSeg k) ∈ repairedNineGonFamily :=
      mem_repairedNineGonFamily.2 (Or.inl (mem_paperNineGonFamily.2 (Or.inl ⟨k, rfl⟩)))
    have hmemR : GeoObj.antiSeg (redAntiSeg k) ∈ repairedNineGonFamily :=
      mem_repairedNineGonFamily.2 (Or.inl (mem_paperNineGonFamily.2 (Or.inr (Or.inl ⟨k, rfl⟩))))
    have hmemO : GeoObj.antiSeg (step3AntiSeg k) ∈ repairedNineGonFamily :=
      mem_repairedNineGonFamily.2 (Or.inr ⟨k, rfl⟩)
    have hmemQ : GeoObj.antiSeg (purpleAntiSeg k) ∈ repairedNineGonFamily :=
      mem_repairedNineGonFamily.2
        (Or.inl (mem_paperNineGonFamily.2 (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))))
    have hmemQt : GeoObj.antiSeg (purpleTildeAntiSeg k) ∈ repairedNineGonFamily :=
      mem_repairedNineGonFamily.2
        (Or.inl (mem_paperNineGonFamily.2 (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))))
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases hcov _ hmemG with h1 | h2
      · exact Or.inl (hmulNonpos_of_pierces L₁ _ _ h1)
      · exact Or.inr (hmulNonpos_of_pierces L₂ _ _ h2)
    · rcases hcov _ hmemR with h1 | h2
      · left; exact Bool.eq_false_iff.2 fun h ↦ hmiss_open_anti L₁ (redAntiSeg k) rfl h h1
      · right; exact Bool.eq_false_iff.2 fun h ↦ hmiss_open_anti L₂ (redAntiSeg k) rfl h h2
    · rcases hcov _ hmemO with h1 | h2
      · left; exact Bool.eq_false_iff.2 fun h ↦ hmiss_open_anti L₁ (step3AntiSeg k) rfl h h1
      · right; exact Bool.eq_false_iff.2 fun h ↦ hmiss_open_anti L₂ (step3AntiSeg k) rfl h h2
    · rcases hcov _ hmemQ with h1 | h2
      · left; exact Bool.eq_false_iff.2 fun h ↦ by
          cases hw : wForcedSign s₁ k <;> cases hu : uForcedSign s₁ k <;>
            rw [hw, hu] at h
          · cases h
          · cases h
          · cases h
          · rename_i sw su
            rw [← hw_sound L₁ k sw hw, ← hu_sound L₁ k su hu] at h
            exact hmiss_closed_anti L₁ (purpleAntiSeg k) rfl h h1
      · right; exact Bool.eq_false_iff.2 fun h ↦ by
          cases hw : wForcedSign s₂ k <;> cases hu : uForcedSign s₂ k <;>
            rw [hw, hu] at h
          · cases h
          · cases h
          · cases h
          · rename_i sw su
            rw [← hw_sound L₂ k sw hw, ← hu_sound L₂ k su hu] at h
            exact hmiss_closed_anti L₂ (purpleAntiSeg k) rfl h h2
    · rcases hcov _ hmemQt with h1 | h2
      · left; exact Bool.eq_false_iff.2 fun h ↦ by
          cases hw : wForcedSign s₁ k <;> cases hu : uForcedSign s₁ (k + 1) <;>
            rw [hw, hu] at h
          · cases h
          · cases h
          · cases h
          · rename_i sw su
            rw [← hw_sound L₁ k sw hw, ← hu_sound L₁ (k + 1) su hu] at h
            exact hmiss_closed_anti L₁ (purpleTildeAntiSeg k) rfl h h1
      · right; exact Bool.eq_false_iff.2 fun h ↦ by
          cases hw : wForcedSign s₂ k <;> cases hu : uForcedSign s₂ (k + 1) <;>
            rw [hw, hu] at h
          · cases h
          · cases h
          · cases h
          · rename_i sw su
            rw [← hw_sound L₂ k sw hw, ← hu_sound L₂ (k + 1) su hu] at h
            exact hmiss_closed_anti L₂ (purpleTildeAntiSeg k) rfl h h2
  obtain ⟨r₁, neg₁, t₁, hs₁⟩ := line_sign_in_orbit L₁
  obtain ⟨r₂, neg₂, t₂, hs₂⟩ := line_sign_in_orbit L₂
  have hneg_inv : ∀ (a b : Fin 9 → Sign3) (na nb : Bool),
      pairSurvives (fun i ↦ if na then (a i).negate else a i)
        (fun i ↦ if nb then (b i).negate else b i) = pairSurvives a b := by
    intro a b na nb
    have hmn : ∀ (x y : Sign3) (n : Bool),
        (if n then x.negate else x).mulNonpos (if n then y.negate else y) = x.mulNonpos y := by
      intro x y n; cases n <;> cases x <;> cases y <;> rfl
    have hmg : ∀ (x y : Sign3) (n : Bool),
        (if n then x.negate else x).mulNeg (if n then y.negate else y) = x.mulNeg y := by
      intro x y n; cases n <;> cases x <;> cases y <;> rfl
    have hray_neg : ∀ (x y : Sign3),
        raySign x.negate y.negate = (raySign x y).map Sign3.negate := by
      intro x y; cases x <;> cases y <;> rfl
    have hopen_neg : ∀ (x y : Sign3),
        openSegSign x.negate y.negate = (openSegSign x y).map Sign3.negate := by
      intro x y; cases x <;> cases y <;> rfl
    have hcomb_neg : ∀ o1 o2 : Option Sign3,
        combineOpt (o1.map Sign3.negate) (o2.map Sign3.negate) =
          (combineOpt o1 o2).map Sign3.negate := by
      intro o1 o2; cases o1 <;> cases o2 <;> rfl
    have hfcm : ∀ (o1 o2 : Option Sign3) (n : Bool),
        forcesClosedAntiMiss (if n then o1.map Sign3.negate else o1)
          (if n then o2.map Sign3.negate else o2) = forcesClosedAntiMiss o1 o2 := by
      intro o1 o2 n; cases n
      · rfl
      · cases o1 with
        | none => rfl
        | some s1 => cases o2 with
          | none => rfl
          | some s2 => cases s1 <;> cases s2 <;> rfl
    have hw_neg : ∀ (f : Fin 9 → Sign3) (n : Bool) (k : Fin 9),
        wForcedSign (fun i ↦ if n then (f i).negate else f i) k =
          if n then (wForcedSign f k).map Sign3.negate else wForcedSign f k := by
      intro f n k; cases n
      · rfl
      · simp [wForcedSign, hray_neg, hcomb_neg]
    have hu_neg : ∀ (f : Fin 9 → Sign3) (n : Bool) (k : Fin 9),
        uForcedSign (fun i ↦ if n then (f i).negate else f i) k =
          if n then (uForcedSign f k).map Sign3.negate else uForcedSign f k := by
      intro f n k; cases n
      · rfl
      · simp [uForcedSign, hopen_neg, hcomb_neg]
    simp only [pairSurvives, hmn, hmg, hw_neg, hu_neg, hfcm]
  have hrot_inv : ∀ (r : Fin 9) (a b : Fin 9 → Sign3),
      pairSurvives (rotSign r a) (rotSign r b) = pairSurvives a b := by
    intro r a b
    have hw_rot : ∀ (f : Fin 9 → Sign3) (k : Fin 9),
        wForcedSign (rotSign r f) k = wForcedSign f (k + r) := by
      intro f k
      simp only [wForcedSign, rotSign]
      rw [(by decide : ∀ x y : Fin 9, x - 1 + y = x + y - 1) k r,
        (by decide : ∀ x y : Fin 9, x + 1 + y = x + y + 1) k r,
        (by decide : ∀ x y : Fin 9, x + 2 + y = x + y + 2) k r]
    have hu_rot : ∀ (f : Fin 9 → Sign3) (k : Fin 9),
        uForcedSign (rotSign r f) k = uForcedSign f (k + r) := by
      intro f k
      simp only [uForcedSign, rotSign]
      rw [(by decide : ∀ x y : Fin 9, x + 2 + y = x + y + 2) k r,
        (by decide : ∀ x y : Fin 9, x + 5 + y = x + y + 5) k r,
        (by decide : ∀ x y : Fin 9, x + 4 + y = x + y + 4) k r,
        (by decide : ∀ x y : Fin 9, x + 7 + y = x + y + 7) k r]
    have hstep : ∀ k : Fin 9,
        (((rotSign r a k).mulNonpos (rotSign r a (k + 3)) ||
            (rotSign r b k).mulNonpos (rotSign r b (k + 3))) &&
          !((rotSign r a k).mulNeg (rotSign r a (k + 4)) &&
            (rotSign r b k).mulNeg (rotSign r b (k + 4))) &&
          !((rotSign r a k).mulNeg (rotSign r a (k + 3)) &&
            (rotSign r b k).mulNeg (rotSign r b (k + 3))) &&
          !(forcesClosedAntiMiss (wForcedSign (rotSign r a) k) (uForcedSign (rotSign r a) k) &&
            forcesClosedAntiMiss (wForcedSign (rotSign r b) k) (uForcedSign (rotSign r b) k)) &&
          !(forcesClosedAntiMiss (wForcedSign (rotSign r a) k)
              (uForcedSign (rotSign r a) (k + 1)) &&
            forcesClosedAntiMiss (wForcedSign (rotSign r b) k)
              (uForcedSign (rotSign r b) (k + 1)))) =
        (((a (k + r)).mulNonpos (a (k + r + 3)) || (b (k + r)).mulNonpos (b (k + r + 3))) &&
          !((a (k + r)).mulNeg (a (k + r + 4)) && (b (k + r)).mulNeg (b (k + r + 4))) &&
          !((a (k + r)).mulNeg (a (k + r + 3)) && (b (k + r)).mulNeg (b (k + r + 3))) &&
          !(forcesClosedAntiMiss (wForcedSign a (k + r)) (uForcedSign a (k + r)) &&
            forcesClosedAntiMiss (wForcedSign b (k + r)) (uForcedSign b (k + r))) &&
          !(forcesClosedAntiMiss (wForcedSign a (k + r)) (uForcedSign a (k + r + 1)) &&
            forcesClosedAntiMiss (wForcedSign b (k + r)) (uForcedSign b (k + r + 1)))) := by
      intro k
      have h1 : k + 3 + r = k + r + 3 := (by decide : ∀ x y : Fin 9, x + 3 + y = x + y + 3) k r
      have h2 : k + 4 + r = k + r + 4 := (by decide : ∀ x y : Fin 9, x + 4 + y = x + y + 4) k r
      have h3 : k + 1 + r = k + r + 1 := (by decide : ∀ x y : Fin 9, x + 1 + y = x + y + 1) k r
      simp only [rotSign, hw_rot, hu_rot, h1, h2, h3]
    apply Bool.eq_iff_iff.2
    simp only [pairSurvives, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h k
      have hk := h (k - r)
      rw [hstep (k - r), (by decide : ∀ x y : Fin 9, x - y + y = x) k r] at hk
      exact hk
    · intro h k
      rw [hstep k]
      exact h (k + r)
  have h1 : pairSurvives (rotSign r₁ (orbitRep t₁)) (rotSign r₂ (orbitRep t₂)) = true := by
    have := hsurv
    rw [show s₁ = _ from hs₁, show s₂ = _ from hs₂, hneg_inv] at this
    exact this
  have h2 : pairSurvives (orbitRep t₁) (rotSign (r₂ - r₁) (orbitRep t₂)) = true := by
    have hr := hrot_inv (-r₁) (rotSign r₁ (orbitRep t₁)) (rotSign r₂ (orbitRep t₂))
    rw [h1] at hr
    have ha : rotSign (-r₁) (rotSign r₁ (orbitRep t₁)) = orbitRep t₁ := by
      funext i; simp only [rotSign]
      rw [(by decide : ∀ x y : Fin 9, x + -y + y = x) i r₁]
    have hb : rotSign (-r₁) (rotSign r₂ (orbitRep t₂)) = rotSign (r₂ - r₁) (orbitRep t₂) := by
      funext i; simp only [rotSign]
      rw [(by decide : ∀ x y z : Fin 9, x + -y + z = x + (z - y)) i r₁ r₂]
    rw [ha, hb] at hr
    exact hr
  rw [no_orbit_pair_survives t₁ (r₂ - r₁) t₂] at h2
  cases h2

/-- Three lines suffice to pierce `repairedNineGonFamily` (`L₁ = line(p₀, p₂)` and
`L₂ = line(p₃, p₅)` pierce all 9 green segments, and one far-away line pierces all 36
anti-segments). -/
theorem repairedNineGonFamily_pierceable_by_three :
    PierceableBy 3 (GeoObj.toSet '' (repairedNineGonFamily : Set GeoObj)) := by
  classical
  let L₁ : Line2D := Line2D.ofPoints (ngPt 0) (ngPt 2)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  let L₂ : Line2D := Line2D.ofPoints (ngPt 3) (ngPt 5)
    (fun h ↦ absurd (ngPt_injective h) (by decide))
  obtain ⟨hg, -, -⟩ := paperNineGonFamily_prolonged_pierceable_by_two
  let antis : Finset AntiSegment2D := Finset.univ.image antiOfIdx
  obtain ⟨L₃, hL₃⟩ := exists_line_piercing_all_antiSegments antis
  refine ⟨{L₁, L₂, L₃},
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1), ?_⟩
  rintro _ ⟨g, hgF, rfl⟩
  rw [Finset.mem_coe, mem_repairedNineGonFamily, mem_paperNineGonFamily] at hgF
  rcases hgF with (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · rcases hg k with h1 | h2
    · exact ⟨L₁, by simp, h1⟩
    · exact ⟨L₂, by simp, h2⟩
  · exact ⟨L₃, by simp, hL₃ (redAntiSeg k)
      (Finset.mem_image.2 ⟨(0, k), Finset.mem_univ _, rfl⟩)⟩
  · exact ⟨L₃, by simp, hL₃ (purpleAntiSeg k)
      (Finset.mem_image.2 ⟨(2, k), Finset.mem_univ _, rfl⟩)⟩
  · exact ⟨L₃, by simp, hL₃ (purpleTildeAntiSeg k)
      (Finset.mem_image.2 ⟨(3, k), Finset.mem_univ _, rfl⟩)⟩
  · exact ⟨L₃, by simp, hL₃ (step3AntiSeg k)
      (Finset.mem_image.2 ⟨(1, k), Finset.mem_univ _, rfl⟩)⟩

/-- **Theorem 3.3 (`thm:3lines_necessary`, `main.tex:281-284`)**:
There exists a finite family `F` of segments and anti-segments in `ℝ²` such that any three
elements of `F` can be pierced by a single line (`T(3)`), yet three lines are necessary (and
sufficient) to pierce `F`. -/
theorem thm_3lines_necessary :
    ∃ F : Finset GeoObj,
      HasTkProperty 3 (GeoObj.toSet '' (F : Set GeoObj)) ∧
      ¬PierceableBy 2 (GeoObj.toSet '' (F : Set GeoObj)) ∧
      PierceableBy 3 (GeoObj.toSet '' (F : Set GeoObj)) :=
  ⟨repairedNineGonFamily, repairedNineGonFamily_hasT3,
    repairedNineGonFamily_not_pierceable_by_two, repairedNineGonFamily_pierceable_by_three⟩

end Papers.arxiv_2604_23330
