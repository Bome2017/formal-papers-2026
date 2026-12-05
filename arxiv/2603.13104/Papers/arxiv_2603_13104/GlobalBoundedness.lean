module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.AsymptoticDecay

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bianchi Types VIII and IX: Supercritical Boundedness and Full Lemma

Formalization of uniform forward boundedness of `N₁, N₂, N₃` in the supercritical regime
`v ∈ (1/2, 1)` for Bianchi types VIII and IX, combining global forward existence and curvature
bounds (`Papers.arxiv_2603_13104.GlobalExistence`) with asymptotic decay
`lim_{τ_- → ∞} Δ(τ_-) = 0` (`Papers.arxiv_2603_13104.AsymptoticDecay`) to establish the
complete Lemma in both 5D Misner and 6D variables under standard Lean axioms.

## Main declarations

* **Supercritical boundedness**: `exists_coord_bound_of_isSolution5On_supercritical`,
  `bddAbove_norm_of_isSolution5On_supercritical`,
  `bddAbove_norm_of_isSolution6On_supercritical`, `lemma_bdd_bianchi5`, `lemma_bdd_bianchi6`.

## Source correspondence

* `main.tex`: `\label{lem:bdd}`,
  `\label{SigmaBOUND}`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 5. Supercritical Boundedness of `N_α` for `v ∈ (1/2, 1)` -/

section SupercriticalBoundedness

private def maxAbsN5 (y : EuclideanSpace ℝ (Fin 5)) : ℝ := max |y 2| (max |y 3| |y 4|)

private theorem maxAbsN5_negN5 (y : EuclideanSpace ℝ (Fin 5)) :
    maxAbsN5 (negN5 y) = maxAbsN5 y := by
  simp [maxAbsN5, Matrix.cons_val]

private theorem maxAbsN5_swap23Five (y : EuclideanSpace ℝ (Fin 5)) :
    maxAbsN5 (swap23Five y) = maxAbsN5 y := by
  simp only [maxAbsN5, swap23Five_apply, Matrix.cons_val]; rw [max_comm |y 4| |y 3|]

private theorem maxAbsN5_cycle5 (y : EuclideanSpace ℝ (Fin 5)) :
    maxAbsN5 (cycle5 y) = maxAbsN5 y := by
  simp only [maxAbsN5, cycle5_apply, Matrix.cons_val]; grind

private theorem maxAbsN5_cycle5_symm (y : EuclideanSpace ℝ (Fin 5)) :
    maxAbsN5 (cycle5.symm y) = maxAbsN5 y := by
  simp only [maxAbsN5, cycle5_symm_apply, Matrix.cons_val]; grind

private def hasDominantPair5 (y : EuclideanSpace ℝ (Fin 5)) : Prop :=
  (|y 2| < 1 / 4 ∧ 5 ≤ |y 3| ∧ 5 ≤ |y 4|) ∨
  (|y 3| < 1 / 4 ∧ 5 ≤ |y 4| ∧ 5 ≤ |y 2|) ∨
  (|y 4| < 1 / 4 ∧ 5 ≤ |y 2| ∧ 5 ≤ |y 3|)

private theorem hasDominantPair5_negN5 {y : EuclideanSpace ℝ (Fin 5)} :
    hasDominantPair5 (negN5 y) ↔ hasDominantPair5 y := by
  simp [hasDominantPair5, Matrix.cons_val]

private theorem hasDominantPair5_swap23Five {y : EuclideanSpace ℝ (Fin 5)} :
    hasDominantPair5 (swap23Five y) ↔ hasDominantPair5 y := by
  simp [hasDominantPair5, Matrix.cons_val]; tauto

private theorem hasDominantPair5_cycle5 {y : EuclideanSpace ℝ (Fin 5)} :
    hasDominantPair5 (cycle5 y) ↔ hasDominantPair5 y := by
  simp [hasDominantPair5, Matrix.cons_val]; tauto

private theorem hasDominantPair5_cycle5_symm {y : EuclideanSpace ℝ (Fin 5)} :
    hasDominantPair5 (cycle5.symm y) ↔ hasDominantPair5 y := by
  simp [hasDominantPair5, Matrix.cons_val]; tauto

private theorem exists_canonical_symm5 (y : EuclideanSpace ℝ (Fin 5)) :
    ∃ z : EuclideanSpace ℝ (Fin 5),
      |z 2| ≤ |z 3| ∧ |z 3| ≤ z 4 ∧ z 4 = maxAbsN5 y ∧
      constraint5 z = constraint5 y ∧ delta5 z = delta5 y ∧ omegaK5 z = omegaK5 y ∧
      (hasDominantPair5 z ↔ hasDominantPair5 y) := by
  have hperm : ∃ w : EuclideanSpace ℝ (Fin 5),
      |w 2| ≤ |w 3| ∧ |w 3| ≤ |w 4| ∧ maxAbsN5 w = maxAbsN5 y ∧
      constraint5 w = constraint5 y ∧ delta5 w = delta5 y ∧ omegaK5 w = omegaK5 y ∧
      (hasDominantPair5 w ↔ hasDominantPair5 y) := by
    rcases le_total |y 2| |y 3| with h12 | h21
    · rcases le_total |y 3| |y 4| with h23 | h32
      · exact ⟨y, h12, h23, rfl, rfl, rfl, rfl, Iff.rfl⟩
      · rcases le_total |y 2| |y 4| with h13 | h31
        · exact ⟨swap23Five y, h13, h32, maxAbsN5_swap23Five y, constraint5_swap23Five y,
            delta5_swap23Five y, omegaK5_swap23Five y, hasDominantPair5_swap23Five⟩
        · exact ⟨cycle5.symm y, h31, h12, maxAbsN5_cycle5_symm y, constraint5_cycle5_symm y,
            delta5_cycle5_symm y, omegaK5_cycle5_symm y, hasDominantPair5_cycle5_symm⟩
    · rcases le_total |y 2| |y 4| with h13 | h31
      · exact ⟨swap23Five (cycle5 y), h21, h13,
          by simp [maxAbsN5_swap23Five, maxAbsN5_cycle5],
          by simp [constraint5_swap23Five, constraint5_cycle5],
          by simp [delta5_swap23Five, delta5_cycle5],
          by simp [omegaK5_swap23Five, omegaK5_cycle5],
          hasDominantPair5_swap23Five.trans hasDominantPair5_cycle5⟩
      · rcases le_total |y 3| |y 4| with h23 | h32
        · exact ⟨cycle5 y, h23, h31, maxAbsN5_cycle5 y, constraint5_cycle5 y,
            delta5_cycle5 y, omegaK5_cycle5 y, hasDominantPair5_cycle5⟩
        · exact ⟨swap23Five (cycle5.symm y), h32, h21,
            by simp [maxAbsN5_swap23Five, maxAbsN5_cycle5_symm],
            by simp [constraint5_swap23Five, constraint5_cycle5_symm],
            by simp [delta5_swap23Five, delta5_cycle5_symm],
            by simp [omegaK5_swap23Five, omegaK5_cycle5_symm],
            hasDominantPair5_swap23Five.trans hasDominantPair5_cycle5_symm⟩
  obtain ⟨w, hw12, hw23, hw_inv⟩ := hperm
  have hw_max : |w 4| = maxAbsN5 y := by rw [← hw_inv.1]; dsimp [maxAbsN5]; grind
  rcases le_total 0 (w 4) with hw4 | hw4
  · have ha4 : |w 4| = w 4 := abs_of_nonneg hw4
    exact ⟨w, hw12, ha4 ▸ hw23, ha4 ▸ hw_max, hw_inv.2⟩
  · have ha4 : |w 4| = -w 4 := abs_of_nonpos hw4
    refine ⟨negN5 w, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.cons_val] using hw12
    · simp only [negN5_apply, Matrix.cons_val, abs_neg]; linarith
    · simp only [negN5_apply, Matrix.cons_val]; linarith
    · simp [hw_inv.2, hasDominantPair5_negN5]

private theorem dominant_pair_of_large_maxAbsN5 {y : EuclideanSpace ℝ (Fin 5)} {D : ℝ}
    (hc : constraint5 y = 0) (hdel : delta5 y ≤ D)
    (hlarge : 16 * Real.sqrt (D ^ 3 / 27) + 10 ≤ maxAbsN5 y) :
    let K_r := Real.sqrt (D ^ 3 / 27)
    hasDominantPair5 y ∧
    (|y 2| < 1 / 4 → 0 < y 3 → 0 < y 4 →
      maxAbsN5 y ≤ y 3 + y 4 ∧ (y 3 - y 4) ^ 2 ≤ 2 ∧ |y 2| * (y 3 + y 4) ≤ 8 * K_r) := by
  intro K_r
  have hKr : 0 ≤ K_r := Real.sqrt_nonneg _
  obtain ⟨z, hz12, hz23, hz4_max, hcon_z, hdel_z, _, hdom_iff⟩ := exists_canonical_symm5 y
  have hom_z1 : omegaK5 z ≤ 1 := omegaK5_le_one_of_constraint5 (hcon_z.trans hc)
  have hr_z : |z 2 * z 3 * z 4| ≤ K_r := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    have hcb : delta5 z ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (delta5_nonneg z) (hdel_z ▸ hdel) 3
    rw [cube_delta5_eq] at hcb; linarith
  have hc_ge : 16 * K_r + 10 ≤ z 4 := by linarith
  have hz3_pos : 0 < z 3 := by
    by_contra hle; push Not at hle
    have habs3 : |z 3| = -z 3 := abs_of_nonpos hle
    have hz2_le : z 2 ≤ -z 3 := (le_abs_self (z 2)).trans (habs3 ▸ hz12)
    have hom_big : z 4 ^ 2 ≤ omegaK5 z := by
      rw [omegaK5_def]
      have : 0 ≤ z 2 ^ 2 + 3 * z 3 ^ 2 + 2 * (z 3 + z 4) * (-z 3 - z 2) :=
        add_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      linarith
    nlinarith
  have habs3 : |z 3| = z 3 := abs_of_pos hz3_pos
  have hz2_qtr : |z 2| < 1 / 4 := by
    by_contra hge; push Not at hge
    have hz3_ge : 1 / 4 ≤ z 3 := hge.trans (habs3 ▸ hz12)
    have : |z 2| * z 3 * z 4 ≤ K_r := by
      simpa [abs_mul, abs_of_pos hz3_pos,
        abs_of_pos (by linarith : 0 < z 4)] using hr_z
    have : (1 / 4 : ℝ) * (1 / 4) ≤ |z 2| * z 3 :=
      mul_le_mul hge hz3_ge (by norm_num) (abs_nonneg _)
    nlinarith
  have hz3_ge5 : 5 ≤ z 3 := by
    by_contra hlt; push Not at hlt
    have h1 : 2 * z 2 * (z 3 + z 4) ≤ (1 / 2) * (z 3 + z 4) := by
      nlinarith only [(abs_le.mp hz2_qtr.le).2, hz3_pos, hc_ge, hKr]
    have hom' :
        z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 - 2 * z 2 * z 3 - 2 * z 3 * z 4 - 2 * z 4 * z 2 ≤ 1 := by
      simpa [omegaK5_def] using hom_z1
    nlinarith only [hom', h1, hlt, hz3_pos, hc_ge, hKr, sq_nonneg (z 2)]
  have hz4_ge5 : 5 ≤ |z 4| := by
    rw [abs_of_pos (by linarith [hc_ge, hKr] : 0 < z 4)]; linarith [hc_ge, hKr]
  have hdom : hasDominantPair5 y := hdom_iff.mp (Or.inl ⟨hz2_qtr, habs3.symm ▸ hz3_ge5, hz4_ge5⟩)
  refine ⟨hdom, fun hy2_small hy3_pos hy4_pos ↦ ?_⟩
  have hsum_ge : maxAbsN5 y ≤ y 3 + y 4 := by
    have : maxAbsN5 y = max (y 3) (y 4) := by
      dsimp [maxAbsN5]; rw [abs_of_pos hy3_pos, abs_of_pos hy4_pos]
      exact max_eq_right (by
        have h10 : 10 ≤ max |y 2| (max (y 3) (y 4)) := by
          dsimp [maxAbsN5] at hlarge
          rw [abs_of_pos hy3_pos, abs_of_pos hy4_pos] at hlarge
          linarith
        rcases le_max_iff.mp h10 with h | h <;> linarith)
    rw [this]; exact max_le (by linarith) (by linarith)
  have hsum10 : 16 * K_r + 10 ≤ y 3 + y 4 := by linarith
  have hom_y1 : omegaK5 y ≤ 1 := omegaK5_le_one_of_constraint5 hc
  have hr_y : |y 2| * y 3 * y 4 ≤ K_r := by
    rw [← abs_of_pos hy3_pos, ← abs_of_pos hy4_pos, ← abs_mul, ← abs_mul,
      ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hcb : delta5 y ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (delta5_nonneg y) hdel 3
    rw [cube_delta5_eq] at hcb; linarith
  have hmin_ge : (y 3 + y 4) / 4 ≤ min (y 3) (y 4) := by
    by_contra hlt; push Not at hlt
    have hdiff : (y 3 + y 4) / 2 < max (y 3) (y 4) - min (y 3) (y 4) := by
      linarith [min_add_max (y 3) (y 4)]
    have hsq_diff : (y 3 + y 4) ^ 2 / 4 < (y 3 - y 4) ^ 2 := by
      have : (y 3 - y 4) ^ 2 = (max (y 3) (y 4) - min (y 3) (y 4)) ^ 2 := by
        have h1 := min_add_max (y 3) (y 4); have h2 := min_mul_max (y 3) (y 4)
        linear_combination
          4 * h2 - (y 3 + y 4 + min (y 3) (y 4) + max (y 3) (y 4)) * h1
      rw [this]; nlinarith
    have h2y2 : 2 * y 2 * (y 3 + y 4) ≤ (y 3 + y 4) / 2 := by
      nlinarith only [(abs_le.mp hy2_small.le).2, hy3_pos, hy4_pos]
    have hom' :
        y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 - 2 * y 2 * y 3 - 2 * y 3 * y 4 - 2 * y 4 * y 2 ≤ 1 := by
      simpa [omegaK5_def] using hom_y1
    nlinarith only [hom', hsq_diff, h2y2, hsum10, hKr, sq_nonneg (y 2)]
  have hprod_ge : (y 3 + y 4) ^ 2 / 8 ≤ y 3 * y 4 := by
    have hmax_ge : (y 3 + y 4) / 2 ≤ max (y 3) (y 4) := by
      linarith [min_add_max (y 3) (y 4), min_le_max (a := y 3) (b := y 4)]
    have hmul : min (y 3) (y 4) * max (y 3) (y 4) = y 3 * y 4 := min_mul_max (y 3) (y 4)
    nlinarith
  set y2 : ℝ := y 2; set y3 : ℝ := y 3; set y4 : ℝ := y 4
  have hprod_small : |y2| * (y3 + y4) ^ 2 ≤ 8 * K_r := by
    have h1 : |y2| * ((y3 + y4) ^ 2 / 8) ≤ |y2| * (y3 * y4) :=
      mul_le_mul_of_nonneg_left hprod_ge (abs_nonneg y2)
    have h2 : |y2| * (y3 * y4) ≤ K_r := by dsimp [y2, y3, y4]; rw [← mul_assoc]; exact hr_y
    linarith only [h1, h2]
  have hy2_sum : |y2| * (y3 + y4) ≤ 8 * K_r := by
    have h1 : |y2| * (y3 + y4) ≤ |y2| * (y3 + y4) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hsum10, hKr]) (abs_nonneg y2)
    linarith only [h1, hprod_small]
  have h2y2_one : 2 * (|y2| * (y3 + y4)) ≤ 1 := by
    nlinarith only [hprod_small, hsum10, hKr, abs_nonneg y2]
  have hdiff_sq : (y3 - y4) ^ 2 ≤ 2 := by
    have h2y : 2 * y2 * (y3 + y4) ≤ 2 * (|y2| * (y3 + y4)) := by
      nlinarith only [le_abs_self y2, hsum10, hKr]
    have hom' : y2 ^ 2 + y3 ^ 2 + y4 ^ 2 - 2 * y2 * y3 - 2 * y3 * y4 - 2 * y4 * y2 ≤ 1 := by
      simpa [y2, y3, y4, omegaK5_def] using hom_y1
    nlinarith only [hom', h2y, h2y2_one, sq_nonneg y2]
  exact ⟨hsum_ge, hdiff_sq, hy2_sum⟩

private noncomputable def lyapG (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.log (y 3 * y 4) - (2 * v / Real.sqrt 3) * (y 1 * (y 3 - y 4) / (y 3 + y 4))

private noncomputable def remG (v : ℝ) (y : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (2 * v / Real.sqrt 3) * (4 * v * (sigmaSq5 y - 1)) * y 1 *
    (y 3 - y 4) / (y 3 + y 4) +
  4 * v * y 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) -
  4 * v * y 1 ^ 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) ^ 2 +
  4 * v * (y 2 ^ 2 - 2 * y 2 * (y 3 + y 4))

private theorem hasDerivWithinAt_lyapG {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {I : Set ℝ} {t : ℝ} (ht : HasDerivWithinAt γ (bianchi5VF v (γ t)) I t)
    (hcon : constraint5 (γ t) = 0) (hn2 : 0 < γ t 3) (hn3 : 0 < γ t 4) :
    HasDerivWithinAt (fun τ ↦ lyapG v (γ τ))
      (-4 * (v * γ t 0 ^ 2 + γ t 0 + v) + remG v (γ t)) I t := by
  set y := γ t
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hp_pos : 0 < y 3 * y 4 := mul_pos hn2 hn3
  have hs_pos : 0 < y 3 + y 4 := add_pos hn2 hn3
  rw [hasDerivWithinAt_euclidean_iff] at ht
  set d1 : ℝ := bianchi5VF v y 1; set d3 : ℝ := bianchi5VF v y 3; set d4 : ℝ := bianchi5VF v y 4
  have hp_d : HasDerivWithinAt (fun τ ↦ γ τ 3 * γ τ 4) (d3 * y 4 + y 3 * d4) I t :=
    (ht 3).mul (ht 4)
  have hlog_d : HasDerivWithinAt (fun τ ↦ Real.log (γ τ 3 * γ τ 4))
      ((y 3 * y 4)⁻¹ * (d3 * y 4 + y 3 * d4)) I t :=
    HasDerivAt.comp_hasDerivWithinAt t (Real.hasDerivAt_log hp_pos.ne') hp_d
  have hnum_d : HasDerivWithinAt (fun τ ↦ γ τ 1 * (γ τ 3 - γ τ 4))
      (d1 * (y 3 - y 4) + y 1 * (d3 - d4)) I t :=
    (ht 1).mul ((ht 3).sub (ht 4))
  have hquot_d : HasDerivWithinAt
      (fun τ ↦ (2 * v / Real.sqrt 3) * (γ τ 1 * (γ τ 3 - γ τ 4) / (γ τ 3 + γ τ 4)))
      ((2 * v / Real.sqrt 3) * (((d1 * (y 3 - y 4) + y 1 * (d3 - d4)) * (y 3 + y 4) -
        y 1 * (y 3 - y 4) * (d3 + d4)) / (y 3 + y 4) ^ 2)) I t :=
    (hnum_d.div ((ht 3).add (ht 4)) hs_pos.ne').const_mul (2 * v / Real.sqrt 3)
  refine (hlog_d.sub hquot_d).congr_deriv ?_
  have hd1 : d1 = 4 * v * (1 - (y 0 ^ 2 + y 1 ^ 2)) * y 1 +
      2 * Real.sqrt 3 * (y 4 - y 3) * (y 2 - y 3 - y 4) := by
    simp only [d1, bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def, shearForceMinus5_def]
  have hd3 : d3 = -2 * (2 * v * (y 0 ^ 2 + y 1 ^ 2) + y 0 + Real.sqrt 3 * y 1) * y 3 := by
    simp only [d3, bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def]
  have hd4 : d4 = -2 * (2 * v * (y 0 ^ 2 + y 1 ^ 2) + y 0 - Real.sqrt 3 * y 1) * y 4 := by
    simp only [d4, bianchi5VF_apply, Matrix.cons_val, sigmaSq5_def]
  have hcon_eq : y 1 ^ 2 = 1 - y 0 ^ 2 - (y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 -
      2 * y 2 * y 3 - 2 * y 3 * y 4 - 2 * y 4 * y 2) := by
    rw [constraint5_def, sigmaSq5_def, omegaK5_def] at hcon; linarith
  dsimp only [remG]
  rw [sigmaSq5_def, hd1, hd3, hd4]
  set x0 : ℝ := y 0; set x1 : ℝ := y 1; set x2 : ℝ := y 2; set x3 : ℝ := y 3; set x4 : ℝ := y 4
  have hpart1 : (x3 * x4)⁻¹ *
      (-2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 + Real.sqrt 3 * x1) * x3 * x4 +
        x3 * (-2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 - Real.sqrt 3 * x1) * x4)) =
      -4 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0) := by
    field_simp [hn2.ne', hn3.ne']; ring
  have hpart2 : ((4 * v * (1 - (x0 ^ 2 + x1 ^ 2)) * x1 +
        2 * Real.sqrt 3 * (x4 - x3) * (x2 - x3 - x4)) * (x3 - x4) +
      x1 * (-2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 + Real.sqrt 3 * x1) * x3 -
        -2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 - Real.sqrt 3 * x1) * x4)) * (x3 + x4) -
      x1 * (x3 - x4) *
        (-2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 + Real.sqrt 3 * x1) * x3 +
          -2 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0 - Real.sqrt 3 * x1) * x4) =
      -(4 * v * ((x0 ^ 2 + x1 ^ 2) - 1)) * x1 * (x3 - x4) * (x3 + x4) -
      2 * Real.sqrt 3 * (x3 - x4) ^ 2 * (x2 - x3 - x4) * (x3 + x4) -
      8 * Real.sqrt 3 * x1 ^ 2 * x3 * x4 := by ring
  rw [hpart1, hpart2]
  have h4x34 : 4 * x3 * x4 = (x3 + x4) ^ 2 - (x3 - x4) ^ 2 := by ring
  have hmain : -4 * (2 * v * (x0 ^ 2 + x1 ^ 2) + x0) -
      2 * v / Real.sqrt 3 * (-(4 * v * ((x0 ^ 2 + x1 ^ 2) - 1)) * x1 *
        (x3 - x4) * (x3 + x4) -
        2 * Real.sqrt 3 * (x3 - x4) ^ 2 * (x2 - x3 - x4) * (x3 + x4) -
        2 * Real.sqrt 3 * x1 ^ 2 * (4 * x3 * x4)) / (x3 + x4) ^ 2 =
      -4 * (v * x0 ^ 2 + x0 + v) +
        (2 * v / Real.sqrt 3 * (4 * v * ((x0 ^ 2 + x1 ^ 2) - 1)) * x1 *
          (x3 - x4) / (x3 + x4) +
        4 * v * x2 * (x3 - x4) ^ 2 / (x3 + x4) -
        4 * v * x1 ^ 2 * (x3 - x4) ^ 2 / (x3 + x4) ^ 2 +
        4 * v * (x2 ^ 2 - 2 * x2 * (x3 + x4))) := by
    rw [h4x34]; field_simp [hs_pos.ne', hrt3]
    linear_combination -4 * v * Real.sqrt 3 * (x3 + x4) ^ 2 * hcon_eq
  convert hmain using 1; ring

private theorem remG_abs_le {v D : ℝ} (hv : v ∈ Ioo (1 / 2) 1) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    {y : EuclideanSpace ℝ (Fin 5)} (hc : constraint5 y = 0) (hdel : delta5 y ≤ D)
    (hy2 : |y 2| < 1 / 4) (hy3 : 0 < y 3) (hy4 : 0 < y 4)
    (hdiff : (y 3 - y 4) ^ 2 ≤ 2) (hy2s : |y 2| * (y 3 + y 4) ≤ 8 * Real.sqrt (D ^ 3 / 27))
    (hsum : 10 ≤ y 3 + y 4) :
    |remG v y| ≤ 150 * (1 + D) / (y 3 + y 4) + 96 * Real.sqrt (D ^ 3 / 27) := by
  let K_r := Real.sqrt (D ^ 3 / 27)
  have hKr : 0 ≤ K_r := Real.sqrt_nonneg _
  have hs_pos : 0 < y 3 + y 4 := by linarith
  have hsig : sigmaSq5 y ≤ 1 + D :=
    (sigmaSq5_le_one_add_delta5_of_constraint5 hc).trans (by linarith)
  have hy0 : |y 0| ≤ Real.sqrt (1 + D) :=
    (abs_coord0_le_sqrt_one_add_delta5_of_constraint5 hc).trans (Real.sqrt_le_sqrt (by linarith))
  have hy1 : |y 1| ≤ Real.sqrt (1 + D) :=
    (abs_coord1_le_sqrt_one_add_delta5_of_constraint5 hc).trans (Real.sqrt_le_sqrt (by linarith))
  have hr1D_nn : 0 ≤ Real.sqrt (1 + D) := Real.sqrt_nonneg _
  have hr1D_le : Real.sqrt (1 + D) ≤ 1 + D := by
    have : Real.sqrt (1 + D) ^ 2 ≤ (1 + D) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith
  have hdm : |y 3 - y 4| ≤ 2 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdm2 : |y 3 - y 4| ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (abs_nonneg _) hdm 2).trans_eq (by norm_num)
  have hrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcoef2 : 2 * v / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [hv.2]
  have h1 : |(2 * v / Real.sqrt 3) * (4 * v * (sigmaSq5 y - 1)) * y 1 *
      (y 3 - y 4) / (y 3 + y 4)| ≤ 130 * (1 + D) / (y 3 + y 4) := by
    rw [abs_div, abs_of_pos hs_pos]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have ha : |4 * v * (sigmaSq5 y - 1)| ≤ 4 * (1 + D) := by
      rw [abs_mul, abs_of_pos (by linarith [hv.1] : 0 < 4 * v)]
      have hsig_abs : |sigmaSq5 y - 1| ≤ 1 + D :=
        abs_le.mpr ⟨by linarith [sigmaSq5_nonneg y, hD], by linarith⟩
      have hm := mul_le_mul (by linarith [hv.2] : 4 * v ≤ 4) hsig_abs
        (abs_nonneg _) (by norm_num)
      linarith
    have hpos_c : 0 < 2 * v / Real.sqrt 3 :=
      div_pos (by linarith [hv.1]) (Real.sqrt_pos.mpr (by norm_num))
    have habs1 : |(2 * v / Real.sqrt 3) * (4 * v * (sigmaSq5 y - 1)) * y 1 * (y 3 - y 4)| =
        ((2 * v / Real.sqrt 3) * |4 * v * (sigmaSq5 y - 1)|) *
          (|y 1| * |y 3 - y 4|) := by
      simp only [abs_mul, abs_of_pos hpos_c]; ring
    rw [habs1]
    have h12 : (2 * v / Real.sqrt 3) * |4 * v * (sigmaSq5 y - 1)| ≤
        2 * (4 * (1 + D)) := mul_le_mul hcoef2 ha (abs_nonneg _) (by norm_num)
    have h34 : |y 1| * |y 3 - y 4| ≤ (1 + D) * 2 :=
      mul_le_mul (hy1.trans hr1D_le) hdm (abs_nonneg _) (by linarith)
    have hprod := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    nlinarith only [hprod, hD, hD1]
  have h2 : |4 * v * y 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4)| ≤ 4 / (y 3 + y 4) := by
    rw [abs_div, abs_of_pos hs_pos]
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    have habs2 : |4 * v * y 2 * (y 3 - y 4) ^ 2| = (4 * v) * (|y 2| * |y 3 - y 4| ^ 2) := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by linarith [hv.1] : 0 < v)]; ring
    rw [habs2]
    have h23 : |y 2| * |y 3 - y 4| ^ 2 ≤ (1 / 4) * 4 :=
      mul_le_mul hy2.le hdm2 (sq_nonneg _) (by norm_num)
    exact (mul_le_mul (by linarith [hv.2] : 4 * v ≤ 4) h23
      (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)).trans_eq (by norm_num)
  have h3 : |4 * v * y 1 ^ 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) ^ 2| ≤
      16 * (1 + D) / (y 3 + y 4) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hs_pos),
      div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
    have habs3 : |4 * v * y 1 ^ 2 * (y 3 - y 4) ^ 2| =
        (4 * v) * (|y 1| ^ 2 * |y 3 - y 4| ^ 2) := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by linarith [hv.1] : 0 < v)]; ring
    rw [habs3]
    have hy1_sq : |y 1| ^ 2 ≤ 1 + D := by
      rw [sq_abs]; exact (sq_le_sq.mpr (by rwa [abs_of_nonneg hr1D_nn])).trans
        (by rw [Real.sq_sqrt (by linarith)])
    have h12 : |y 1| ^ 2 * |y 3 - y 4| ^ 2 ≤ (1 + D) * 4 :=
      mul_le_mul hy1_sq hdm2 (sq_nonneg _) (by linarith)
    have hnum : (4 * v) * (|y 1| ^ 2 * |y 3 - y 4| ^ 2) ≤ 16 * (1 + D) :=
      (mul_le_mul (by linarith [hv.2] : 4 * v ≤ 4) h12
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hnum hs_pos.le).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hsum]) (by positivity))
  have h4 : |4 * v * (y 2 ^ 2 - 2 * y 2 * (y 3 + y 4))| ≤ 96 * K_r := by
    rw [abs_mul, abs_of_pos (by linarith [hv.1] : 0 < 4 * v)]
    have hy2_sq : y 2 ^ 2 ≤ 8 * K_r := by
      have : y 2 ^ 2 ≤ |y 2| * (y 3 + y 4) := by
        rw [← sq_abs]; nlinarith [abs_nonneg (y 2)]
      linarith
    have : |y 2 ^ 2 - 2 * y 2 * (y 3 + y 4)| ≤ 24 * K_r := by
      calc _ ≤ |y 2 ^ 2| + |2 * y 2 * (y 3 + y 4)| := abs_sub _ _
        _ = y 2 ^ 2 + 2 * (|y 2| * (y 3 + y 4)) := by
            rw [abs_of_nonneg (sq_nonneg (y 2)), abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos]; ring
        _ ≤ 8 * K_r + 2 * (8 * K_r) := by linarith
        _ = 24 * K_r := by ring
    nlinarith [hv.1, hv.2]
  dsimp [remG]
  have htri : |((2 * v / Real.sqrt 3) * (4 * v * (sigmaSq5 y - 1)) * y 1 *
      (y 3 - y 4) / (y 3 + y 4) + 4 * v * y 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) -
      4 * v * y 1 ^ 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) ^ 2) +
      4 * v * (y 2 ^ 2 - 2 * y 2 * (y 3 + y 4))| ≤
      130 * (1 + D) / (y 3 + y 4) + 4 / (y 3 + y 4) + 16 * (1 + D) / (y 3 + y 4) + 96 * K_r := by
    have htri1 : |(2 * v / Real.sqrt 3) * (4 * v * (sigmaSq5 y - 1)) * y 1 *
        (y 3 - y 4) / (y 3 + y 4) + 4 * v * y 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) -
        4 * v * y 1 ^ 2 * (y 3 - y 4) ^ 2 / (y 3 + y 4) ^ 2| ≤
        130 * (1 + D) / (y 3 + y 4) + 4 / (y 3 + y 4) + 16 * (1 + D) / (y 3 + y 4) :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    exact (abs_add_le _ _).trans (add_le_add htri1 h4)
  have hfrac : 130 * (1 + D) / (y 3 + y 4) + 4 / (y 3 + y 4) + 16 * (1 + D) / (y 3 + y 4) ≤
      150 * (1 + D) / (y 3 + y 4) := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
  linarith

/-- **Uniform coordinate boundedness in the supercritical regime `v ∈ (1/2, 1)`**: every
constrained 5D Misner solution `γ` on `[t₀, ∞)` has uniformly bounded coordinates on `[t₀, ∞)`. -/
theorem exists_coord_bound_of_isSolution5On_supercritical {v : ℝ}
    (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ (Ici t₀)) :
    ∃ M > 0, ∀ t ∈ Ici t₀, ∀ i : Fin 5, |γ t i| ≤ M := by
  have hv_pos : 0 < v := by linarith [hv.1]
  set c_v : ℝ := (4 * v ^ 2 - 1) / v
  have hcv_pos : 0 < c_v := div_pos (by nlinarith [hv.1]) hv_pos
  set D : ℝ := min 1 ((c_v / 200) ^ 2)
  have hD_pos : 0 < D := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hD : 0 ≤ D := hD_pos.le
  set K_r : ℝ := Real.sqrt (D ^ 3 / 27)
  have hKr : 0 ≤ K_r := Real.sqrt_nonneg _
  have hKr_small : 96 * K_r ≤ c_v / 2 := by
    have hD1 : D ≤ 1 := min_le_left _ _
    have hD_cv : D ≤ (c_v / 200) ^ 2 := min_le_right _ _
    have hD2 : D ^ 2 ≤ D := by nlinarith only [hD, hD1]
    have hD3 : D ^ 3 ≤ D := by nlinarith only [hD, hD2, hD1]
    have hD3_nn : 0 ≤ D ^ 3 := pow_nonneg hD 3
    have hKr_le : K_r ≤ c_v / 200 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c_v / 200)]
      exact Real.sqrt_le_sqrt (by linarith only [hD3, hD_cv, hD3_nn])
    linarith only [hKr_le, hcv_pos]
  obtain ⟨T_raw, hT_raw⟩ := eventually_atTop.mp
    ((tendsto_delta5_atTop_zero ⟨hv_pos, hv.2⟩ hγ).eventually (Iic_mem_nhds hD_pos))
  set T₀ : ℝ := max t₀ T_raw
  have hT₀_ge : t₀ ≤ T₀ := le_max_left _ _
  have hdel_tail : ∀ t ∈ Ici T₀, delta5 (γ t) ≤ D := fun t ht ↦
    hT_raw t ((le_max_right t₀ T_raw).trans ht)
  have hcont_max : ContinuousOn (fun t ↦ maxAbsN5 (γ t)) (Ici t₀) := by
    have hc := continuousOn_euclidean_iff.mp fun t ht ↦ (hγ t ht).1.continuousWithinAt
    exact (hc 2).abs.sup ((hc 3).abs.sup (hc 4).abs)
  obtain ⟨M_init, hM_init⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_max.mono (Icc_subset_Ici_self : Icc t₀ T₀ ⊆ Ici t₀))
  set R_base : ℝ :=
    max (maxAbsN5 (γ T₀)) (16 * K_r + 10 + 150 * (1 + D) / (c_v / 2))
  have hR_base_ge : 16 * K_r + 10 ≤ R_base :=
    (le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity))).trans (le_max_right _ _)
  have hR_base10 : 10 ≤ R_base := by linarith only [hR_base_ge, hKr]
  set R₀ : ℝ := 2 * R_base * Real.exp (Real.sqrt (1 + D)) + 2
  have hR₀_gt : R_base < R₀ := by
    have : 1 ≤ Real.exp (Real.sqrt (1 + D)) := Real.one_le_exp (Real.sqrt_nonneg _)
    nlinarith only [this, hR_base10]
  have hmax_tail : ∀ t ∈ Ici T₀, maxAbsN5 (γ t) ≤ R₀ := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₂, ht₂, ht₂_gt⟩ := hnot
    have hIci_sub : Ici T₀ ⊆ Ici t₀ := Ici_subset_Ici.mpr hT₀_ge
    let S_exit : Set ℝ := {t ∈ Icc T₀ t₂ | maxAbsN5 (γ t) ≤ R_base}
    have hT₀_S : T₀ ∈ S_exit := ⟨⟨le_rfl, ht₂⟩, le_max_left _ _⟩
    have hS_ne : S_exit.Nonempty := ⟨T₀, hT₀_S⟩
    have hS_bdd : BddAbove S_exit := ⟨t₂, fun _ ht ↦ ht.1.2⟩
    set t₁ : ℝ := sSup S_exit
    have ht₁_mem : t₁ ∈ Icc T₀ t₂ := ⟨le_csSup hS_bdd hT₀_S, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
    have hS_closed : IsClosed S_exit :=
      (hcont_max.mono (Icc_subset_Ici_self.trans hIci_sub)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have ht₁_S : t₁ ∈ S_exit := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_lt_t₂ : t₁ < t₂ :=
      lt_of_le_of_ne ht₁_mem.2 fun heq ↦ by linarith only [ht₁_S.2, heq ▸ ht₂_gt, hR₀_gt]
    have hIcc_sub : Icc t₁ t₂ ⊆ Ici T₀ := fun _ ht ↦ ht₁_mem.1.trans ht.1
    have h_ge_Rbase : ∀ t ∈ Icc t₁ t₂, R_base ≤ maxAbsN5 (γ t) := by
      intro t ht; by_contra hlt; push Not at hlt
      have hteq : t = t₁ :=
        le_antisymm (le_csSup hS_bdd ⟨⟨ht₁_mem.1.trans ht.1, ht.2⟩, hlt.le⟩) ht.1
      rw [hteq] at hlt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hcont_max.continuousWithinAt (hIci_sub ht₁_mem.1))
        (R_base - maxAbsN5 (γ t₁)) (sub_pos.mpr hlt)
      set s := min (t₁ + δ / 2) t₂
      have hs_gt : t₁ < s := lt_min (by linarith only [hδ_pos]) ht₁_lt_t₂
      have hs_Ici : s ∈ Ici T₀ := ht₁_mem.1.trans hs_gt.le
      have hs_dist : dist s t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        linarith only [min_le_left (t₁ + δ / 2) t₂, hδ_pos]
      have hs_le : maxAbsN5 (γ s) ≤ R_base := by
        have := (abs_lt.mp (hball (hIci_sub hs_Ici) hs_dist)).2; linarith only [this]
      linarith only [le_csSup hS_bdd ⟨⟨hs_Ici, min_le_right _ _⟩, hs_le⟩, hs_gt]
    have hdom_all : ∀ t ∈ Icc t₁ t₂, hasDominantPair5 (γ t) := fun t ht ↦
      (dominant_pair_of_large_maxAbsN5 (hγ t (hIci_sub (hIcc_sub ht))).2
        (hdel_tail t (hIcc_sub ht)) (hR_base_ge.trans (h_ge_Rbase t ht))).1
    have hcoord_const : ∀ (j : Fin 5), j ∈ ({2, 3, 4} : Finset (Fin 5)) →
        |γ t₁ j| < 1 / 4 → ∀ t ∈ Icc t₁ t₂, |γ t j| < 1 / 4 := by
      intro j hj hj1 t ht; by_contra hge; push Not at hge
      have hsub_t : Icc t₁ t ⊆ Ici t₀ := fun s hs ↦ hIci_sub (hIcc_sub ⟨hs.1, hs.2.trans ht.2⟩)
      have hc_j : ContinuousOn (fun s ↦ |γ s j|) (Icc t₁ t) :=
        ((continuousOn_euclidean_iff.mp
          (fun s hs ↦ ((hγ s (hsub_t hs)).1.continuousWithinAt).mono hsub_t)) j).abs
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc ht.1 hc_j ⟨hj1.le, hge⟩
      have hds := hdom_all s ⟨hs.1, hs.2.trans ht.2⟩
      fin_cases hj
      · rcases hds with ⟨h2, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2, _⟩ <;> linarith only [hseq, h2]
      · rcases hds with ⟨_, h3, _⟩ | ⟨h3, _, _⟩ | ⟨_, _, h3⟩ <;> linarith only [hseq, h3]
      · rcases hds with ⟨_, _, h4⟩ | ⟨_, h4, _⟩ | ⟨h4, _, _⟩ <;> linarith only [hseq, h4]
    have h_rot : ∃ δ : ℝ → EuclideanSpace ℝ (Fin 5),
        IsSolution5On v δ (Icc t₁ t₂) ∧
        (∀ t ∈ Icc t₁ t₂, maxAbsN5 (δ t) = maxAbsN5 (γ t)) ∧
        (∀ t ∈ Icc t₁ t₂, delta5 (δ t) = delta5 (γ t)) ∧
        (∀ t ∈ Icc t₁ t₂, |δ t 2| < 1 / 4 ∧ 5 ≤ |δ t 3| ∧ 5 ≤ |δ t 4|) := by
      have hγ_Icc : IsSolution5On v γ (Icc t₁ t₂) := fun t ht ↦
        ⟨(hγ t (hIci_sub (hIcc_sub ht))).1.mono (hIcc_sub.trans hIci_sub),
         (hγ t (hIci_sub (hIcc_sub ht))).2⟩
      rcases hdom_all t₁ ⟨le_rfl, ht₁_lt_t₂.le⟩ with ⟨h2, _, _⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩
      · refine ⟨γ, hγ_Icc, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
        have hc2 := hcoord_const 2 (by simp) h2 t ht
        rcases hdom_all t ht with d1 | d2 | d3
        · exact d1
        · linarith only [hc2, d2.2.2]
        · linarith only [hc2, d3.2.1]
      · refine ⟨cycle5 ∘ γ, isSolution5On_comp_cycle5_iff.mpr hγ_Icc,
          fun t _ ↦ maxAbsN5_cycle5 (γ t), fun t _ ↦ delta5_cycle5 (γ t), fun t ht ↦ ?_⟩
        have hc2 : |cycle5 (γ t) 2| < 1 / 4 := by
          simpa [Matrix.cons_val] using hcoord_const 3 (by simp) h3 t ht
        rcases hasDominantPair5_cycle5.mpr (hdom_all t ht) with d1 | d2 | d3
        · exact d1
        · linarith only [hc2, d2.2.2]
        · linarith only [hc2, d3.2.1]
      · refine ⟨cycle5.symm ∘ γ, isSolution5On_comp_cycle5_symm_iff.mpr hγ_Icc,
          fun t _ ↦ maxAbsN5_cycle5_symm (γ t),
          fun t _ ↦ delta5_cycle5_symm (γ t), fun t ht ↦ ?_⟩
        have hc2 : |cycle5.symm (γ t) 2| < 1 / 4 := by
          simpa [Matrix.cons_val] using hcoord_const 4 (by simp) h4 t ht
        rcases hasDominantPair5_cycle5_symm.mpr (hdom_all t ht) with d1 | d2 | d3
        · exact d1
        · linarith only [hc2, d2.2.2]
        · linarith only [hc2, d3.2.1]
    obtain ⟨δ, hδ_sol, hδ_max, hδ_del, hδ_dom⟩ := h_rot
    have ht₁_I : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht₁_lt_t₂.le⟩
    have ht₂_I : t₂ ∈ Icc t₁ t₂ := ⟨ht₁_lt_t₂.le, le_rfl⟩
    have hδ_same_sign : 0 < δ t₁ 3 * δ t₁ 4 := by
      by_contra hnp; push Not at hnp
      obtain ⟨h2_q, h3_5, h4_5⟩ := hδ_dom t₁ ht₁_I
      have hom1 : omegaK5 (δ t₁) ≤ 1 := omegaK5_le_one_of_constraint5 (hδ_sol t₁ ht₁_I).2
      have h2_prod : 2 * δ t₁ 2 * (δ t₁ 3 + δ t₁ 4) ≤ (|δ t₁ 3| + |δ t₁ 4|) / 2 := by
        have : |δ t₁ 2 * (δ t₁ 3 + δ t₁ 4)| ≤ (1 / 4) * (|δ t₁ 3| + |δ t₁ 4|) := by
          rw [abs_mul]
          exact mul_le_mul h2_q.le (abs_add_le _ _) (abs_nonneg _) (by norm_num)
        linarith only [this, le_abs_self (δ t₁ 2 * (δ t₁ 3 + δ t₁ 4))]
      rw [omegaK5_def] at hom1
      nlinarith only [hom1, h2_prod, h3_5, h4_5, hnp,
        sq_abs (δ t₁ 3), sq_abs (δ t₁ 4), sq_nonneg (δ t₁ 2)]
    have h_pos_pair : ∃ η : ℝ → EuclideanSpace ℝ (Fin 5),
        IsSolution5On v η (Icc t₁ t₂) ∧
        (∀ t ∈ Icc t₁ t₂, maxAbsN5 (η t) = maxAbsN5 (γ t)) ∧
        (∀ t ∈ Icc t₁ t₂, delta5 (η t) = delta5 (γ t)) ∧
        (∀ t ∈ Icc t₁ t₂, |η t 2| < 1 / 4 ∧ 0 < η t 3 ∧ 0 < η t 4) := by
      have hne3 : δ t₁ 3 ≠ 0 := fun h ↦ by
        have := (hδ_dom t₁ ht₁_I).2.1; rw [h, abs_zero] at this; linarith only [this]
      rcases lt_or_gt_of_ne hne3 with hneg3 | hpos3
      · have hneg4 : δ t₁ 4 < 0 := neg_of_mul_pos_right hδ_same_sign hneg3.le
        refine ⟨negN5 ∘ δ, isSolution5On_comp_negN5_iff.mpr hδ_sol,
          fun t ht ↦ (maxAbsN5_negN5 (δ t)).trans (hδ_max t ht),
          fun t ht ↦ (delta5_negN5 (δ t)).trans (hδ_del t ht), fun t ht ↦
            ⟨by simpa [Matrix.cons_val] using (hδ_dom t ht).1,
             by simp only [Function.comp_apply, negN5_apply, Matrix.cons_val, neg_pos]
                exact n2_neg_of_isODE5On (convex_Icc t₁ t₂) ht₁_I
                  hδ_sol.isODE5On hneg3 t ht,
             by simp only [Function.comp_apply, negN5_apply, Matrix.cons_val, neg_pos]
                exact n3_neg_of_isODE5On (convex_Icc t₁ t₂) ht₁_I
                  hδ_sol.isODE5On hneg4 t ht⟩⟩
      · have hpos4 : 0 < δ t₁ 4 := pos_of_mul_pos_right hδ_same_sign hpos3.le
        exact ⟨δ, hδ_sol, hδ_max, hδ_del, fun t ht ↦ ⟨(hδ_dom t ht).1,
          n2_pos_of_isODE5On (convex_Icc t₁ t₂) ht₁_I hδ_sol.isODE5On hpos3 t ht,
          n3_pos_of_isODE5On (convex_Icc t₁ t₂) ht₁_I hδ_sol.isODE5On hpos4 t ht⟩⟩
    obtain ⟨η, hη_sol, hη_max, hη_del_eq, hη_pos⟩ := h_pos_pair
    have hη_del : ∀ t ∈ Icc t₁ t₂, delta5 (η t) ≤ D := fun t ht ↦
      (hη_del_eq t ht).trans_le (hdel_tail t (hIcc_sub ht))
    have hG_anti : AntitoneOn (fun t ↦ lyapG v (η t)) (Icc t₁ t₂) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
        (fun t ht ↦ (hasDerivWithinAt_lyapG (hη_sol t ht).1 (hη_sol t ht).2
          (hη_pos t ht).2.1 (hη_pos t ht).2.2).continuousWithinAt)
        (fun t ht ↦ (hasDerivWithinAt_lyapG (hη_sol t (interior_subset ht)).1
          (hη_sol t (interior_subset ht)).2 (hη_pos t (interior_subset ht)).2.1
          (hη_pos t (interior_subset ht)).2.2).mono interior_subset) fun t ht ↦ ?_
      have htm := interior_subset ht
      obtain ⟨hy2, hy3, hy4⟩ := hη_pos t htm
      obtain ⟨hsum_ge, hdiff_sq, hy2s⟩ := (dominant_pair_of_large_maxAbsN5 (hη_sol t htm).2
        (hη_del t htm)
        (hR_base_ge.trans ((hη_max t htm).symm ▸ h_ge_Rbase t htm))).2 hy2 hy3 hy4
      have hsum_Rbase : R_base ≤ η t 3 + η t 4 :=
        (h_ge_Rbase t htm).trans ((hη_max t htm).symm ▸ hsum_ge)
      have hrem := remG_abs_le hv hD (min_le_left _ _) (hη_sol t htm).2 (hη_del t htm)
        hy2 hy3 hy4 hdiff_sq hy2s (hR_base10.trans hsum_Rbase)
      have hrem_cv : |remG v (η t)| ≤ c_v := by
        have hnum_le : 150 * (1 + D) / (η t 3 + η t 4) ≤ 150 * (1 + D) / R_base :=
          div_le_div_of_nonneg_left (by positivity) (by linarith only [hR_base10]) hsum_Rbase
        have hR_part : 150 * (1 + D) / (c_v / 2) ≤ R_base :=
          (le_add_of_nonneg_left (by positivity : 0 ≤ 16 * K_r + 10)).trans (le_max_right _ _)
        have hdiv2 : 150 * (1 + D) / R_base ≤ c_v / 2 := by
          rw [div_le_iff₀ (by linarith only [hR_base10])]
          have := (div_le_iff₀ (by positivity : 0 < c_v / 2)).mp hR_part
          linarith only [this]
        linarith only [hrem, hnum_le, hdiv2, hKr_small]
      have hquad : c_v ≤ 4 * (v * η t 0 ^ 2 + η t 0 + v) := by
        have hsq : 0 ≤ (2 * v * η t 0 + 1) ^ 2 := sq_nonneg _
        dsimp [c_v]; rw [div_le_iff₀ hv_pos]; nlinarith only [hsq, hv_pos]
      linarith only [hquad, (abs_le.mp hrem_cv).2]
    have hGt := hG_anti ht₁_I ht₂_I ht₁_lt_t₂.le
    have hW_abs : ∀ t ∈ Icc t₁ t₂,
        |(2 * v / Real.sqrt 3) * (η t 1 * (η t 3 - η t 4) / (η t 3 + η t 4))| ≤
          Real.sqrt (1 + D) := fun t ht ↦ by
      obtain ⟨hy2, hy3, hy4⟩ := hη_pos t ht
      obtain ⟨hsum_ge, hdiff_sq, _⟩ := (dominant_pair_of_large_maxAbsN5 (hη_sol t ht).2
        (hη_del t ht)
        (hR_base_ge.trans ((hη_max t ht).symm ▸ h_ge_Rbase t ht))).2 hy2 hy3 hy4
      have hsum10 : 10 ≤ η t 3 + η t 4 :=
        hR_base10.trans ((h_ge_Rbase t ht).trans ((hη_max t ht).symm ▸ hsum_ge))
      have hy1 : |η t 1| ≤ Real.sqrt (1 + D) :=
        (abs_coord1_le_sqrt_one_add_delta5_of_constraint5 (hη_sol t ht).2).trans
          (Real.sqrt_le_sqrt (by linarith only [hη_del t ht]))
      have hdm : |η t 3 - η t 4| ≤ 2 := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hdiff_sq])
      have hrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hcoef2 : 2 * v / Real.sqrt 3 ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hrt3_ge1])]; nlinarith only [hv.2, hrt3_ge1]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * v / Real.sqrt 3),
        abs_div, abs_mul, abs_of_pos (add_pos hy3 hy4)]
      have hq : |η t 1| * |η t 3 - η t 4| / (η t 3 + η t 4) ≤ Real.sqrt (1 + D) / 2 := by
        rw [div_le_div_iff₀ (add_pos hy3 hy4) (by norm_num)]
        have hm := mul_le_mul hy1 hdm (abs_nonneg _) (Real.sqrt_nonneg _)
        nlinarith only [hm, hsum10, Real.sqrt_nonneg (1 + D)]
      calc 2 * v / Real.sqrt 3 * (|η t 1| * |η t 3 - η t 4| / (η t 3 + η t 4))
          ≤ 2 * (Real.sqrt (1 + D) / 2) := mul_le_mul hcoef2 hq (by positivity) (by norm_num)
        _ = Real.sqrt (1 + D) := by ring
    have hlog_le : Real.log (η t₂ 3 * η t₂ 4) ≤
        Real.log (η t₁ 3 * η t₁ 4) + 2 * Real.sqrt (1 + D) := by
      have hw1 := (abs_le.mp (hW_abs t₁ ht₁_I)).1
      have hw2 := (abs_le.mp (hW_abs t₂ ht₂_I)).2
      dsimp [lyapG] at hGt; linarith only [hGt, hw1, hw2]
    have hprod_le :
        η t₂ 3 * η t₂ 4 ≤ (η t₁ 3 * η t₁ 4) * Real.exp (2 * Real.sqrt (1 + D)) := by
      have hp1 : 0 < η t₁ 3 * η t₁ 4 := mul_pos (hη_pos t₁ ht₁_I).2.1 (hη_pos t₁ ht₁_I).2.2
      have hp2 : 0 < η t₂ 3 * η t₂ 4 := mul_pos (hη_pos t₂ ht₂_I).2.1 (hη_pos t₂ ht₂_I).2.2
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log hp2, Real.exp_add, Real.exp_log hp1] at hexp
    have ht₁_sum : η t₁ 3 + η t₁ 4 ≤ 2 * R_base := by
      have hm1 : maxAbsN5 (η t₁) ≤ R_base := (hη_max t₁ ht₁_I).trans_le ht₁_S.2
      have h3 : η t₁ 3 ≤ R_base := (le_abs_self _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans hm1))
      have h4 : η t₁ 4 ≤ R_base := (le_abs_self _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hm1))
      linarith only [h3, h4]
    have hp1_le : 4 * (η t₁ 3 * η t₁ 4) ≤ 4 * R_base ^ 2 := by
      nlinarith only [ht₁_sum, (hη_pos t₁ ht₁_I).2.1, (hη_pos t₁ ht₁_I).2.2,
        sq_nonneg (η t₁ 3 - η t₁ 4)]
    obtain ⟨hsum2_ge, hdiff2_sq, _⟩ := (dominant_pair_of_large_maxAbsN5
      (hη_sol t₂ ht₂_I).2 (hη_del t₂ ht₂_I)
      (hR_base_ge.trans ((hη_max t₂ ht₂_I).symm ▸ h_ge_Rbase t₂ ht₂_I))).2
      (hη_pos t₂ ht₂_I).1 (hη_pos t₂ ht₂_I).2.1 (hη_pos t₂ ht₂_I).2.2
    set s2 : ℝ := η t₂ 3 + η t₂ 4
    set eD : ℝ := Real.exp (Real.sqrt (1 + D))
    have heD_pos : 0 < eD := Real.exp_pos _
    have hsum2_sq : s2 ^ 2 ≤ R₀ ^ 2 := by
      have hid : s2 ^ 2 = 4 * (η t₂ 3 * η t₂ 4) + (η t₂ 3 - η t₂ 4) ^ 2 := by
        dsimp [s2]; ring
      have hexp2 : Real.exp (2 * Real.sqrt (1 + D)) = eD ^ 2 := by
        dsimp [eD]; rw [← Real.exp_nat_mul]; simp
      have hmul_exp : 4 * (η t₂ 3 * η t₂ 4) ≤ 4 * R_base ^ 2 * eD ^ 2 := by
        have hm :=
          mul_le_mul_of_nonneg_right hp1_le (Real.exp_pos (2 * Real.sqrt (1 + D))).le
        rw [hexp2] at hm hprod_le; linarith only [hprod_le, hm]
      have hR₀_eq : R₀ = 2 * R_base * eD + 2 := rfl
      nlinarith only [hid, hmul_exp, hdiff2_sq, hR₀_eq, hR_base10, heD_pos]
    have hsum2_le_R₀ : s2 ≤ R₀ := by
      nlinarith only [hsum2_sq, hR₀_gt, hR_base10,
        (hη_pos t₂ ht₂_I).2.1, (hη_pos t₂ ht₂_I).2.2]
    have hmax2_le : maxAbsN5 (γ t₂) ≤ R₀ :=
      (hη_max t₂ ht₂_I).symm.trans_le (hsum2_ge.trans hsum2_le_R₀)
    linarith only [ht₂_gt, hmax2_le]
  let D_init : ℝ := delta5 (γ t₀)
  have hD_init : 0 ≤ D_init := delta5_nonneg _
  let M_N : ℝ := max M_init R₀
  let M : ℝ := max (Real.sqrt (1 + D_init) + 1) M_N
  refine ⟨M, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht i ↦ ?_⟩
  have hdel : delta5 (γ t) ≤ D_init :=
    delta5_le_of_isODE5On hv_pos.le (convex_Ici t₀) hγ.isODE5On (le_rfl : t₀ ∈ Ici t₀) ht ht
  have hcon : constraint5 (γ t) = 0 := (hγ t ht).2
  have hmax_all : maxAbsN5 (γ t) ≤ M_N := by
    rcases le_total t T₀ with hle | hge
    · exact ((le_abs_self _).trans (hM_init t ⟨ht, hle⟩)).trans (le_max_left _ _)
    · exact (hmax_tail t hge).trans (le_max_right _ _)
  have hn_le : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)), |γ t j| ≤ M_N := by
    dsimp [maxAbsN5] at hmax_all
    intro j hj; fin_cases hj <;> simp at hmax_all ⊢ <;> linarith
  match i with
  | 0 =>
    have h0 : |γ t 0| ≤ Real.sqrt (1 + D_init) :=
      (abs_coord0_le_sqrt_one_add_delta5_of_constraint5 hcon).trans
        (Real.sqrt_le_sqrt (by linarith))
    exact h0.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  | 1 =>
    have h1 : |γ t 1| ≤ Real.sqrt (1 + D_init) :=
      (abs_coord1_le_sqrt_one_add_delta5_of_constraint5 hcon).trans
        (Real.sqrt_le_sqrt (by linarith))
    exact h1.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  | 2 => exact (hn_le 2 (by simp)).trans (le_max_right _ _)
  | 3 => exact (hn_le 3 (by simp)).trans (le_max_right _ _)
  | 4 => exact (hn_le 4 (by simp)).trans (le_max_right _ _)

/-- **Supercritical forward boundedness in 5D Misner variables**: for
`v ∈ (1/2, 1)` and any constrained 5D Misner solution `γ` on `[t₀, ∞)`, the forward orbit
`γ '' Ici t₀` is bounded in `EuclideanSpace ℝ (Fin 5)`. -/
theorem bddAbove_norm_of_isSolution5On_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀)) :
    Bornology.IsBounded (γ '' Ici t₀) := by
  obtain ⟨M, hM, hcoord⟩ := exists_coord_bound_of_isSolution5On_supercritical hv hγ
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 5))]
  refine ⟨3 * M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_euclidean_fin5_le_three_mul hM.le (hcoord t ht)

/-- **Supercritical forward boundedness in 6D variables**: for `v ∈ (1/2, 1)`
and any constrained 6D Bianchi solution `γ` on `[t₀, ∞)`, both coordinates and `γ '' Ici t₀`
are uniformly bounded on `[t₀, ∞)`. -/
theorem bddAbove_norm_of_isSolution6On_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {t₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀)) :
    Bornology.IsBounded (γ '' Ici t₀) ∧
      ∃ M > 0, ∀ t ∈ Ici t₀, ∀ i : Fin 6, |γ t i| ≤ M := by
  have h5 := isSolution5On_comp_sixToMisner_of_isSolution6On hγ
  obtain ⟨M₅, hM₅, hcoord5⟩ := exists_coord_bound_of_isSolution5On_supercritical hv h5
  have hrt3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  let M : ℝ := 3 * M₅
  have hcoord6 : ∀ t ∈ Ici t₀, ∀ i : Fin 6, |γ t i| ≤ M := fun t ht i ↦ by
    have hmy : misnerToSix ((sixToMisner ∘ γ) t) = γ t :=
      misnerToSix_sixToMisner (hγ t ht).2.2
    rw [← hmy]
    have h0 := abs_le.mp (hcoord5 t ht 0)
    have h1 := abs_le.mp (hcoord5 t ht 1)
    have h2 := abs_le.mp (hcoord5 t ht 2)
    have h3 := abs_le.mp (hcoord5 t ht 3)
    have h4 := abs_le.mp (hcoord5 t ht 4)
    match i with
    | 0 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 1 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr
             ⟨by nlinarith [Real.sqrt_nonneg 3], by nlinarith [Real.sqrt_nonneg 3]⟩
    | 2 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr
             ⟨by nlinarith [Real.sqrt_nonneg 3], by nlinarith [Real.sqrt_nonneg 3]⟩
    | 3 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 4 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 5 => simp only [misnerToSix_apply, Matrix.cons_val]
           exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, M, by positivity, hcoord6⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 6))]
  refine ⟨3 * M, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    ← Real.sqrt_sq (by positivity : 0 ≤ 3 * M), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_six]
  have hsq : ∀ i : Fin 6, ‖γ t i‖ ^ 2 ≤ M ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord6 t ht i) 2
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5, sq_nonneg M]

/-- **Complete Lemma in 5D Misner variables**: for any `v ∈ (0, 1)` and
`y₀ ∈ BianchiVIII5 ∪ BianchiIX5`, there exists a unique global forward solution `γ` on `[t₀, ∞)`
satisfying `-Δ ≤ Ω_k ≤ 1`, `Σ² ≤ 1 + Δ`, `Δ → 0`, `0 ≤ liminf Ω_k`, `limsup Ω_k ≤ 1`,
`limsup Σ² ≤ 1`, and if `v ∈ (1/2, 1)` then `γ '' Ici t₀` is bounded. -/
theorem lemma_bdd_bianchi5 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ BianchiVIII5 ∪ BianchiIX5) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ t₀ = y₀ ∧ IsSolution5On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, -delta5 (γ t) ≤ omegaK5 (γ t) ∧ omegaK5 (γ t) ≤ 1 ∧
        sigmaSq5 (γ t) ≤ 1 + delta5 (γ t)) ∧
      Tendsto (fun t ↦ delta5 (γ t)) atTop (𝓝 0) ∧
      0 ≤ Filter.liminf (fun t ↦ omegaK5 (γ t)) atTop ∧
      Filter.limsup (fun t ↦ omegaK5 (γ t)) atTop ≤ 1 ∧
      Filter.limsup (fun t ↦ sigmaSq5 (γ t)) atTop ≤ 1 ∧
      (1 / 2 < v → Bornology.IsBounded (γ '' Ici t₀)) := by
  obtain ⟨γ, hγ0, hγ_sol, hγ_props, -⟩ := existsUnique_globalForward_bianchi5 hv t₀ hy₀
  exact ⟨γ, hγ0, hγ_sol,
    fun t ht ↦
      ⟨(hγ_props t ht).2.2.2.1, (hγ_props t ht).2.2.2.2.1, (hγ_props t ht).2.2.2.2.2⟩,
    tendsto_delta5_atTop_zero hv hγ_sol,
    liminf_omegaK5_nonneg hv hγ_sol,
    limsup_omegaK5_le_one hv hγ_sol,
    limsup_sigmaSq5_le_one hv hγ_sol,
    fun hv_sup ↦ bddAbove_norm_of_isSolution5On_supercritical ⟨hv_sup, hv.2⟩ hγ_sol⟩

/-- **Complete Lemma in 6D variables**: for any `v ∈ (0, 1)` and
`x₀ ∈ BianchiVIII6 ∪ BianchiIX6`, there exists a unique global forward solution `γ` on `[t₀, ∞)`
satisfying `-Δ ≤ Ω_k ≤ 1`, `Σ² ≤ 1 + Δ`, `Δ → 0`, `0 ≤ liminf Ω_k`, `limsup Ω_k ≤ 1`,
`limsup Σ² ≤ 1`, and if `v ∈ (1/2, 1)` then `γ '' Ici t₀` is bounded. -/
theorem lemma_bdd_bianchi6 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ BianchiVIII6 ∪ BianchiIX6) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 6),
      γ t₀ = x₀ ∧ IsSolution6On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, -delta6 (γ t) ≤ omegaK6 (γ t) ∧ omegaK6 (γ t) ≤ 1 ∧
        sigmaSq6 (γ t) ≤ 1 + delta6 (γ t)) ∧
      Tendsto (fun t ↦ delta6 (γ t)) atTop (𝓝 0) ∧
      0 ≤ Filter.liminf (fun t ↦ omegaK6 (γ t)) atTop ∧
      Filter.limsup (fun t ↦ omegaK6 (γ t)) atTop ≤ 1 ∧
      Filter.limsup (fun t ↦ sigmaSq6 (γ t)) atTop ≤ 1 ∧
      (1 / 2 < v → Bornology.IsBounded (γ '' Ici t₀)) := by
  obtain ⟨γ, hγ0, hγ_sol, hγ_props, -⟩ := existsUnique_globalForward_bianchi6 hv t₀ hx₀
  exact ⟨γ, hγ0, hγ_sol,
    fun t ht ↦
      ⟨(hγ_props t ht).2.2.2.1, (hγ_props t ht).2.2.2.2.1, (hγ_props t ht).2.2.2.2.2⟩,
    tendsto_delta6_atTop_zero hv hγ_sol,
    liminf_omegaK6_nonneg hv hγ_sol,
    limsup_omegaK6_le_one hv hγ_sol,
    limsup_sigmaSq6_le_one hv hγ_sol,
    fun hv_sup ↦ (bddAbove_norm_of_isSolution6On_supercritical ⟨hv_sup, hv.2⟩ hγ_sol).1⟩

end SupercriticalBoundedness

end Papers.arxiv_2603_13104
