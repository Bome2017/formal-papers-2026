module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.CounterexampleMeasure

/-!
# Piecewise-Linear Profile Bounds for `rawIntervalMass`

Analytical lower and upper bounds on the limiting interval density profile `rawIntervalMass` for
`propRowsCounterModel` (`arXiv:2608.11321v1`, Appendix A), proved under standard Lean axioms:

* `rawIntervalMass_concave_min`: concavity lower bound on `[A, B]` when `[A - ρ, A + ρ]` and
  `[B - ρ, B + ρ]` both overlap `[1, 2]` and `[2/3, 4/3]`.
* `rawIntervalMass_case2`: exact saturation `rawIntervalMass (u - ρ) (u + ρ) = 1` on
  `[1.18, 1.26]` for `0.83 ≤ ρ`.
* `mMid`, `rawIntervalMass_case3_inner`, and `rawIntervalMass_case3_outer`: uniform interior lower
  bound and complementary exterior upper bound for `0.50 ≤ r < 0.85`.
* `rawIntervalMass_case4a`: strict dominance of the middle core band `[1.10, 1.22]` over the
  upper tail `[1.958 - 2r, 2]` for `0.05 ≤ r < 0.50`.
* `rawIntervalMass_case4b_mid` and `rawIntervalMass_case4b_top`: small-radius scaling bounds
  (`2.425 * r` vs `1.14 * r`) for `0 < r < 0.05`.
-/

public section

namespace Papers.arxiv_2608_11321

/-! ### 1. Concavity Minimum Principle for `rawIntervalMass` -/

lemma rawIntervalMass_concave_min {A B u ρ : ℝ} (hAB : A ≤ B) (hu : u ∈ Set.Icc A B)
    (hA1 : max (A - ρ) 1 ≤ min (A + ρ) 2)
    (hB1 : max (B - ρ) 1 ≤ min (B + ρ) 2)
    (hA2 : max (A - ρ) (2 / 3) ≤ min (A + ρ) (4 / 3))
    (hB2 : max (B - ρ) (2 / 3) ≤ min (B + ρ) (4 / 3)) :
    min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) ≤
      rawIntervalMass (u - ρ) (u + ρ) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · have huA : u = A := le_antisymm hu.2 hu.1
    subst huA
    simp
  have hden_pos : 0 < B - A := sub_pos.mpr hlt
  let t : ℝ := (u - A) / (B - A)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.1) hden_pos.le
  have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hu.2 A)
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hu_eq : (1 - t) * A + t * B = u := by
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have hgap : ∀ α β : ℝ,
      max (A - ρ) α ≤ min (A + ρ) β → max (B - ρ) α ≤ min (B + ρ) β →
      (1 - t) * max 0 (min (A + ρ) β - max (A - ρ) α) +
        t * max 0 (min (B + ρ) β - max (B - ρ) α) ≤
        max 0 (min (u + ρ) β - max (u - ρ) α) := by
    intro α β hAαβ hBαβ
    rw [max_eq_right (sub_nonneg.mpr hAαβ), max_eq_right (sub_nonneg.mpr hBαβ)]
    have hmin_le1 : (1 - t) * min (A + ρ) β + t * min (B + ρ) β ≤ u + ρ := by
      have ha : min (A + ρ) β ≤ A + ρ := min_le_left _ _
      have hb : min (B + ρ) β ≤ B + ρ := min_le_left _ _
      calc (1 - t) * min (A + ρ) β + t * min (B + ρ) β
          ≤ (1 - t) * (A + ρ) + t * (B + ρ) := by gcongr
        _ = (1 - t) * A + t * B + ρ := by ring
        _ = u + ρ := by rw [hu_eq]
    have hmin_le2 : (1 - t) * min (A + ρ) β + t * min (B + ρ) β ≤ β := by
      have ha : min (A + ρ) β ≤ β := min_le_right _ _
      have hb : min (B + ρ) β ≤ β := min_le_right _ _
      calc (1 - t) * min (A + ρ) β + t * min (B + ρ) β
          ≤ (1 - t) * β + t * β := by gcongr
        _ = β := by ring
    have hmin : (1 - t) * min (A + ρ) β + t * min (B + ρ) β ≤ min (u + ρ) β :=
      le_min hmin_le1 hmin_le2
    have hle_max1 : u - ρ ≤ (1 - t) * max (A - ρ) α + t * max (B - ρ) α := by
      have ha : A - ρ ≤ max (A - ρ) α := le_max_left _ _
      have hb : B - ρ ≤ max (B - ρ) α := le_max_left _ _
      calc u - ρ = (1 - t) * A + t * B - ρ := by rw [hu_eq]
        _ = (1 - t) * (A - ρ) + t * (B - ρ) := by ring
        _ ≤ (1 - t) * max (A - ρ) α + t * max (B - ρ) α := by gcongr
    have hle_max2 : α ≤ (1 - t) * max (A - ρ) α + t * max (B - ρ) α := by
      have ha : α ≤ max (A - ρ) α := le_max_right _ _
      have hb : α ≤ max (B - ρ) α := le_max_right _ _
      calc α = (1 - t) * α + t * α := by ring
        _ ≤ (1 - t) * max (A - ρ) α + t * max (B - ρ) α := by gcongr
    have hmax : max (u - ρ) α ≤ (1 - t) * max (A - ρ) α + t * max (B - ρ) α :=
      max_le hle_max1 hle_max2
    have hcomb : (1 - t) * (min (A + ρ) β - max (A - ρ) α) +
        t * (min (B + ρ) β - max (B - ρ) α) ≤ min (u + ρ) β - max (u - ρ) α := by
      linarith
    exact hcomb.trans (le_max_right _ _)
  have h1 := hgap 1 2 hA1 hB1
  have h2 := hgap (2 / 3) (4 / 3) hA2 hB2
  have hconv : (1 - t) * rawIntervalMass (A - ρ) (A + ρ) +
      t * rawIntervalMass (B - ρ) (B + ρ) ≤ rawIntervalMass (u - ρ) (u + ρ) := by
    rw [rawIntervalMass_def, rawIntervalMass_def, rawIntervalMass_def]
    linarith
  have hmin_le : min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) ≤
      (1 - t) * rawIntervalMass (A - ρ) (A + ρ) + t * rawIntervalMass (B - ρ) (B + ρ) := by
    have ha : min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) ≤
        rawIntervalMass (A - ρ) (A + ρ) := min_le_left _ _
    have hb : min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) ≤
        rawIntervalMass (B - ρ) (B + ρ) := min_le_right _ _
    calc min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ))
        = (1 - t) * min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) +
            t * min (rawIntervalMass (A - ρ) (A + ρ)) (rawIntervalMass (B - ρ) (B + ρ)) := by ring
      _ ≤ (1 - t) * rawIntervalMass (A - ρ) (A + ρ) +
            t * rawIntervalMass (B - ρ) (B + ρ) := by gcongr
  exact hmin_le.trans hconv

/-! ### 2. Case 2 (`0.85 ≤ r`), Case 3 (`0.50 ≤ r < 0.85`), and Case 4 (`0 < r < 0.50`) -/

lemma rawIntervalMass_case2 {u ρ : ℝ} (hu : u ∈ Set.Icc (1.18 : ℝ) 1.26) (hρ : 0.83 ≤ ρ) :
    rawIntervalMass (u - ρ) (u + ρ) = 1 := by
  rw [rawIntervalMass_def]
  have h_a1 : max (u - ρ) 1 = 1 := max_eq_right (by linarith [hu.2])
  have h_b1 : min (u + ρ) 2 = 2 := min_eq_right (by linarith [hu.1])
  have h_a2 : max (u - ρ) (2 / 3) = 2 / 3 := max_eq_right (by linarith [hu.2])
  have h_b2 : min (u + ρ) (4 / 3) = 4 / 3 := min_eq_right (by linarith [hu.1])
  rw [h_a1, h_b1, h_a2, h_b2]
  norm_num

/-- Reference middle-band mass threshold for Case 3 (`0.50 ≤ r < 0.85`). -/
def mMid (r : ℝ) : ℝ :=
  min (0.185 + 1.25 * r) (min (0.59 + 0.5 * r) 1)

lemma mMid_def (r : ℝ) :
    mMid r = min (0.185 + 1.25 * r) (min (0.59 + 0.5 * r) 1) := by rfl

@[simp]
lemma mMid_apply (r : ℝ) :
    mMid r = min (0.185 + 1.25 * r) (min (0.59 + 0.5 * r) 1) := by rfl

private lemma rawIntervalMass_case3_at_118 {r : ℝ} (hr0 : 0.50 ≤ r) (_hr1 : r < 0.85) :
    mMid r - 0.00125 ≤ rawIntervalMass (1.18 - (r - 0.001)) (1.18 + (r - 0.001)) := by
  rw [rawIntervalMass_def, mMid_def]
  have h_b2 : min (1.18 + (r - 0.001)) (4 / 3) = 4 / 3 := min_eq_right (by linarith)
  have h_a1 : max (1.18 - (r - 0.001)) 1 = 1 := max_eq_right (by linarith)
  rw [h_b2, h_a1]
  rcases le_total (1.18 + (r - 0.001)) 2 with hb | hb <;>
    rcases le_total (1.18 - (r - 0.001)) (2 / 3) with ha | ha
  · rw [min_eq_left hb, max_eq_right ha]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (sub_le_sub_right (min_le_right _ _ |>.trans (min_le_left _ _)) _) (by linarith)
  · rw [min_eq_left hb, max_eq_left ha]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith)
  · rw [min_eq_right hb, max_eq_right ha]
    rw [max_eq_right (by norm_num), max_eq_right (by norm_num)]
    exact le_trans (sub_le_sub_right (min_le_right _ _ |>.trans (min_le_right _ _)) _) (by linarith)
  · rw [min_eq_right hb, max_eq_left ha]
    rw [max_eq_right (by norm_num), max_eq_right (by linarith)]
    linarith

private lemma rawIntervalMass_case3_at_126 {r : ℝ} (hr0 : 0.50 ≤ r) (_hr1 : r < 0.85) :
    mMid r - 0.00125 ≤ rawIntervalMass (1.26 - (r - 0.001)) (1.26 + (r - 0.001)) := by
  rw [rawIntervalMass_def, mMid_def]
  have h_b2 : min (1.26 + (r - 0.001)) (4 / 3) = 4 / 3 := min_eq_right (by linarith)
  have h_a1 : max (1.26 - (r - 0.001)) 1 = 1 := max_eq_right (by linarith)
  rw [h_b2, h_a1]
  rcases le_total (1.26 + (r - 0.001)) 2 with hb | hb <;>
    rcases le_total (1.26 - (r - 0.001)) (2 / 3) with ha | ha
  · rw [min_eq_left hb, max_eq_right ha]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (sub_le_sub_right (min_le_right _ _ |>.trans (min_le_left _ _)) _) (by linarith)
  · rw [min_eq_left hb, max_eq_left ha]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith)
  · rw [min_eq_right hb, max_eq_right ha]
    rw [max_eq_right (by norm_num), max_eq_right (by norm_num)]
    exact le_trans (sub_le_sub_right (min_le_right _ _ |>.trans (min_le_right _ _)) _) (by linarith)
  · rw [min_eq_right hb, max_eq_left ha]
    rw [max_eq_right (by norm_num), max_eq_right (by linarith)]
    exact le_trans (sub_le_sub_right (min_le_right _ _ |>.trans (min_le_right _ _)) _) (by linarith)

lemma rawIntervalMass_case3_inner {r u ρ : ℝ} (hr0 : 0.50 ≤ r) (hr1 : r < 0.85)
    (hu : u ∈ Set.Icc (1.18 : ℝ) 1.26) (hρ : r - 0.001 ≤ ρ) :
    mMid r - 0.00125 ≤ rawIntervalMass (u - ρ) (u + ρ) := by
  have hmono : rawIntervalMass (u - (r - 0.001)) (u + (r - 0.001)) ≤
      rawIntervalMass (u - ρ) (u + ρ) :=
    rawIntervalMass_mono (by linarith) (by linarith)
  have hconc :
      min (rawIntervalMass (1.18 - (r - 0.001)) (1.18 + (r - 0.001)))
          (rawIntervalMass (1.26 - (r - 0.001)) (1.26 + (r - 0.001))) ≤
        rawIntervalMass (u - (r - 0.001)) (u + (r - 0.001)) :=
    rawIntervalMass_concave_min (by norm_num : (1.18 : ℝ) ≤ 1.26) hu
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
  exact le_trans (le_min (rawIntervalMass_case3_at_118 hr0 hr1)
    (rawIntervalMass_case3_at_126 hr0 hr1)) (hconc.trans hmono)

lemma rawIntervalMass_case3_outer {r u ρ : ℝ} (hr0 : 0.50 ≤ r) (hr1 : r < 0.85)
    (hρ : ρ ≤ r + 0.001) (hu : u ≤ 1.26 - r / 2 ∨ 1.18 + r / 2 ≤ u) :
    rawIntervalMass (u - ρ) (u + ρ) ≤ mMid r - 0.04125 := by
  let r'' : ℝ := r + 0.001
  have hmono : rawIntervalMass (u - ρ) (u + ρ) ≤ rawIntervalMass (u - r'') (u + r'') :=
    rawIntervalMass_mono (by dsimp only [r'']; linarith) (by dsimp only [r'']; linarith)
  refine hmono.trans ?_
  have hmm_ge : (0.81 : ℝ) ≤ mMid r := by
    rw [mMid_def]
    exact le_min (by linarith) (le_min (by linarith) (by norm_num))
  rcases hu with huL | huR
  · have ha23 : u - r'' ≤ 2 / 3 := by dsimp only [r'']; linarith
    have ha1 : u - r'' ≤ 1 := by linarith
    have hb_le : u + r'' ≤ 1.261 + r / 2 := by dsimp only [r'']; linarith
    have h_eq : rawIntervalMass (u - r'') (u + r'') ≤ rawIntervalMass (2 / 3) (1.261 + r / 2) := by
      rw [rawIntervalMass_def, rawIntervalMass_def]
      rw [max_eq_right ha1, max_eq_right ha23, max_eq_right (by norm_num : (2 / 3 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (2 / 3 : ℝ) ≤ 2 / 3)]
      have h1 : min (u + r'') 2 ≤ min (1.261 + r / 2) 2 := min_le_min_right 2 hb_le
      have h2 : min (u + r'') (4 / 3) ≤ min (1.261 + r / 2) (4 / 3) :=
        min_le_min_right (4 / 3) hb_le
      gcongr
    have h_eval : rawIntervalMass (2 / 3) (1.261 + r / 2) ≤ mMid r - 0.04125 := by
      rw [rawIntervalMass_def, mMid_def, le_sub_iff_add_le]
      rw [max_eq_right (by norm_num : (2 / 3 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (2 / 3 : ℝ) ≤ 2 / 3),
        min_eq_left (by linarith : (1.261 : ℝ) + r / 2 ≤ 2),
        min_eq_right (by linarith : (4 / 3 : ℝ) ≤ 1.261 + r / 2),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1.261 + r / 2 - 1),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 4 / 3 - 2 / 3)]
      exact le_min (by linarith) (le_min (by linarith) (by linarith))
    exact h_eq.trans h_eval
  · rcases le_or_gt 1 (u - r'') with ha1 | ha1
    · have h34 : rawIntervalMass (u - r'') (u + r'') ≤ 3 / 4 := by
        rw [rawIntervalMass_def]
        have h_t1 : max 0 (min (u + r'') 2 - max (u - r'') 1) ≤ 1 :=
          max_le (by norm_num) (by linarith [min_le_right (u + r'') 2, le_max_left (u - r'') 1])
        have h_t2 : max 0 (min (u + r'') (4 / 3) - max (u - r'') (2 / 3)) ≤ 1 / 3 :=
          max_le (by norm_num)
            (by linarith [min_le_right (u + r'') (4 / 3), le_max_left (u - r'') (2 / 3)])
        linarith
      linarith
    · let uR : ℝ := 1.18 + r / 2
      let t : ℝ := u - uR
      have ht : 0 ≤ t := sub_nonneg.mpr huR
      have huR_a : (2 / 3 : ℝ) ≤ uR - r'' := by dsimp only [uR, r'']; linarith
      have huR_b : (4 / 3 : ℝ) ≤ uR + r'' := by dsimp only [uR, r'']; linarith
      have h_shift : rawIntervalMass (u - r'') (u + r'') ≤
          rawIntervalMass (uR - r'') (uR + r'') := by
        rw [rawIntervalMass_def, rawIntervalMass_def]
        have h_a1 : max (u - r'') 1 = 1 := max_eq_right ha1.le
        have h_uRa1 : max (uR - r'') 1 = 1 := max_eq_right (by dsimp only [uR, r'']; linarith)
        have h_b2 : min (u + r'') (4 / 3) = 4 / 3 := min_eq_right (by linarith)
        have h_uRb2 : min (uR + r'') (4 / 3) = 4 / 3 := min_eq_right huR_b
        have h_a2 : max (u - r'') (2 / 3) = u - r'' := max_eq_left (by linarith)
        have h_uRa2 : max (uR - r'') (2 / 3) = uR - r'' := max_eq_left huR_a
        have hmin_shift : min (u + r'') 2 ≤ min (uR + r'') 2 + t := by
          rcases le_total (uR + r'') 2 with h2 | h2
          · rw [min_eq_left h2]
            exact le_trans (min_le_left _ _) (by dsimp only [t]; linarith)
          · rw [min_eq_right h2]
            exact le_trans (min_le_right _ _) (by linarith)
        have ht1_nn : 0 ≤ min (uR + r'') 2 - 1 :=
          sub_nonneg.mpr (le_min (by dsimp only [uR, r'']; linarith) (by norm_num))
        have ht1_u : max 0 (min (u + r'') 2 - max (u - r'') 1) ≤
            max 0 (min (uR + r'') 2 - max (uR - r'') 1) + t := by
          rw [h_a1, h_uRa1, max_eq_right ht1_nn]
          exact max_le (by linarith) (by linarith)
        have ht2_u : max 0 (min (u + r'') (4 / 3) - max (u - r'') (2 / 3)) ≤
            max 0 (min (uR + r'') (4 / 3) - max (uR - r'') (2 / 3)) - t := by
          rw [h_b2, h_uRb2, h_a2, h_uRa2]
          have hpos2 : 0 ≤ (4 / 3 : ℝ) - (u - r'') := by linarith
          rw [max_eq_right hpos2, max_eq_right (by linarith)]
          dsimp only [t]; linarith
        linarith
      have h_eval : rawIntervalMass (uR - r'') (uR + r'') ≤ mMid r - 0.04125 := by
        rw [rawIntervalMass_def, mMid_def, le_sub_iff_add_le]
        have h_uRa1 : max (uR - r'') 1 = 1 := max_eq_right (by dsimp only [uR, r'']; linarith)
        have h_uRb2 : min (uR + r'') (4 / 3) = 4 / 3 := min_eq_right huR_b
        have h_uRa2 : max (uR - r'') (2 / 3) = uR - r'' := max_eq_left huR_a
        have hpos2 : 0 ≤ (4 / 3 : ℝ) - (uR - r'') := by linarith
        rw [h_uRa1, h_uRb2, h_uRa2]
        rcases le_total (uR + r'') 2 with hb2 | hb2
        · have hpos1 : 0 ≤ uR + r'' - 1 := by dsimp only [uR, r'']; linarith
          rw [min_eq_left hb2, max_eq_right hpos1, max_eq_right hpos2]
          dsimp only [uR, r''] at hb2 ⊢
          exact le_min (by linarith) (le_min (by linarith) (by linarith))
        · rw [min_eq_right hb2, max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1), max_eq_right hpos2]
          dsimp only [uR, r''] at hb2 ⊢
          exact le_min (by linarith) (le_min (by linarith) (by linarith))
      exact h_shift.trans h_eval

private lemma rawIntervalMass_case4a_top_ub {r : ℝ} (hr0 : 0.05 ≤ r) (hr1 : r < 0.50) :
    rawIntervalMass (1.958 - 2 * r) 2 ≤
      max (0.021 + r) (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) := by
  rw [rawIntervalMass_def]
  rw [min_eq_left (le_refl (2 : ℝ)), min_eq_right (by norm_num : (4 / 3 : ℝ) ≤ 2)]
  rcases le_total (1.958 - 2 * r) (4 / 3) with ha43 | ha43
  · rcases le_total (1.958 - 2 * r) 1 with ha1 | ha1
    · rw [max_eq_right ha1, max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 1.958 - 2 * r),
        max_eq_right (by norm_num), max_eq_right (by linarith)]
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · rw [max_eq_left ha1, max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 1.958 - 2 * r),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · rw [max_eq_left (by linarith : (1 : ℝ) ≤ 1.958 - 2 * r),
      max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 1.958 - 2 * r),
      max_eq_right (by linarith), max_eq_left (by linarith)]
    exact le_max_of_le_left (by linarith)

private lemma rawIntervalMass_case4a_110 {r : ℝ} (hr0 : 0.05 ≤ r) (hr1 : r < 0.50) :
    min (-0.0025 + 2.5 * r)
      (min (0.048 + 2 * r) (min (0.22375 + 1.25 * r) (0.5495 + 0.5 * r))) ≤
      rawIntervalMass (1.10 - (r - 0.001)) (1.10 + (r - 0.001)) := by
  rw [rawIntervalMass_def]
  rw [min_eq_left (by linarith : 1.10 + (r - 0.001) ≤ 2)]
  rcases le_total (1.10 - (r - 0.001)) (2 / 3) with ha23 | ha23 <;>
    rcases le_total (1.10 - (r - 0.001)) 1 with ha1 | ha1 <;>
    rcases le_total (1.10 + (r - 0.001)) (4 / 3) with hb43 | hb43
  · rw [max_eq_right ha1, max_eq_right ha23, min_eq_left hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _)))
      (by linarith)
  · rw [max_eq_right ha1, max_eq_right ha23, min_eq_right hb43,
      max_eq_right (by linarith), max_eq_right (by norm_num)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_right _ _)))
      (by linarith)
  · rw [max_eq_left ha1, max_eq_right ha23, min_eq_left hb43]
    linarith
  · rw [max_eq_left ha1, max_eq_right ha23, min_eq_right hb43]
    linarith
  · rw [max_eq_right ha1, max_eq_left ha23, min_eq_left hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) (by linarith)
  · rw [max_eq_right ha1, max_eq_left ha23, min_eq_right hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _ |>.trans (min_le_left _ _)))
      (by linarith)
  · rw [max_eq_left ha1, max_eq_left ha23, min_eq_left hb43,
      max_eq_right (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)
  · rw [max_eq_left ha1, max_eq_left ha23, min_eq_right hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) (by linarith)

private lemma rawIntervalMass_case4a_122 {r : ℝ} (hr0 : 0.05 ≤ r) (hr1 : r < 0.50) :
    min (-0.0025 + 2.5 * r) (min (0.08325 + 1.75 * r) (0.19375 + 1.25 * r)) ≤
      rawIntervalMass (1.22 - (r - 0.001)) (1.22 + (r - 0.001)) := by
  rw [rawIntervalMass_def]
  rw [min_eq_left (by linarith : 1.22 + (r - 0.001) ≤ 2),
    max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 1.22 - (r - 0.001))]
  rcases le_total (1.22 - (r - 0.001)) 1 with ha1 | ha1 <;>
    rcases le_total (1.22 + (r - 0.001)) (4 / 3) with hb43 | hb43
  · rw [max_eq_right ha1, min_eq_left hb43]
    linarith
  · rw [max_eq_right ha1, min_eq_right hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_right _ _)) (by linarith)
  · rw [max_eq_left ha1, min_eq_left hb43,
      max_eq_right (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)
  · rw [max_eq_left ha1, min_eq_right hb43,
      max_eq_right (by linarith), max_eq_right (by linarith)]
    exact le_trans (min_le_right _ _ |>.trans (min_le_left _ _)) (by linarith)

lemma rawIntervalMass_case4a {r u ρ : ℝ} (hr0 : 0.05 ≤ r) (hr1 : r < 0.50)
    (hu : u ∈ Set.Icc (1.10 : ℝ) 1.22) (hρ : r - 0.001 ≤ ρ) :
    rawIntervalMass (1.958 - 2 * r) 2 + 0.018 ≤ rawIntervalMass (u - ρ) (u + ρ) := by
  have hmono : rawIntervalMass (u - (r - 0.001)) (u + (r - 0.001)) ≤
      rawIntervalMass (u - ρ) (u + ρ) :=
    rawIntervalMass_mono (by linarith) (by linarith)
  have hconc : min (rawIntervalMass (1.10 - (r - 0.001)) (1.10 + (r - 0.001)))
      (rawIntervalMass (1.22 - (r - 0.001)) (1.22 + (r - 0.001))) ≤
      rawIntervalMass (u - (r - 0.001)) (u + (r - 0.001)) :=
    rawIntervalMass_concave_min (by norm_num : (1.10 : ℝ) ≤ 1.22) hu
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
      (max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by norm_num)))
  have hub := rawIntervalMass_case4a_top_ub hr0 hr1
  have h110 := rawIntervalMass_case4a_110 hr0 hr1
  have h122 := rawIntervalMass_case4a_122 hr0 hr1
  have h_top_plus : ∀ z : ℝ, (0.021 + r) + 0.018 ≤ z →
      (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) + 0.018 ≤ z →
      max (0.021 + r) (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) + 0.018 ≤ z := by
    intro z hz1 hz2
    rcases le_total (0.021 + r) (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h_gap1 : max (0.021 + r) (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) + 0.018 ≤
      min (-0.0025 + 2.5 * r)
        (min (0.048 + 2 * r) (min (0.22375 + 1.25 * r) (0.5495 + 0.5 * r))) := by
    have hL := min_le_left (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)
    have hR := min_le_right (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · exact h_top_plus _ (by linarith) (by linarith)
    · exact h_top_plus _ (by linarith) (by linarith)
    · exact h_top_plus _ (by linarith) (by linarith)
    · exact h_top_plus _ (by linarith) (by linarith)
  have h_gap2 : max (0.021 + r) (min (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)) + 0.018 ≤
      min (-0.0025 + 2.5 * r) (min (0.08325 + 1.75 * r) (0.19375 + 1.25 * r)) := by
    have hL := min_le_left (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)
    have hR := min_le_right (-0.4475 + 2.5 * r) (0.0315 + 1.5 * r)
    refine le_min ?_ (le_min ?_ ?_)
    · exact h_top_plus _ (by linarith) (by linarith)
    · exact h_top_plus _ (by linarith) (by linarith)
    · exact h_top_plus _ (by linarith) (by linarith)
  have h_mid_ub : rawIntervalMass (1.958 - 2 * r) 2 + 0.018 ≤
      min (rawIntervalMass (1.10 - (r - 0.001)) (1.10 + (r - 0.001)))
        (rawIntervalMass (1.22 - (r - 0.001)) (1.22 + (r - 0.001))) :=
    le_min (by linarith [hub, h_gap1, h110]) (by linarith [hub, h_gap2, h122])
  exact h_mid_ub.trans (hconc.trans hmono)

lemma rawIntervalMass_case4b_mid {r u ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 0.05)
    (hu : u ∈ Set.Icc (1.10 : ℝ) 1.22) (hρ : 0.97 * r ≤ ρ) :
    2.425 * r ≤ rawIntervalMass (u - ρ) (u + ρ) := by
  have hmono : rawIntervalMass (u - 0.97 * r) (u + 0.97 * r) ≤
      rawIntervalMass (u - ρ) (u + ρ) :=
    rawIntervalMass_mono (by linarith) (by linarith)
  refine le_trans ?_ hmono
  rw [rawIntervalMass_def]
  have ha1 : (1 : ℝ) ≤ u - 0.97 * r := by linarith [hu.1]
  have hb2 : u + 0.97 * r ≤ 2 := by linarith [hu.2]
  have ha23 : (2 / 3 : ℝ) ≤ u - 0.97 * r := by linarith [hu.1]
  have hb43 : u + 0.97 * r ≤ 4 / 3 := by linarith [hu.2]
  rw [min_eq_left hb2, max_eq_left ha1, min_eq_left hb43, max_eq_left ha23,
    max_eq_right (by linarith)]
  linarith

lemma rawIntervalMass_case4b_top {r u ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 0.05)
    (hu : 2 - 1.26 * r ≤ u) (hρ : ρ ≤ 1.02 * r) :
    rawIntervalMass (u - ρ) (u + ρ) ≤ 1.14 * r := by
  have h_top : rawIntervalMass (u - ρ) (u + ρ) ≤ rawIntervalMass (2 - 2.28 * r) 2 := by
    calc rawIntervalMass (u - ρ) (u + ρ) ≤ rawIntervalMass (u - ρ) 2 :=
          rawIntervalMass_le_right_two _ _
      _ ≤ rawIntervalMass (2 - 2.28 * r) 2 := rawIntervalMass_mono (by linarith) le_rfl
  refine h_top.trans ?_
  rw [rawIntervalMass_def]
  have h43 : (4 / 3 : ℝ) ≤ 2 - 2.28 * r := by linarith
  have h1 : (1 : ℝ) ≤ 2 - 2.28 * r := by linarith
  rw [min_eq_left (le_refl (2 : ℝ)), max_eq_left h1, min_eq_right (by norm_num : (4 / 3 : ℝ) ≤ 2),
    max_eq_left (by linarith : (2 / 3 : ℝ) ≤ 2 - 2.28 * r)]
  have hm1 : max (0 : ℝ) (2 - (2 - 2.28 * r)) = 2.28 * r := by
    rw [max_eq_right (by linarith)]; ring
  have hm2 : max (0 : ℝ) ((4 / 3 : ℝ) - (2 - 2.28 * r)) = 0 := max_eq_left (by linarith)
  rw [hm1, hm2]
  linarith

end Papers.arxiv_2608_11321
