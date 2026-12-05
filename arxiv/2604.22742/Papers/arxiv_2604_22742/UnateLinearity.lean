module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.UnateCurves

/-!
# Midpoint Closure on Unate Threshold Curves (Claim D.8)

This module formalizes **Claim D.8** (`midpoint_on_curve`, `appendix/s.unate.tex:290-365`)
and the midpoint-convexity characterization of affine functions
(`eq_affine_of_midpoint_continuous`).
-/

public section

open scoped BigOperators
open Cslib.BitString

namespace Papers.arxiv_2604_22742

/-- Helper: build `x ≤ x''` in `Fin w → Bool` with weights `a ≤ b ≤ w`. -/
private theorem pair_vec_weights (w a b : ℕ) (hab : a ≤ b) (hbw : b ≤ w) :
    ∃ x x'' : Fin w → Bool, x ≤ x'' ∧ weight x = a ∧ weight x'' = b := by
  refine ⟨fun i => decide (i.val < a), fun i => decide (i.val < b),
    fun i => by by_cases h : i.val < a <;> simp [h, lt_of_lt_of_le _ hab], ?_, ?_⟩
  · have heq : (Finset.univ.filter fun i : Fin w => decide (i.val < a) = true) =
        (Finset.univ.filter fun i : Fin w => i.val < a) := by ext i; simp
    rw [weight, heq]
    refine (Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) (hab.trans hbw)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)).trans
      (Finset.card_range a)
  · have heq : (Finset.univ.filter fun i : Fin w => decide (i.val < b) = true) =
        (Finset.univ.filter fun i : Fin w => i.val < b) := by ext i; simp
    rw [weight, heq]
    refine (Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) hbw⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)).trans
      (Finset.card_range b)

private theorem midpoint_on_curve_le
    {M : Minion Bool Bool} (hun : IsUnateMinion M) {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    {P Q : ℝ × ℝ} (hP : P.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ P.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hPT : T.mem P) (hQT : T.mem Q) (hPQ1 : P.1 ≤ Q.1) (hPQ2 : P.2 ≤ Q.2) :
    (P.1 + Q.1) / 2 ≤ T.p (((P.1 + Q.1) / 2 + (P.2 + Q.2) / 2) / 2) := by
  have hP10 : 0 < P.1 := hP.1.1
  have hP20 : 0 < P.2 := hP.2.1
  have hQ10 : 0 < Q.1 := hQ.1.1
  have hQ20 : 0 < Q.2 := hQ.2.1
  let Mid : ℝ × ℝ := ((P.1 + Q.1) / 2, (P.2 + Q.2) / 2)
  let sM := (Mid.1 + Mid.2) / 2
  have hsM : sM ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [sM, Mid]; linarith [hP.1.1, hP.2.1, hQ.1.1, hQ.2.1],
     by dsimp [sM, Mid]; linarith [hP.1.2, hP.2.2, hQ.1.2, hQ.2.2]⟩
  change Mid.1 ≤ T.p sM
  by_contra hgt; push Not at hgt
  let η : ℝ := Mid.1 - T.p sM
  have hη : 0 < η := sub_pos.2 hgt
  -- Pick `w = 2 * k` large enough that `2 / w < min (η / 8) (min P.1 (1 - Q.2))`.
  let dmin : ℝ := min (η / 8) (min (min P.1 (1 - P.2)) (min Q.1 (1 - Q.2)))
  have hdmin : 0 < dmin := lt_min (by positivity)
    (lt_min (lt_min hP.1.1 (by linarith [hP.2.2])) (lt_min hQ.1.1 (by linarith [hQ.2.2])))
  let k : ℕ := max 2 (Nat.ceil (2 / dmin) + 1)
  let w : ℕ := 2 * k
  have hw_pos : 0 < w := by omega
  have h2w_lt : (2 : ℝ) / (w : ℝ) < dmin := by
    have hk : 2 / dmin + 1 ≤ (k : ℝ) := by
      have : (Nat.ceil (2 / dmin) + 1 : ℕ) ≤ k := le_max_right _ _
      have h1 : 2 / dmin ≤ (Nat.ceil (2 / dmin) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (2 / dmin) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      push_cast at h2; linarith
    rw [div_lt_iff₀ (by positivity)]
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    rw [hwR]
    have : 2 < dmin * (k : ℝ) := by
      have h1 := (div_le_iff₀ hdmin).1 (by linarith : 2 / dmin ≤ (k : ℝ) - 1)
      nlinarith
    nlinarith
  have h2w_lt' : (2 : ℝ) / (2 * (k : ℝ)) < dmin := by
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    rwa [← hwR]
  -- Choose even integers `2 * a1 < w * P.1`, `2 * a2 > w * P.2`, `2 * b1 < w * Q.1`, `2 * b2 >
  -- w * Q.2`.
  let a1 : ℕ := Nat.floor (P.1 * (k : ℝ)) - 1
  let b1 : ℕ := Nat.floor (Q.1 * (k : ℝ)) - 1
  let a2 : ℕ := Nat.floor (P.2 * (k : ℝ)) + 1
  let b2 : ℕ := Nat.floor (Q.2 * (k : ℝ)) + 1
  have hP1k : 1 < P.1 * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < P.1 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have hQ1k : 1 < Q.1 * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < Q.1 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have h1P2k : 1 < (1 - P.2) * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < 1 - P.2 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have h1Q2k : 1 < (1 - Q.2) * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < 1 - Q.2 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have ha1_le_b1 : a1 ≤ b1 := Nat.sub_le_sub_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hPQ1 (Nat.cast_nonneg _))) 1
  have ha2_le_b2 : a2 ≤ b2 := Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hPQ2 (Nat.cast_nonneg _))) 1
  have hb1_le : 2 * b1 ≤ w := by
    have hfl : (Nat.floor (Q.1 * (k : ℝ)) : ℝ) ≤ (k : ℝ) :=
      (Nat.floor_le (by positivity)).trans (by nlinarith [hQ.1.2])
    have : Nat.floor (Q.1 * (k : ℝ)) ≤ k := by exact_mod_cast hfl
    omega
  have hb2_le : 2 * b2 ≤ w := by
    have hlt : Q.2 * (k : ℝ) + 1 < (k : ℝ) := by linarith
    have : Nat.floor (Q.2 * (k : ℝ)) + 1 ≤ k := by
      have h1 : (Nat.floor (Q.2 * (k : ℝ)) : ℝ) < (k : ℝ) - 1 :=
        lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith)
      have h2 : Nat.floor (Q.2 * (k : ℝ)) < k - 1 := by
        have : ((Nat.floor (Q.2 * (k : ℝ)) : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
        exact_mod_cast this
      omega
    omega
  obtain ⟨x, x'', hx_le, hwx, hwx''⟩ := pair_vec_weights w (2 * a1) (2 * b1) (by omega) hb1_le
  obtain ⟨y, y'', hy_le, hwy, hwy''⟩ := pair_vec_weights w (2 * a2) (2 * b2) (by omega) hb2_le
  obtain ⟨g, hg_mem, hg_spec⟩ := hssm hw_pos hw_pos
  have hPw_lt : MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (w : ℝ)) T := by
    refine MonoCurve.lt_of_lt_gt
      ⟨⟨hP.1.1.le, hP.1.2.le⟩, ⟨hP.2.1.le, hP.2.2.le⟩⟩
      ⟨⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight x ≤
        w))⟩,
       ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight y ≤
         w))⟩⟩
      hPT ?_ ?_
    · rw [hwx, div_lt_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have ha1R : (a1 : ℝ) ≤ P.1 * (k : ℝ) - 1 := by
        have hge1 : 1 ≤ Nat.floor (P.1 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hP1k.le)
        dsimp [a1]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ P.1 * (k : ℝ) by positivity)]
      push_cast; rw [hwR]; linarith
    · rw [hwy, lt_div_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have ha2R : P.2 * (k : ℝ) < (a2 : ℝ) := by
        dsimp [a2]; push_cast; exact Nat.lt_floor_add_one _
      push_cast; rw [hwR]; linarith
  have hQw_lt : MonoCurve.lt ((weight x'' : ℝ) / (w : ℝ), (weight y'' : ℝ) / (w : ℝ)) T := by
    refine MonoCurve.lt_of_lt_gt
      ⟨⟨hQ.1.1.le, hQ.1.2.le⟩, ⟨hQ.2.1.le, hQ.2.2.le⟩⟩
      ⟨⟨by positivity,
        (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight x'' ≤ w))⟩,
       ⟨by positivity,
         (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight y'' ≤ w))⟩⟩
      hQT ?_ ?_
    · rw [hwx'', div_lt_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have hb1R : (b1 : ℝ) ≤ Q.1 * (k : ℝ) - 1 := by
        have hge1 : 1 ≤ Nat.floor (Q.1 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hQ1k.le)
        dsimp [b1]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ Q.1 * (k : ℝ) by positivity)]
      push_cast; rw [hwR]; linarith
    · rw [hwy'', lt_div_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have hb2R : Q.2 * (k : ℝ) < (b2 : ℝ) := by
        dsimp [b2]; push_cast; exact Nat.lt_floor_add_one _
      push_cast; rw [hwR]; linarith
  have hg0_1 : g (concatVec x y) = false := (hg_spec x y).2 hPw_lt
  have hg0_2 : g (concatVec x'' y'') = false := (hg_spec x'' y'').2 hQw_lt
  have hevx : Even (weight x'' - weight x) := ⟨b1 - a1, by omega⟩
  have hevy : Even (weight y'' - weight y) := ⟨b2 - a2, by omega⟩
  obtain ⟨x', y', _, _, _, _, hwx', hwy', hgm⟩ :=
    boundary_is_line (fun {m} π => by
      by_cases hm : 0 < m
      · exact hun hm _ (M.minor_closed (by omega) hm π hg_mem)
      · have hm0 : m = 0 := by omega
        subst hm0; exact fun i => i.elim0)
      hx_le hy_le hevx hevy hg0_1 hg0_2
  -- Show `((|x'|/w), (|y'|/w))` is within `2 / w < η / 8` of `Mid`, so it satisfies `> T`!
  have hMid_gt : MonoCurve.gt ((weight x' : ℝ) / (w : ℝ), (weight y' : ℝ) / (w : ℝ)) T := by
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    have hmx_near : |(weight x' : ℝ) / (w : ℝ) - Mid.1| ≤ 2 / (k : ℝ) := by
      have ha1_lo : P.1 * (k : ℝ) - 2 < (a1 : ℝ) := by
        have hge1 : 1 ≤ Nat.floor (P.1 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hP1k.le)
        dsimp [a1]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.lt_floor_add_one (P.1 * (k : ℝ))]
      have ha1_hi : (a1 : ℝ) ≤ P.1 * (k : ℝ) := by
        have : a1 ≤ Nat.floor (P.1 * (k : ℝ)) := Nat.sub_le _ _
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
      have hb1_lo : Q.1 * (k : ℝ) - 2 < (b1 : ℝ) := by
        have hge1 : 1 ≤ Nat.floor (Q.1 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hQ1k.le)
        dsimp [b1]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.lt_floor_add_one (Q.1 * (k : ℝ))]
      have hb1_hi : (b1 : ℝ) ≤ Q.1 * (k : ℝ) := by
        have : b1 ≤ Nat.floor (Q.1 * (k : ℝ)) := Nat.sub_le _ _
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
      have hwx'R : (weight x' : ℝ) = (a1 : ℝ) + (b1 : ℝ) := by
        have : weight x' = a1 + b1 := by omega
        exact_mod_cast this
      have hdiff : (weight x' : ℝ) / (w : ℝ) - Mid.1 =
          (((a1 : ℝ) - P.1 * (k : ℝ)) + ((b1 : ℝ) - Q.1 * (k : ℝ))) / (2 * (k : ℝ)) := by
        rw [hwx'R, hwR]; dsimp [Mid]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have habs : |((a1 : ℝ) - P.1 * (k : ℝ)) + ((b1 : ℝ) - Q.1 * (k : ℝ))| ≤ 4 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ 4 * (k : ℝ) := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg k)
        _ = 2 * (2 * (k : ℝ)) := by ring
    have hmy_near : |(weight y' : ℝ) / (w : ℝ) - Mid.2| ≤ 1 / (k : ℝ) := by
      have ha2_lo : P.2 * (k : ℝ) < (a2 : ℝ) := by
        dsimp [a2]; push_cast; exact Nat.lt_floor_add_one _
      have ha2_hi : (a2 : ℝ) ≤ P.2 * (k : ℝ) + 1 := by
        dsimp [a2]; push_cast; linarith [Nat.floor_le (show 0 ≤ P.2 * (k : ℝ) by positivity)]
      have hb2_lo : Q.2 * (k : ℝ) < (b2 : ℝ) := by
        dsimp [b2]; push_cast; exact Nat.lt_floor_add_one _
      have hb2_hi : (b2 : ℝ) ≤ Q.2 * (k : ℝ) + 1 := by
        dsimp [b2]; push_cast; linarith [Nat.floor_le (show 0 ≤ Q.2 * (k : ℝ) by positivity)]
      have hwy'R : (weight y' : ℝ) = (a2 : ℝ) + (b2 : ℝ) := by
        have : weight y' = a2 + b2 := by omega
        exact_mod_cast this
      have hdiff : (weight y' : ℝ) / (w : ℝ) - Mid.2 =
          (((a2 : ℝ) - P.2 * (k : ℝ)) + ((b2 : ℝ) - Q.2 * (k : ℝ))) / (2 * (k : ℝ)) := by
        rw [hwy'R, hwR]; dsimp [Mid]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have habs : |((a2 : ℝ) - P.2 * (k : ℝ)) + ((b2 : ℝ) - Q.2 * (k : ℝ))| ≤ 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg k)
        _ = 1 * (2 * (k : ℝ)) := by ring
    let s' := ((weight x' : ℝ) / (w : ℝ) + (weight y' : ℝ) / (w : ℝ)) / 2
    have hs' : s' ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : (weight x' : ℝ) / (w : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2
          (by exact_mod_cast (by simpa using weight_le x' : weight x' ≤ w))
      have h2 : (weight y' : ℝ) / (w : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2
          (by exact_mod_cast (by simpa using weight_le y' : weight y' ≤ w))
      exact ⟨by positivity, by dsimp [s']; linarith⟩
    have hLip := T.lipschitz_p hs' hsM
    have hs_diff : |s' - sM| ≤ 3 / (2 * (k : ℝ)) := by
      have heq : s' - sM =
          (((weight x' : ℝ) / (w : ℝ) - Mid.1) + ((weight y' : ℝ) / (w : ℝ) - Mid.2)) / 2 := by
        dsimp [s', sM]; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri := abs_add_le ((weight x' : ℝ) / (w : ℝ) - Mid.1) ((weight y' : ℝ) / (w : ℝ) -
        Mid.2)
      have h32 : 3 / (2 * (k : ℝ)) = (2 / (k : ℝ) + 1 / (k : ℝ)) / 2 := by ring
      linarith
    have h1k_lt : 1 / (k : ℝ) < η / 8 := by
      have : (2 : ℝ) / (2 * (k : ℝ)) < η / 8 :=
        lt_of_lt_of_le h2w_lt' (min_le_left _ _)
      have h2eq : (2 : ℝ) / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
        field_simp [(by positivity : (k : ℝ) ≠ 0)]
      linarith
    have h32' : 3 / (2 * (k : ℝ)) = (3 / 2 : ℝ) * (1 / (k : ℝ)) := by ring
    have h2k' : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
    have hp_close : |T.p s' - T.p sM| < 3 * η / 8 := by linarith
    rw [MonoCurve.gt_iff]
    have h1 := (abs_le.1 hmx_near).1
    have h2 := (abs_lt.1 hp_close).2
    dsimp only [η] at h1k_lt hp_close h2
    linarith
  have hgt_true := (hg_spec x' y').1 hMid_gt
  rw [hgm] at hgt_true; exact Bool.false_ne_true hgt_true

private theorem midpoint_on_curve_ge
    {M : Minion Bool Bool} (hun : IsUnateMinion M) {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    {P Q : ℝ × ℝ} (hP : P.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ P.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hQ : Q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ Q.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hPT : T.mem P) (hQT : T.mem Q) (hPQ1 : P.1 ≤ Q.1) (hPQ2 : P.2 ≤ Q.2) :
    T.p (((P.1 + Q.1) / 2 + (P.2 + Q.2) / 2) / 2) ≤ (P.1 + Q.1) / 2 := by
  have hP10 : 0 < P.1 := hP.1.1
  have hP20 : 0 < P.2 := hP.2.1
  have hQ10 : 0 < Q.1 := hQ.1.1
  have hQ20 : 0 < Q.2 := hQ.2.1
  let Mid : ℝ × ℝ := ((P.1 + Q.1) / 2, (P.2 + Q.2) / 2)
  let sM := (Mid.1 + Mid.2) / 2
  have hsM : sM ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [sM, Mid]; linarith [hP.1.1, hP.2.1, hQ.1.1, hQ.2.1],
     by dsimp [sM, Mid]; linarith [hP.1.2, hP.2.2, hQ.1.2, hQ.2.2]⟩
  change T.p sM ≤ Mid.1
  by_contra hlt; push Not at hlt
  let η : ℝ := T.p sM - Mid.1
  have hη : 0 < η := sub_pos.2 hlt
  let dmin : ℝ := min (η / 8) (min (min (1 - P.1) P.2) (min (1 - Q.1) Q.2))
  have hdmin : 0 < dmin := lt_min (by positivity)
    (lt_min (lt_min (by linarith [hP.1.2]) hP.2.1) (lt_min (by linarith [hQ.1.2]) hQ.2.1))
  let k : ℕ := max 2 (Nat.ceil (2 / dmin) + 1)
  let w : ℕ := 2 * k
  have hw_pos : 0 < w := by omega
  have h2w_lt : (2 : ℝ) / (w : ℝ) < dmin := by
    have hk : 2 / dmin + 1 ≤ (k : ℝ) := by
      have : (Nat.ceil (2 / dmin) + 1 : ℕ) ≤ k := le_max_right _ _
      have h1 : 2 / dmin ≤ (Nat.ceil (2 / dmin) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (2 / dmin) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      push_cast at h2; linarith
    rw [div_lt_iff₀ (by positivity)]
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    rw [hwR]
    have : 2 < dmin * (k : ℝ) := by
      have h1 := (div_le_iff₀ hdmin).1 (by linarith : 2 / dmin ≤ (k : ℝ) - 1)
      nlinarith
    nlinarith
  have h2w_lt' : (2 : ℝ) / (2 * (k : ℝ)) < dmin := by
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    rwa [← hwR]
  let a1 : ℕ := Nat.floor (P.1 * (k : ℝ)) + 1
  let b1 : ℕ := Nat.floor (Q.1 * (k : ℝ)) + 1
  let a2 : ℕ := Nat.floor (P.2 * (k : ℝ)) - 1
  let b2 : ℕ := Nat.floor (Q.2 * (k : ℝ)) - 1
  have h1Q1k : 1 < (1 - Q.1) * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < 1 - Q.1 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have hP2k : 1 < P.2 * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < P.2 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have hQ2k : 1 < Q.2 * (k : ℝ) := by
    have : (2 : ℝ) / (2 * (k : ℝ)) < Q.2 :=
      lt_of_lt_of_le h2w_lt'
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).1 this; linarith
  have ha1_le_b1 : a1 ≤ b1 := Nat.add_le_add_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hPQ1 (Nat.cast_nonneg _))) 1
  have ha2_le_b2 : a2 ≤ b2 := Nat.sub_le_sub_right
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hPQ2 (Nat.cast_nonneg _))) 1
  have hb1_le : 2 * b1 ≤ w := by
    have h1 : (Nat.floor (Q.1 * (k : ℝ)) : ℝ) < (k : ℝ) - 1 :=
      lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith)
    have h2 : Nat.floor (Q.1 * (k : ℝ)) < k - 1 := by
      have : ((Nat.floor (Q.1 * (k : ℝ)) : ℕ) : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
      exact_mod_cast this
    omega
  have hb2_le : 2 * b2 ≤ w := by
    have hfl : (Nat.floor (Q.2 * (k : ℝ)) : ℝ) ≤ (k : ℝ) :=
      (Nat.floor_le (by positivity)).trans (by nlinarith [hQ.2.2])
    have : Nat.floor (Q.2 * (k : ℝ)) ≤ k := by exact_mod_cast hfl
    omega
  obtain ⟨x, x'', hx_le, hwx, hwx''⟩ := pair_vec_weights w (2 * a1) (2 * b1) (by omega) hb1_le
  obtain ⟨y, y'', hy_le, hwy, hwy''⟩ := pair_vec_weights w (2 * a2) (2 * b2) (by omega) hb2_le
  obtain ⟨g, hg_mem, hg_spec⟩ := hssm hw_pos hw_pos
  have hPw_gt : MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (w : ℝ)) T := by
    refine MonoCurve.gt_of_gt_lt
      ⟨⟨hP.1.1.le, hP.1.2.le⟩, ⟨hP.2.1.le, hP.2.2.le⟩⟩
      ⟨⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight x ≤
        w))⟩,
       ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight y ≤
         w))⟩⟩
      hPT ?_ ?_
    · rw [hwx, lt_div_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have ha1R : P.1 * (k : ℝ) < (a1 : ℝ) := by
        dsimp [a1]; push_cast; exact Nat.lt_floor_add_one _
      push_cast; rw [hwR]; linarith
    · rw [hwy, div_lt_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have ha2R : (a2 : ℝ) ≤ P.2 * (k : ℝ) - 1 := by
        have hge1 : 1 ≤ Nat.floor (P.2 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hP2k.le)
        dsimp [a2]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ P.2 * (k : ℝ) by positivity)]
      push_cast; rw [hwR]; linarith
  have hQw_gt : MonoCurve.gt ((weight x'' : ℝ) / (w : ℝ), (weight y'' : ℝ) / (w : ℝ)) T := by
    refine MonoCurve.gt_of_gt_lt
      ⟨⟨hQ.1.1.le, hQ.1.2.le⟩, ⟨hQ.2.1.le, hQ.2.2.le⟩⟩
      ⟨⟨by positivity,
        (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight x'' ≤ w))⟩,
       ⟨by positivity,
         (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : weight y'' ≤ w))⟩⟩
      hQT ?_ ?_
    · rw [hwx'', lt_div_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have hb1R : Q.1 * (k : ℝ) < (b1 : ℝ) := by
        dsimp [b1]; push_cast; exact Nat.lt_floor_add_one _
      push_cast; rw [hwR]; linarith
    · rw [hwy'', div_lt_iff₀ (by positivity)]
      have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
      have hb2R : (b2 : ℝ) ≤ Q.2 * (k : ℝ) - 1 := by
        have hge1 : 1 ≤ Nat.floor (Q.2 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hQ2k.le)
        dsimp [b2]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ Q.2 * (k : ℝ) by positivity)]
      push_cast; rw [hwR]; linarith
  have hg1_1 : g (concatVec x y) = true := (hg_spec x y).1 hPw_gt
  have hg1_2 : g (concatVec x'' y'') = true := (hg_spec x'' y'').1 hQw_gt
  have hevx : Even (weight x'' - weight x) := ⟨b1 - a1, by omega⟩
  have hevy : Even (weight y'' - weight y) := ⟨b2 - a2, by omega⟩
  obtain ⟨x', y', _, _, _, _, hwx', hwy', hgm⟩ :=
    boundary_is_line (fun {m} π => by
      by_cases hm : 0 < m
      · exact hun hm _ (M.minor_closed (by omega) hm π hg_mem)
      · have hm0 : m = 0 := by omega
        subst hm0; exact fun i => i.elim0)
      hx_le hy_le hevx hevy hg1_1 hg1_2
  have hMid_lt : MonoCurve.lt ((weight x' : ℝ) / (w : ℝ), (weight y' : ℝ) / (w : ℝ)) T := by
    have hwR : (w : ℝ) = 2 * (k : ℝ) := by dsimp [w]; push_cast; ring
    have hmx_near : |(weight x' : ℝ) / (w : ℝ) - Mid.1| ≤ 1 / (k : ℝ) := by
      have ha1_lo : P.1 * (k : ℝ) < (a1 : ℝ) := by
        dsimp [a1]; push_cast; exact Nat.lt_floor_add_one _
      have ha1_hi : (a1 : ℝ) ≤ P.1 * (k : ℝ) + 1 := by
        dsimp [a1]; push_cast; linarith [Nat.floor_le (show 0 ≤ P.1 * (k : ℝ) by positivity)]
      have hb1_lo : Q.1 * (k : ℝ) < (b1 : ℝ) := by
        dsimp [b1]; push_cast; exact Nat.lt_floor_add_one _
      have hb1_hi : (b1 : ℝ) ≤ Q.1 * (k : ℝ) + 1 := by
        dsimp [b1]; push_cast; linarith [Nat.floor_le (show 0 ≤ Q.1 * (k : ℝ) by positivity)]
      have hwx'R : (weight x' : ℝ) = (a1 : ℝ) + (b1 : ℝ) := by
        have : weight x' = a1 + b1 := by omega
        exact_mod_cast this
      have hdiff : (weight x' : ℝ) / (w : ℝ) - Mid.1 =
          (((a1 : ℝ) - P.1 * (k : ℝ)) + ((b1 : ℝ) - Q.1 * (k : ℝ))) / (2 * (k : ℝ)) := by
        rw [hwx'R, hwR]; dsimp [Mid]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have habs : |((a1 : ℝ) - P.1 * (k : ℝ)) + ((b1 : ℝ) - Q.1 * (k : ℝ))| ≤ 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg k)
        _ = 1 * (2 * (k : ℝ)) := by ring
    have hmy_near : |(weight y' : ℝ) / (w : ℝ) - Mid.2| ≤ 2 / (k : ℝ) := by
      have ha2_lo : P.2 * (k : ℝ) - 2 < (a2 : ℝ) := by
        have hge1 : 1 ≤ Nat.floor (P.2 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hP2k.le)
        dsimp [a2]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.lt_floor_add_one (P.2 * (k : ℝ))]
      have ha2_hi : (a2 : ℝ) ≤ P.2 * (k : ℝ) :=
        (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      have hb2_lo : Q.2 * (k : ℝ) - 2 < (b2 : ℝ) := by
        have hge1 : 1 ≤ Nat.floor (Q.2 * (k : ℝ)) :=
          Nat.le_floor (by rw [Nat.cast_one]; exact hQ2k.le)
        dsimp [b2]; rw [Nat.cast_sub hge1, Nat.cast_one]
        linarith [Nat.lt_floor_add_one (Q.2 * (k : ℝ))]
      have hb2_hi : (b2 : ℝ) ≤ Q.2 * (k : ℝ) :=
        (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      have hwy'R : (weight y' : ℝ) = (a2 : ℝ) + (b2 : ℝ) := by
        have : weight y' = a2 + b2 := by omega
        exact_mod_cast this
      have hdiff : (weight y' : ℝ) / (w : ℝ) - Mid.2 =
          (((a2 : ℝ) - P.2 * (k : ℝ)) + ((b2 : ℝ) - Q.2 * (k : ℝ))) / (2 * (k : ℝ)) := by
        rw [hwy'R, hwR]; dsimp [Mid]; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have habs : |((a2 : ℝ) - P.2 * (k : ℝ)) + ((b2 : ℝ) - Q.2 * (k : ℝ))| ≤ 4 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ 4 * (k : ℝ) := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg k)
        _ = 2 * (2 * (k : ℝ)) := by ring
    let s' := ((weight x' : ℝ) / (w : ℝ) + (weight y' : ℝ) / (w : ℝ)) / 2
    have hs' : s' ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : (weight x' : ℝ) / (w : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2
          (by exact_mod_cast (by simpa using weight_le x' : weight x' ≤ w))
      have h2 : (weight y' : ℝ) / (w : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).2
          (by exact_mod_cast (by simpa using weight_le y' : weight y' ≤ w))
      exact ⟨by positivity, by dsimp [s']; linarith⟩
    have hLip := T.lipschitz_p hs' hsM
    have hs_diff : |s' - sM| ≤ 3 / (2 * (k : ℝ)) := by
      have heq : s' - sM =
          (((weight x' : ℝ) / (w : ℝ) - Mid.1) + ((weight y' : ℝ) / (w : ℝ) - Mid.2)) / 2 := by
        dsimp [s', sM]; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri := abs_add_le ((weight x' : ℝ) / (w : ℝ) - Mid.1) ((weight y' : ℝ) / (w : ℝ) -
        Mid.2)
      have h32 : 3 / (2 * (k : ℝ)) = (1 / (k : ℝ) + 2 / (k : ℝ)) / 2 := by ring
      linarith
    have h1k_lt : 1 / (k : ℝ) < η / 8 := by
      have : (2 : ℝ) / (2 * (k : ℝ)) < η / 8 :=
        lt_of_lt_of_le h2w_lt' (min_le_left _ _)
      have h2eq : (2 : ℝ) / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
        field_simp [(by positivity : (k : ℝ) ≠ 0)]
      linarith
    have h32' : 3 / (2 * (k : ℝ)) = (3 / 2 : ℝ) * (1 / (k : ℝ)) := by ring
    have hp_close : |T.p s' - T.p sM| < 3 * η / 8 := by linarith
    rw [MonoCurve.lt_iff]
    have h1 := (abs_le.1 hmx_near).2
    have h2 := (abs_lt.1 hp_close).1
    dsimp only [η] at h1k_lt hp_close h2
    linarith
  have hlt_false := (hg_spec x' y').2 hMid_lt
  rw [hgm] at hlt_false; exact Bool.false_ne_true hlt_false.symm

/-- Helper: midpoint-closed curve in `(0, 1)^2` (**Claim D.8**, `appendix/s.unate.tex:283-316`):
if `A, B ∈ T ∩ (0, 1)^2`, then `((A.1 + B.1) / 2, (A.2 + B.2) / 2) ∈ T`. -/
theorem midpoint_on_curve {M : Minion Bool Bool} (hun : IsUnateMinion M)
    {T : MonoCurve}
    (hssm : ∀ {w h : ℕ} (hw : 0 < w) (hh : 0 < h),
      ∃ g : (Fin (w + h) → Bool) → Bool, M.mem (by omega) g ∧
        ∀ (x : Fin w → Bool) (y : Fin h → Bool),
          (MonoCurve.gt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = true) ∧
          (MonoCurve.lt ((weight x : ℝ) / (w : ℝ), (weight y : ℝ) / (h : ℝ)) T →
            g (concatVec x y) = false))
    {A B : ℝ × ℝ} (hA : A.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ A.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hB : B.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ B.2 ∈ Set.Ioo (0 : ℝ) 1)
    (hAT : T.mem A) (hBT : T.mem B) :
    T.mem ((A.1 + B.1) / 2, (A.2 + B.2) / 2) := by
  -- WLOG `s_A ≤ s_B`, so `A.1 ≤ B.1` and `A.2 ≤ B.2`.
  have horder : (A.1 ≤ B.1 ∧ A.2 ≤ B.2) ∨ (B.1 ≤ A.1 ∧ B.2 ≤ A.2) := by
    have hsA : (A.1 + A.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hA.1.1, hA.2.1], by linarith [hA.1.2, hA.2.2]⟩
    have hsB : (B.1 + B.2) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hB.1.1, hB.2.1], by linarith [hB.1.2, hB.2.2]⟩
    rcases le_total ((A.1 + A.2) / 2) ((B.1 + B.2) / 2) with hle | hle
    · left
      have hp := T.p_mono hsA hsB hle
      have hq := T.q_mono hsA hsB hle
      rw [MonoCurve.mem_iff] at hAT hBT
      exact ⟨by linarith, by linarith⟩
    · right
      have hp := T.p_mono hsB hsA hle
      have hq := T.q_mono hsB hsA hle
      rw [MonoCurve.mem_iff] at hAT hBT
      exact ⟨by linarith, by linarith⟩
  -- Core one-direction helper assuming `A.1 ≤ B.1 ∧ A.2 ≤ B.2`: prove BOTH `¬ M > T` and `¬ M < T`!
  rcases horder with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_antisymm (midpoint_on_curve_le hun hssm hA hB hAT hBT h1 h2)
      (midpoint_on_curve_ge hun hssm hA hB hAT hBT h1 h2)
  · have h := le_antisymm (midpoint_on_curve_le hun hssm hB hA hBT hAT h1 h2)
      (midpoint_on_curve_ge hun hssm hB hA hBT hAT h1 h2)
    simpa [MonoCurve.mem_iff, add_comm] using h

/-! ### Theorem 5.4: Tractability for Unate PCSPs via 2D Sharp Thresholds -/

/-- A continuous midpoint-affine function on `[a, b]` is affine
(`f ((1 - t) * a + t * b) = (1 - t) * f a + t * f b`). -/
theorem eq_affine_of_midpoint_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hmid : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, f ((x + y) / 2) = (f x + f y) / 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f ((1 - t) * a + t * b) = (1 - t) * f a + t * f b := by
  -- First prove for every dyadic `t = m / 2^k` (`m ≤ 2^k`) by induction on `k`.
  have hdyad : ∀ (k m : ℕ), m ≤ 2 ^ k →
      f ((1 - (m : ℝ) / (2 : ℝ) ^ k) * a + ((m : ℝ) / (2 : ℝ) ^ k) * b) =
        (1 - (m : ℝ) / (2 : ℝ) ^ k) * f a + ((m : ℝ) / (2 : ℝ) ^ k) * f b := by
    intro k
    induction k with
    | zero =>
      intro m hm
      interval_cases m <;> simp
    | succ k ih =>
      intro m hm
      by_cases hev : Even m
      · obtain ⟨r, rfl⟩ := hev
        have hr : r ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
        have hdiv : ((r + r : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (r : ℝ) / (2 : ℝ) ^ k := by
          rw [pow_succ']; push_cast; field_simp; ring
        rw [hdiv]; exact ih r hr
      · have hodd : m % 2 = 1 := Nat.mod_two_ne_zero.1 fun h => hev (Nat.even_iff.2 h)
        let r := m / 2
        have hm_eq : m = 2 * r + 1 := by omega
        have hr1 : r ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
        have hr2 : r + 1 ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
        let t1 : ℝ := (r : ℝ) / (2 : ℝ) ^ k
        let t2 : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
        let tm : ℝ := (m : ℝ) / (2 : ℝ) ^ (k + 1)
        have htm : tm = (t1 + t2) / 2 := by
          dsimp [tm, t1, t2]; rw [hm_eq, pow_succ']; push_cast; field_simp; ring
        have hx1 : (1 - t1) * a + t1 * b ∈ Set.Icc a b := by
          have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hr1)⟩
          exact ⟨by nlinarith [ht1.1], by nlinarith [ht1.2]⟩
        have hx2 : (1 - t2) * a + t2 * b ∈ Set.Icc a b := by
          have ht2 : t2 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hr2)⟩
          exact ⟨by nlinarith [ht2.1], by nlinarith [ht2.2]⟩
        have harg : (1 - tm) * a + tm * b =
          (((1 - t1) * a + t1 * b) + ((1 - t2) * a + t2 * b)) / 2 := by
          rw [htm]; ring
        change f ((1 - tm) * a + tm * b) = (1 - tm) * f a + tm * f b
        rw [harg, hmid _ hx1 _ hx2, ih r hr1, ih (r + 1) hr2, htm]; ring
  -- Extend to all `t ∈ [0, 1]` by continuity and density of dyadic rationals.
  intro t ht
  by_contra hne
  let ε := |f ((1 - t) * a + t * b) - ((1 - t) * f a + t * f b)|
  have hε : 0 < ε := abs_pos.2 (sub_ne_zero.2 hne)
  let g : ℝ → ℝ := fun u => f ((1 - u) * a + u * b) - ((1 - u) * f a + u * f b)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hlin : Continuous (fun u : ℝ => (1 - u) * a + u * b) := by fun_prop
    have hmap : Set.MapsTo (fun u : ℝ => (1 - u) * a + u * b) (Set.Icc 0 1) (Set.Icc a b) :=
      fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    exact (hcont.comp hlin.continuousOn hmap).sub (by fun_prop)
  have hev := Metric.continuousWithinAt_iff.1 (hg_cont t ht) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := hev
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := min (2 ^ k) (Nat.floor (t * (2 : ℝ) ^ k))
  let td : ℝ := (m : ℝ) / (2 : ℝ) ^ k
  have htd_I : td ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast min_le_left _ _)⟩
  have htd_dist : dist td t < δ := by
    rw [Real.dist_eq]
    by_cases ht1 : t = 1
    · subst ht1
      have hm : m = 2 ^ k := by
        dsimp [m]; rw [one_mul]; rw [show ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) by norm_cast,
          Nat.floor_natCast, min_self]
      have : td = 1 := by
        dsimp [td]; rw [hm, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
      rw [this, sub_self, abs_zero]; exact hδ
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have ht2k_nn : 0 ≤ t * (2 : ℝ) ^ k := mul_nonneg ht.1 h2k_pos.le
      have hfl : Nat.floor (t * (2 : ℝ) ^ k) < 2 ^ k :=
        (Nat.floor_lt ht2k_nn).2 (by
          rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith [h2k_pos])
      have hm : m = Nat.floor (t * (2 : ℝ) ^ k) := min_eq_right hfl.le
      have h1 : (m : ℝ) ≤ t * (2 : ℝ) ^ k := by rw [hm]; exact Nat.floor_le ht2k_nn
      have h2 : t * (2 : ℝ) ^ k < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
      have hle : |td - t| ≤ (1 / 2 : ℝ) ^ k := by
        rw [abs_of_nonpos (sub_nonpos.2 ((div_le_iff₀ h2k_pos).2 h1))]
        rw [one_div, inv_pow, ← one_div]
        have heq : t - (m : ℝ) / (2 : ℝ) ^ k = (t * (2 : ℝ) ^ k - (m : ℝ)) / (2 : ℝ) ^ k := by
          field_simp [h2k_pos.ne']
        rw [neg_sub, heq]; exact div_le_div_of_nonneg_right (by linarith) h2k_pos.le
      exact lt_of_le_of_lt hle hk
  have hg_td : g td = 0 := by
    dsimp [g, td]; rw [hdyad k m (min_le_left _ _), sub_self]
  have hgt_close := hclose htd_I htd_dist
  rw [hg_td, Real.dist_eq, zero_sub, abs_neg] at hgt_close
  dsimp only [g, ε] at hgt_close; linarith


end Papers.arxiv_2604_22742
