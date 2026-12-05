module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00351.Defs
import Papers.arxiv_2604_00351.StripCovering
import Papers.arxiv_2604_00351.StripSplitting

/-!
# Structural Cases for Distinguished Sets Not Splittable by a Strip

Formalizes Propositions 3.6 and 3.7: any distinguished three-element set that is not splittable
by a strip has approximate collinearity from every point and satisfies either the all-in-half-strip
configuration or the boundary-and-below strip configuration.

## Main declarations

- `Papers.arxiv_2604_00351.propIfSharpNotAsteriskThenStrips`: in a distinguished set not
  splittable by a strip, every point is approximately collinear with another point of the set.
- `Papers.arxiv_2604_00351.propIfSharpNotAsteriskThenCases`: classification of distinguished sets
  not splittable by a strip into a single-half-strip configuration or a boundary-and-below
  configuration.

## Source correspondence

Formalizes Section 3 Propositions 3.6 and 3.7 of
`Kukumber_4.tex` (`arXiv:2604.00351`):
- Proposition `\label{propIfSharpNotAsteriskThenStrips}` (lines 293–298):
  `propIfSharpNotAsteriskThenStrips`.
- Proposition `\label{propIfSharpNotAsteriskThenCases}` (lines 302–344):
  `propIfSharpNotAsteriskThenCases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric Set

private theorem exists_third_of_encard_eq_three {α : Type*} {E : Set α} (hcard : E.encard = 3)
    {x y : α} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ∃ z ∈ E, z ≠ x ∧ z ≠ y ∧ E = {x, y, z} := by
  classical
  have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hcard]; rfl)
  let S : Finset α := hfin.toFinset
  have hScard : S.card = 3 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hfin.encard_eq_coe_toFinset_card, hcard]; rfl)
  have hxS : x ∈ S := hfin.mem_toFinset.mpr hx
  have hyS : y ∈ S := hfin.mem_toFinset.mpr hy
  have hcard1 : ((S.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩),
      Finset.card_erase_of_mem hxS, hScard]
  obtain ⟨z, hzRem⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase x).erase y).card)
  have hzEx := (Finset.mem_erase.mp hzRem).2
  have hzy := (Finset.mem_erase.mp hzRem).1
  have hzx := (Finset.mem_erase.mp hzEx).1
  have hzS := (Finset.mem_erase.mp hzEx).2
  have hSub : ({x, y, z} : Finset α) ⊆ S := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> first | exact hxS | exact hyS | exact hzS
  have hTcard : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
      Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
  have hEq := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨z, hfin.mem_toFinset.mp hzS, hzx, hzy, ?_⟩
  have hSetEq : (({x, y, z} : Finset α) : Set α) = (S : Set α) :=
    congrArg (fun T : Finset α ↦ (T : Set α)) hEq
  simpa [S, hfin.coe_toFinset] using hSetEq.symm

private theorem exists_mem_of_encard_eq_three {α : Type*} {E : Set α} (hcard : E.encard = 3) :
    ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ E = {x, y, z} := by
  classical
  have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hcard]; rfl)
  let S : Finset α := hfin.toFinset
  have hScard : S.card = 3 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hfin.encard_eq_coe_toFinset_card, hcard]; rfl)
  obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨z, hzE, hzx, hzy, hEq⟩ := exists_third_of_encard_eq_three hcard
    (hfin.mem_toFinset.mp hxS) (hfin.mem_toFinset.mp hyS) hxy
  exact ⟨x, hfin.mem_toFinset.mp hxS, y, hfin.mem_toFinset.mp hyS, z, hzE,
    hxy, hzx.symm, hzy.symm, hEq⟩

private theorem div_circleExp_eq (z : ℂ) (t : ℝ) :
    z / (Circle.exp t : ℂ) = z * Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [div_eq_mul_inv, Circle.coe_exp, ← Complex.exp_neg]

private theorem mul_exp_neg_re_im {z : ℂ} {t₀ : ℝ}
    (ht₀_im : (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0)
    (ht₀_re : 0 < (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).re) (t : ℝ) :
    (z * Complex.exp (-((t : ℂ) * Complex.I))).re = ‖z‖ * Real.cos (t - t₀) ∧
      (z * Complex.exp (-((t : ℂ) * Complex.I))).im = -(‖z‖ * Real.sin (t - t₀)) := by
  set w := z * Complex.exp (-((t₀ : ℂ) * Complex.I))
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl ht₀_im
  have hnorm : ‖w‖ = ‖z‖ := by
    dsimp [w]
    rw [norm_mul, show -((t₀ : ℂ) * Complex.I) = (((-t₀ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hwre : w.re = ‖z‖ := calc
    w.re = |w.re| := (abs_of_pos ht₀_re).symm
    _ = ‖(w.re : ℂ)‖ := (Complex.norm_real w.re).symm
    _ = ‖w‖ := by rw [← hw_eq]
    _ = ‖z‖ := hnorm
  have hfact : z * Complex.exp (-((t : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * Complex.exp (((-(t - t₀) : ℝ) : ℂ) * Complex.I) := calc
    z * Complex.exp (-((t : ℂ) * Complex.I))
        = w * Complex.exp (((-(t - t₀) : ℝ) : ℂ) * Complex.I) := by
          dsimp [w]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = (‖z‖ : ℂ) * Complex.exp (((-(t - t₀) : ℝ) : ℂ) * Complex.I) := by rw [hw_eq, hwre]
  simp only [hfact, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    mul_neg, and_self]

/-! ### Proposition 3.6: Approximate Collinearity in Non-Strip-Splittable Sets -/

private theorem splittableByStrip_of_opposite_halfStrip {E : Set ℂ} (hE : IsDistinguished E)
    {z w : ℂ} (hzE : z ∈ E) (hwE : w ∈ E) {a : Circle}
    (hz : z / (a : ℂ) ∈ halfStrip) (hwre : (w / (a : ℂ)).re ≤ 0)
    (hwim : |(w / (a : ℂ)).im| ≤ 1) : IsSplittableByStrip E := by
  have hEOm : Disjoint E omegaSet := ((isDistinguished_def E).mp hE).2.1
  rw [mem_halfStrip] at hz
  let u := z / (a : ℂ); let v := w / (a : ℂ)
  have hu_norm : 1 < ‖u‖ := by
    have h3 := sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hzE)
    simpa [u, norm_div, Circle.norm_coe] using (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le h3
  have hu_pos : 0 < u.re := by
    by_contra hle; push Not at hle
    have h0 : u.re = 0 := le_antisymm hle hz.1
    have hnorm : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    rw [h0, zero_pow two_ne_zero, zero_add] at hnorm
    have hsq1 : 1 < ‖u‖ ^ 2 := by nlinarith
    have him1 : u.im ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hz.2).1, (abs_le.mp hz.2).2]
    linarith
  have hden : 0 < u.re - v.re := by linarith
  let s : ℝ := u.re / (u.re - v.re)
  have hs0 : 0 ≤ s := div_nonneg hu_pos.le hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
  let p : ℂ := (1 - s) • z + s • w
  have hpConv : p ∈ convexHull ℝ ({z, w} : Set ℂ) :=
    convex_convexHull ℝ {z, w} (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr hs1) hs0 (by ring)
  have hp_div : p / (a : ℂ) = (1 - s) • u + s • v := by
    simp only [p, u, v, Complex.real_smul]; ring
  have hre0 : (p / (a : ℂ)).re = 0 := by
    simp only [hp_div, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    dsimp [s]; field_simp [hden.ne']; ring
  have him1 : |(p / (a : ℂ)).im| ≤ 1 := by
    simp only [hp_div, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    calc |(1 - s) * u.im + s * v.im| ≤ |(1 - s) * u.im| + |s * v.im| := abs_add_le _ _
      _ = (1 - s) * |u.im| + s * |v.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      _ ≤ (1 - s) * 1 + s * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left hwim hs0)
      _ = 1 := by ring
  have hpBall : p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormp : ‖p‖ = ‖p / (a : ℂ)‖ := by rw [norm_div, Circle.norm_coe, div_one]
    have hbd := abs_le.mp him1
    have hnormsq : ‖p / (a : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre0, mul_zero, zero_add]
      nlinarith [hbd.1, hbd.2]
    rw [hnormp]; nlinarith [norm_nonneg (p / (a : ℂ))]
  exact lemIfNotAsteriskThenNoOppositeStrips hE ⟨w, hwE, z, hzE, p, hpConv, hpBall⟩

private theorem strip_split_of_const_sign {E : Set ℂ} (hEcard : E.encard = 3)
    {z w v : ℂ} (hEq : E = {z, w, v}) (hzE : z ∈ E) (hwE : w ∈ E)
    {t₀ α : ℝ} (hz1 : 1 < ‖z‖) (hα0 : 0 < α) (hα_lt : α < Real.pi / 2)
    (ht₀_im : (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0)
    (ht₀_re : 0 < (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).re)
    (hα_eq : α = Real.arcsin (1 / ‖z‖))
    (hv_gt : ∀ t ∈ Set.Icc (t₀ - α) (t₀ + α), 1 < |(v / (Circle.exp t : ℂ)).im|)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hw_sign : ∀ t ∈ Set.Icc (t₀ - α) (t₀ + α), 1 < s * (w / (Circle.exp t : ℂ)).im) :
    IsSplittableByStrip E := by
  let tStar := t₀ + s * α
  have ht_mem : tStar ∈ Set.Icc (t₀ - α) (t₀ + α) := by
    rcases hs with rfl | rfl <;>
      [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩]
  have hcontW : Continuous (fun t : ℝ ↦ s * (w / (Circle.exp t : ℂ)).im) := by
    simp_rw [div_circleExp_eq]; fun_prop
  have hcontV : Continuous (fun t : ℝ ↦ |(v / (Circle.exp t : ℂ)).im|) := by
    simp_rw [div_circleExp_eq]; fun_prop
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp
    ((hcontW.continuousAt.eventually (lt_mem_nhds (hw_sign tStar ht_mem))).and
      (hcontV.continuousAt.eventually (lt_mem_nhds (hv_gt tStar ht_mem))))
  let ε := min (δ / 2) ((Real.pi / 2 - α) / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hα_lt))
  let t := tStar + s * ε
  have ht_dist : |t - tStar| = ε := by
    rw [show t - tStar = s * ε by dsimp [t]; ring, abs_mul]
    rcases hs with rfl | rfl <;> simp [abs_of_pos hε0]
  obtain ⟨hw_t, hv_t⟩ := hBall (by
    rw [Metric.mem_ball, Real.dist_eq, ht_dist]
    linarith [min_le_left (δ / 2) ((Real.pi / 2 - α) / 2)])
  have hz_inv_pos : 0 ≤ 1 / ‖z‖ := by positivity
  have hsinα : Real.sin α = 1 / ‖z‖ := hα_eq ▸ Real.sin_arcsin
    (by linarith) ((div_le_one (zero_lt_one.trans hz1)).mpr hz1.le)
  have hsin_gt : 1 / ‖z‖ < Real.sin (α + ε) := hsinα ▸ Real.strictMonoOn_sin
    ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith [min_le_right (δ / 2) ((Real.pi / 2 - α) / 2)]⟩ (by linarith)
  have hz_sin : 1 < ‖z‖ * Real.sin (α + ε) := (div_lt_iff₀' (zero_lt_one.trans hz1)).mp hsin_gt
  have hzt_im : s * (z / (Circle.exp t : ℂ)).im < -1 := by
    rw [div_circleExp_eq, (mul_exp_neg_re_im ht₀_im ht₀_re t).2]
    rcases hs with rfl | rfl
    · rw [show t - t₀ = α + ε by dsimp [t, tStar]; ring]; linarith
    · rw [show t - t₀ = -(α + ε) by dsimp [t, tStar]; ring, Real.sin_neg]; linarith
  refine (isSplittableByStrip_def E).mpr ⟨hEcard, Circle.exp t, fun u hu ↦ ?_, ?_, ?_⟩
  · have humem : u = z ∨ u = w ∨ u = v := by
      simpa [hEq, Set.mem_insert_iff, Set.mem_singleton_iff] using hu
    rcases humem with rfl | rfl | rfl
    · rcases hs with rfl | rfl <;>
        [rw [abs_of_neg (by linarith), lt_neg]; rw [abs_of_pos (by linarith)]] <;> linarith
    · rcases hs with rfl | rfl <;>
        [rw [abs_of_pos (by linarith)]; rw [abs_of_neg (by linarith), lt_neg]] <;> linarith
    · exact hv_t
  · rcases hs with rfl | rfl
    · exact ⟨w, hwE, by linarith⟩
    · exact ⟨z, hzE, by linarith⟩
  · rcases hs with rfl | rfl
    · exact ⟨z, hzE, by linarith⟩
    · exact ⟨w, hwE, by linarith⟩

/-- In any distinguished three-element set that is not splittable by a strip, every point is
approximately collinear with at least one other point of the set. -/
theorem propIfSharpNotAsteriskThenStrips {E : Set ℂ} (hE : IsDistinguished E)
    (hNot : ¬ IsSplittableByStrip E) :
    ∀ z ∈ E, ∃ w ∈ E, w ≠ z ∧ ApproxCollinear z w := by
  obtain ⟨hEcard, hEOm, _⟩ := (isDistinguished_def E).mp hE
  intro z hzE; by_contra hno; push Not at hno
  have h3 := sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hzE)
  have hz1 : 1 < ‖z‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le h3
  obtain ⟨t₀, ht₀_im, ht₀_re⟩ := exists_rot_pos_real (norm_pos_iff.mp (zero_lt_one.trans hz1))
  let α : ℝ := Real.arcsin (1 / ‖z‖)
  have hα0 : 0 < α := Real.arcsin_pos.mpr (div_pos one_pos (zero_lt_one.trans hz1))
  have hα_lt : α < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one (zero_lt_one.trans hz1)).mpr hz1)
  let J : Set ℝ := Set.Icc (t₀ - α) (t₀ + α)
  have hz_half : ∀ t ∈ J, z / (Circle.exp t : ℂ) ∈ halfStrip := fun t ht ↦ by
    rw [div_circleExp_eq, lemArcsin_ii hz1 ht₀_im ht₀_re]
    exact ⟨0, by simpa only [Int.cast_zero, mul_zero, add_zero] using ht⟩
  have hOther_gt : ∀ w ∈ E, w ≠ z → ∀ t ∈ J, 1 < |(w / (Circle.exp t : ℂ)).im| := by
    intro w hwE hwz t ht; by_contra hle; push Not at hle
    rcases le_total 0 (w / (Circle.exp t : ℂ)).re with hre_pos | hre_neg
    · exact hno w hwE hwz ((approxCollinear_def z w).mpr ⟨Circle.exp t, hz_half t ht,
        mem_halfStrip.mpr ⟨hre_pos, hle⟩⟩)
    · exact hNot (splittableByStrip_of_opposite_halfStrip hE hzE hwE (hz_half t ht) hre_neg hle)
  have hFin : ∃ w ∈ E, ∃ v ∈ E, w ≠ z ∧ v ≠ z ∧ E = {z, w, v} := by
    classical
    have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hEcard]; rfl)
    let S := hfin.toFinset
    have hScard : S.card = 3 :=
      Nat.cast_injective (R := ℕ∞) (by rw [← hfin.encard_eq_coe_toFinset_card, hEcard]; rfl)
    have hErase : (S.erase z).card = 2 := by
      rw [Finset.card_erase_of_mem (hfin.mem_toFinset.mpr hzE), hScard]
    obtain ⟨w, hwE', _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase z).card)
    have hwz : w ≠ z := (Finset.mem_erase.mp hwE').1
    have hwE : w ∈ E := hfin.mem_toFinset.mp (Finset.mem_erase.mp hwE').2
    obtain ⟨v, hvE, hvz, _, hEq⟩ := exists_third_of_encard_eq_three hEcard hzE hwE hwz.symm
    exact ⟨w, hwE, v, hvE, hwz, hvz, hEq⟩
  obtain ⟨w, hwE, v, hvE, hwz, hvz, hEq⟩ := hFin
  have hconst_sign : (∀ t ∈ J, 1 < (w / (Circle.exp t : ℂ)).im) ∨
      (∀ t ∈ J, (w / (Circle.exp t : ℂ)).im < -1) := by
    have hcont : Continuous (fun t : ℝ ↦ (w / (Circle.exp t : ℂ)).im) := by
      simp_rw [div_circleExp_eq]; fun_prop
    by_contra hboth; push Not at hboth
    obtain ⟨⟨t₁, ht₁J, ht₁le⟩, ⟨t₂, ht₂J, ht₂ge⟩⟩ := hboth
    have ht₁_neg : (w / (Circle.exp t₁ : ℂ)).im < -1 := by
      have him := hOther_gt w hwE hwz t₁ ht₁J
      have hne : (w / (Circle.exp t₁ : ℂ)).im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at him; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rwa [abs_of_neg hneg, lt_neg] at him
      · linarith [abs_of_pos hpos]
    have ht₂_pos : 1 < (w / (Circle.exp t₂ : ℂ)).im := by
      have him := hOther_gt w hwE hwz t₂ ht₂J
      have hne : (w / (Circle.exp t₂ : ℂ)).im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at him; linarith
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · linarith [abs_of_neg hneg, lt_neg.mp (abs_of_neg hneg ▸ him)]
      · rwa [abs_of_pos hpos] at him
    have hIVT : (0 : ℝ) ∈ (fun t : ℝ ↦ (w / (Circle.exp t : ℂ)).im) '' Set.uIcc t₁ t₂ :=
      intermediate_value_uIcc hcont.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
    obtain ⟨t, ht_uIcc, ht_im⟩ := hIVT
    have him := hOther_gt w hwE hwz t ((Set.uIcc_subset_Icc ht₁J ht₂J) ht_uIcc)
    dsimp only at ht_im; rw [ht_im, abs_zero] at him; linarith
  rcases hconst_sign with hw_pos | hw_neg
  · exact hNot (strip_split_of_const_sign hEcard hEq hzE hwE hz1 hα0 hα_lt ht₀_im ht₀_re rfl
      (hOther_gt v hvE hvz) 1 (Or.inl rfl) (fun t ht ↦ by simpa using hw_pos t ht))
  · exact hNot (strip_split_of_const_sign hEcard hEq hzE hwE hz1 hα0 hα_lt ht₀_im ht₀_re rfl
      (hOther_gt v hvE hvz) (-1) (Or.inr rfl) (fun t ht ↦ by linarith [hw_neg t ht]))

/-! ### Proposition 3.7: Classification of Non-Strip-Splittable Distinguished Sets -/

private theorem arcsin_inv_norm_lt_pi_div_four {p : ℂ} (hp : √3 ≤ ‖p‖) :
    Real.arcsin (1 / ‖p‖) < Real.pi / 4 := by
  have hp1 : 1 < ‖p‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le hp
  have h1 : 1 / ‖p‖ ≤ 1 / √3 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hp
  have h2 : (1 / √3) ^ 2 < (√2 / 2) ^ 2 := by
    rw [div_pow, one_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : 1 / ‖p‖ < √2 / 2 := by
    have hpos : 0 < √2 / 2 := by positivity
    have hle : 1 / √3 < √2 / 2 := by nlinarith [Real.sqrt_nonneg 3]
    linarith
  have hnonneg : 0 ≤ 1 / ‖p‖ := by positivity
  rw [← Real.sin_pi_div_four] at hlt
  exact (Real.arcsin_lt_iff_lt_sin
    ⟨by linarith, (div_le_one (zero_lt_one.trans hp1)).mpr hp1.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr hlt

private theorem aux_interval_of_approxCollinear {p q : ℂ} (hpq : ApproxCollinear p q)
    (hp : √3 ≤ ‖p‖) (hq : √3 ≤ ‖q‖) {t₀ : ℝ}
    (ht₀_im : (p * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0)
    (ht₀_re : 0 < (p * Complex.exp (-((t₀ : ℂ) * Complex.I))).re) :
    let α := Real.arcsin (1 / ‖p‖)
    let J := Set.Icc (t₀ - α) (t₀ + α)
    ∃ c d : ℝ, c ≤ d ∧ Set.Icc c d ⊆ J ∧
      (∀ t ∈ Set.Icc c d, q / (Circle.exp t : ℂ) ∈ halfStrip) ∧
      (t₀ - α < c → (q / (Circle.exp c : ℂ)).im = 1) ∧
      (∀ s ∈ J, d < s → (q / (Circle.exp s : ℂ)).im < -1) := by
  intro α J
  have hp1 : 1 < ‖p‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le hp
  have hq1 : 1 < ‖q‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le hq
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq1)
  obtain ⟨s₀, hs₀_im, hs₀_re⟩ := exists_rot_pos_real hq0
  let β : ℝ := Real.arcsin (1 / ‖q‖)
  have hα_lt_pi4 : α < Real.pi / 4 := arcsin_inv_norm_lt_pi_div_four hp
  have hβ_lt_pi4 : β < Real.pi / 4 := arcsin_inv_norm_lt_pi_div_four hq
  rw [approxCollinear_def] at hpq
  obtain ⟨a, hpa, hqa⟩ := hpq
  obtain ⟨t', rfl⟩ := Circle.exp_surjective a
  rw [div_circleExp_eq, lemArcsin_ii hp1 ht₀_im ht₀_re] at hpa
  obtain ⟨m, hm⟩ := hpa
  let t₁ : ℝ := t' - 2 * Real.pi * m
  have ht₁_J : t₁ ∈ J := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have ht₁_exp : Circle.exp t₁ = Circle.exp t' := by
    dsimp [t₁]; rw [sub_eq_add_neg, Circle.exp_add, show -(2 * Real.pi * (m : ℝ)) =
      ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, Circle.exp_int_mul_two_pi, mul_one]
  have hqt₁ : q / (Circle.exp t₁ : ℂ) ∈ halfStrip := by rwa [ht₁_exp]
  have hqt₁_band : |(q / (Circle.exp t₁ : ℂ)).im| ≤ 1 := (mem_halfStrip.mp hqt₁).2
  rw [div_circleExp_eq, lemArcsin_i hq1 hs₀_im hs₀_re] at hqt₁_band
  obtain ⟨n₀, hn₀⟩ := hqt₁_band
  let c : ℝ := max (t₀ - α) (s₀ + Real.pi * n₀ - β)
  let d : ℝ := min (t₀ + α) (s₀ + Real.pi * n₀ + β)
  have ht₁_mem : t₁ ∈ Set.Icc c d := ⟨max_le ht₁_J.1 hn₀.1, le_min ht₁_J.2 hn₀.2⟩
  have hc_le_d : c ≤ d := ht₁_mem.1.trans ht₁_mem.2
  have hIcc_sub : Set.Icc c d ⊆ J := fun t ht ↦
    ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hIff : ∀ t ∈ J, |(q / (Circle.exp t : ℂ)).im| ≤ 1 ↔ t ∈ Set.Icc c d := fun t htJ ↦ by
    constructor
    · intro hband; rw [div_circleExp_eq, lemArcsin_i hq1 hs₀_im hs₀_re] at hband
      obtain ⟨n, hn⟩ := hband
      have hn_eq : n = n₀ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (n : ℝ) ≤ (n₀ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have hpi : Real.pi ≤ Real.pi * (n₀ - n) := by nlinarith [Real.pi_pos]
          linarith [hn₀.1, hn.2, ht₁_J.2, htJ.1, hα_lt_pi4, hβ_lt_pi4]
        · have hle : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          have hpi : Real.pi ≤ Real.pi * (n - n₀) := by nlinarith [Real.pi_pos]
          linarith [hn.1, hn₀.2, ht₁_J.1, htJ.2, hα_lt_pi4, hβ_lt_pi4]
      subst hn_eq; exact ⟨max_le htJ.1 hn.1, le_min htJ.2 hn.2⟩
    · intro htcd; rw [div_circleExp_eq, lemArcsin_i hq1 hs₀_im hs₀_re]
      exact ⟨n₀, (le_max_right _ _).trans htcd.1, htcd.2.trans (min_le_right _ _)⟩
  have hre_ne0 : ∀ t ∈ Set.Icc c d, (q / (Circle.exp t : ℂ)).re ≠ 0 := fun t ht h0 ↦ by
    have hband := abs_le.mp ((hIff t (hIcc_sub ht)).mpr ht)
    have hnorm : ‖q / (Circle.exp t : ℂ)‖ ^ 2 =
        (q / (Circle.exp t : ℂ)).re ^ 2 + (q / (Circle.exp t : ℂ)).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have h3 : 3 ≤ ‖q / (Circle.exp t : ℂ)‖ ^ 2 := by
      rw [norm_div, Circle.norm_coe, div_one]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hq 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith [hband.1, hband.2]
  have hre_pos : ∀ t ∈ Set.Icc c d, 0 < (q / (Circle.exp t : ℂ)).re := fun t ht ↦ by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | h0
    · have hcont : Continuous (fun u : ℝ ↦ (q / (Circle.exp u : ℂ)).re) := by
        simp_rw [div_circleExp_eq]; fun_prop
      have hqt₁_pos : 0 < (q / (Circle.exp t₁ : ℂ)).re :=
        lt_of_le_of_ne (mem_halfStrip.mp hqt₁).1 (Ne.symm (hre_ne0 t₁ ht₁_mem))
      have hIVT : (0 : ℝ) ∈ (fun u : ℝ ↦ (q / (Circle.exp u : ℂ)).re) '' Set.uIcc t t₁ :=
        intermediate_value_uIcc hcont.continuousOn
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      obtain ⟨u, hu_uIcc, hu_re⟩ := hIVT
      exact hre_ne0 u ((Set.uIcc_subset_Icc ht ht₁_mem) hu_uIcc) hu_re
    · exact hre_ne0 t ht h0
  have hHalf : ∀ t ∈ Set.Icc c d, q / (Circle.exp t : ℂ) ∈ halfStrip := fun t ht ↦
    mem_halfStrip.mpr ⟨(hre_pos t ht).le, (hIff t (hIcc_sub ht)).mpr ht⟩
  have hn₀_even : Even n₀ := by
    have hre_t₁ := hre_pos t₁ ht₁_mem
    rw [div_circleExp_eq, (mul_exp_neg_re_im hs₀_im hs₀_re t₁).1] at hre_t₁
    have hcos_pos : 0 < Real.cos (t₁ - s₀) := by nlinarith [norm_nonneg q]
    rcases Int.even_or_odd n₀ with he | ⟨k, rfl⟩
    · exact he
    · exfalso
      let ψ : ℝ := t₁ - (s₀ + Real.pi * ((2 * k + 1 : ℤ) : ℝ))
      have hψ : ψ ∈ Set.Icc (-β) β := ⟨by linarith [hn₀.1], by linarith [hn₀.2]⟩
      have hψ_pi : t₁ - s₀ = (ψ + Real.pi) + k * (2 * Real.pi) := by dsimp [ψ]; push_cast; ring
      rw [hψ_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_pi] at hcos_pos
      have hcosψ := Real.cos_pos_of_mem_Ioo (x := ψ)
        ⟨by linarith [hψ.1, hβ_lt_pi4, Real.pi_pos], by linarith [hψ.2, hβ_lt_pi4, Real.pi_pos]⟩
      linarith
  obtain ⟨k₀, rfl⟩ := hn₀_even
  have hq_nonneg : 0 ≤ 1 / ‖q‖ := by positivity
  have hsinβ : Real.sin β = 1 / ‖q‖ :=
    Real.sin_arcsin (by linarith) ((div_le_one (zero_lt_one.trans hq1)).mpr hq1.le)
  have hc_im : t₀ - α < c → (q / (Circle.exp c : ℂ)).im = 1 := fun hlt ↦ by
    have hc_eq : c = s₀ + Real.pi * ((k₀ + k₀ : ℤ) : ℝ) - β := by
      dsimp [c] at hlt ⊢
      rcases le_total (t₀ - α) (s₀ + Real.pi * ((k₀ + k₀ : ℤ) : ℝ) - β) with h1 | h2
      · exact max_eq_right h1
      · rw [max_eq_left h2] at hlt; exact absurd hlt (lt_irrefl _)
    rw [div_circleExp_eq, (mul_exp_neg_re_im hs₀_im hs₀_re c).2]
    have harg : c - s₀ = (-β) + k₀ * (2 * Real.pi) := by rw [hc_eq]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, hsinβ]; field_simp [hq0]
  have hd_im : d < t₀ + α → (q / (Circle.exp d : ℂ)).im = -1 := fun hlt ↦ by
    have hd_eq : d = s₀ + Real.pi * ((k₀ + k₀ : ℤ) : ℝ) + β := by
      dsimp [d] at hlt ⊢
      rcases le_total (s₀ + Real.pi * ((k₀ + k₀ : ℤ) : ℝ) + β) (t₀ + α) with h1 | h2
      · exact min_eq_right h1
      · rw [min_eq_left h2] at hlt; exact absurd hlt (lt_irrefl _)
    rw [div_circleExp_eq, (mul_exp_neg_re_im hs₀_im hs₀_re d).2]
    have harg : d - s₀ = β + k₀ * (2 * Real.pi) := by rw [hd_eq]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi, hsinβ]; field_simp [hq0]
  have hright : ∀ s ∈ J, d < s → (q / (Circle.exp s : ℂ)).im < -1 := fun s hsJ hds ↦ by
    have hs_gt : 1 < |(q / (Circle.exp s : ℂ)).im| := by
      by_contra hle; push Not at hle; exact hds.not_ge ((hIff s hsJ).mp hle).2
    have hdd := hd_im (lt_of_lt_of_le hds hsJ.2)
    by_contra hle; push Not at hle
    have hpos : 1 < (q / (Circle.exp s : ℂ)).im := by
      have hne : (q / (Circle.exp s : ℂ)).im ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hs_gt; linarith
      rcases lt_or_gt_of_ne hne with h1 | h2
      · linarith [abs_of_neg h1, lt_neg.mp (abs_of_neg h1 ▸ hs_gt)]
      · rwa [abs_of_pos h2] at hs_gt
    have hcont : Continuous (fun u : ℝ ↦ (q / (Circle.exp u : ℂ)).im) := by
      simp_rw [div_circleExp_eq]; fun_prop
    have hIVT : (0 : ℝ) ∈ (fun u : ℝ ↦ (q / (Circle.exp u : ℂ)).im) '' Set.Icc d s :=
      intermediate_value_Icc hds.le hcont.continuousOn ⟨by linarith, by linarith⟩
    obtain ⟨u, hu_ds, hu_im⟩ := hIVT
    have huJ : u ∈ J := ⟨(hIcc_sub ⟨hc_le_d, le_rfl⟩).1.trans hu_ds.1, hu_ds.2.trans hsJ.2⟩
    have hu_cd : u ∈ Set.Icc c d :=
      (hIff u huJ).mp (by dsimp only at hu_im; rw [hu_im, abs_zero]; norm_num)
    have hud : u = d := le_antisymm hu_cd.2 hu_ds.1
    dsimp only at hu_im; rw [hud, hdd] at hu_im; norm_num at hu_im
  exact ⟨c, d, hc_le_d, hIcc_sub, hHalf, hc_im, hright⟩

/-- Any distinguished three-element set `E` that is not splittable by a strip either maps wholly
into `halfStrip` under some rotation, or has an enumeration `{z₁, z₂, z₃}` and a rotation `a`
putting `z₁ / a` on the upper boundary of `halfStrip`, `z₂ / a` in `halfStrip`, `z₃ / a` strictly
below the strip, with `z₂` and `z₃` approximately collinear. -/
theorem propIfSharpNotAsteriskThenCases {E : Set ℂ} (hE : IsDistinguished E)
    (hNot : ¬ IsSplittableByStrip E) :
    (∃ a : Circle, ∀ z ∈ E, z / (a : ℂ) ∈ halfStrip) ∨
      (∃ a : Circle, ∃ z₁ z₂ z₃ : ℂ, E = {z₁, z₂, z₃} ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
        0 ≤ (z₁ / (a : ℂ)).re ∧ (z₁ / (a : ℂ)).im = 1 ∧ z₂ / (a : ℂ) ∈ halfStrip ∧
        (z₃ / (a : ℂ)).im < -1 ∧ ApproxCollinear z₂ z₃) := by
  obtain ⟨hEcard, hEOm, _⟩ := (isDistinguished_def E).mp hE
  obtain ⟨u, huE, -⟩ := exists_mem_of_encard_eq_three hEcard
  have hStrips := propIfSharpNotAsteriskThenStrips hE hNot
  obtain ⟨v, hvE, hvu, hApproxUV⟩ := hStrips u huE
  obtain ⟨w, hwE, hwu, hwv, hEq⟩ := exists_third_of_encard_eq_three hEcard huE hvE hvu.symm
  obtain ⟨q, hqE, hqw, hApproxWQ⟩ := hStrips w hwE
  have hq_mem : q = u ∨ q = v := by
    have : q ∈ ({u, v, w} : Set ℂ) := hEq ▸ hqE
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl |
      exact (hqw rfl).elim
  have hChain : ∃ z₁ z₂ z₃ : ℂ, E = {z₁, z₂, z₃} ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      ApproxCollinear z₁ z₂ ∧ ApproxCollinear z₂ z₃ := by
    rcases hq_mem with hqu | hqv
    · refine ⟨v, u, w, ?_, hvu, hwv.symm, hwu.symm, hApproxUV.symm, (hqu ▸ hApproxWQ).symm⟩
      ext x; simp only [hEq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact ⟨u, v, w, hEq, hvu.symm, hwu.symm, hwv.symm, hApproxUV, (hqv ▸ hApproxWQ).symm⟩
  obtain ⟨z₁, z₂, z₃, hEz, hz12, hz13, hz23, hA12, hA23⟩ := hChain
  have hz1_3 : √3 ≤ ‖z₁‖ :=
    sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm (by rw [hEz]; simp))
  have hz2_3 : √3 ≤ ‖z₂‖ :=
    sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm (by rw [hEz]; simp))
  have hz3_3 : √3 ≤ ‖z₃‖ :=
    sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm (by rw [hEz]; simp))
  have hz2_1 : 1 < ‖z₂‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le hz2_3
  obtain ⟨t₀, ht₀_im, ht₀_re⟩ := exists_rot_pos_real (norm_pos_iff.mp (zero_lt_one.trans hz2_1))
  let α : ℝ := Real.arcsin (1 / ‖z₂‖)
  let J : Set ℝ := Set.Icc (t₀ - α) (t₀ + α)
  have hz₂_half : ∀ t ∈ J, z₂ / (Circle.exp t : ℂ) ∈ halfStrip := fun t ht ↦ by
    rw [div_circleExp_eq, lemArcsin_ii hz2_1 ht₀_im ht₀_re]
    exact ⟨0, by simpa only [Int.cast_zero, mul_zero, add_zero] using ht⟩
  obtain ⟨c₁, d₁, hc1d1, hc1J, hHalf1, hc1_im, hright1⟩ :=
    aux_interval_of_approxCollinear hA12.symm hz2_3 hz1_3 ht₀_im ht₀_re
  obtain ⟨c₃, d₃, hc3d3, hc3J, hHalf3, hc3_im, hright3⟩ :=
    aux_interval_of_approxCollinear hA23 hz2_3 hz3_3 ht₀_im ht₀_re
  by_cases hInter : (Set.Icc c₁ d₁ ∩ Set.Icc c₃ d₃).Nonempty
  · obtain ⟨t, ht1, ht3⟩ := hInter
    refine Or.inl ⟨Circle.exp t, fun z hz ↦ ?_⟩
    have hzm : z = z₁ ∨ z = z₂ ∨ z = z₃ := by
      simpa [hEz, Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    rcases hzm with rfl | rfl | rfl
    · exact hHalf1 t ht1
    · exact hz₂_half t (hc1J ht1)
    · exact hHalf3 t ht3
  · rw [Set.not_nonempty_iff_eq_empty] at hInter
    have hDisj : d₃ < c₁ ∨ d₁ < c₃ := by
      by_contra hno; push Not at hno
      have hmax : max c₁ c₃ ∈ Set.Icc c₁ d₁ ∩ Set.Icc c₃ d₃ :=
        ⟨⟨le_max_left _ _, max_le hc1d1 hno.2⟩, ⟨le_max_right _ _, max_le hno.1 hc3d3⟩⟩
      rw [hInter] at hmax; exact hmax
    rcases hDisj with hd3c1 | hd1c3
    · have hc1_mem : c₁ ∈ Set.Icc c₁ d₁ := ⟨le_rfl, hc1d1⟩
      have hc1_J := hc1J hc1_mem
      have hc1_gt : t₀ - α < c₁ :=
        lt_of_le_of_lt (hc3J ⟨le_rfl, hc3d3⟩).1 (lt_of_le_of_lt hc3d3 hd3c1)
      exact Or.inr ⟨Circle.exp c₁, z₁, z₂, z₃, hEz, hz12, hz13, hz23,
        (mem_halfStrip.mp (hHalf1 c₁ hc1_mem)).1, hc1_im hc1_gt, hz₂_half c₁ hc1_J,
        hright3 c₁ hc1_J hd3c1, hA23⟩
    · have hc3_mem : c₃ ∈ Set.Icc c₃ d₃ := ⟨le_rfl, hc3d3⟩
      have hc3_J := hc3J hc3_mem
      have hc3_gt : t₀ - α < c₃ :=
        lt_of_le_of_lt (hc1J ⟨le_rfl, hc1d1⟩).1 (lt_of_le_of_lt hc1d1 hd1c3)
      refine Or.inr ⟨Circle.exp c₃, z₃, z₂, z₁, ?_, hz23.symm, hz13.symm, hz12.symm,
        (mem_halfStrip.mp (hHalf3 c₃ hc3_mem)).1, hc3_im hc3_gt, hz₂_half c₃ hc3_J,
        hright1 c₃ hc3_J hd1c3, hA12.symm⟩
      ext x; simp only [hEz, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

end

end Papers.arxiv_2604_00351

end
