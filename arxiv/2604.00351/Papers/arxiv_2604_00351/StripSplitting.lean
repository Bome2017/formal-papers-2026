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

/-!
# Splitting by a Strip, Angular Interval Bounds, and Opposite-Side Exclusion

Formalizes the strip-splitting criterion, angular interval characterizations under rotation, and
the obstruction to approximate collinearity across opposite sides of the horizontal strip.

## Main declarations

- `Papers.arxiv_2604_00351.propSplittingIfAsterisk`: a three-element set splittable by a strip
  yields a splittable six-point configuration when adjoined with `1`, `-1`, and `∞`.
- `Papers.arxiv_2604_00351.exists_rot_pos_real`: every nonzero complex number can be rotated to
  the positive real axis.
- `Papers.arxiv_2604_00351.lemArcsin_i`, `Papers.arxiv_2604_00351.lemArcsin_ii`: exact angular
  interval characterizations of `|z.im| ≤ 1` and `halfStrip` under rotation.
- `Papers.arxiv_2604_00351.lemIfLargeImaginaryOppositeSignsThenNotApprox`: points on opposite
  sides of `|z.im| ≤ 1` with at least one strictly outside cannot be approximately collinear.

## Source correspondence

Formalizes Section 3 Proposition 3.2, Lemma 3.4, and Lemma 3.8 of
`Kukumber_4.tex` (`arXiv:2604.00351`):
- Proposition `\label{propSplittingIfAsterisk}` (lines 204–213): `propSplittingIfAsterisk`.
- Lemma `\label{lemArcsin}` (lines 224–233): `exists_rot_pos_real`, `lemArcsin_i`, `lemArcsin_ii`.
- Lemma `\label{lemIfLargeImaginaryOppositeSignsThenNotApprox}` (lines 348–355):
  `lemIfLargeImaginaryOppositeSignsThenNotApprox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate

/-! ### Elementary Set and Geometry Helpers -/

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

private theorem encard_embedWithPmOneInfty {E : Set ℂ} (hcard : E.encard = 3)
    (h1 : (1 : ℂ) ∉ E) (hm1 : (-1 : ℂ) ∉ E) :
    (embedWithPmOneInfty E).encard = 6 := by
  rw [embedWithPmOneInfty_def]
  have hDisj : Disjoint (((↑) : ℂ → OnePoint ℂ) '' E)
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞} := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe,
      OnePoint.coe_ne_infty, or_false] at hx
    rcases hx with rfl | rfl <;> [exact h1 hz; exact hm1 hz]
  have hcard1 : (((↑) : ℂ → OnePoint ℂ) '' E).encard = 3 := by
    rw [OnePoint.coe_injective.encard_image, hcard]
  have hcard2 : ({((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ), ∞} :
      Set (OnePoint ℂ)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp; norm_num),
      Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; norm_num
  rw [Set.encard_union_eq hDisj, hcard1, hcard2]; norm_num

private theorem exists_closedBall_upperHalfPlane {p₁ p₂ : ℂ} (hp₁ : 1 < p₁.im) (hp₂ : 1 < p₂.im) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ p₁ ∈ Metric.closedBall c r ∧ p₂ ∈ Metric.closedBall c r ∧
      ∀ t ∈ Metric.closedBall c r, 1 < t.im := by
  let m : ℝ := 1 + (min p₁.im p₂.im - 1) / 2
  have hmin : 1 < min p₁.im p₂.im := lt_min hp₁ hp₂
  have hm1 : 1 < m := by dsimp [m]; linarith
  have hmp1 : m < p₁.im := by have := min_le_left p₁.im p₂.im; dsimp [m]; linarith
  have hmp2 : m < p₂.im := by have := min_le_right p₁.im p₂.im; dsimp [m]; linarith
  let x₀ : ℝ := (p₁.re + p₂.re) / 2
  let A₁ := (p₁.re - x₀) ^ 2 + p₁.im ^ 2 - m ^ 2; let B₁ := 2 * (p₁.im - m)
  let A₂ := (p₂.re - x₀) ^ 2 + p₂.im ^ 2 - m ^ 2; let B₂ := 2 * (p₂.im - m)
  have hB₁ : 0 < B₁ := by dsimp [B₁]; linarith
  have hB₂ : 0 < B₂ := by dsimp [B₂]; linarith
  let y₀ : ℝ := max (m + 1) (max (A₁ / B₁) (A₂ / B₂))
  have hy₀_m : m + 1 ≤ y₀ := le_max_left _ _
  let c : ℂ := ⟨x₀, y₀⟩; let r : ℝ := y₀ - m
  have hr : 0 < r := by dsimp [r]; linarith
  refine ⟨c, r, hr, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, c]
    have hmul : A₁ ≤ B₁ * y₀ := by
      rw [mul_comm]; exact (div_le_iff₀ hB₁).mp ((le_max_left _ _).trans (le_max_right _ _))
    have hdiff : r ^ 2 - ((p₁.re - x₀) * (p₁.re - x₀) + (p₁.im - y₀) * (p₁.im - y₀)) =
        B₁ * y₀ - A₁ := by dsimp [r, A₁, B₁]; ring
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, c]
    have hmul : A₂ ≤ B₂ * y₀ := by
      rw [mul_comm]; exact (div_le_iff₀ hB₂).mp ((le_max_right _ _).trans (le_max_right _ _))
    have hdiff : r ^ 2 - ((p₂.re - x₀) * (p₂.re - x₀) + (p₂.im - y₀) * (p₂.im - y₀)) =
        B₂ * y₀ - A₂ := by dsimp [r, A₂, B₂]; ring
    linarith
  · intro t ht; rw [Metric.mem_closedBall, dist_eq_norm] at ht
    have him : |t.im - c.im| ≤ ‖t - c‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (t - c)
    linarith [(abs_le.mp (him.trans ht)).1]

private def divCircleGL (a : Circle) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![(1 : ℂ), (a : ℂ)]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [a.coe_ne_zero])

private theorem divCircleGL_smul_infty (a : Circle) : divCircleGL a • (∞ : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]; simp [divCircleGL, Matrix.diagonal]

private theorem divCircleGL_smul_coe (a : Circle) (z : ℂ) :
    divCircleGL a • (z : OnePoint ℂ) = ((z / (a : ℂ) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; simp [divCircleGL, Matrix.diagonal, a.coe_ne_zero]

/-! ### Proposition 3.2: Strip Splittability Implies Splittability -/

/-- If a three-element subset `E ⊆ ℂ` is splittable by a strip, then its embedding
`embedWithPmOneInfty E` into `OnePoint ℂ` is splittable. -/
theorem propSplittingIfAsterisk {E : Set ℂ} (hE : IsSplittableByStrip E) :
    IsSplittable (embedWithPmOneInfty E) := by
  rw [isSplittableByStrip_def] at hE
  obtain ⟨hcard, a₀, hAll₀, ⟨z₁₀, hz₁₀E, hz₁₀⟩, ⟨z₂₀, hz₂₀E, hz₂₀⟩⟩ := hE
  have hnorm : ∀ z ∈ E, 1 < ‖z‖ := fun z hz ↦ calc
    (1 : ℝ) < |(z / (a₀ : ℂ)).im| := hAll₀ z hz
    _ ≤ ‖z / (a₀ : ℂ)‖ := Complex.abs_im_le_norm _
    _ = ‖z‖ := by rw [norm_div, Circle.norm_coe, div_one]
  have h1not : (1 : ℂ) ∉ E := fun h ↦ by have := hnorm 1 h; norm_num at this
  have hm1not : (-1 : ℂ) ∉ E := fun h ↦ by have := hnorm (-1) h; norm_num at this
  have hEmbCard := encard_embedWithPmOneInfty hcard h1not hm1not
  have hne₀ : z₁₀ ≠ z₂₀ := fun h ↦ by subst h; linarith
  obtain ⟨z₃₀, hz₃₀E, hz₃₀1, hz₃₀2, hEq₀⟩ := exists_third_of_encard_eq_three hcard hz₁₀E hz₂₀E hne₀
  have hCases : ∃ (a : Circle) (u₁ u₂ u₃ : ℂ),
      E = {u₁, u₂, u₃} ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      1 < (u₁ / (a : ℂ)).im ∧ 1 < (u₂ / (a : ℂ)).im ∧ (u₃ / (a : ℂ)).im < -1 := by
    have hne3 : (z₃₀ / (a₀ : ℂ)).im ≠ 0 := fun heq ↦ by
      have h := hAll₀ z₃₀ hz₃₀E; rw [heq, abs_zero] at h; linarith
    rcases lt_or_gt_of_ne hne3 with hneg | hpos
    · have hlt : (z₃₀ / (a₀ : ℂ)).im < -1 := by
        have h := hAll₀ z₃₀ hz₃₀E; rwa [abs_of_neg hneg, lt_neg] at h
      refine ⟨-a₀, z₂₀, z₃₀, z₁₀,
        (by ext x; simp only [hEq₀, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto),
        hz₃₀2.symm, hne₀.symm, hz₃₀1, ?_, ?_, ?_⟩ <;>
        · rw [Circle.coe_neg, div_neg, Complex.neg_im]; linarith
    · have hgt : 1 < (z₃₀ / (a₀ : ℂ)).im := by
        have h := hAll₀ z₃₀ hz₃₀E; rwa [abs_of_pos hpos] at h
      exact ⟨a₀, z₁₀, z₃₀, z₂₀,
        (by ext x; simp only [hEq₀, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto),
        hz₃₀1.symm, hne₀, hz₃₀2, hz₁₀, hgt, hz₂₀⟩
  obtain ⟨a, u₁, u₂, u₃, hEqE, hu12, hu13, hu23, him1, him2, him3⟩ := hCases
  let p₁ := u₁ / (a : ℂ); let p₂ := u₂ / (a : ℂ); let p₃ := u₃ / (a : ℂ)
  let q₁ := (1 : ℂ) / (a : ℂ); let q₂ := (-1 : ℂ) / (a : ℂ)
  obtain ⟨c, r, hr, hp1_mem, hp2_mem, hc_gt⟩ := exists_closedBall_upperHalfPlane him1 him2
  have hDisj : Disjoint (Metric.closedBall c r) (Metric.closedBall (0 : ℂ) 1) := by
    rw [Set.disjoint_left]; intro t ht1 ht2
    have hnormt : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht2
    linarith [hc_gt t ht1, (abs_le.mp ((Complex.abs_im_le_norm t).trans hnormt)).2]
  have hConvSub : convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall (0 : ℂ) 1) ⊆
      {t : ℂ | -1 ≤ t.im} := by
    refine convexHull_min (fun t ht ↦ ?_) (fun x hx y hy s t hs ht hst ↦ ?_)
    · rcases ht with ht | ht
      · exact le_trans (by norm_num) (hc_gt t ht).le
      · have hnormt : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
        exact (abs_le.mp ((Complex.abs_im_le_norm t).trans hnormt)).1
    · simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul,
        Complex.im_ofReal_mul] at hx hy ⊢
      nlinarith
  have hp3_not : p₃ ∉ convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall (0 : ℂ) 1) :=
    fun hmem ↦ by have := hConvSub hmem; simp only [Set.mem_ofPred_eq] at this; linarith [him3]
  have hInj : Function.Injective ![p₁, p₂, q₁, q₂, p₃] := by
    have hdiv : Function.Injective (fun z : ℂ ↦ z / (a : ℂ)) := fun x y h ↦ by
      simpa [a.coe_ne_zero] using congrArg (· * (a : ℂ)) h
    have hu_ne : ∀ u ∈ E, u ≠ 1 ∧ u ≠ -1 := fun u hu ↦
      ⟨fun h ↦ h1not (h ▸ hu), fun h ↦ hm1not (h ▸ hu)⟩
    have h1 := hu_ne u₁ (by rw [hEqE]; simp)
    have h2 := hu_ne u₂ (by rw [hEqE]; simp)
    have h3 := hu_ne u₃ (by rw [hEqE]; simp)
    have hvInj : Function.Injective ![u₁, u₂, (1 : ℂ), -1, u₃] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij
      all_goals first
        | rfl | exact absurd hij hu12 | exact absurd hij.symm hu12
        | exact absurd hij hu13 | exact absurd hij.symm hu13
        | exact absurd hij hu23 | exact absurd hij.symm hu23
        | exact absurd hij h1.1 | exact absurd hij.symm h1.1
        | exact absurd hij h1.2 | exact absurd hij.symm h1.2
        | exact absurd hij h2.1 | exact absurd hij.symm h2.1
        | exact absurd hij h2.2 | exact absurd hij.symm h2.2
        | exact absurd hij h3.1 | exact absurd hij.symm h3.1
        | exact absurd hij h3.2 | exact absurd hij.symm h3.2
        | norm_num at hij
    intro i j hij; exact hvInj (hdiv (by fin_cases i <;> fin_cases j <;> exact hij))
  have hq1_mem : q₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [q₁, Metric.mem_closedBall, dist_zero_right]
  have hq2_mem : q₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [q₂, Metric.mem_closedBall, dist_zero_right]
  have hSplitImg := lemFinishingSplitting hInj hDisj hp1_mem hp2_mem hq1_mem hq2_mem hp3_not
  have hEmbEq : embedWithPmOneInfty E =
      {(u₁ : OnePoint ℂ), (u₂ : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((-1 : ℂ) : OnePoint ℂ), (u₃ : OnePoint ℂ), ∞} := by
    ext x; induction x using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [mem_embedWithPmOneInfty_coe, hEqE, Set.mem_insert_iff, Set.mem_singleton_iff,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]; tauto
  have hImgEq : (fun x ↦ divCircleGL a • x) '' embedWithPmOneInfty E =
      {(p₁ : OnePoint ℂ), (p₂ : OnePoint ℂ), (q₁ : OnePoint ℂ),
        (q₂ : OnePoint ℂ), (p₃ : OnePoint ℂ), ∞} := by
    rw [hEmbEq]
    simp only [Set.image_insert_eq, Set.image_singleton, divCircleGL_smul_coe,
      divCircleGL_smul_infty, p₁, p₂, p₃, q₁, q₂]
  exact (lemProjectiveInvarianceSplittable (embedWithPmOneInfty E) hEmbCard
    (divCircleGL a)).mpr (hImgEq ▸ hSplitImg)

/-! ### Lemma 3.4: Rotation and Angular Interval Characterizations -/

private theorem div_circleExp_eq (z : ℂ) (t : ℝ) :
    z / (Circle.exp t : ℂ) = z * Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [div_eq_mul_inv, Circle.coe_exp, ← Complex.exp_neg]

/-- Every nonzero complex number can be rotated to lie on the positive real ray. -/
theorem exists_rot_pos_real {z : ℂ} (hz : z ≠ 0) :
    ∃ t₀ : ℝ, (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0 ∧
      0 < (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).re := by
  have hmul : z * Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) = (‖z‖ : ℂ) := calc
    z * Complex.exp (-((Complex.arg z : ℂ) * Complex.I))
        = ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
            Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  exact ⟨Complex.arg z, by rw [hmul, Complex.ofReal_im],
    by rw [hmul, Complex.ofReal_re]; exact norm_pos_iff.mpr hz⟩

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

private theorem abs_sin_le_iff_mem_Icc_arcsin {φ r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hφ : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.sin φ| ≤ r ↔ φ ∈ Set.Icc (-Real.arcsin r) (Real.arcsin r) := by
  have hrIcc : r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
  have hnrIcc : -r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [abs_le, Set.mem_Icc, ← Real.le_arcsin_iff_sin_le hφ hrIcc,
    ← Real.arcsin_le_iff_le_sin hnrIcc hφ, Real.arcsin_neg]

/-- Angular interval characterization of the horizontal strip `|(z * exp (-it)).im| ≤ 1`. -/
theorem lemArcsin_i {z : ℂ} (hz : 1 < ‖z‖) {t₀ : ℝ}
    (ht₀_im : (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0)
    (ht₀_re : 0 < (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).re) (t : ℝ) :
    |(z * Complex.exp (-((t : ℂ) * Complex.I))).im| ≤ 1 ↔
      ∃ n : ℤ, t ∈ Set.Icc (t₀ + Real.pi * n - Real.arcsin (1 / ‖z‖))
        (t₀ + Real.pi * n + Real.arcsin (1 / ‖z‖)) := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hr0 : 0 ≤ 1 / ‖z‖ := by positivity
  have hr1 : 1 / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr hz.le
  rw [(mul_exp_neg_re_im ht₀_im ht₀_re t).2, abs_neg, abs_mul, abs_of_pos hzpos,
    ← le_div_iff₀' hzpos]
  set α := Real.arcsin (1 / ‖z‖)
  have hαpi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  constructor
  · intro hsin
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.pi_pos (t - t₀) (-(Real.pi / 2))
    let n : ℤ := -k; let φ : ℝ := t - t₀ - Real.pi * n
    have hφ_eq : t - t₀ + k • Real.pi = φ := by
      dsimp [φ, n]; rw [zsmul_eq_mul]; push_cast; ring
    have hφ_mem : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [← hφ_eq]; exact ⟨hk.1.le, by linarith [hk.2]⟩
    have hper : t - t₀ = φ + n * Real.pi := by dsimp [φ]; ring
    have hsinφ : |Real.sin φ| ≤ 1 / ‖z‖ := by
      rwa [hper, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul] at hsin
    have hφ_Icc := (abs_sin_le_iff_mem_Icc_arcsin hr0 hr1 hφ_mem).mp hsinφ
    exact ⟨n, by linarith [hφ_Icc.1], by linarith [hφ_Icc.2]⟩
  · rintro ⟨n, hlo, hhi⟩
    let φ : ℝ := t - t₀ - Real.pi * n
    have hφ_Icc : φ ∈ Set.Icc (-α) α := ⟨by linarith, by linarith⟩
    have hφ_mem : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ_Icc.1, hαpi], by linarith [hφ_Icc.2, hαpi]⟩
    have hsinφ := (abs_sin_le_iff_mem_Icc_arcsin hr0 hr1 hφ_mem).mpr hφ_Icc
    have hper : t - t₀ = φ + n * Real.pi := by dsimp [φ]; ring
    rwa [hper, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- Angular interval characterization of the half-strip `z * exp (-it) ∈ halfStrip`. -/
theorem lemArcsin_ii {z : ℂ} (hz : 1 < ‖z‖) {t₀ : ℝ}
    (ht₀_im : (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).im = 0)
    (ht₀_re : 0 < (z * Complex.exp (-((t₀ : ℂ) * Complex.I))).re) (t : ℝ) :
    z * Complex.exp (-((t : ℂ) * Complex.I)) ∈ halfStrip ↔
      ∃ n : ℤ, t ∈ Set.Icc (t₀ + 2 * Real.pi * n - Real.arcsin (1 / ‖z‖))
        (t₀ + 2 * Real.pi * n + Real.arcsin (1 / ‖z‖)) := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hr0 : 0 ≤ 1 / ‖z‖ := by positivity
  have hr1 : 1 / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr hz.le
  obtain ⟨hre, him⟩ := mul_exp_neg_re_im ht₀_im ht₀_re t
  rw [mem_halfStrip, hre, him, abs_neg, abs_mul, abs_of_pos hzpos,
    mul_nonneg_iff_right_nonneg_of_pos hzpos, ← le_div_iff₀' hzpos]
  set α := Real.arcsin (1 / ‖z‖)
  have hαpi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  constructor
  · rintro ⟨hcos, hsin⟩
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (t - t₀) (-Real.pi)
    let n : ℤ := -k; let φ : ℝ := t - t₀ - 2 * Real.pi * n
    have hφ_eq : t - t₀ + k • (2 * Real.pi) = φ := by
      dsimp [φ, n]; rw [zsmul_eq_mul]; push_cast; ring
    have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [← hφ_eq]; exact ⟨hk.1, by linarith [hk.2]⟩
    have hper : t - t₀ = φ + n * (2 * Real.pi) := by dsimp [φ]; ring
    have hcosφ : 0 ≤ Real.cos φ := by rwa [hper, Real.cos_add_int_mul_two_pi] at hcos
    have hsinφ : |Real.sin φ| ≤ 1 / ‖z‖ := by rwa [hper, Real.sin_add_int_mul_two_pi] at hsin
    have hφ_lo : -(Real.pi / 2) ≤ φ := by
      by_contra hlt; push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo (x := φ + Real.pi) ⟨by linarith [hφ_Ioc.1], by linarith⟩
      rw [Real.cos_add_pi] at hpos; linarith
    have hφ_hi : φ ≤ Real.pi / 2 := by
      by_contra hlt; push Not at hlt
      rcases lt_or_eq_of_le hφ_Ioc.2 with hltpi | hpi
      · have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hlt
          (hltpi.trans (lt_add_of_pos_right Real.pi (half_pos Real.pi_pos)))
        linarith
      · rw [hpi, Real.cos_pi] at hcosφ; linarith
    have hφ_Icc := (abs_sin_le_iff_mem_Icc_arcsin hr0 hr1 ⟨hφ_lo, hφ_hi⟩).mp hsinφ
    exact ⟨n, by linarith [hφ_Icc.1], by linarith [hφ_Icc.2]⟩
  · rintro ⟨n, hlo, hhi⟩
    let φ : ℝ := t - t₀ - 2 * Real.pi * n
    have hφ_Icc : φ ∈ Set.Icc (-α) α := ⟨by linarith, by linarith⟩
    have hφ_mem : φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hφ_Icc.1, hαpi], by linarith [hφ_Icc.2, hαpi]⟩
    have hsinφ := (abs_sin_le_iff_mem_Icc_arcsin hr0 hr1 hφ_mem).mpr hφ_Icc
    have hcosφ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc hφ_mem
    have hper : t - t₀ = φ + n * (2 * Real.pi) := by dsimp [φ]; ring
    rw [hper, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨hcosφ, hsinφ⟩

/-! ### Lemma 3.8: Opposite Sides of the Strip Cannot Be Approximately Collinear -/

/-- Two complex numbers `z₁, z₂` with `z₁.im ≥ 1`, `z₂.im ≤ -1`, and `max |z₁.im| |z₂.im| > 1`
cannot be approximately collinear. -/
theorem lemIfLargeImaginaryOppositeSignsThenNotApprox {z₁ z₂ : ℂ} (h₁ : 1 ≤ z₁.im)
    (h₂ : z₂.im ≤ -1) (hMax : 1 < max |z₁.im| |z₂.im|) : ¬ ApproxCollinear z₁ z₂ := by
  intro hApprox; rw [approxCollinear_def] at hApprox
  obtain ⟨b, hb1, hb2⟩ := hApprox; rw [mem_halfStrip] at hb1 hb2
  let w₁ := z₁ / (b : ℂ); let w₂ := z₂ / (b : ℂ)
  have hz₁_eq : z₁ = w₁ * (b : ℂ) := (div_mul_cancel₀ z₁ b.coe_ne_zero).symm
  have hz₂_eq : z₂ = w₂ * (b : ℂ) := (div_mul_cancel₀ z₂ b.coe_ne_zero).symm
  have hb_sq : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
    have hnorm := Circle.normSq_coe b; rwa [Complex.normSq_apply, ← sq, ← sq] at hnorm
  have hb_im_nonpos : (b : ℂ).im ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hre_lt : |(b : ℂ).re| < 1 :=
      abs_lt.mpr ⟨by nlinarith [sq_pos_of_pos hpos], by nlinarith [sq_pos_of_pos hpos]⟩
    have him2 : z₂.im = w₂.re * (b : ℂ).im + w₂.im * (b : ℂ).re := by rw [hz₂_eq, Complex.mul_im]
    have hterm1 : 0 ≤ w₂.re * (b : ℂ).im := mul_nonneg hb2.1 hpos.le
    have hterm2 : -1 < w₂.im * (b : ℂ).re := (abs_lt.mp (by
      rw [abs_mul]; calc |w₂.im| * |(b : ℂ).re| ≤ 1 * |(b : ℂ).re| :=
            mul_le_mul_of_nonneg_right hb2.2 (abs_nonneg _)
        _ < 1 := by linarith)).1
    linarith
  have hb_im_nonneg : 0 ≤ (b : ℂ).im := by
    by_contra hneg; push Not at hneg
    have hre_lt : |(b : ℂ).re| < 1 :=
      abs_lt.mpr ⟨by nlinarith [sq_pos_of_neg hneg], by nlinarith [sq_pos_of_neg hneg]⟩
    have him1 : z₁.im = w₁.re * (b : ℂ).im + w₁.im * (b : ℂ).re := by rw [hz₁_eq, Complex.mul_im]
    have hterm1 : w₁.re * (b : ℂ).im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb1.1 hneg.le
    have hterm2 : w₁.im * (b : ℂ).re < 1 := (abs_lt.mp (by
      rw [abs_mul]; calc |w₁.im| * |(b : ℂ).re| ≤ 1 * |(b : ℂ).re| :=
            mul_le_mul_of_nonneg_right hb1.2 (abs_nonneg _)
        _ < 1 := by linarith)).2
    linarith
  have hb_im0 : (b : ℂ).im = 0 := le_antisymm hb_im_nonpos hb_im_nonneg
  have hb_re_abs : |(b : ℂ).re| = 1 := by
    have hsq : |(b : ℂ).re| ^ 2 = 1 := by rw [sq_abs]; nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [exact h; linarith [abs_nonneg (b : ℂ).re]]
  have him1_le : |z₁.im| ≤ 1 := by
    have heq : z₁.im = w₁.im * (b : ℂ).re := by rw [hz₁_eq, Complex.mul_im, hb_im0]; ring
    rw [heq, abs_mul, hb_re_abs, mul_one]; exact hb1.2
  have him2_le : |z₂.im| ≤ 1 := by
    have heq : z₂.im = w₂.im * (b : ℂ).re := by rw [hz₂_eq, Complex.mul_im, hb_im0]; ring
    rw [heq, abs_mul, hb_re_abs, mul_one]; exact hb2.2
  linarith [max_le him1_le him2_le]

end

end Papers.arxiv_2604_00351

end
