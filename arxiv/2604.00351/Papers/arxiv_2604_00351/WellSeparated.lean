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
import Papers.arxiv_2604_00351.ConvexHullDiscs
import Papers.arxiv_2604_00351.DeformedDisc
import Papers.arxiv_2604_00351.DiameterDiscs
import Papers.arxiv_2604_00351.StripCases
import Papers.arxiv_2604_00351.StripCovering
import Papers.arxiv_2604_00351.StripSplitting

/-!
# Splittability of Well-Separated Distinguished Sets

Formalizes the diameter-disc and deformed-disc splitting arguments establishing that every
distinguished three-element set `E ⊆ ℂ` that is well-separated from zero yields a splittable
six-point configuration `embedWithPmOneInfty E`.

## Main declarations

- `Papers.arxiv_2604_00351.lemIfSharpAndImpersandPartialThenSplittable_i`: splittability when all
  three points of a well-separated distinguished set rotate into `halfStrip`.
- `Papers.arxiv_2604_00351.lemIfSharpAndImpersandPartialThenSplittable_ii`: splittability in the
  boundary-and-below configuration when `‖z₂‖ ≤ ‖z₁‖`.
- `Papers.arxiv_2604_00351.propIfWellSeparatedThenSplittable`: every distinguished three-element
  set well-separated from zero yields a splittable six-point configuration `embedWithPmOneInfty E`.

## Source correspondence

Formalizes Section 4 Lemma 4.10 (`\label{lemIfSharpAndImpersandPartialThenSplittable}`,
lines 506–521) and Proposition 4.2 (`\label{propIfWellSeparatedThenSplittable}`,
lines 369–371 & 568–574) of `Kukumber_4.tex` (`arXiv:2604.00351`):
- Lemma `\label{lemIfSharpAndImpersandPartialThenSplittable}` part `(i)`:
  `lemIfSharpAndImpersandPartialThenSplittable_i`.
- Lemma `\label{lemIfSharpAndImpersandPartialThenSplittable}` part `(ii)`:
  `lemIfSharpAndImpersandPartialThenSplittable_ii`.
- Proposition `\label{propIfWellSeparatedThenSplittable}`:
  `propIfWellSeparatedThenSplittable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set

private theorem exists_triple_of_encard_eq_three {α : Type*} {E : Set α} (hcard : E.encard = 3) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ E = {x, y, z} := by
  classical
  have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hcard]; rfl)
  have hScard : hfin.toFinset.card = 3 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hfin.encard_eq_coe_toFinset_card, hcard]; rfl)
  obtain ⟨x, y, z, hxy, hxz, hyz, hEq⟩ := Finset.card_eq_three.mp hScard
  refine ⟨x, y, z, hxy, hxz, hyz, ?_⟩
  have hSetEq : ((hfin.toFinset : Finset α) : Set α) = (({x, y, z} : Finset α) : Set α) :=
    congrArg (fun S : Finset α ↦ (S : Set α)) hEq
  simpa [hfin.coe_toFinset] using hSetEq

private theorem exists_sorted_triple {u₁ u₂ u₃ : ℂ} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃)
    (h23 : u₂ ≠ u₃) :
    ∃ z₁ z₂ z₃ : ℂ, ({z₁, z₂, z₃} : Set ℂ) = {u₁, u₂, u₃} ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧ (z₂.re = z₃.re → z₃.im ≠ z₁.im) := by
  have break_tie : ∀ {p₁ p₂ p₃ : ℂ}, ({p₁, p₂, p₃} : Set ℂ) = {u₁, u₂, u₃} →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₁.re ≤ p₂.re → p₂.re ≤ p₃.re →
      ∃ z₁ z₂ z₃ : ℂ, ({z₁, z₂, z₃} : Set ℂ) = {u₁, u₂, u₃} ∧
        z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
        z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧ (z₂.re = z₃.re → z₃.im ≠ z₁.im) := by
    intro p₁ p₂ p₃ hEq hp12 hp13 hp23 hre12 hre23
    by_cases him : p₂.re = p₃.re ∧ p₃.im = p₁.im
    · refine ⟨p₁, p₃, p₂, ?_, hp13, hp12, hp23.symm, by linarith [him.1], him.1.symm.le, ?_⟩
      · rw [← hEq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · intro _ him21; exact hp23 (Complex.ext him.1 (him21.trans him.2.symm))
    · refine ⟨p₁, p₂, p₃, hEq, hp12, hp13, hp23, hre12, hre23, ?_⟩
      intro hre heq; exact him ⟨hre, heq⟩
  rcases le_total u₁.re u₂.re with h12r | h21r
  · rcases le_total u₂.re u₃.re with h23r | h32r
    · exact break_tie rfl h12 h13 h23 h12r h23r
    · rcases le_total u₁.re u₃.re with h13r | h31r
      · exact break_tie (by ext x; simp; tauto) h13 h12 h23.symm h13r h32r
      · exact break_tie (by ext x; simp; tauto) h13.symm h23.symm h12 h31r h12r
  · rcases le_total u₁.re u₃.re with h13r | h31r
    · exact break_tie (by ext x; simp; tauto) h12.symm h23 h13 h21r h13r
    · rcases le_total u₂.re u₃.re with h23r | h32r
      · exact break_tie (by ext x; simp; tauto) h23 h12.symm h13.symm h23r h31r
      · exact break_tie (by ext x; simp; tauto) h23.symm h13.symm h12.symm h32r h21r

private def divCircleGL (a : Circle) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![(1 : ℂ), (a : ℂ)]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [a.coe_ne_zero])

private theorem divCircleGL_smul_infty (a : Circle) : divCircleGL a • (∞ : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]; simp [divCircleGL, Matrix.diagonal]

private theorem divCircleGL_smul_coe (a : Circle) (z : ℂ) :
    divCircleGL a • (z : OnePoint ℂ) = ((z / (a : ℂ) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; simp [divCircleGL, Matrix.diagonal, a.coe_ne_zero]

private theorem dist_div_circle (z w : ℂ) (a : Circle) :
    dist (z / (a : ℂ)) (w / (a : ℂ)) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_div, norm_div, Circle.norm_coe, div_one]

private theorem disjoint_diamDisc_div_circle {z w : ℂ} (a : Circle)
    (h : Disjoint (diamDisc z w) (Metric.closedBall (0 : ℂ) 1)) :
    Disjoint (diamDisc (z / (a : ℂ)) (w / (a : ℂ))) (Metric.closedBall (0 : ℂ) 1) := by
  rw [diamDisc_div_circle, Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ huBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_div, Circle.norm_coe, div_one] at huBall
  exact Set.disjoint_left.mp h hu (by simpa [Metric.mem_closedBall, dist_zero_right] using huBall)

private theorem isSplittable_embed_of_div_circle_ball {E : Set ℂ} (hE : IsDistinguished E)
    (a : Circle) {e₁ e₂ e₃ : ℂ} (hEq : E = {e₁, e₂, e₃})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    {c : ℂ} {r : ℝ}
    (hDisj : Disjoint (Metric.closedBall c r) (Metric.closedBall (0 : ℂ) 1))
    (he₁ : e₁ / (a : ℂ) ∈ Metric.closedBall c r)
    (he₂ : e₂ / (a : ℂ) ∈ Metric.closedBall c r)
    (he₃ : e₃ / (a : ℂ) ∉ convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall (0 : ℂ) 1)) :
    IsSplittable (embedWithPmOneInfty E) := by
  have h1not : (1 : ℂ) ∉ E := one_notMem_of_isDistinguished hE
  have hm1not : (-1 : ℂ) ∉ E := neg_one_notMem_of_isDistinguished hE
  have hEmbCard : (embedWithPmOneInfty E).encard = 6 :=
    encard_embedWithPmOneInfty_of_isDistinguished hE
  have hmem : ∀ e ∈ ({e₁, e₂, e₃} : Set ℂ), e ≠ 1 ∧ e ≠ -1 := fun e he ↦ by
    have heE : e ∈ E := by rwa [hEq]
    exact ⟨fun h ↦ h1not (h ▸ heE), fun h ↦ hm1not (h ▸ heE)⟩
  have hne1 := hmem e₁ (by simp)
  have hne2 := hmem e₂ (by simp)
  have hne3 := hmem e₃ (by simp)
  have hvInj : Function.Injective ![e₁, e₂, (1 : ℂ), -1, e₃] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | rfl | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij hne1.1 | exact absurd hij.symm hne1.1
      | exact absurd hij hne1.2 | exact absurd hij.symm hne1.2
      | exact absurd hij hne2.1 | exact absurd hij.symm hne2.1
      | exact absurd hij hne2.2 | exact absurd hij.symm hne2.2
      | exact absurd hij hne3.1 | exact absurd hij.symm hne3.1
      | exact absurd hij hne3.2 | exact absurd hij.symm hne3.2
      | norm_num at hij
  let w₁ := e₁ / (a : ℂ); let w₂ := e₂ / (a : ℂ); let w₃ := e₃ / (a : ℂ)
  let q₁ := (1 : ℂ) / (a : ℂ); let q₂ := (-1 : ℂ) / (a : ℂ)
  have hInj : Function.Injective ![w₁, w₂, q₁, q₂, w₃] := by
    have hdiv : Function.Injective (fun z : ℂ ↦ z / (a : ℂ)) := fun x y h ↦ by
      simpa [a.coe_ne_zero] using congrArg (· * (a : ℂ)) h
    intro i j hij; exact hvInj (hdiv (by fin_cases i <;> fin_cases j <;> exact hij))
  have hq1_mem : q₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [q₁, Metric.mem_closedBall, dist_zero_right]
  have hq2_mem : q₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [q₂, Metric.mem_closedBall, dist_zero_right]
  have hSplitImg := lemFinishingSplitting hInj hDisj he₁ he₂ hq1_mem hq2_mem he₃
  have hEmbEq : embedWithPmOneInfty E =
      {(e₁ : OnePoint ℂ), (e₂ : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((-1 : ℂ) : OnePoint ℂ), (e₃ : OnePoint ℂ), ∞} := by
    ext x; induction x using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [mem_embedWithPmOneInfty_coe, hEq, Set.mem_insert_iff, Set.mem_singleton_iff,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]; tauto
  have hImgEq : (fun x ↦ divCircleGL a • x) '' embedWithPmOneInfty E =
      {(w₁ : OnePoint ℂ), (w₂ : OnePoint ℂ), (q₁ : OnePoint ℂ),
        (q₂ : OnePoint ℂ), (w₃ : OnePoint ℂ), ∞} := by
    rw [hEmbEq]
    simp only [Set.image_insert_eq, Set.image_singleton, divCircleGL_smul_coe,
      divCircleGL_smul_infty, w₁, w₂, w₃, q₁, q₂]
  exact (lemProjectiveInvarianceSplittable (embedWithPmOneInfty E) hEmbCard
    (divCircleGL a)).mpr (hImgEq ▸ hSplitImg)

private theorem isSplittableByStrip_of_opposite_re {E : Set ℂ} (hE : IsDistinguished E)
    {z₁ z₃ : ℂ} (hz1E : z₁ ∈ E) (hz3E : z₃ ∈ E) (hNotApprox : ¬ ApproxCollinear z₁ z₃)
    {b : Circle} (hz1_im : |(z₁ / (b : ℂ)).im| ≤ 1) (hz3_im : |(z₃ / (b : ℂ)).im| ≤ 1) :
    IsSplittableByStrip E := by
  have hEOm : Disjoint E omegaSet := ((isDistinguished_def E).mp hE).2.1
  let b' : Circle := if 0 ≤ (z₁ / (b : ℂ)).re then b else -b
  have hz1_hs : z₁ / (b' : ℂ) ∈ halfStrip := by
    rw [mem_halfStrip]; dsimp only [b']; split_ifs with hre
    · exact ⟨hre, hz1_im⟩
    · simp only [Circle.coe_neg, div_neg, Complex.neg_re, Complex.neg_im, abs_neg]
      exact ⟨by linarith, hz1_im⟩
  have hz3_im' : |(z₃ / (b' : ℂ)).im| ≤ 1 := by
    dsimp only [b']; split_ifs with hre
    · exact hz3_im
    · simpa [Circle.coe_neg, div_neg] using hz3_im
  let u := z₁ / (b' : ℂ); let v := z₃ / (b' : ℂ)
  have hu_hs := mem_halfStrip.mp hz1_hs
  have hv_re : v.re < 0 := by
    by_contra hle; push Not at hle
    exact hNotApprox ((approxCollinear_def z₁ z₃).mpr
      ⟨b', hz1_hs, mem_halfStrip.mpr ⟨hle, hz3_im'⟩⟩)
  have hu_norm : 1 < ‖u‖ := by
    have h3 := sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hz1E)
    simpa [u, norm_div, Circle.norm_coe] using (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le h3
  have hu_pos : 0 < u.re := by
    by_contra hle; push Not at hle
    have h0 : u.re = 0 := le_antisymm hle hu_hs.1
    have hnorm : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    rw [h0, zero_pow two_ne_zero, zero_add] at hnorm
    have hsq1 : 1 < ‖u‖ ^ 2 := by nlinarith
    have him1 : u.im ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hu_hs.2).1, (abs_le.mp hu_hs.2).2]
    linarith
  have hden : 0 < u.re - v.re := by linarith
  let s : ℝ := u.re / (u.re - v.re)
  have hs0 : 0 ≤ s := div_nonneg hu_pos.le hden.le
  have hs1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
  let p : ℂ := (1 - s) • z₁ + s • z₃
  have hpConv : p ∈ convexHull ℝ ({z₃, z₁} : Set ℂ) :=
    convex_convexHull ℝ {z₃, z₁} (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr hs1) hs0 (by ring)
  have hp_div : p / (b' : ℂ) = (1 - s) • u + s • v := by
    simp only [p, u, v, Complex.real_smul]; ring
  have hre0 : (p / (b' : ℂ)).re = 0 := by
    simp only [hp_div, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    dsimp [s]; field_simp [hden.ne']; ring
  have him1 : |(p / (b' : ℂ)).im| ≤ 1 := by
    simp only [hp_div, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    calc |(1 - s) * u.im + s * v.im| ≤ |(1 - s) * u.im| + |s * v.im| := abs_add_le _ _
      _ = (1 - s) * |u.im| + s * |v.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      _ ≤ (1 - s) * 1 + s * 1 := add_le_add
          (mul_le_mul_of_nonneg_left hu_hs.2 (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left hz3_im' hs0)
      _ = 1 := by ring
  have hpBall : p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormp : ‖p‖ = ‖p / (b' : ℂ)‖ := by rw [norm_div, Circle.norm_coe, div_one]
    have hbd := abs_le.mp him1
    have hnormsq : ‖p / (b' : ℂ)‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre0, mul_zero, zero_add]
      nlinarith [hbd.1, hbd.2]
    rw [hnormp]; nlinarith [norm_nonneg (p / (b' : ℂ))]
  exact lemIfNotAsteriskThenNoOppositeStrips hE ⟨z₁, hz1E, z₃, hz3E, p, hpConv, hpBall⟩

private theorem splittable_of_approx_max_noStrip {E : Set ℂ} (hE : IsDistinguished E)
    (hWell : IsWellSeparatedFromZero E) {w₁ w₂ w₃ : ℂ} (hEq : E = {w₁, w₂, w₃})
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hApprox : ApproxCollinear w₁ w₂) (hMax : max ‖w₁‖ ‖w₂‖ ≤ ‖w₃‖)
    (hNoStrip : ¬ ∃ b : Circle,
      |(w₁ / (b : ℂ)).im| ≤ 1 ∧ |(w₂ / (b : ℂ)).im| ≤ 1 ∧ |(w₃ / (b : ℂ)).im| ≤ 1) :
    IsSplittable (embedWithPmOneInfty E) := by
  obtain ⟨_, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
  have hw1E : w₁ ∈ E := by rw [hEq]; simp
  have hw2E : w₂ ∈ E := by rw [hEq]; simp
  have hw1_norm : 1 < ‖w₁‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le
    (sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hw1E))
  have hw2_norm : 1 < ‖w₂‖ := (Real.lt_sqrt_of_sq_lt (by norm_num)).trans_le
    (sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hw2E))
  have hw3_not_diam : w₃ ∉ diamDisc w₁ w₂ :=
    lemLargestNotInTheSameStrip hMax hApprox (lt_min hw1_norm hw2_norm) hNoStrip
  have hSep : 2 ≤ dist w₁ w₂ := hEPair hw1E hw2E h12
  have hw3_not_conv : w₃ ∉ convexHull ℝ (diamDisc w₁ w₂ ∪ Metric.closedBall 0 1) :=
    lemBiggestDoesNotBelongToConvexHull hSep hMax hw3_not_diam
  have hDisj : Disjoint (diamDisc w₁ w₂) (Metric.closedBall (0 : ℂ) 1) :=
    ((isWellSeparatedFromZero_def E).mp hWell).2 w₁ hw1E w₂ hw2E hApprox
  have hw1_mem : w₁ / ((1 : Circle) : ℂ) ∈ diamDisc w₁ w₂ := by
    simpa using left_mem_diamDisc w₁ w₂
  have hw2_mem : w₂ / ((1 : Circle) : ℂ) ∈ diamDisc w₁ w₂ := by
    simpa using right_mem_diamDisc w₁ w₂
  have hw3_mem :
      w₃ / ((1 : Circle) : ℂ) ∉ convexHull ℝ (diamDisc w₁ w₂ ∪ Metric.closedBall 0 1) := by
    simpa using hw3_not_conv
  rw [diamDisc_def] at hDisj hw1_mem hw2_mem hw3_mem
  exact isSplittable_embed_of_div_circle_ball hE 1 hEq h12 h13 h23
    hDisj hw1_mem hw2_mem hw3_mem

/-- If a distinguished three-element set `E` well-separated from zero can be rotated into
`halfStrip`, then `embedWithPmOneInfty E` is splittable. -/
theorem lemIfSharpAndImpersandPartialThenSplittable_i {E : Set ℂ} (hE : IsDistinguished E)
    (hWell : IsWellSeparatedFromZero E)
    (hCase : ∃ a : Circle, ∀ z ∈ E, z / (a : ℂ) ∈ halfStrip) :
    IsSplittable (embedWithPmOneInfty E) := by
  obtain ⟨a, ha⟩ := hCase
  obtain ⟨hEcard, _, hEPair⟩ := (isDistinguished_def E).mp hE
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hEqU⟩ := exists_triple_of_encard_eq_three hEcard
  have hdivInj : Function.Injective (fun z : ℂ ↦ z / (a : ℂ)) := fun x y h ↦ by
    simpa [a.coe_ne_zero] using congrArg (· * (a : ℂ)) h
  obtain ⟨w₁, w₂, w₃, hEqW, hw12, hw13, hw23, hwre12, hwre23, hwim⟩ :=
    exists_sorted_triple (hdivInj.ne hu12) (hdivInj.ne hu13) (hdivInj.ne hu23)
  let z₁ := w₁ * (a : ℂ); let z₂ := w₂ * (a : ℂ); let z₃ := w₃ * (a : ℂ)
  have hz1_div : z₁ / (a : ℂ) = w₁ := mul_div_cancel_right₀ w₁ a.coe_ne_zero
  have hz2_div : z₂ / (a : ℂ) = w₂ := mul_div_cancel_right₀ w₂ a.coe_ne_zero
  have hz3_div : z₃ / (a : ℂ) = w₃ := mul_div_cancel_right₀ w₃ a.coe_ne_zero
  have hz12 : z₁ ≠ z₂ := fun h ↦ hw12 (by rw [← hz1_div, ← hz2_div, h])
  have hz13 : z₁ ≠ z₃ := fun h ↦ hw13 (by rw [← hz1_div, ← hz3_div, h])
  have hz23 : z₂ ≠ z₃ := fun h ↦ hw23 (by rw [← hz2_div, ← hz3_div, h])
  have hEqZ : E = {z₁, z₂, z₃} := by
    ext x
    have hx_iff : x ∈ ({u₁, u₂, u₃} : Set ℂ) ↔
        x / (a : ℂ) ∈ ({u₁ / (a : ℂ), u₂ / (a : ℂ), u₃ / (a : ℂ)} : Set ℂ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
        fun h ↦ by rcases h with h | h | h <;> simp [hdivInj h]⟩
    rw [hEqU, hx_iff, ← hEqW]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, z₁, z₂, z₃]
    exact ⟨fun h ↦ by
        rcases h with h | h | h <;> [left; right; right] <;> [skip; left; right] <;>
          exact (div_eq_iff a.coe_ne_zero).mp h,
      fun h ↦ by
        rcases h with rfl | rfl | rfl <;> [left; right; right] <;> [skip; left; right] <;>
          exact mul_div_cancel_right₀ _ a.coe_ne_zero⟩
  have hz1E : z₁ ∈ E := by rw [hEqZ]; simp
  have hz2E : z₂ ∈ E := by rw [hEqZ]; simp
  have hz3E : z₃ ∈ E := by rw [hEqZ]; simp
  have hw1_hs : w₁ ∈ halfStrip := hz1_div ▸ ha z₁ hz1E
  have hw2_hs : w₂ ∈ halfStrip := hz2_div ▸ ha z₂ hz2E
  have hw3_hs : w₃ ∈ halfStrip := hz3_div ▸ ha z₃ hz3E
  have hSep12 : 2 ≤ dist w₁ w₂ := by
    rw [← hz1_div, ← hz2_div, dist_div_circle]; exact hEPair hz1E hz2E hz12
  have hSep13 : 2 ≤ dist w₁ w₃ := by
    rw [← hz1_div, ← hz3_div, dist_div_circle]; exact hEPair hz1E hz3E hz13
  have hSep23 : 2 ≤ dist w₂ w₃ := by
    rw [← hz2_div, ← hz3_div, dist_div_circle]; exact hEPair hz2E hz3E hz23
  have hw3_not_diam : w₃ ∉ diamDisc w₁ w₂ :=
    lemInSameStrip hw1_hs hw2_hs hw3_hs (by rw [dist_comm]; exact hSep13)
      (by rw [dist_comm]; exact hSep23) ⟨hwre12, hwre23⟩ hwim
  have hNorm13 : ‖w₁‖ ≤ ‖w₃‖ :=
    (lemComparisonInStrip hw1_hs hw3_hs hSep13).mp (hwre12.trans hwre23)
  have hNorm23 : ‖w₂‖ ≤ ‖w₃‖ :=
    (lemComparisonInStrip hw2_hs hw3_hs hSep23).mp hwre23
  have hw3_not_conv : w₃ ∉ convexHull ℝ (diamDisc w₁ w₂ ∪ Metric.closedBall 0 1) :=
    lemBiggestDoesNotBelongToConvexHull hSep12 (max_le hNorm13 hNorm23) hw3_not_diam
  have hApprox12 : ApproxCollinear z₁ z₂ :=
    (approxCollinear_def z₁ z₂).mpr ⟨a, ha z₁ hz1E, ha z₂ hz2E⟩
  have hDisj : Disjoint (diamDisc w₁ w₂) (Metric.closedBall (0 : ℂ) 1) := by
    rw [← hz1_div, ← hz2_div]
    exact disjoint_diamDisc_div_circle a
      (((isWellSeparatedFromZero_def E).mp hWell).2 z₁ hz1E z₂ hz2E hApprox12)
  have hw1_mem : z₁ / (a : ℂ) ∈ diamDisc w₁ w₂ := hz1_div ▸ left_mem_diamDisc w₁ w₂
  have hw2_mem : z₂ / (a : ℂ) ∈ diamDisc w₁ w₂ := hz2_div ▸ right_mem_diamDisc w₁ w₂
  have hw3_mem : z₃ / (a : ℂ) ∉ convexHull ℝ (diamDisc w₁ w₂ ∪ Metric.closedBall 0 1) :=
    hz3_div ▸ hw3_not_conv
  rw [diamDisc_def] at hDisj hw1_mem hw2_mem hw3_mem
  exact isSplittable_embed_of_div_circle_ball hE a hEqZ hz12 hz13 hz23
    hDisj hw1_mem hw2_mem hw3_mem

/-- If a distinguished three-element set `E` well-separated from zero satisfies the boundary-and-
below strip configuration with `‖z₂‖ ≤ ‖z₁‖`, then `embedWithPmOneInfty E` is splittable. -/
theorem lemIfSharpAndImpersandPartialThenSplittable_ii {E : Set ℂ} (hE : IsDistinguished E)
    (hWell : IsWellSeparatedFromZero E) {a : Circle} {z₁ z₂ z₃ : ℂ} (hEq : E = {z₁, z₂, z₃})
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hI : 0 ≤ (z₁ / (a : ℂ)).re ∧ (z₁ / (a : ℂ)).im = 1)
    (hII : z₂ / (a : ℂ) ∈ halfStrip) (hIII : (z₃ / (a : ℂ)).im < -1)
    (hIV : ApproxCollinear z₂ z₃) (hNorm : ‖z₂‖ ≤ ‖z₁‖) :
    IsSplittable (embedWithPmOneInfty E) := by
  have hz1E : z₁ ∈ E := by rw [hEq]; simp
  have hz3E : z₃ ∈ E := by rw [hEq]; simp
  have hNotApprox13 : ¬ ApproxCollinear z₁ z₃ := by
    have h1 : 1 ≤ (z₁ / (a : ℂ)).im := by linarith [hI.2]
    have h2 : (z₃ / (a : ℂ)).im ≤ -1 := by linarith
    have h3_abs : 1 < |(z₃ / (a : ℂ)).im| := by rw [abs_of_neg (by linarith)]; linarith
    have hNotRot := lemIfLargeImaginaryOppositeSignsThenNotApprox h1 h2 (lt_max_of_lt_right h3_abs)
    exact fun hApprox ↦ hNotRot (hApprox.div_circle a)
  by_cases hStrip : ∃ b : Circle,
      |(z₁ / (b : ℂ)).im| ≤ 1 ∧ |(z₂ / (b : ℂ)).im| ≤ 1 ∧ |(z₃ / (b : ℂ)).im| ≤ 1
  · obtain ⟨b, hb1, _, hb3⟩ := hStrip
    exact propSplittingIfAsterisk
      (isSplittableByStrip_of_opposite_re hE hz1E hz3E hNotApprox13 hb1 hb3)
  · have hApprox12 : ApproxCollinear z₁ z₂ :=
      (approxCollinear_def z₁ z₂).mpr ⟨a, mem_halfStrip.mpr ⟨hI.1, by simp [hI.2]⟩, hII⟩
    rcases le_or_gt ‖z₁‖ ‖z₃‖ with h13_norm | h31_norm
    · exact splittable_of_approx_max_noStrip hE hWell hEq h12 h13 h23 hApprox12
        (max_le h13_norm (hNorm.trans h13_norm)) hStrip
    · have hEq' : E = {z₂, z₃, z₁} := by
        rw [hEq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hNoStrip' : ¬ ∃ b : Circle,
          |(z₂ / (b : ℂ)).im| ≤ 1 ∧ |(z₃ / (b : ℂ)).im| ≤ 1 ∧ |(z₁ / (b : ℂ)).im| ≤ 1 := by
        rintro ⟨b, h2b, h3b, h1b⟩; exact hStrip ⟨b, h1b, h2b, h3b⟩
      exact splittable_of_approx_max_noStrip hE hWell hEq' h23 h12.symm h13.symm hIV
        (max_le hNorm h31_norm.le) hNoStrip'

/-- Every distinguished three-element set `E ⊆ ℂ` well-separated from zero yields a splittable
six-point configuration `embedWithPmOneInfty E`. -/
theorem propIfWellSeparatedThenSplittable {E : Set ℂ} (hE : IsDistinguished E)
    (hWell : IsWellSeparatedFromZero E) : IsSplittable (embedWithPmOneInfty E) := by
  by_cases hStrip : IsSplittableByStrip E
  · exact propSplittingIfAsterisk hStrip
  · rcases propIfSharpNotAsteriskThenCases hE hStrip with
      hCase | ⟨a, z₁, z₂, z₃, hEq, h12, h13, h23, hI_re, hI_im, hII, hIII, hIV⟩
    · exact lemIfSharpAndImpersandPartialThenSplittable_i hE hWell hCase
    · rcases le_or_gt ‖z₂‖ ‖z₁‖ with hNorm | hNorm
      · exact lemIfSharpAndImpersandPartialThenSplittable_ii hE hWell hEq h12 h13 h23
          ⟨hI_re, hI_im⟩ hII hIII hIV hNorm
      · obtain ⟨_, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
        have hz1E : z₁ ∈ E := by rw [hEq]; simp
        have hz2E : z₂ ∈ E := by rw [hEq]; simp
        let w₁ := z₁ / (a : ℂ); let w₂ := z₂ / (a : ℂ); let w₃ := z₃ / (a : ℂ)
        have hw1_hs : w₁ ∈ halfStrip := mem_halfStrip.mpr ⟨hI_re, by simp [w₁, hI_im]⟩
        have hw1_re1 : 1 ≤ w₁.re := by
          have h3 := sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm hz1E)
          have hsq3 : 3 ≤ ‖w₁‖ ^ 2 := by
            have hnw : √3 ≤ ‖w₁‖ := by simpa [w₁, norm_div, Circle.norm_coe] using h3
            have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hnw 2
            rwa [Real.sq_sqrt (by norm_num)] at hpow
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hI_im,
            one_pow] at hsq3
          nlinarith [hI_re]
        have hSep21 : 2 ≤ dist w₂ w₁ := by
          rw [dist_div_circle]; exact hEPair hz2E hz1E h12.symm
        have hw12_re : w₁.re < w₂.re := by
          have hnot : ¬ w₂.re ≤ w₁.re := by
            rw [lemComparisonInStrip hII hw1_hs hSep21]
            have hn1 : ‖w₁‖ = ‖z₁‖ := by simp [w₁]
            have hn2 : ‖w₂‖ = ‖z₂‖ := by simp [w₂]
            linarith
          exact lt_of_not_ge hnot
        have hApprox12 : ApproxCollinear z₁ z₂ := (approxCollinear_def z₁ z₂).mpr ⟨a, hw1_hs, hII⟩
        have hDisjDiam : Disjoint (diamDisc w₁ w₂) (Metric.closedBall (0 : ℂ) 1) :=
          disjoint_diamDisc_div_circle a
            (((isWellSeparatedFromZero_def E).mp hWell).2 z₁ hz1E z₂ hz2E hApprox12)
        obtain ⟨c, r, hr, hw1_mem, hw2_mem, hDisj, hSub⟩ := lemDeformedCircleInImpersandCase
          hw1_re1 hw12_re hI_im (mem_halfStrip.mp hII).2 hDisjDiam
        have hConvSub : convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall (0 : ℂ) 1) ⊆
            {t : ℂ | -1 ≤ t.im} := by
          refine convexHull_min (fun t ht ↦ ?_) (fun x hx y hy s t hs ht _ ↦ ?_)
          · rcases ht with ht | ht
            · exact hSub ht
            · have hnormt : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
              exact (abs_le.mp ((Complex.abs_im_le_norm t).trans hnormt)).1
          · simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul,
              Complex.im_ofReal_mul] at hx hy ⊢
            nlinarith
        have hw3_not : w₃ ∉ convexHull ℝ (Metric.closedBall c r ∪ Metric.closedBall (0 : ℂ) 1) :=
          fun hmem ↦ by
            have him : -1 ≤ w₃.im := hConvSub hmem
            linarith [hIII]
        exact isSplittable_embed_of_div_circle_ball hE a hEq h12 h13 h23
          hDisj hw1_mem hw2_mem hw3_not

end

end Papers.arxiv_2604_00351

end
