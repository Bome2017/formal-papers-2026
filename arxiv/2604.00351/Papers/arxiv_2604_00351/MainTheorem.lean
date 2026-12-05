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
import Papers.arxiv_2604_00351.ConvCoveringBound
import Papers.arxiv_2604_00351.DeformedUnitCircle
import Papers.arxiv_2604_00351.IntersectingDiscs
import Papers.arxiv_2604_00351.SqrtThreeCase
import Papers.arxiv_2604_00351.StripCovering
import Papers.arxiv_2604_00351.StripSplitting
import Papers.arxiv_2604_00351.WellSeparated

/-!
# Proposition 5.7 and Main Theorems 1.1–1.3

Completes the proof of Matvey Smirnov's theorem that any six points on the Riemann sphere
`OnePoint ℂ` (equivalently on the unit sphere `S² ⊂ ℝ³`) can be split into three pairs by three
pairwise disjoint closed or open discs.

## Main declarations

- `Papers.arxiv_2604_00351.propIfNotSqrt3ThenSplittable`: any distinguished three-element set
  `E ⊆ ℂ` avoiding `±(√3 * I)` yields a splittable six-point configuration
  `embedWithPmOneInfty E`.
- `Papers.arxiv_2604_00351.thMain`: any six-element subset `A ⊆ OnePoint ℂ` is splittable by
  three pairwise disjoint closed discs.
- `Papers.arxiv_2604_00351.thMainAlt`: any six-element subset `A ⊆ OnePoint ℂ` is splittable by
  three pairwise disjoint open discs.
- `Papers.arxiv_2604_00351.thMainAltAlt_closed`: closed Euclidean metric ball version on the unit
  sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
- `Papers.arxiv_2604_00351.thMainAltAlt_open`: open Euclidean metric ball version on the unit
  sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
- Non-vacuity examples: `example_distinguished_non_sqrt3`, `example_distinguished_sqrt3`,
  `example_six_points_sphere`.

## Source correspondence

Formalizes Section 5 Proposition 5.7 and Section 1 Theorems 1.1–1.3 of
`Kukumber_4.tex` (`arXiv:2604.00351`):
- Proposition `\label{propIfNotSqrt3ThenSplittable}` (lines 953–960):
  `propIfNotSqrt3ThenSplittable`.
- Theorem `\label{thMain}` (lines 108–110 and 987–1021): `thMain`.
- Theorem `\label{thMainAlt}` (lines 114–116): `thMainAlt`.
- Theorem `\label{thMainAltAlt}` (lines 118–120): `thMainAltAlt_closed`, `thMainAltAlt_open`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate Function

/-! ### Auxiliary Norm, Real-Part, and Opposite-Sign Strip Helpers -/

private theorem complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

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

private theorem notMem_omegaSet_abs_re_le_one {w : ℂ} (hw : w ∉ omegaSet) (hn : ‖w‖ ≤ √5) :
    |w.re| ≤ 1 := by
  rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hw
  have h41 : 4 ≤ ‖w - 1‖ ^ 2 := by nlinarith [hw.1]
  have h42 : 4 ≤ ‖w - (-1)‖ ^ 2 := by nlinarith [hw.2]
  have hns : ‖w‖ ^ 2 ≤ 5 := by
    calc ‖w‖ ^ 2 ≤ √5 ^ 2 := (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg 5)).mpr hn
      _ = 5 := Real.sq_sqrt (by norm_num)
  have hre_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := complex_norm_sq_eq w
  have hid1 : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := by
    rw [complex_norm_sq_eq, hre_sq, Complex.sub_re, Complex.sub_im]; simp; ring
  have hid2 : ‖w - (-1)‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.re + 1 := by
    rw [complex_norm_sq_eq, hre_sq, Complex.sub_re, Complex.sub_im]; simp; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem notMem_omegaSet_im_ne_zero_of_norm_le_sqrt5 {w : ℂ} (hw : w ∉ omegaSet)
    (hn : ‖w‖ ≤ √5) : w.im ≠ 0 := by
  intro him0
  have hre := notMem_omegaSet_abs_re_le_one hw hn
  have hre_sq : w.re ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w.re).mpr hre
  have h3_le : 3 ≤ ‖w‖ ^ 2 := by
    calc (3 : ℝ) = √3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ ‖w‖ ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg 3) (norm_nonneg w)).mpr
          (sqrt_three_le_norm_of_notMem_omegaSet hw)
  rw [complex_norm_sq_eq, him0, zero_pow two_ne_zero, add_zero] at h3_le
  linarith

private theorem norm_sub_two_I_le_of_notMem_omegaSet {w : ℂ} (hw : w ∉ omegaSet) (him : 0 < w.im)
    (hn : ‖w‖ ≤ √5) : ‖w - 2 * Complex.I‖ ≤ 1 ∧ (‖w‖ < √5 → ‖w - 2 * Complex.I‖ < 1) := by
  set α : ℝ := w.re
  set β : ℝ := w.im
  have hre_abs : |α| ≤ 1 := notMem_omegaSet_abs_re_le_one hw hn
  have hnorm_w : ‖w‖ ^ 2 = α ^ 2 + β ^ 2 := complex_norm_sq_eq w
  have hid : ‖w - 2 * Complex.I‖ ^ 2 = α ^ 2 + (β - 2) ^ 2 := by
    rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
    simp [α, β]
  have hnorm_sq5 : ‖w‖ ^ 2 ≤ 5 := by
    calc ‖w‖ ^ 2 ≤ √5 ^ 2 := (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg 5)).mpr hn
      _ = 5 := Real.sq_sqrt (by norm_num)
  rcases le_or_gt 2 β with hβ2 | hβ2
  · have hle1 : ‖w - 2 * Complex.I‖ ^ 2 ≤ 1 := by nlinarith only [hid, hnorm_w, hnorm_sq5, hβ2]
    refine ⟨by nlinarith only [hle1, norm_nonneg (w - 2 * Complex.I)], fun hlt ↦ ?_⟩
    have hlt5 : ‖w‖ ^ 2 < 5 := by
      calc ‖w‖ ^ 2 < √5 ^ 2 := (sq_lt_sq₀ (norm_nonneg w) (Real.sqrt_nonneg 5)).mpr hlt
        _ = 5 := Real.sq_sqrt (by norm_num)
    have hlt1 : ‖w - 2 * Complex.I‖ ^ 2 < 1 := by nlinarith only [hid, hnorm_w, hlt5, hβ2]
    nlinarith only [hlt1, norm_nonneg (w - 2 * Complex.I)]
  · have hlt1 : ‖w - 2 * Complex.I‖ < 1 := by
      by_contra hge
      push Not at hge
      have hsq_ge : 1 ≤ α ^ 2 + (β - 2) ^ 2 := by
        have : 1 ≤ ‖w - 2 * Complex.I‖ ^ 2 := by nlinarith only [hge]
        linarith only [hid, this]
      have h1a : 0 ≤ 1 - |α| := sub_nonneg.mpr hre_abs
      have habs_sq : (1 - |α|) ^ 2 ≤ (2 - β) ^ 2 := by
        have ha_sq : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
        nlinarith only [hsq_ge, ha_sq, mul_nonneg (abs_nonneg α) h1a]
      have hlin_β : β ≤ 1 + |α| := by
        have h2b : 0 ≤ 2 - β := by linarith only [hβ2]
        have hle' : 1 - |α| ≤ 2 - β := (sq_le_sq₀ h1a h2b).mp habs_sq
        linarith only [hle']
      rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm] at hw
      rcases le_or_gt 0 α with hα0 | hα0
      · have h41 : 4 ≤ ‖w - 1‖ ^ 2 := by nlinarith only [hw.1]
        have hid1 : ‖w - 1‖ ^ 2 = (α - 1) ^ 2 + β ^ 2 := by
          rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp [α, β]
        have habs_eq : |α| = α := abs_of_nonneg hα0
        have hα1 : α ≤ 1 := habs_eq ▸ hre_abs
        rcases eq_or_lt_of_le hα1 with h1 | h1
        · nlinarith only [h41, hid1, h1, him, hβ2]
        · have hβ : β ≤ 1 + α := habs_eq ▸ hlin_β
          have hβ_sq : β ^ 2 ≤ (1 + α) ^ 2 := by nlinarith only [him, hβ]
          have h2a : 2 * α ^ 2 + 2 < 4 := by nlinarith only [hα0, h1]
          nlinarith only [h41, hid1, hβ_sq, h2a]
      · have h42 : 4 ≤ ‖w - (-1)‖ ^ 2 := by nlinarith only [hw.2]
        have hid2 : ‖w - (-1)‖ ^ 2 = (α + 1) ^ 2 + β ^ 2 := by
          rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]; simp [α, β]
        have habs_eq : |α| = -α := abs_of_neg hα0
        have hαm1 : -1 ≤ α := by linarith only [habs_eq, hre_abs]
        rcases eq_or_lt_of_le hαm1 with hm1 | hm1
        · nlinarith only [h42, hid2, hm1, him, hβ2]
        · have hβ : β ≤ 1 - α := by linarith only [habs_eq, hlin_β]
          have hβ_sq : β ^ 2 ≤ (1 - α) ^ 2 := by nlinarith only [him, hβ]
          have h2a : 2 * α ^ 2 + 2 < 4 := by nlinarith only [hα0, hm1]
          nlinarith only [h42, hid2, hβ_sq, h2a]
    exact ⟨hlt1.le, fun _ ↦ hlt1⟩

private theorem splittableByStrip_of_opposite_im_abs_re_le_one {E : Set ℂ} (hE : IsDistinguished E)
    {z₁ z₃ : ℂ} (hz₁E : z₁ ∈ E) (hz₃E : z₃ ∈ E) (h1re : |z₁.re| ≤ 1) (h3re : |z₃.re| ≤ 1)
    (him : (0 < z₁.im ∧ z₃.im < 0) ∨ (z₁.im < 0 ∧ 0 < z₃.im)) :
    IsSplittableByStrip E := by
  have hden_ne : z₁.im - z₃.im ≠ 0 := by
    rcases him with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> linarith
  let t : ℝ := z₁.im / (z₁.im - z₃.im)
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    rcases him with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have hd : 0 < z₁.im - z₃.im := by linarith
      exact ⟨div_nonneg h1.le hd.le, (div_le_one hd).mpr (by linarith)⟩
    · have hd : 0 < z₃.im - z₁.im := by linarith
      have ht_eq : t = (-z₁.im) / (z₃.im - z₁.im) := by
        dsimp [t]; rw [show z₁.im - z₃.im = -(z₃.im - z₁.im) by ring, div_neg, neg_div]
      rw [ht_eq]
      exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
  let p : ℂ := (1 - t) • z₁ + t • z₃
  have hpConv : p ∈ convexHull ℝ ({z₃, z₁} : Set ℂ) :=
    convex_convexHull ℝ {z₃, z₁} (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht01.2) ht01.1 (by ring)
  have hp_im : p.im = 0 := by
    simp only [p, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    dsimp [t]; field_simp [hden_ne]; ring
  have hp_re : |p.re| ≤ 1 := by
    simp only [p, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    calc |(1 - t) * z₁.re + t * z₃.re|
        ≤ |(1 - t) * z₁.re| + |t * z₃.re| := abs_add_le _ _
      _ = (1 - t) * |z₁.re| + t * |z₃.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht01.2), abs_of_nonneg ht01.1]
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left h1re (sub_nonneg.mpr ht01.2))
          (mul_le_mul_of_nonneg_left h3re ht01.1)
      _ = 1 := by ring
  have hpBall : p ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 1 := by
      rw [complex_norm_sq_eq, hp_im, zero_pow two_ne_zero, add_zero]
      exact (sq_le_one_iff_abs_le_one p.re).mpr hp_re
    nlinarith [norm_nonneg p]
  exact lemIfNotAsteriskThenNoOppositeStrips hE ⟨z₁, hz₁E, z₃, hz₃E, p, hpConv, hpBall⟩

private theorem notMem_omegaSet_conj {z : ℂ} (hz : z ∉ omegaSet) : conj z ∉ omegaSet := by
  intro hOm; apply hz; rw [mem_omegaSet] at hOm ⊢
  rcases hOm with h1 | hm1
  · left; have heq : conj z - 1 = conj (z - 1) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h1
  · right; have heq : conj z - (-1) = conj (z - (-1)) := by simp
    rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at hm1

private theorem splittable_of_deformed_disjoint {E : Set ℂ} (hE : IsDistinguished E)
    (hNotStrip : ¬ IsSplittableByStrip E) {z₁ z₂ z₃ : ℂ} (hEq : E = {z₁, z₂, z₃})
    (hz12 : z₁ ≠ z₂) (hz13 : z₁ ≠ z₃) (hz23 : z₂ ≠ z₃) (hNorm12 : ‖z₁‖ ≤ ‖z₂‖)
    (hApprox12 : ApproxCollinear z₁ z₂)
    (hInter12 : (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty)
    (hLt12 : ‖z₁ - z₂‖ < 2 * √2)
    {cF : ℂ} {rF : ℝ} (hDisj : Disjoint (diamDisc z₁ z₂) (Metric.closedBall cF rF))
    (hOneMem : (1 : ℂ) ∈ Metric.closedBall cF rF)
    (hNegOneMem : (-1 : ℂ) ∈ Metric.closedBall cF rF)
    (hSubSqrt3 : Metric.closedBall cF rF ⊆ Metric.closedBall (0 : ℂ) √3) :
    IsSplittable (embedWithPmOneInfty E) := by
  obtain ⟨_, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
  have hz₁E : z₁ ∈ E := by rw [hEq]; simp
  have hz₂E : z₂ ∈ E := by rw [hEq]; simp
  have hz₃E : z₃ ∈ E := by rw [hEq]; simp
  have hz₁Om : z₁ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₁E
  have hz₂Om : z₂ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₂E
  have hz₃Om : z₃ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₃E
  have h1_sqrt3 : √3 ≤ ‖z₁‖ := sqrt_three_le_norm_of_notMem_omegaSet hz₁Om
  have h2_sqrt3 : √3 ≤ ‖z₂‖ := sqrt_three_le_norm_of_notMem_omegaSet hz₂Om
  have hSep12 : 2 ≤ ‖z₁ - z₂‖ := by simpa [dist_eq_norm] using hEPair hz₁E hz₂E hz12
  have h1_le_sqrt5 : ‖z₁‖ ≤ √5 :=
    lemPropertiesOfIntersectingCirclesBasic_i hz₁Om hz₂Om hApprox12 hInter12 hNorm12
  have h3_ge_sqrt5 : √5 ≤ ‖z₃‖ := by
    by_contra hlt
    push Not at hlt
    have h1re : |z₁.re| ≤ 1 := notMem_omegaSet_abs_re_le_one hz₁Om h1_le_sqrt5
    have h3re : |z₃.re| ≤ 1 := notMem_omegaSet_abs_re_le_one hz₃Om hlt.le
    have h1im_ne : z₁.im ≠ 0 := notMem_omegaSet_im_ne_zero_of_norm_le_sqrt5 hz₁Om h1_le_sqrt5
    have h3im_ne : z₃.im ≠ 0 := notMem_omegaSet_im_ne_zero_of_norm_le_sqrt5 hz₃Om hlt.le
    rcases lt_or_gt_of_ne h1im_ne with h1neg | h1pos <;>
        rcases lt_or_gt_of_ne h3im_ne with h3neg | h3pos
    · have hd1 := (norm_sub_two_I_le_of_notMem_omegaSet (notMem_omegaSet_conj hz₁Om)
        (by simpa [Complex.conj_im] using h1neg)
        (by simpa [Complex.norm_conj] using h1_le_sqrt5)).1
      have hd3 := (norm_sub_two_I_le_of_notMem_omegaSet (notMem_omegaSet_conj hz₃Om)
        (by simpa [Complex.conj_im] using h3neg)
        (by simpa [Complex.norm_conj] using hlt.le)).2 (by simpa [Complex.norm_conj] using hlt)
      have hdist_conj : dist (conj z₁) (conj z₃) < 2 := by
        rw [dist_eq_norm, show conj z₁ - conj z₃ =
          (conj z₁ - 2 * Complex.I) - (conj z₃ - 2 * Complex.I) by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      have hdist : dist z₁ z₃ < 2 := by
        rwa [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm] at hdist_conj
      linarith [hEPair hz₁E hz₃E hz13]
    · exact hNotStrip (splittableByStrip_of_opposite_im_abs_re_le_one hE hz₁E hz₃E h1re h3re
        (Or.inr ⟨h1neg, h3pos⟩))
    · exact hNotStrip (splittableByStrip_of_opposite_im_abs_re_le_one hE hz₁E hz₃E h1re h3re
        (Or.inl ⟨h1pos, h3neg⟩))
    · have hd1 := (norm_sub_two_I_le_of_notMem_omegaSet hz₁Om h1pos h1_le_sqrt5).1
      have hd3 := (norm_sub_two_I_le_of_notMem_omegaSet hz₃Om h3pos hlt.le).2 hlt
      have hdist : dist z₁ z₃ < 2 := by
        rw [dist_eq_norm, show z₁ - z₃ = (z₁ - 2 * Complex.I) - (z₃ - 2 * Complex.I) by ring]
        exact (norm_sub_le _ _).trans_lt (by linarith)
      linarith [hEPair hz₁E hz₃E hz13]
  have hz₃_not_cov :
      z₃ ∉ Metric.ball (0 : ℂ) √5 ∪ Metric.ball z₁ 2 ∪ Metric.ball z₂ 2 := by
    rintro ((h5 | hz1b) | hz2b)
    · rw [Metric.mem_ball, dist_zero_right] at h5
      linarith
    · rw [Metric.mem_ball] at hz1b
      linarith [hEPair hz₃E hz₁E hz13.symm]
    · rw [Metric.mem_ball] at hz2b
      linarith [hEPair hz₃E hz₂E hz23.symm]
  have hz₃_not_conv :
      z₃ ∉ convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall cF rF) := fun hmem ↦ by
    have hmono : convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall cF rF) ⊆
        convexHull ℝ (diamDisc z₁ z₂ ∪ Metric.closedBall (0 : ℂ) √3) :=
      convexHull_mono (Set.union_subset_union_right _ hSubSqrt3)
    exact hz₃_not_cov (lemNotInConvIfIntersects h1_sqrt3 h2_sqrt3 hSep12 hLt12 hInter12
      (hmono hmem))
  have h1not : (1 : ℂ) ∉ E := one_notMem_of_isDistinguished hE
  have hm1not : (-1 : ℂ) ∉ E := neg_one_notMem_of_isDistinguished hE
  have hne_pm : ∀ e ∈ ({z₁, z₂, z₃} : Set ℂ), e ≠ 1 ∧ e ≠ -1 := fun e he ↦ by
    have heE : e ∈ E := hEq ▸ he
    exact ⟨fun h ↦ h1not (h ▸ heE), fun h ↦ hm1not (h ▸ heE)⟩
  have hne1 := hne_pm z₁ (by simp)
  have hne2 := hne_pm z₂ (by simp)
  have hne3 := hne_pm z₃ (by simp)
  have hInj : Function.Injective ![z₁, z₂, (1 : ℂ), -1, z₃] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | rfl | exact absurd hij hz12 | exact absurd hij.symm hz12
      | exact absurd hij hz13 | exact absurd hij.symm hz13
      | exact absurd hij hz23 | exact absurd hij.symm hz23
      | exact absurd hij hne1.1 | exact absurd hij.symm hne1.1
      | exact absurd hij hne1.2 | exact absurd hij.symm hne1.2
      | exact absurd hij hne2.1 | exact absurd hij.symm hne2.1
      | exact absurd hij hne2.2 | exact absurd hij.symm hne2.2
      | exact absurd hij hne3.1 | exact absurd hij.symm hne3.1
      | exact absurd hij hne3.2 | exact absurd hij.symm hne3.2
      | norm_num at hij
  have hz1_mem := left_mem_diamDisc z₁ z₂
  have hz2_mem := right_mem_diamDisc z₁ z₂
  rw [diamDisc_def] at hDisj hz1_mem hz2_mem hz₃_not_conv
  have hSplit := lemFinishingSplitting hInj hDisj hz1_mem hz2_mem hOneMem hNegOneMem hz₃_not_conv
  have hEmbEq : embedWithPmOneInfty E =
      {(z₁ : OnePoint ℂ), (z₂ : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((-1 : ℂ) : OnePoint ℂ), (z₃ : OnePoint ℂ), ∞} := by
    ext x; induction x using OnePoint.rec with
    | infty => simp
    | coe w =>
      simp only [mem_embedWithPmOneInfty_coe, hEq, Set.mem_insert_iff, Set.mem_singleton_iff,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false]
      tauto
  exact hEmbEq ▸ hSplit

/-! ### Proposition 5.7: Distinguished Sets Avoiding `±√3 * I` -/

/-- Proposition 5.7: if `E ⊆ ℂ` is a distinguished three-element set avoiding both `√3 * I` and
`-(√3 * I)`, then `embedWithPmOneInfty E` is splittable. -/
theorem propIfNotSqrt3ThenSplittable {E : Set ℂ} (hE : IsDistinguished E)
    (hPlus : (√3 : ℂ) * Complex.I ∉ E) (hMinus : -((√3 : ℂ) * Complex.I) ∉ E) :
    IsSplittable (embedWithPmOneInfty E) := by
  by_cases hWell : IsWellSeparatedFromZero E
  · exact propIfWellSeparatedThenSplittable hE hWell
  · by_cases hStrip : IsSplittableByStrip E
    · exact propSplittingIfAsterisk hStrip
    · obtain ⟨hEcard, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
      have hNotWell := hWell
      rw [isWellSeparatedFromZero_def, not_and] at hNotWell
      have hEx := hNotWell hEcard
      push Not at hEx
      obtain ⟨u, huE, v, hvE, hApproxUV, hNotDisj⟩ := hEx
      have hInterUV : (diamDisc u v ∩ Metric.closedBall (0 : ℂ) 1).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hNotDisj
      have huv : u ≠ v := by
        rintro rfl
        obtain ⟨w, hwD, hwB⟩ := hInterUV
        rw [mem_diamDisc, add_self_div_two, sub_self, norm_zero, zero_div,
          norm_le_zero_iff, sub_eq_zero] at hwD
        subst hwD
        rw [Metric.mem_closedBall, dist_zero_right] at hwB
        have h3 := sqrt_three_le_norm_of_notMem_omegaSet (Set.disjoint_left.mp hEOm huE)
        have h13 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
        linarith
      have hPair : ∃ z₁ ∈ E, ∃ z₂ ∈ E, z₁ ≠ z₂ ∧ ‖z₁‖ ≤ ‖z₂‖ ∧
          ApproxCollinear z₁ z₂ ∧ (diamDisc z₁ z₂ ∩ Metric.closedBall (0 : ℂ) 1).Nonempty := by
        rcases le_total ‖u‖ ‖v‖ with hnorm | hnorm
        · exact ⟨u, huE, v, hvE, huv, hnorm, hApproxUV, hInterUV⟩
        · exact ⟨v, hvE, u, huE, huv.symm, hnorm, hApproxUV.symm,
            by rwa [diamDisc_symm]⟩
      obtain ⟨z₁, hz₁E, z₂, hz₂E, hz12, hNorm12, hApprox12, hInter12⟩ := hPair
      obtain ⟨z₃, _, hz31, hz32, hEq⟩ := exists_third_of_encard_eq_three hEcard hz₁E hz₂E hz12
      have hz₁Om : z₁ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₁E
      have hz₂Om : z₂ ∉ omegaSet := Set.disjoint_left.mp hEOm hz₂E
      have hSep12 : 2 ≤ ‖z₁ - z₂‖ := by simpa [dist_eq_norm] using hEPair hz₁E hz₂E hz12
      have hLe12 : ‖z₁ - z₂‖ ≤ 2 * √2 :=
        lemPropertiesOfIntersectingCirclesBasic_ii hz₁Om hz₂Om hApprox12 hInter12 hNorm12
      have hNe12 : ‖z₁ - z₂‖ ≠ 2 * √2 := fun hEqNorm ↦ by
        rcases lemPropertiesOfIntersectingCirclesBasic_iii hz₁Om hz₂Om hApprox12 hInter12
            hNorm12 hEqNorm with hP | hM
        · exact hPlus (hP ▸ hz₁E)
        · exact hMinus (hM ▸ hz₁E)
      have hLt12 : ‖z₁ - z₂‖ < 2 * √2 := lt_of_le_of_ne hLe12 hNe12
      rcases lemDeformedUnitCircle hz₁Om hz₂Om hApprox12 hInter12 hSep12 with
          hDisjPlus | hDisjMinus
      · have hSub := discFPlus_subset_closedBall_sqrt_three
        have h1m := one_mem_discFPlus
        have hm1m := neg_one_mem_discFPlus
        rw [discFPlus_def] at hDisjPlus hSub h1m hm1m
        exact splittable_of_deformed_disjoint hE hStrip hEq hz12 hz31.symm hz32.symm
          hNorm12 hApprox12 hInter12 hLt12 hDisjPlus h1m hm1m hSub
      · have hSub := discFMinus_subset_closedBall_sqrt_three
        have h1m := one_mem_discFMinus
        have hm1m := neg_one_mem_discFMinus
        rw [discFMinus_def] at hDisjMinus hSub h1m hm1m
        exact splittable_of_deformed_disjoint hE hStrip hEq hz12 hz31.symm hz32.symm
          hNorm12 hApprox12 hInter12 hLt12 hDisjMinus h1m hm1m hSub

/-! ### Main Theorems 1.1–1.3 -/

/-- Theorem 1.1: any six-element subset of the Riemann sphere `OnePoint ℂ` can be split into three
pairs by three pairwise disjoint closed discs. -/
theorem thMain (A : Set (OnePoint ℂ)) (hA : A.encard = 6) : IsSplittable A := by
  refine propReductionToSharp (fun E hE ↦ ?_) A hA
  by_cases hPlus : (√3 : ℂ) * Complex.I ∈ E
  · exact splittable_embedWithPmOneInfty_of_sqrt3I_mem hE hPlus
  · by_cases hMinus : -((√3 : ℂ) * Complex.I) ∈ E
    · exact splittable_embedWithPmOneInfty_of_neg_sqrt3I_mem hE hMinus
    · exact propIfNotSqrt3ThenSplittable hE hPlus hMinus

/-- Theorem 1.2: any six-element subset of the Riemann sphere `OnePoint ℂ` can be split into three
pairs by three pairwise disjoint open discs. -/
theorem thMainAlt (A : Set (OnePoint ℂ)) (hA : A.encard = 6) :
    ∃ D : Fin 3 → Set (OnePoint ℂ),
      (∀ j, IsOpenDisc (D j)) ∧ Pairwise (Disjoint on D) ∧ ∀ j, (D j ∩ A).encard = 2 := by
  classical
  obtain ⟨_, F, hF, hFDisj, hFInter⟩ := (isSplittable_def A).mp (thMain A hA)
  obtain ⟨U, hU, hFU, hUDisj⟩ := exists_pairwise_disjoint_isOpenDisc_of_isClosedDisc hF hFDisj
  have hA_fin : A.Finite := Set.finite_of_encard_eq_coe (by rw [hA]; rfl)
  let S : Finset (OnePoint ℂ) := hA_fin.toFinset
  have hScard : S.card = 6 :=
    Nat.cast_injective (R := ℕ∞) (by rw [← hA_fin.encard_eq_coe_toFinset_card, hA]; rfl)
  let T : Fin 3 → Finset (OnePoint ℂ) := fun j ↦ S.filter (· ∈ U j)
  have hT_eq : ∀ j : Fin 3, (T j : Set (OnePoint ℂ)) = U j ∩ A := fun j ↦ by
    ext x
    simp only [T, S, Finset.coe_filter, Set.mem_ofPred_eq, hA_fin.mem_toFinset, Set.mem_inter_iff]
    exact and_comm
  have hT_disj : Pairwise (Disjoint on T) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    exact Set.disjoint_left.mp (hUDisj hij)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hSum_le : ∑ j : Fin 3, (T j).card ≤ 6 := by
    have hsub : Finset.univ.biUnion T ⊆ S := by
      intro x hx
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hj).1
    have hcard_bi : (Finset.univ.biUnion T).card = ∑ j : Fin 3, (T j).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ hT_disj hij)
    linarith [Finset.card_le_card hsub]
  have hGe2 : ∀ j : Fin 3, 2 ≤ (T j).card := fun j ↦ by
    have hle_en : (2 : ℕ∞) ≤ ((T j).card : ℕ∞) := by
      calc (2 : ℕ∞) = (F j ∩ A).encard := (hFInter j).symm
        _ ≤ (U j ∩ A).encard := Set.encard_le_encard (Set.inter_subset_inter_left A (hFU j))
        _ = ((T j : Set (OnePoint ℂ))).encard := by rw [hT_eq j]
        _ = ((T j).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard (T j)
    exact Nat.cast_le.mp hle_en
  rw [Fin.sum_univ_three] at hSum_le
  have h02 := hGe2 0
  have h12 := hGe2 1
  have h22 := hGe2 2
  have hEq2 : ∀ j : Fin 3, (T j).card = 2 := fun j ↦ by fin_cases j <;> dsimp <;> omega
  refine ⟨U, hU, hUDisj, fun j ↦ ?_⟩
  rw [← hT_eq j, Set.encard_coe_eq_coe_finsetCard, hEq2 j]
  rfl

/-- Theorem 1.3 (closed balls): any six-element subset of the unit sphere `S² ⊂ ℝ³` can be split
into three pairs by three pairwise disjoint closed Euclidean metric balls on `S²`. -/
theorem thMainAltAlt_closed (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA : A.encard = 6) :
    ∃ B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ j, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ r ∈ Set.Ioo (0 : ℝ) 2, B j = Metric.closedBall u r) ∧
      Pairwise (Disjoint on B) ∧ ∀ j, (B j ∩ A).encard = 2 := by
  let A₀ : Set (OnePoint ℂ) := OnePoint.homeomorphSphere.symm '' A
  have hA₀ : A₀.encard = 6 := by
    rw [OnePoint.homeomorphSphere.symm.injective.encard_image, hA]
  obtain ⟨_, D, hD, hDDisj, hDInter⟩ := (isSplittable_def A₀).mp (thMain A₀ hA₀)
  let B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun j ↦ OnePoint.homeomorphSphere '' D j
  refine ⟨B, fun j ↦ isClosedDisc_iff_exists_closedBall_sphere.mp (hD j), fun i j hij ↦ ?_,
      fun j ↦ ?_⟩
  · simp only [Function.onFun, B]
    exact Set.disjoint_image_iff OnePoint.homeomorphSphere.injective |>.mpr (hDDisj hij)
  · have hA_eq : OnePoint.homeomorphSphere '' A₀ = A := by
      dsimp [A₀]
      rw [Set.image_image]
      simp
    have hInter_eq : B j ∩ A = OnePoint.homeomorphSphere '' (D j ∩ A₀) := by
      dsimp [B]
      rw [Set.image_inter OnePoint.homeomorphSphere.injective, hA_eq]
    rw [hInter_eq, OnePoint.homeomorphSphere.injective.encard_image, hDInter j]

/-- Theorem 1.3 (open balls): any six-element subset of the unit sphere `S² ⊂ ℝ³` can be split
into three pairs by three pairwise disjoint open Euclidean metric balls on `S²`. -/
theorem thMainAltAlt_open (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA : A.encard = 6) :
    ∃ B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ j, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ r ∈ Set.Ioo (0 : ℝ) 2, B j = Metric.ball u r) ∧
      Pairwise (Disjoint on B) ∧ ∀ j, (B j ∩ A).encard = 2 := by
  let A₀ : Set (OnePoint ℂ) := OnePoint.homeomorphSphere.symm '' A
  have hA₀ : A₀.encard = 6 := by
    rw [OnePoint.homeomorphSphere.symm.injective.encard_image, hA]
  obtain ⟨D, hD, hDDisj, hDInter⟩ := thMainAlt A₀ hA₀
  let B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun j ↦ OnePoint.homeomorphSphere '' D j
  refine ⟨B, fun j ↦ isOpenDisc_iff_exists_ball_sphere.mp (hD j), fun i j hij ↦ ?_,
      fun j ↦ ?_⟩
  · simp only [Function.onFun, B]
    exact Set.disjoint_image_iff OnePoint.homeomorphSphere.injective |>.mpr (hDDisj hij)
  · have hA_eq : OnePoint.homeomorphSphere '' A₀ = A := by
      dsimp [A₀]
      rw [Set.image_image]
      simp
    have hInter_eq : B j ∩ A = OnePoint.homeomorphSphere '' (D j ∩ A₀) := by
      dsimp [B]
      rw [Set.image_inter OnePoint.homeomorphSphere.injective, hA_eq]
    rw [hInter_eq, OnePoint.homeomorphSphere.injective.encard_image, hDInter j]

/-! ### Non-Vacuity Checks on Concrete Six-Point Configurations -/

private theorem encard_triple_complex {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set ℂ).encard = 3 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac]),
    Set.encard_insert_of_notMem (by simp [hbc]), Set.encard_singleton]
  norm_num

/-- Non-vacuity witness for `propIfNotSqrt3ThenSplittable`: `E₀ = {3, -3, 3 * I}` is
distinguished and avoids `±(√3 * I)`. -/
theorem example_distinguished_non_sqrt3 :
    let E₀ : Set ℂ := {(3 : ℂ), -3, 3 * Complex.I}
    IsDistinguished E₀ ∧ (√3 : ℂ) * Complex.I ∉ E₀ ∧ -((√3 : ℂ) * Complex.I) ∉ E₀ ∧
      IsSplittable (embedWithPmOneInfty E₀) := by
  intro E₀
  have h12 : (3 : ℂ) ≠ -3 := by norm_num
  have h13 : (3 : ℂ) ≠ 3 * Complex.I := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have h23 : (-3 : ℂ) ≠ 3 * Complex.I := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hcard : E₀.encard = 3 := encard_triple_complex h12 h13 h23
  have hOm : Disjoint E₀ omegaSet := by
    rw [Set.disjoint_left]
    rintro z (rfl | rfl | rfl) hz
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz
      norm_num at hz
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz
      norm_num at hz
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz
      have hsq : ∀ s : ℝ, 4 ≤ ‖(3 : ℂ) * Complex.I - (s : ℂ)‖ ^ 2 := fun s ↦ by
        rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.I_re, mul_zero, Complex.im_ofNat,
          Complex.I_im, sub_self, Complex.ofReal_re, zero_sub, Complex.mul_im, mul_one,
          Complex.ofReal_im, sub_zero, add_zero]
        nlinarith only [sq_nonneg s]
      rcases hz with h1 | hm1
      · have hlt : ‖(3 : ℂ) * Complex.I - 1‖ ^ 2 < 4 := by
          have := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr h1
          linarith only [this]
        have hge : 4 ≤ ‖(3 : ℂ) * Complex.I - 1‖ ^ 2 := by simpa using hsq 1
        linarith only [hge, hlt]
      · have hlt : ‖(3 : ℂ) * Complex.I - (-1)‖ ^ 2 < 4 := by
          have := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr hm1
          linarith only [this]
        have hge : 4 ≤ ‖(3 : ℂ) * Complex.I - (-1)‖ ^ 2 := by simpa using hsq (-1)
        linarith only [hge, hlt]
  have hPair : E₀.Pairwise (fun z w ↦ 2 ≤ dist z w) := by
    rintro z (rfl | rfl | rfl) w (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · rw [dist_eq_norm]; norm_num
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; norm_num
    · rw [dist_eq_norm]; norm_num
    · exact absurd rfl hne
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; norm_num
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; norm_num
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; norm_num
    · exact absurd rfl hne
  have hE₀ : IsDistinguished E₀ := (isDistinguished_def E₀).mpr ⟨hcard, hOm, hPair⟩
  have hPlus : (√3 : ℂ) * Complex.I ∉ E₀ := by
    rintro (h | h | h)
    · have := congrArg Complex.re h; simp at this
    · have := congrArg Complex.re h; simp at this
    · have := congrArg Complex.im h
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, Complex.re_ofNat, Complex.im_ofNat] at this
      have : √3 ^ 2 = 3 ^ 2 := congrArg (· ^ 2) this
      rw [Real.sq_sqrt (by norm_num)] at this
      norm_num at this
  have hMinus : -((√3 : ℂ) * Complex.I) ∉ E₀ := by
    rintro (h | h | h)
    · have := congrArg Complex.re h; simp at this
    · have := congrArg Complex.re h; simp at this
    · have := congrArg Complex.im h
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.re_ofNat,
        Complex.im_ofNat] at this
      have : (-√3) ^ 2 = 3 ^ 2 := congrArg (· ^ 2) this
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact ⟨hE₀, hPlus, hMinus, propIfNotSqrt3ThenSplittable hE₀ hPlus hMinus⟩

/-- Non-vacuity witness for the `√3 * I ∈ E` branch and `thMain` / `thMainAlt`:
`E₁ = {√3 * I, 3, -3}` is distinguished and `embedWithPmOneInfty E₁` has `6` elements. -/
theorem example_distinguished_sqrt3 :
    let E₁ : Set ℂ := {(√3 : ℂ) * Complex.I, 3, -3}
    IsDistinguished E₁ ∧ (√3 : ℂ) * Complex.I ∈ E₁ ∧
      (embedWithPmOneInfty E₁).encard = 6 ∧ IsSplittable (embedWithPmOneInfty E₁) := by
  intro E₁
  have h12 : (√3 : ℂ) * Complex.I ≠ 3 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have h13 : (√3 : ℂ) * Complex.I ≠ -3 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have h23 : (3 : ℂ) ≠ -3 := by norm_num
  have hcard : E₁.encard = 3 := encard_triple_complex h12 h13 h23
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hOm : Disjoint E₁ omegaSet := by
    rw [Set.disjoint_left]
    rintro z (rfl | rfl | rfl) hz
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz
      have hsq : ∀ s : ℝ, s ^ 2 = 1 → 4 ≤ ‖(√3 : ℂ) * Complex.I - (s : ℂ)‖ ^ 2 := fun s hs ↦ by
        rw [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, sub_self, zero_sub, Complex.mul_im, mul_one, add_zero, sub_zero]
        nlinarith only [hs, hs2]
      rcases hz with h1 | hm1
      · have hlt : ‖(√3 : ℂ) * Complex.I - 1‖ ^ 2 < 4 := by
          have := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr h1
          linarith only [this]
        have hge : 4 ≤ ‖(√3 : ℂ) * Complex.I - 1‖ ^ 2 := by simpa using hsq 1 (by norm_num)
        linarith only [hge, hlt]
      · have hlt : ‖(√3 : ℂ) * Complex.I - (-1)‖ ^ 2 < 4 := by
          have := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr hm1
          linarith only [this]
        have hge : 4 ≤ ‖(√3 : ℂ) * Complex.I - (-1)‖ ^ 2 := by simpa using hsq (-1) (by norm_num)
        linarith only [hge, hlt]
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz; norm_num at hz
    · rw [mem_omegaSet, dist_eq_norm, dist_eq_norm] at hz; norm_num at hz
  have hPair : E₁.Pairwise (fun z w ↦ 2 ≤ dist z w) := by
    rintro z (rfl | rfl | rfl) w (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; nlinarith
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; nlinarith
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; nlinarith
    · exact absurd rfl hne
    · rw [dist_eq_norm]; norm_num
    · rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg _), complex_norm_sq_eq,
        Complex.sub_re, Complex.sub_im]; simp; nlinarith
    · rw [dist_eq_norm]; norm_num
    · exact absurd rfl hne
  have hE₁ : IsDistinguished E₁ := (isDistinguished_def E₁).mpr ⟨hcard, hOm, hPair⟩
  have h6 := encard_embedWithPmOneInfty_of_isDistinguished hE₁
  exact ⟨hE₁, by simp [E₁], h6, thMain (embedWithPmOneInfty E₁) h6⟩

/-- Non-vacuity witness for `thMainAltAlt_closed` and `thMainAltAlt_open` on the unit sphere
`S² ⊂ ℝ³`. -/
theorem example_six_points_sphere :
    let E₀ : Set ℂ := {(3 : ℂ), -3, 3 * Complex.I}
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      OnePoint.homeomorphSphere '' embedWithPmOneInfty E₀
    A.encard = 6 ∧
      (∃ B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ j, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ r ∈ Set.Ioo (0 : ℝ) 2, B j = Metric.closedBall u r) ∧
        Pairwise (Disjoint on B) ∧ ∀ j, (B j ∩ A).encard = 2) ∧
      (∃ B : Fin 3 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ j, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ∃ r ∈ Set.Ioo (0 : ℝ) 2, B j = Metric.ball u r) ∧
        Pairwise (Disjoint on B) ∧ ∀ j, (B j ∩ A).encard = 2) := by
  intro E₀ A
  have h6 : A.encard = 6 := by
    rw [OnePoint.homeomorphSphere.injective.encard_image,
      encard_embedWithPmOneInfty_of_isDistinguished example_distinguished_non_sqrt3.1]
  exact ⟨h6, thMainAltAlt_closed A h6, thMainAltAlt_open A h6⟩

end

end Papers.arxiv_2604_00351

end
