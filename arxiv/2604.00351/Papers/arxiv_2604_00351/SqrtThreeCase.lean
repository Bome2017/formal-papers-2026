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
import Papers.arxiv_2604_00351.StripCases
import Papers.arxiv_2604_00351.StripSplitting

/-!
# Splittability When `±√3 * I` Belongs to the Distinguished Set

Formalizes the half-plane confinement lemma for non-strip-splittable distinguished sets containing
`√3 * I`, the three-fold Euclidean rotation permuting `{1, √3 * I, -1}`, the open-triangle
covering by radius-`2` discs around `-1`, `1`, and `√3 * I`, and the resulting splittability of
`embedWithPmOneInfty E` whenever `√3 * I ∈ E` or `-√3 * I ∈ E`.

## Main declarations

- `Papers.arxiv_2604_00351.lemIfSqrt3AndNotSplittableByAStripThenHalfPlane`: if `E` is
  distinguished, `√3 * I ∈ E`, and `E` is not splittable by a strip, then `-1 < z.im` for every
  `z ∈ E`.
- `Papers.arxiv_2604_00351.triRot`, `Papers.arxiv_2604_00351.triRot_def`: the three-fold
  rotation `x ↦ e^{2πi/3} x + e^{πi/3}` of `ℂ` around `I / √3`, together with `triRot_one`,
  `triRot_sqrt_three_mul_I`, `triRot_neg_one`, and `dist_triRot`.
- `Papers.arxiv_2604_00351.splittable_embedWithPmOneInfty_of_sqrt3I_mem`: if `E` is
  distinguished and `√3 * I ∈ E`, then `embedWithPmOneInfty E` is splittable.
- `Papers.arxiv_2604_00351.splittable_embedWithPmOneInfty_of_neg_sqrt3I_mem`: conjugate
  counterpart when `-(√3 * I) ∈ E`.
- `Papers.arxiv_2604_00351.lemIfSqrt3AndNotSplittableByAStripThenHalfPlane_line980_witness`:
  witness verifying the Lemma 5.8 line-980 arithmetic typo.

## Source correspondence

Formalizes Section 5 Lemma 5.8 and the `±√3 * i ∈ E` part of the proof of Theorem 1.1 from
`Kukumber_4.tex` (`arXiv:2604.00351`):
- Lemma `\label{lemIfSqrt3AndNotSplittableByAStripThenHalfPlane}` (lines 964–985):
  `lemIfSqrt3AndNotSplittableByAStripThenHalfPlane`.
- Proof of Theorem `\ref{thMain}` (`±√3 * i ∈ E` rotational triangle-covering argument,
  lines 987–1021): `triRot`, `splittable_embedWithPmOneInfty_of_sqrt3I_mem`,
  `splittable_embedWithPmOneInfty_of_neg_sqrt3I_mem`.

## Formalization Notes

In the proof of Lemma 5.8 (line 980), the displayed upper bound on `Im(z / a)` evaluates
`((3 + 2√3) - (1 + √3)(2 + 2√3)) / (5 + 2√3)` as `1`; the numerator equals `-5 - 2√3`, so the
quotient is `-1` (witnessed by `lemIfSqrt3AndNotSplittableByAStripThenHalfPlane_line980_witness`),
which is the bound needed to apply Lemma 3.8 (`lemIfLargeImaginaryOppositeSignsThenNotApprox`).
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate

/-! ### Auxiliary Set and Symmetry Helpers -/

private theorem exists_third_of_encard_eq_three {E : Set ℂ} (hcard : E.encard = 3)
    {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    ∃ z ∈ E, z ≠ x ∧ z ≠ y ∧ E = {x, y, z} := by
  classical
  have hfin : E.Finite := Set.finite_of_encard_eq_coe (by rw [hcard]; rfl)
  let S : Finset ℂ := hfin.toFinset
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
  have hSub : ({x, y, z} : Finset ℂ) ⊆ S := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> first | exact hxS | exact hyS | exact hzS
  have hTcard : ({x, y, z} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
      Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
  have hEq := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨z, hfin.mem_toFinset.mp hzS, hzx, hzy, ?_⟩
  have hSetEq : (({x, y, z} : Finset ℂ) : Set ℂ) = (S : Set ℂ) :=
    congrArg (fun T : Finset ℂ ↦ (T : Set ℂ)) hEq
  simpa [S, hfin.coe_toFinset] using hSetEq.symm

private theorem notMem_omegaSet_neg_conj {z : ℂ} (hz : z ∉ omegaSet) : -conj z ∉ omegaSet := by
  intro hOm
  apply hz
  rw [mem_omegaSet] at hOm ⊢
  rcases hOm with h1 | hm1
  · right
    have heq : -conj z - 1 = -conj (z - (-1)) := by simp; ring
    rwa [dist_eq_norm, heq, norm_neg, Complex.norm_conj, ← dist_eq_norm] at h1
  · left
    have heq : -conj z - (-1) = -conj (z - 1) := by simp; ring
    rwa [dist_eq_norm, heq, norm_neg, Complex.norm_conj, ← dist_eq_norm] at hm1

private theorem approxCollinear_neg_conj {p q : ℂ} (h : ApproxCollinear p q) :
    ApproxCollinear (-conj p) (-conj q) := by
  rw [approxCollinear_def] at h ⊢
  obtain ⟨b, hp, hq⟩ := h
  rw [mem_halfStrip] at hp hq
  have hb' : -conj (b : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  let b' : Circle := ⟨-conj (b : ℂ), hb'⟩
  have hdiv : ∀ w : ℂ, (-conj w) / (b' : ℂ) = conj (w / (b : ℂ)) := fun w ↦ by
    change (-conj w) / (-conj (b : ℂ)) = conj (w / (b : ℂ))
    rw [neg_div_neg_eq, ← map_div₀]
  refine ⟨b', ?_, ?_⟩
  · rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]
    exact hp
  · rw [hdiv, mem_halfStrip, Complex.conj_re, Complex.conj_im, abs_neg]
    exact hq

/-! ### Lemma 5.8: Half-Plane Bound When `√3 * I ∈ E` -/

private theorem not_approxCollinear_sqrt3I_of_re_nonneg_abs_im_le_one {u : ℂ}
    (huOm : u ∉ omegaSet) (hre : 0 ≤ u.re) (him : |u.im| ≤ 1) :
    ¬ ApproxCollinear ((√3 : ℂ) * Complex.I) u := by
  let s : ℝ := √3
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by nlinarith
  have hu_dist1 : 2 ≤ ‖u - 1‖ := by
    rw [mem_omegaSet, not_or, not_lt, not_lt, dist_eq_norm] at huOm
    exact huOm.1
  have hu_sq : 4 ≤ (u.re - 1) ^ 2 + u.im ^ 2 := by
    have h4 : 4 ≤ ‖u - 1‖ ^ 2 := by nlinarith [norm_nonneg (u - 1)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h4
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h4
    nlinarith
  have him_bd := abs_le.mp him
  have him_sq : u.im ^ 2 ≤ 1 := by nlinarith [him_bd.1, him_bd.2]
  have hre_ge : 1 + s ≤ u.re := by
    by_contra hlt
    push Not at hlt
    have hprod : 0 < (s - (u.re - 1)) * (s + (u.re - 1)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  let den : ℝ := 5 + 2 * s
  have hden_pos : 0 < den := by dsimp [den]; positivity
  let aVal : ℂ := ⟨(3 + 2 * s) / den, (2 + 2 * s) / den⟩
  have haNorm : aVal ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hnum : (3 + 2 * s) ^ 2 + (2 + 2 * s) ^ 2 = den ^ 2 := by
      dsimp [den]; linear_combination 4 * hs2
    have hsq : ‖aVal‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [aVal]
      have hden_ne : den ≠ 0 := hden_pos.ne'
      field_simp [hden_ne]
      nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [exact h; linarith [norm_nonneg aVal]]
  let a : Circle := ⟨aVal, haNorm⟩
  have him_p : (((√3 : ℂ) * Complex.I) / (a : ℂ)).im = (6 + 3 * s) / den := by
    rw [Complex.div_im, Circle.normSq_coe, div_one, div_one]
    have hp_re : ((√3 : ℂ) * Complex.I).re = 0 := by simp
    have hp_im : ((√3 : ℂ) * Complex.I).im = s := by simp [s]
    rw [hp_re, hp_im]
    change s * ((3 + 2 * s) / den) - 0 * ((2 + 2 * s) / den) = (6 + 3 * s) / den
    have hden_ne : den ≠ 0 := hden_pos.ne'
    field_simp [hden_ne]
    linear_combination 2 * hs2
  have him_p_gt : 1 < (((√3 : ℂ) * Complex.I) / (a : ℂ)).im := by
    rw [him_p, one_lt_div hden_pos]
    dsimp [den]; linarith
  have him_u : (u / (a : ℂ)).im = (u.im * (3 + 2 * s) - u.re * (2 + 2 * s)) / den := by
    rw [Complex.div_im, Circle.normSq_coe, div_one, div_one]
    change u.im * ((3 + 2 * s) / den) - u.re * ((2 + 2 * s) / den) = _
    ring
  have him_u_le : (u / (a : ℂ)).im ≤ -1 := by
    rw [him_u, div_le_iff₀ hden_pos]
    have h1 : u.im * (3 + 2 * s) ≤ 1 * (3 + 2 * s) :=
      mul_le_mul_of_nonneg_right him_bd.2 (by positivity)
    have h2 : (1 + s) * (2 + 2 * s) ≤ u.re * (2 + 2 * s) :=
      mul_le_mul_of_nonneg_right hre_ge (by positivity)
    have hid : (3 + 2 * s) - (1 + s) * (2 + 2 * s) = -1 * den := by
      dsimp [den]; linear_combination -2 * hs2
    linarith
  intro hApprox
  have hRot := hApprox.div_circle a
  have hMax : 1 < max |(((√3 : ℂ) * Complex.I) / (a : ℂ)).im| |(u / (a : ℂ)).im| :=
    lt_max_of_lt_left (him_p_gt.trans_le (le_abs_self _))
  exact lemIfLargeImaginaryOppositeSignsThenNotApprox him_p_gt.le him_u_le hMax hRot

private theorem one_lt_im_of_approxCollinear_sqrt3I {z : ℂ} (hzOm : z ∉ omegaSet)
    (hApprox : ApproxCollinear ((√3 : ℂ) * Complex.I) z) : 1 < z.im := by
  have hs1 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp_im : ((√3 : ℂ) * Complex.I).im = √3 := by simp
  by_contra hle
  push Not at hle
  rcases le_or_gt z.im (-1) with hneg | hgt
  · have hMax : 1 < max |((√3 : ℂ) * Complex.I).im| |z.im| :=
      lt_max_of_lt_left (by rw [hp_im]; exact hs1.trans_le (le_abs_self _))
    exact lemIfLargeImaginaryOppositeSignsThenNotApprox
      (by rw [hp_im]; exact hs1.le) hneg hMax hApprox
  · have habs : |z.im| ≤ 1 := abs_le.mpr ⟨hgt.le, hle⟩
    rcases le_or_gt 0 z.re with hre | hre_neg
    · exact not_approxCollinear_sqrt3I_of_re_nonneg_abs_im_le_one hzOm hre habs hApprox
    · have huOm : -conj z ∉ omegaSet := notMem_omegaSet_neg_conj hzOm
      have hu_re : 0 ≤ (-conj z).re := by simp [hre_neg.le]
      have hu_im : |(-conj z).im| ≤ 1 := by simpa using habs
      have hp_fix : -conj ((√3 : ℂ) * Complex.I) = (√3 : ℂ) * Complex.I := by simp
      have hApprox' : ApproxCollinear ((√3 : ℂ) * Complex.I) (-conj z) :=
        hp_fix ▸ approxCollinear_neg_conj hApprox
      exact not_approxCollinear_sqrt3I_of_re_nonneg_abs_im_le_one huOm hu_re hu_im hApprox'

/-- Lemma 5.8: if `E ⊆ ℂ` is a distinguished set containing `√3 * I` that is not splittable by a
strip, then every point `z ∈ E` satisfies `-1 < z.im`. -/
theorem lemIfSqrt3AndNotSplittableByAStripThenHalfPlane {E : Set ℂ}
    (hE : IsDistinguished E) (hSqrt3 : (√3 : ℂ) * Complex.I ∈ E)
    (hNot : ¬ IsSplittableByStrip E) : ∀ z ∈ E, -1 < z.im := by
  obtain ⟨hEcard, hEOm, _⟩ := (isDistinguished_def E).mp hE
  let p₀ : ℂ := (√3 : ℂ) * Complex.I
  have hs1 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hp₀_im : p₀.im = √3 := by simp [p₀]
  have hStrips := propIfSharpNotAsteriskThenStrips hE hNot
  obtain ⟨z₀, hz₀E, hz₀_ne, hApproxP⟩ := hStrips p₀ hSqrt3
  obtain ⟨w₀, hw₀E, hw₀_p, hw₀_z, hEq⟩ :=
    exists_third_of_encard_eq_three hEcard hSqrt3 hz₀E hz₀_ne.symm
  have hz₀_im : 1 < z₀.im :=
    one_lt_im_of_approxCollinear_sqrt3I (Set.disjoint_left.mp hEOm hz₀E) hApproxP
  obtain ⟨v, hvE, hvw, hApproxWV⟩ := hStrips w₀ hw₀E
  have hv_im : 1 < v.im := by
    have hv_mem : v = p₀ ∨ v = z₀ ∨ v = w₀ := by
      simpa [hEq, Set.mem_insert_iff, Set.mem_singleton_iff] using hvE
    rcases hv_mem with rfl | rfl | rfl
    · linarith [hp₀_im]
    · exact hz₀_im
    · exact (hvw rfl).elim
  have hw₀_im : -1 < w₀.im := by
    by_contra hle
    push Not at hle
    have hMax : 1 < max |v.im| |w₀.im| :=
      lt_max_of_lt_left (hv_im.trans_le (le_abs_self _))
    exact lemIfLargeImaginaryOppositeSignsThenNotApprox hv_im.le hle hMax hApproxWV.symm
  intro z hzE
  have hz_mem : z = p₀ ∨ z = z₀ ∨ z = w₀ := by
    simpa [hEq, Set.mem_insert_iff, Set.mem_singleton_iff] using hzE
  rcases hz_mem with rfl | rfl | rfl
  · linarith [hp₀_im]
  · linarith [hz₀_im]
  · exact hw₀_im

/-! ### Three-Fold Euclidean Rotation `triRot` and Open-Triangle Covering -/

/-- The three-fold Euclidean rotation `x ↦ e^{2πi/3} x + e^{πi/3}` of `ℂ` around `I / √3`,
permuting `1 ↦ √3 * I ↦ -1 ↦ 1`. -/
def triRot (x : ℂ) : ℂ :=
  (-(1 / 2 : ℝ) + (√3 / 2) * Complex.I) * x + (1 / 2 + (√3 / 2) * Complex.I)

theorem triRot_def (x : ℂ) :
    triRot x = (-(1 / 2 : ℝ) + (√3 / 2) * Complex.I) * x + (1 / 2 + (√3 / 2) * Complex.I) :=
  (rfl)

private theorem triRot_re (x : ℂ) :
    (triRot x).re = -(1 / 2) * x.re - (√3 / 2) * x.im + 1 / 2 := by
  rw [triRot_def]
  simp [Complex.mul_re]

private theorem triRot_im (x : ℂ) :
    (triRot x).im = (√3 / 2) * x.re - (1 / 2) * x.im + √3 / 2 := by
  rw [triRot_def]
  simp [Complex.mul_im]
  ring

@[simp] theorem triRot_one : triRot 1 = (√3 : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [triRot_re]; simp
  · rw [triRot_im]; simp

@[simp] theorem triRot_sqrt_three_mul_I : triRot ((√3 : ℂ) * Complex.I) = -1 := by
  have hs2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [triRot_re]; simp; nlinarith
  · rw [triRot_im]; simp; ring

@[simp] theorem triRot_neg_one : triRot (-1) = 1 := by
  apply Complex.ext
  · rw [triRot_re]; simp; ring
  · rw [triRot_im]; simp

@[simp] theorem dist_triRot (x y : ℂ) : dist (triRot x) (triRot y) = dist x y := by
  let α : ℂ := -(1 / 2 : ℝ) + (√3 / 2) * Complex.I
  have hsub : triRot x - triRot y = α * (x - y) := by
    rw [triRot_def, triRot_def]; dsimp [α]; ring
  have hnorm : ‖α‖ = 1 := by
    have hs2 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : ‖α‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : α.re = -1 / 2 := by simp [α]; ring
      have him : α.im = √3 / 2 := by simp [α]
      rw [hre, him]; nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> [exact h; linarith [norm_nonneg α]]
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_mul, hnorm, one_mul]

private theorem triRot_injective : Function.Injective triRot := fun x y h ↦ by
  rw [← dist_eq_zero, ← dist_triRot x y, h, dist_self]

private theorem triRot_triRot_im (x : ℂ) :
    (triRot (triRot x)).im = -(√3 / 2) * x.re - (1 / 2) * x.im + √3 / 2 := by
  have hs2 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [triRot_im, triRot_re, triRot_im]
  linear_combination -(x.im / 4) * hs2

private def triRotGL : GL (Fin 2) ℂ :=
  let α : ℂ := -(1 / 2 : ℝ) + (√3 / 2) * Complex.I
  let β : ℂ := 1 / 2 + (√3 / 2) * Complex.I
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![α, β; (0 : ℂ), (1 : ℂ)] (by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    intro h0
    have hre := congrArg Complex.re h0
    simp [α] at hre)

private theorem triRotGL_smul_infty : triRotGL • (∞ : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [triRotGL]

private theorem triRotGL_smul_coe (w : ℂ) :
    triRotGL • (w : OnePoint ℂ) = ((triRot w : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [triRotGL, triRot_def]

private theorem step_triRot_distinguished {F : Set ℂ} (hF : IsDistinguished F)
    (hSqrt3 : (√3 : ℂ) * Complex.I ∈ F) :
    let F' : Set ℂ := (triRot '' (F ∪ {1, -1})) \ {1, -1}
    IsDistinguished F' ∧ (√3 : ℂ) * Complex.I ∈ F' ∧
      (∀ z ∈ F, z ≠ (√3 : ℂ) * Complex.I → triRot z ∈ F') ∧
      embedWithPmOneInfty F' = (fun p ↦ triRotGL • p) '' embedWithPmOneInfty F := by
  intro F'
  obtain ⟨hFcard, hFOm, hFPair⟩ := (isDistinguished_def F).mp hF
  have h1_not : (1 : ℂ) ∉ F := one_notMem_of_isDistinguished hF
  have hm1_not : (-1 : ℂ) ∉ F := neg_one_notMem_of_isDistinguished hF
  let p₀ : ℂ := (√3 : ℂ) * Complex.I
  have hp₀_ne1 : p₀ ≠ 1 := fun h ↦ h1_not (h ▸ hSqrt3)
  have hp₀_nem1 : p₀ ≠ -1 := fun h ↦ hm1_not (h ▸ hSqrt3)
  let B : Set ℂ := F ∪ {1, -1}
  let B' : Set ℂ := triRot '' B
  have hBPair : B.Pairwise (fun u v ↦ 2 ≤ dist u v) := by
    intro u hu v hv huv
    have hu' : u ∈ F ∨ u = 1 ∨ u = -1 := by
      simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hu; exact hu
    have hv' : v ∈ F ∨ v = 1 ∨ v = -1 := by
      simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hv; exact hv
    rcases hu' with huF | rfl | rfl <;> rcases hv' with hvF | rfl | rfl
    · exact hFPair huF hvF huv
    · have hnot := Set.disjoint_left.mp hFOm huF
      rw [mem_omegaSet, not_or, not_lt, not_lt] at hnot; exact hnot.1
    · have hnot := Set.disjoint_left.mp hFOm huF
      rw [mem_omegaSet, not_or, not_lt, not_lt] at hnot; exact hnot.2
    · have hnot := Set.disjoint_left.mp hFOm hvF
      rw [mem_omegaSet, not_or, not_lt, not_lt] at hnot; rw [dist_comm]; exact hnot.1
    · exact (huv rfl).elim
    · rw [dist_eq_norm]; norm_num
    · have hnot := Set.disjoint_left.mp hFOm hvF
      rw [mem_omegaSet, not_or, not_lt, not_lt] at hnot; rw [dist_comm]; exact hnot.2
    · rw [dist_eq_norm]; norm_num
    · exact (huv rfl).elim
  have hB'Pair : B'.Pairwise (fun u v ↦ 2 ≤ dist u v) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [dist_triRot]
    exact hBPair hu hv (fun huv ↦ hne (congrArg triRot huv))
  have h1_B' : (1 : ℂ) ∈ B' := ⟨-1, Or.inr (Or.inr rfl), triRot_neg_one⟩
  have hm1_B' : (-1 : ℂ) ∈ B' := ⟨p₀, Or.inl hSqrt3, triRot_sqrt_three_mul_I⟩
  have hp₀_F' : p₀ ∈ F' :=
    ⟨⟨1, Or.inr (Or.inl rfl), triRot_one⟩, by simp [hp₀_ne1, hp₀_nem1]⟩
  have hz_F' : ∀ z ∈ F, z ≠ p₀ → triRot z ∈ F' := fun z hzF hzp ↦ by
    refine ⟨⟨z, Or.inl hzF, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h1 ↦ hm1_not ?_, fun hm1 ↦ hzp ?_⟩
    · have hz_eq : z = -1 := triRot_injective (h1.trans triRot_neg_one.symm)
      exact hz_eq ▸ hzF
    · exact triRot_injective (hm1.trans triRot_sqrt_three_mul_I.symm)
  have hB_card : B.encard = 5 := by
    have hDisj : Disjoint F ({1, -1} : Set ℂ) := by
      rw [Set.disjoint_right]
      intro u hu; rcases hu with rfl | rfl <;> [exact h1_not; exact hm1_not]
    rw [Set.encard_union_eq hDisj, hFcard,
      Set.encard_insert_of_notMem (by norm_num), Set.encard_singleton]
    norm_num
  have hF'_card : F'.encard = 3 := by
    have hSub : ({1, -1} : Set ℂ) ⊆ B' := fun u hu ↦ by
      rcases hu with rfl | rfl <;> assumption
    have hsum := Set.encard_sdiff_add_encard_of_subset hSub
    rw [show B' \ {1, -1} = F' from rfl, triRot_injective.encard_image, hB_card,
      Set.encard_insert_of_notMem (by norm_num), Set.encard_singleton] at hsum
    have hB_fin : B.Finite := Set.finite_of_encard_eq_coe (by rw [hB_card]; rfl)
    have hF'_fin : F'.Finite := (hB_fin.image triRot).subset Set.sdiff_subset
    have hFc := hF'_fin.encard_eq_coe_toFinset_card
    rw [hFc] at hsum ⊢
    norm_num at hsum
    have hnat := Nat.cast_injective (R := ℕ∞)
      (by simpa [Nat.cast_add] using hsum :
        ((hF'_fin.toFinset.card + 2 : ℕ) : ℕ∞) = ((5 : ℕ) : ℕ∞))
    rw [show hF'_fin.toFinset.card = 3 by omega]; rfl
  have hF'_Om : Disjoint F' omegaSet := by
    rw [Set.disjoint_left]
    rintro u ⟨huB', hunot⟩ hOm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hunot
    rcases mem_omegaSet.mp hOm with hlt | hlt
    · linarith [hB'Pair huB' h1_B' hunot.1]
    · linarith [hB'Pair huB' hm1_B' hunot.2]
  have hF'_dist : IsDistinguished F' :=
    (isDistinguished_def F').mpr ⟨hF'_card, hF'_Om, hB'Pair.mono Set.sdiff_subset⟩
  have hEmb : embedWithPmOneInfty F' = (fun p ↦ triRotGL • p) '' embedWithPmOneInfty F := by
    ext q; induction q using OnePoint.rec with
    | infty =>
      simp only [infty_mem_embedWithPmOneInfty, Set.mem_image, true_iff]
      exact ⟨∞, infty_mem_embedWithPmOneInfty F, triRotGL_smul_infty⟩
    | coe w =>
      rw [mem_embedWithPmOneInfty_coe]
      have hLHS : (w ∈ F' ∨ w = 1 ∨ w = -1) ↔ w ∈ B' := by
        constructor
        · rintro (⟨hwB', _⟩ | rfl | rfl) <;> assumption
        · intro hwB'
          by_cases h1 : w = 1
          · exact Or.inr (Or.inl h1)
          · by_cases hm1 : w = -1
            · exact Or.inr (Or.inr hm1)
            · exact Or.inl ⟨hwB', by simp [h1, hm1]⟩
      rw [hLHS]
      constructor
      · rintro ⟨u, huB, rfl⟩
        refine ⟨(u : OnePoint ℂ), ?_, triRotGL_smul_coe u⟩
        rw [mem_embedWithPmOneInfty_coe]
        simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at huB
        exact huB
      · rintro ⟨p, hpEmb, hpq⟩
        dsimp only at hpq
        induction p using OnePoint.rec with
        | infty =>
          rw [triRotGL_smul_infty] at hpq
          exact (OnePoint.coe_ne_infty w hpq.symm).elim
        | coe u =>
          rw [triRotGL_smul_coe] at hpq
          obtain rfl := OnePoint.coe_injective hpq
          rw [mem_embedWithPmOneInfty_coe] at hpEmb
          exact ⟨u, by
            simp only [B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact hpEmb, rfl⟩
  exact ⟨hF'_dist, hp₀_F', hz_F', hEmb⟩

private theorem mem_omegaSet_or_dist_sqrt3I_lt_two_of_triangle {z : ℂ}
    (h0 : -1 < z.im) (h1 : -1 < (triRot z).im) (h2 : -1 < (triRot (triRot z)).im) :
    z ∈ omegaSet ∨ dist z ((√3 : ℂ) * Complex.I) < 2 := by
  let s : ℝ := √3
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < s := by nlinarith
  let u : ℝ := |z.re|
  let y : ℝ := z.im
  have hu0 : 0 ≤ u := abs_nonneg z.re
  have h1' : y - s * z.re < 2 + s := by
    rw [triRot_im] at h1
    change -1 < (s / 2) * z.re - (1 / 2) * y + s / 2 at h1
    linarith
  have h2' : y + s * z.re < 2 + s := by
    rw [triRot_triRot_im] at h2
    change -1 < -(s / 2) * z.re - (1 / 2) * y + s / 2 at h2
    linarith
  have huy : y + s * u < 2 + s := by
    rcases le_or_gt 0 z.re with hre | hre
    · have hu_eq : u = z.re := abs_of_nonneg hre
      rw [hu_eq]; linarith
    · have hu_eq : u = -z.re := abs_of_neg hre
      rw [hu_eq]; linarith
  have hOm_of_sq : (u - 1) ^ 2 + y ^ 2 < 4 → z ∈ omegaSet := fun hsq ↦ by
    rw [mem_omegaSet]
    rcases le_or_gt 0 z.re with hre | hre
    · left
      have hu_eq : u = z.re := abs_of_nonneg hre
      have hnorm : ‖z - 1‖ ^ 2 < 2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        nlinarith [hsq]
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm
    · right
      have hu_eq : u = -z.re := abs_of_neg hre
      have hnorm : ‖z - (-1)‖ ^ 2 < 2 ^ 2 := by
        rw [sub_neg_eq_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
        nlinarith [hsq]
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm
  rcases lt_or_ge 1 u with hu_gt1 | hu_le1
  · left
    apply hOm_of_sq
    have hsu_pos : 0 < s * (u - 1) := mul_pos hs0 (by linarith)
    have hsu_lt : s * (u - 1) < 2 - y := by linarith
    have h2my_pos : 0 < 2 - y := hsu_pos.trans hsu_lt
    have hsq_bound : 3 * (u - 1) ^ 2 < (2 - y) ^ 2 := by
      have hmul : (s * (u - 1)) ^ 2 < (2 - y) ^ 2 := by nlinarith
      nlinarith
    have hprod_pos : 0 < 4 * (1 + y) * (2 - y) :=
      mul_pos (mul_pos (by norm_num) (by linarith [show -1 < y from h0])) h2my_pos
    nlinarith
  · rcases lt_or_ge y s with hy_lt | hy_ge
    · left
      apply hOm_of_sq
      have hu_sq : (u - 1) ^ 2 ≤ 1 := by nlinarith
      have hy_sq : y ^ 2 < 3 := by
        have hprod : 0 < (s - y) * (s + y) :=
          mul_pos (by linarith) (by linarith [show -1 < y from h0])
        nlinarith
      linarith
    · right
      have hys0 : 0 ≤ y - s := by linarith
      have hys_lt : y - s < 2 - s * u := by linarith
      have hys_sq : (y - s) ^ 2 < (2 - s * u) ^ 2 := by nlinarith
      have hu_prod : 0 ≤ 4 * u * (s - u) :=
        mul_nonneg (mul_nonneg (by norm_num) hu0) (by linarith)
      have hsq_z : z.re ^ 2 = u ^ 2 := (sq_abs z.re).symm
      have hnorm : ‖z - ((√3 : ℂ) * Complex.I)‖ ^ 2 < 2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre_sub : (z - ((√3 : ℂ) * Complex.I)).re = z.re := by simp
        have him_sub : (z - ((√3 : ℂ) * Complex.I)).im = y - s := by simp [y, s]
        rw [hre_sub, him_sub]
        have hcomb : u ^ 2 + (2 - s * u) ^ 2 = 4 - 4 * u * (s - u) + (s ^ 2 - 3) * u ^ 2 := by ring
        nlinarith
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm

/-! ### Splittability in the `±√3 * I ∈ E` Case of Theorem 1.1 -/

/-- If `E ⊆ ℂ` is a distinguished set containing `√3 * I`, then `embedWithPmOneInfty E` is
splittable. -/
theorem splittable_embedWithPmOneInfty_of_sqrt3I_mem {E : Set ℂ}
    (hE : IsDistinguished E) (hSqrt3 : (√3 : ℂ) * Complex.I ∈ E) :
    IsSplittable (embedWithPmOneInfty E) := by
  by_contra hNotSplit
  obtain ⟨hEcard, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
  obtain ⟨hE₁, hSqrt3₁, hz₁, hEmb₁⟩ := step_triRot_distinguished hE hSqrt3
  obtain ⟨hE₂, hSqrt3₂, hz₂, hEmb₂⟩ := step_triRot_distinguished hE₁ hSqrt3₁
  have hNotSplit₁ : ¬ IsSplittable (embedWithPmOneInfty ((triRot '' (E ∪ {1, -1})) \ {1, -1})) := by
    intro hS₁
    apply hNotSplit
    exact (lemProjectiveInvarianceSplittable (embedWithPmOneInfty E)
      (encard_embedWithPmOneInfty_of_isDistinguished hE) triRotGL).mpr (hEmb₁ ▸ hS₁)
  have hNotSplit₂ : ¬ IsSplittable
      (embedWithPmOneInfty
        ((triRot '' (((triRot '' (E ∪ {1, -1})) \ {1, -1}) ∪ {1, -1})) \ {1, -1})) := by
    intro hS₂
    apply hNotSplit₁
    exact (lemProjectiveInvarianceSplittable _
      (encard_embedWithPmOneInfty_of_isDistinguished hE₁) triRotGL).mpr (hEmb₂ ▸ hS₂)
  have hNotStrip₀ : ¬ IsSplittableByStrip E :=
    fun h ↦ hNotSplit (propSplittingIfAsterisk h)
  have hNotStrip₁ : ¬ IsSplittableByStrip ((triRot '' (E ∪ {1, -1})) \ {1, -1}) :=
    fun h ↦ hNotSplit₁ (propSplittingIfAsterisk h)
  have hNotStrip₂ : ¬ IsSplittableByStrip
      ((triRot '' (((triRot '' (E ∪ {1, -1})) \ {1, -1}) ∪ {1, -1})) \ {1, -1}) :=
    fun h ↦ hNotSplit₂ (propSplittingIfAsterisk h)
  obtain ⟨z, hzE, hz_ne, -⟩ := propIfSharpNotAsteriskThenStrips hE hNotStrip₀
    ((√3 : ℂ) * Complex.I) hSqrt3
  have hz_ne1 : z ≠ 1 := fun h1 ↦ one_notMem_of_isDistinguished hE (h1 ▸ hzE)
  have htz_mem₁ : triRot z ∈ (triRot '' (E ∪ {1, -1})) \ {1, -1} := hz₁ z hzE hz_ne
  have htz_ne : triRot z ≠ (√3 : ℂ) * Complex.I := fun heq ↦
    hz_ne1 (triRot_injective (heq.trans triRot_one.symm))
  have httz_mem₂ : triRot (triRot z) ∈
      (triRot '' (((triRot '' (E ∪ {1, -1})) \ {1, -1}) ∪ {1, -1})) \ {1, -1} :=
    hz₂ (triRot z) htz_mem₁ htz_ne
  have him₀ : -1 < z.im :=
    lemIfSqrt3AndNotSplittableByAStripThenHalfPlane hE hSqrt3 hNotStrip₀ z hzE
  have him₁ : -1 < (triRot z).im :=
    lemIfSqrt3AndNotSplittableByAStripThenHalfPlane hE₁ hSqrt3₁ hNotStrip₁ (triRot z) htz_mem₁
  have him₂ : -1 < (triRot (triRot z)).im :=
    lemIfSqrt3AndNotSplittableByAStripThenHalfPlane hE₂ hSqrt3₂ hNotStrip₂
      (triRot (triRot z)) httz_mem₂
  rcases mem_omegaSet_or_dist_sqrt3I_lt_two_of_triangle him₀ him₁ him₂ with hOm | hlt
  · exact Set.disjoint_left.mp hEOm hzE hOm
  · linarith [hEPair hzE hSqrt3 hz_ne]

/-- Conjugate counterpart of `splittable_embedWithPmOneInfty_of_sqrt3I_mem`: if `E ⊆ ℂ` is a
distinguished set containing `-((√3 : ℂ) * Complex.I)`, then `embedWithPmOneInfty E` is
splittable. -/
theorem splittable_embedWithPmOneInfty_of_neg_sqrt3I_mem {E : Set ℂ}
    (hE : IsDistinguished E) (hNegSqrt3 : -((√3 : ℂ) * Complex.I) ∈ E) :
    IsSplittable (embedWithPmOneInfty E) := by
  obtain ⟨hEcard, hEOm, hEPair⟩ := (isDistinguished_def E).mp hE
  let E' : Set ℂ := (fun z : ℂ ↦ conj z) '' E
  have hconj_inj : Function.Injective (fun z : ℂ ↦ conj z) := (starRingEnd ℂ).injective
  have hE' : IsDistinguished E' := by
    refine (isDistinguished_def E').mpr ⟨?_, ?_, ?_⟩
    · rw [hconj_inj.encard_image, hEcard]
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hzE, rfl⟩ hOm
      apply Set.disjoint_left.mp hEOm hzE
      rw [mem_omegaSet] at hOm ⊢
      rcases hOm with h1 | hm1
      · left
        have heq : conj z - 1 = conj (z - 1) := by simp
        rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at h1
      · right
        have heq : conj z - (-1) = conj (z - (-1)) := by simp
        rwa [dist_eq_norm, heq, Complex.norm_conj, ← dist_eq_norm] at hm1
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
      have hd : dist (conj z₁) (conj z₂) = dist z₁ z₂ := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
      rw [hd]
      exact hEPair hz₁ hz₂ (fun h ↦ hne (congrArg _ h))
  have hSqrt3' : (√3 : ℂ) * Complex.I ∈ E' :=
    ⟨-((√3 : ℂ) * Complex.I), hNegSqrt3, by simp⟩
  have hEmbEq : conjOnePoint '' embedWithPmOneInfty E = embedWithPmOneInfty E' := by
    ext x; induction x using OnePoint.rec with
    | infty =>
      simp only [infty_mem_embedWithPmOneInfty, Set.mem_image, iff_true]
      exact ⟨∞, infty_mem_embedWithPmOneInfty E, conjOnePoint_infty⟩
    | coe w =>
      rw [mem_embedWithPmOneInfty_coe]
      constructor
      · rintro ⟨y, hy, hyw⟩
        induction y using OnePoint.rec with
        | infty =>
          rw [conjOnePoint_infty] at hyw
          exact (OnePoint.coe_ne_infty w hyw.symm).elim
        | coe z =>
          rw [conjOnePoint_coe] at hyw
          obtain rfl := OnePoint.coe_injective hyw
          rw [mem_embedWithPmOneInfty_coe] at hy
          rcases hy with hzE | rfl | rfl
          · exact Or.inl ⟨z, hzE, rfl⟩
          · exact Or.inr (Or.inl (by simp))
          · exact Or.inr (Or.inr (by simp))
      · rintro (⟨z, hzE, rfl⟩ | rfl | rfl)
        · exact ⟨(z : OnePoint ℂ), (mem_embedWithPmOneInfty_coe E z).mpr (Or.inl hzE),
            conjOnePoint_coe z⟩
        · exact ⟨((1 : ℂ) : OnePoint ℂ),
            (mem_embedWithPmOneInfty_coe E 1).mpr (Or.inr (Or.inl rfl)), by simp⟩
        · exact ⟨((-1 : ℂ) : OnePoint ℂ),
            (mem_embedWithPmOneInfty_coe E (-1)).mpr (Or.inr (Or.inr rfl)), by simp⟩
  exact (isSplittable_conjOnePoint_iff (embedWithPmOneInfty E)).mpr
    (hEmbEq ▸ splittable_embedWithPmOneInfty_of_sqrt3I_mem hE' hSqrt3')

/-- Witness verifying the Lemma 5.8 line-980 arithmetic typo: the displayed quotient equals `-1`
rather than `1`. -/
theorem lemIfSqrt3AndNotSplittableByAStripThenHalfPlane_line980_witness :
    ((3 + 2 * √3) - (1 + √3) * (2 + 2 * √3)) / (5 + 2 * √3) = -1 := by
  have hden : 5 + 2 * √3 ≠ 0 := by positivity
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hden]
  linear_combination -2 * hs2

end

end Papers.arxiv_2604_00351

end
