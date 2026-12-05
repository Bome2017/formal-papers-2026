module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kurnosenko, "Apollonius problem in
   terms of oriented circles", arXiv:2601.05795, https://arxiv.org/abs/2601.05795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05795.Defs

/-!
# Radical Center and the Apollonius Problem for Three Lines

Formalization of the radical axis and radical center of three oriented circles, together with the
complete theory of the oriented and classical non-oriented Apollonius problem for three straight
lines in Alexey Kurnosenko, *"Apollonius problem in terms of oriented circles"*
(`arXiv:2601.05795v1`), proved under standard Lean axioms.

## Main declarations

* **Radical center**:
  - `Papers.arxiv_2601_05795.radicalCenter_mem_radicalAxis_fst_snd`,
    `Papers.arxiv_2601_05795.radicalCenter_mem_radicalAxis_snd_thd`,
    `Papers.arxiv_2601_05795.radicalCenter_mem_radicalAxis_thd_fst`: membership of
    `radicalCenter C₁ C₂ C₃` in each defined pairwise `OrientedCircle.radicalAxis`.
  - `Papers.arxiv_2601_05795.radicalCenter_power_eq`: when `C₁, C₂, C₃` are proper circles
    (`aᵢ ≠ 0`) with `Δ₄ ≠ 0`, `Cᵢ.toSphere.power (radicalCenter C₁ C₂ C₃) = 4 U / Δ₄²`.
  - `Papers.arxiv_2601_05795.eq_radicalCenter_of_mul_eval_eq`,
    `Papers.arxiv_2601_05795.eq_radicalCenter_of_mem_three_radicalAxes`,
    `Papers.arxiv_2601_05795.eq_radicalCenter_of_mem_two_radicalAxes`: uniqueness of the
    radical center as the common point of the pairwise radical axes when `Δ₄ ≠ 0`.
* **Apollonius problem for three lines**:
  - `Papers.arxiv_2601_05795.deltaBC_sq_eq_of_lines` (`Δ_{bc}² = 16 Q₁ Q₂ Q₃`) and
    `Papers.arxiv_2601_05795.deltaBC_eq_zero_iff_of_lines` (`Δ_{bc} = 0` iff two of the three
    lines are parallel and equally directed).
  - `Papers.arxiv_2601_05795.threeLinesSystem_equiv`,
    `Papers.arxiv_2601_05795.threeLinesSolution`,
    `Papers.arxiv_2601_05795.threeLinesSolution_center`, and
    `Papers.arxiv_2601_05795.threeLines_apollonius_iff`: explicit closed-form solution, center
    formula, and uniqueness when `Δ₁ ≠ 0` and `Δ_{bc} ≠ 0`, plus non-existence when exactly one
    of `Δ₁, Δ_{bc}` vanishes and full `∃!` characterization `existsUnique_threeLines_iff`.
* **Line intersections, concurrency, triangle area, and four classical solutions**:
  - `Papers.arxiv_2601_05795.lineInter` and
    `Papers.arxiv_2601_05795.exists_common_point_of_lines_iff`: pairwise line intersection and
    equivalence `Δ₁ = 0 ↔ ∃ p, p ∈ C₁ ∧ p ∈ C₂ ∧ p ∈ C₃` when `Δ_{bc} ≠ 0`.
  - `Papers.arxiv_2601_05795.threeLines_triangle_area` and
    `Papers.arxiv_2601_05795.threeLines_triangle_area_ofLinePointAngle`: area of the triangle
    bounded by three pairwise non-parallel lines.
  - `Papers.arxiv_2601_05795.threeLines_nonoriented_four_solutions`: the four reversals
    `(C₁, C₂, C₃)`, `(-C₁, C₂, C₃)`, `(C₁, -C₂, C₃)`, `(C₁, C₂, -C₃)` yield four pairwise distinct
    underlying Euclidean circles (incircle and three excircles) exhausting all unoriented tangent
    circles.

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Classical incircle and three excircles for three non-parallel lines: lines 663–666.
  - Radical axis and radical center `\eqref{RadC}`: lines 1099–1128.
  - Linear tangency system `\eqref{sys3}` and solution for three lines `\eqref{3lines}`,
    `\eqref{O000}`, `Δ_{bc}² = 16 Q₁ Q₂ Q₃`, concurrency, and triangle area: lines 1287–1397.

## Formalization Notes

* In `ApolRE.tex:1394` (`arXiv:2601.05795v1`), the area of the triangle bounded by three lines is
  printed as `S = Δ₁² / (4 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)` instead of
  `S = Δ₁² / (8 |sin Ψ₁ sin Ψ₂ sin Ψ₃|)` (missing the factor `1/2` of triangle area relative to
  the parallelogram determinant; verified on a concrete `3-4-5` right triangle in
  `threeLines_triangle_area_errata_witness`, where `S = 3/2` while the denominator `4` gives `3`).
* In `ApolRE.tex:1121–1123` (`arXiv:2601.05795v1`), the prose defines the radical center of three
  circles (allowing lines) as the intersection of *any two* radical axes. When `C₂` is a straight
  line (`a₂ = 0`) and `C₁, C₃` are proper circles (`a₁ ≠ 0, a₃ ≠ 0`) with `Δ₄ ≠ 0`, the radical
  axes of `(C₁, C₂)` and `(C₂, C₃)` both coincide as point sets with `C₂` itself; uniqueness holds
  upon intersecting all three radical axes (`eq_radicalCenter_of_mem_three_radicalAxes`) or two
  radical axes sharing a proper circle `C₂.a ≠ 0` (`eq_radicalCenter_of_mem_two_radicalAxes`).
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 1: Radical Axis and Radical Center -/

section RadicalCenter

/-- Cyclic permutation of `(C₁, C₂, C₃)` preserves `radicalCenter`. -/
theorem radicalCenter_cycle (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₂ C₃ C₁ = radicalCenter C₁ C₂ C₃ := by
  ext i
  fin_cases i <;> simp [delta2_cycle, delta3_cycle, delta4_cycle]

/-- Swapping `C₁` and `C₂` preserves `radicalCenter`. -/
theorem radicalCenter_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₂ C₁ C₃ = radicalCenter C₁ C₂ C₃ := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, radicalCenter_apply_zero,
      radicalCenter_apply_one]
  · rw [delta2_swap12, delta4_swap12, neg_div_neg_eq]
  · rw [delta3_swap12, delta4_swap12, neg_div_neg_eq]

/-- Reversing `C₁` preserves `radicalCenter`. -/
@[simp]
theorem radicalCenter_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter (-C₁) C₂ C₃ = radicalCenter C₁ C₂ C₃ := by
  ext i
  fin_cases i <;> simp [neg_div_neg_eq]

/-- Reversing `C₂` preserves `radicalCenter`. -/
@[simp]
theorem radicalCenter_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₁ (-C₂) C₃ = radicalCenter C₁ C₂ C₃ := by
  ext i
  fin_cases i <;> simp [neg_div_neg_eq]

/-- Reversing `C₃` preserves `radicalCenter`. -/
@[simp]
theorem radicalCenter_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₁ C₂ (-C₃) = radicalCenter C₁ C₂ C₃ := by
  ext i
  fin_cases i <;> simp [neg_div_neg_eq]

/-- Weighted evaluation identity `a₁ N₂ - a₂ N₁ = 0` at `radicalCenter C₁ C₂ C₃` when `Δ₄ ≠ 0`. -/
theorem mul_eval_radicalCenter_fst_snd {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₁.a * C₂.eval (radicalCenter C₁ C₂ C₃) = C₂.a * C₁.eval (radicalCenter C₁ C₂ C₃) := by
  rw [eval_radicalCenter_fst hd4, eval_radicalCenter_snd hd4]
  ring

/-- Weighted evaluation identity `a₂ N₃ - a₃ N₂ = 0` at `radicalCenter C₁ C₂ C₃` when `Δ₄ ≠ 0`. -/
theorem mul_eval_radicalCenter_snd_thd {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₂.a * C₃.eval (radicalCenter C₁ C₂ C₃) = C₃.a * C₂.eval (radicalCenter C₁ C₂ C₃) := by
  rw [eval_radicalCenter_snd hd4, eval_radicalCenter_thd hd4]
  ring

/-- Weighted evaluation identity `a₃ N₁ - a₁ N₃ = 0` at `radicalCenter C₁ C₂ C₃` when `Δ₄ ≠ 0`. -/
theorem mul_eval_radicalCenter_thd_fst {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₃.a * C₁.eval (radicalCenter C₁ C₂ C₃) = C₁.a * C₃.eval (radicalCenter C₁ C₂ C₃) := by
  rw [eval_radicalCenter_thd hd4, eval_radicalCenter_fst hd4]
  ring

private lemma mem_radicalAxis_iff_mul_eval_eq {C₁ C₂ : OrientedCircle}
    (hpos : 0 < radAxisNormSq C₁ C₂) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ radicalAxis C₁ C₂ hpos ↔ C₁.a * C₂.eval p = C₂.a * C₁.eval p := by
  rw [mem_iff_eval_eq_zero, eval_radicalAxis, div_eq_zero_iff]
  have hsqrt : Real.sqrt (radAxisNormSq C₁ C₂) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp [hsqrt, sub_eq_zero]

/-- When `Δ₄ ≠ 0` and the radical axis of `(C₁, C₂)` is defined, `radicalCenter C₁ C₂ C₃` lies on
`radicalAxis C₁ C₂ hpos`. -/
theorem radicalCenter_mem_radicalAxis_fst_snd {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hpos : 0 < radAxisNormSq C₁ C₂) :
    radicalCenter C₁ C₂ C₃ ∈ radicalAxis C₁ C₂ hpos :=
  (mem_radicalAxis_iff_mul_eval_eq hpos _).mpr (mul_eval_radicalCenter_fst_snd hd4)

/-- When `Δ₄ ≠ 0` and the radical axis of `(C₂, C₃)` is defined, `radicalCenter C₁ C₂ C₃` lies on
`radicalAxis C₂ C₃ hpos`. -/
theorem radicalCenter_mem_radicalAxis_snd_thd {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hpos : 0 < radAxisNormSq C₂ C₃) :
    radicalCenter C₁ C₂ C₃ ∈ radicalAxis C₂ C₃ hpos :=
  (mem_radicalAxis_iff_mul_eval_eq hpos _).mpr (mul_eval_radicalCenter_snd_thd hd4)

/-- When `Δ₄ ≠ 0` and the radical axis of `(C₃, C₁)` is defined, `radicalCenter C₁ C₂ C₃` lies on
`radicalAxis C₃ C₁ hpos`. -/
theorem radicalCenter_mem_radicalAxis_thd_fst {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hpos : 0 < radAxisNormSq C₃ C₁) :
    radicalCenter C₁ C₂ C₃ ∈ radicalAxis C₃ C₁ hpos :=
  (mem_radicalAxis_iff_mul_eval_eq hpos _).mpr (mul_eval_radicalCenter_thd_fst hd4)

/-- Power of `radicalCenter C₁ C₂ C₃` with respect to `C₁.toSphere` when `C₁.a ≠ 0` and
`Δ₄ ≠ 0`. -/
theorem radicalCenter_power_fst {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a ≠ 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₁.toSphere.power (radicalCenter C₁ C₂ C₃) =
      4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have hev := eval_radicalCenter_fst hd4
  rw [eval_eq_curvature_mul_power ha₁] at hev
  apply mul_left_cancel₀ ha₁
  rw [hev]
  ring

/-- Power of `radicalCenter C₁ C₂ C₃` with respect to `C₂.toSphere` when `C₂.a ≠ 0` and
`Δ₄ ≠ 0`. -/
theorem radicalCenter_power_snd {C₁ C₂ C₃ : OrientedCircle} (ha₂ : C₂.a ≠ 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₂.toSphere.power (radicalCenter C₁ C₂ C₃) =
      4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have h := radicalCenter_power_fst (C₁ := C₂) (C₂ := C₃) (C₃ := C₁) ha₂
    (by rwa [delta4_cycle])
  rwa [radicalCenter_cycle, tripleU_cycle, delta4_cycle] at h

/-- Power of `radicalCenter C₁ C₂ C₃` with respect to `C₃.toSphere` when `C₃.a ≠ 0` and
`Δ₄ ≠ 0`. -/
theorem radicalCenter_power_thd {C₁ C₂ C₃ : OrientedCircle} (ha₃ : C₃.a ≠ 0)
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₃.toSphere.power (radicalCenter C₁ C₂ C₃) =
      4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have h := radicalCenter_power_snd (C₁ := C₂) (C₂ := C₃) (C₃ := C₁) ha₃
    (by rwa [delta4_cycle])
  rwa [radicalCenter_cycle, tripleU_cycle, delta4_cycle] at h

/-- For three proper circles (`a₁ ≠ 0`, `a₂ ≠ 0`, `a₃ ≠ 0`) with `Δ₄ ≠ 0`, `radicalCenter` has
the common power `4 U / Δ₄²` with respect to all three underlying Euclidean circles. -/
theorem radicalCenter_power_eq {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0)
    (ha₃ : C₃.a ≠ 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₁.toSphere.power (radicalCenter C₁ C₂ C₃) = 4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 ∧
      C₂.toSphere.power (radicalCenter C₁ C₂ C₃) = 4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 ∧
      C₃.toSphere.power (radicalCenter C₁ C₂ C₃) = 4 * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 :=
  ⟨radicalCenter_power_fst ha₁ hd4, radicalCenter_power_snd ha₂ hd4,
    radicalCenter_power_thd ha₃ hd4⟩

private lemma exists_common_eval_ratio_of_mul_eval_eq {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) {p : EuclideanSpace ℝ (Fin 2)}
    (h12 : C₁.a * C₂.eval p = C₂.a * C₁.eval p)
    (h23 : C₂.a * C₃.eval p = C₃.a * C₂.eval p)
    (h31 : C₃.a * C₁.eval p = C₁.a * C₃.eval p) :
    ∃ t : ℝ, C₁.eval p = C₁.a * t ∧ C₂.eval p = C₂.a * t ∧ C₃.eval p = C₃.a * t := by
  have hne : C₁.a ≠ 0 ∨ C₂.a ≠ 0 ∨ C₃.a ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3⟩
    apply hd4
    rw [delta4_eq, h1, h2, h3]
    ring
  rcases hne with ha₁ | ha₂ | ha₃
  · refine ⟨C₁.eval p / C₁.a, (mul_div_cancel₀ _ ha₁).symm, ?_, ?_⟩
    · apply mul_left_cancel₀ ha₁
      rw [h12, mul_left_comm, mul_div_cancel₀ _ ha₁]
    · apply mul_left_cancel₀ ha₁
      rw [← h31, mul_left_comm, mul_div_cancel₀ _ ha₁]
  · refine ⟨C₂.eval p / C₂.a, ?_, (mul_div_cancel₀ _ ha₂).symm, ?_⟩
    · apply mul_left_cancel₀ ha₂
      rw [← h12, mul_left_comm, mul_div_cancel₀ _ ha₂]
    · apply mul_left_cancel₀ ha₂
      rw [h23, mul_left_comm, mul_div_cancel₀ _ ha₂]
  · refine ⟨C₃.eval p / C₃.a, ?_, ?_, (mul_div_cancel₀ _ ha₃).symm⟩
    · apply mul_left_cancel₀ ha₃
      rw [h31, mul_left_comm, mul_div_cancel₀ _ ha₃]
    · apply mul_left_cancel₀ ha₃
      rw [← h23, mul_left_comm, mul_div_cancel₀ _ ha₃]

/-- Uniqueness of the radical center: if `Δ₄ ≠ 0` and `p` satisfies all three radical-axis
equations `aᵢ Nⱼ(p) = aⱼ Nᵢ(p)`, then `p = radicalCenter C₁ C₂ C₃`. -/
theorem eq_radicalCenter_of_mul_eval_eq {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)}
    (h12 : C₁.a * C₂.eval p = C₂.a * C₁.eval p)
    (h23 : C₂.a * C₃.eval p = C₃.a * C₂.eval p)
    (h31 : C₃.a * C₁.eval p = C₁.a * C₃.eval p) :
    p = radicalCenter C₁ C₂ C₃ := by
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := exists_common_eval_ratio_of_mul_eval_eq hd4 h12 h23 h31
  rw [eval_def] at ht₁ ht₂ ht₃
  have hx : 2 * delta4 C₁ C₂ C₃ * p 0 = -2 * delta2 C₁ C₂ C₃ := by
    rw [delta4_eq, delta2_eq]
    linear_combination
      -(C₂.a * C₃.c - C₃.a * C₂.c) * ht₁ +
      (C₁.a * C₃.c - C₃.a * C₁.c) * ht₂ -
      (C₁.a * C₂.c - C₂.a * C₁.c) * ht₃
  have hy : 2 * delta4 C₁ C₂ C₃ * p 1 = -2 * delta3 C₁ C₂ C₃ := by
    rw [delta4_eq, delta3_eq]
    linear_combination
      (C₂.a * C₃.b - C₃.a * C₂.b) * ht₁ -
      (C₁.a * C₃.b - C₃.a * C₁.b) * ht₂ +
      (C₁.a * C₂.b - C₂.a * C₁.b) * ht₃
  ext i
  fin_cases i
  · change p 0 = radicalCenter C₁ C₂ C₃ 0
    rw [radicalCenter_apply_zero, ← neg_div, eq_div_iff hd4]
    linarith
  · change p 1 = radicalCenter C₁ C₂ C₃ 1
    rw [radicalCenter_apply_one, ← neg_div, eq_div_iff hd4]
    linarith

/-- Characterization of `radicalCenter C₁ C₂ C₃` by the three pairwise radical-axis equations when
`Δ₄ ≠ 0`. -/
theorem mul_eval_eq_iff_eq_radicalCenter {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (C₁.a * C₂.eval p = C₂.a * C₁.eval p ∧
      C₂.a * C₃.eval p = C₃.a * C₂.eval p ∧
      C₃.a * C₁.eval p = C₁.a * C₃.eval p) ↔
      p = radicalCenter C₁ C₂ C₃ := by
  constructor
  · rintro ⟨h12, h23, h31⟩
    exact eq_radicalCenter_of_mul_eval_eq hd4 h12 h23 h31
  · rintro rfl
    exact ⟨mul_eval_radicalCenter_fst_snd hd4, mul_eval_radicalCenter_snd_thd hd4,
      mul_eval_radicalCenter_thd_fst hd4⟩

/-- When `Δ₄ ≠ 0` and all three pairwise radical axes are defined, `radicalCenter C₁ C₂ C₃` is
their unique common point. -/
theorem eq_radicalCenter_of_mem_three_radicalAxes {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (h12 : 0 < radAxisNormSq C₁ C₂) (h23 : 0 < radAxisNormSq C₂ C₃)
    (h31 : 0 < radAxisNormSq C₃ C₁) {p : EuclideanSpace ℝ (Fin 2)}
    (hp12 : p ∈ radicalAxis C₁ C₂ h12) (hp23 : p ∈ radicalAxis C₂ C₃ h23)
    (hp31 : p ∈ radicalAxis C₃ C₁ h31) :
    p = radicalCenter C₁ C₂ C₃ :=
  eq_radicalCenter_of_mul_eval_eq hd4
    ((mem_radicalAxis_iff_mul_eval_eq h12 p).mp hp12)
    ((mem_radicalAxis_iff_mul_eval_eq h23 p).mp hp23)
    ((mem_radicalAxis_iff_mul_eval_eq h31 p).mp hp31)

/-- When `Δ₄ ≠ 0` and `C₂` is a proper circle (`C₂.a ≠ 0`), intersecting the two radical axes
`radicalAxis C₁ C₂` and `radicalAxis C₂ C₃` uniquely determines `radicalCenter C₁ C₂ C₃`. -/
theorem eq_radicalCenter_of_mem_two_radicalAxes {C₁ C₂ C₃ : OrientedCircle}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (ha₂ : C₂.a ≠ 0)
    (h12 : 0 < radAxisNormSq C₁ C₂) (h23 : 0 < radAxisNormSq C₂ C₃)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp12 : p ∈ radicalAxis C₁ C₂ h12) (hp23 : p ∈ radicalAxis C₂ C₃ h23) :
    p = radicalCenter C₁ C₂ C₃ := by
  have he12 := (mem_radicalAxis_iff_mul_eval_eq h12 p).mp hp12
  have he23 := (mem_radicalAxis_iff_mul_eval_eq h23 p).mp hp23
  have he31 : C₃.a * C₁.eval p = C₁.a * C₃.eval p := by
    apply mul_left_cancel₀ ha₂
    linear_combination -C₃.a * he12 - C₁.a * he23
  exact eq_radicalCenter_of_mul_eval_eq hd4 he12 he23 he31

end RadicalCenter

/-! ### Section 2: Apollonius Problem for Three Straight Lines -/

section ThreeLines

/-- Lagrange identity for two oriented straight lines (`a₁ = a₂ = 0`):
`(b₁ c₂ - b₂ c₁)² = 4 Q₁₂ (1 - Q₁₂)`. -/
theorem lineCross_sq_eq_inversiveInvariant {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) :
    (C₁.b * C₂.c - C₂.b * C₁.c) ^ 2 =
      4 * inversiveInvariant C₁ C₂ * (1 - inversiveInvariant C₁ C₂) := by
  have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by linear_combination C₁.norm_eq + C₁.d * ha₁
  have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by linear_combination C₂.norm_eq + C₂.d * ha₂
  have hdot : C₁.b * C₂.b + C₁.c * C₂.c = 1 - 2 * inversiveInvariant C₁ C₂ := by
    linarith [two_mul_inversiveInvariant_of_lines ha₁ ha₂]
  have hlag : (C₁.b * C₂.c - C₂.b * C₁.c) ^ 2 =
      (C₁.b ^ 2 + C₁.c ^ 2) * (C₂.b ^ 2 + C₂.c ^ 2) - (C₁.b * C₂.b + C₁.c * C₂.c) ^ 2 := by ring
  rw [hlag, hn₁, hn₂, hdot]
  ring

private lemma norm_sub_sq_eq_four_mul_inversiveInvariant {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) :
    (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 4 * inversiveInvariant C₁ C₂ := by
  have hn₁ := C₁.norm_eq
  have hn₂ := C₂.norm_eq
  have hQ := two_mul_inversiveInvariant_of_lines ha₁ ha₂
  linear_combination hn₁ + hn₂ + C₁.d * ha₁ + C₂.d * ha₂ - 2 * hQ

/-- Two oriented straight lines are oriented-tangent (`Q = 0`) if and only if they are parallel
and equally directed (`(b₁, c₁) = (b₂, c₂)`). -/
theorem isTangent_of_lines_iff {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) :
    IsTangent C₁ C₂ ↔ C₁.b = C₂.b ∧ C₁.c = C₂.c := by
  rw [isTangent_iff]
  have hsq := norm_sub_sq_eq_four_mul_inversiveInvariant ha₁ ha₂
  constructor
  · intro hQ
    rw [hQ, mul_zero] at hsq
    exact ⟨by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)],
      by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]⟩
  · rintro ⟨hb, hc⟩
    rw [hb, hc] at hsq
    linarith

/-- Two oriented straight lines are counter-tangent (`Q = 1`) if and only if they are parallel and
oppositely directed (`(b₁, c₁) = -(b₂, c₂)`). -/
theorem isCounterTangent_of_lines_iff {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) :
    IsCounterTangent C₁ C₂ ↔ C₁.b = -C₂.b ∧ C₁.c = -C₂.c := by
  rw [isCounterTangent_iff_isTangent_neg_right,
    isTangent_of_lines_iff ha₁ (by rw [neg_a, ha₂, neg_zero]), neg_b, neg_c]

/-- For two oriented straight lines (`a₁ = a₂ = 0`), `0 < Q₁₂ < 1` holds if and only if the lines
are non-parallel (`b₁ c₂ - b₂ c₁ ≠ 0`). -/
theorem inversiveInvariant_mem_Ioo_iff_lineCross_ne_zero {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) :
    0 < inversiveInvariant C₁ C₂ ∧ inversiveInvariant C₁ C₂ < 1 ↔
      C₁.b * C₂.c - C₂.b * C₁.c ≠ 0 := by
  have hsq := lineCross_sq_eq_inversiveInvariant ha₁ ha₂
  have hge : 0 ≤ inversiveInvariant C₁ C₂ := by
    have h1 := norm_sub_sq_eq_four_mul_inversiveInvariant ha₁ ha₂
    nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
  have hle : inversiveInvariant C₁ C₂ ≤ 1 := by
    have h2 := norm_sub_sq_eq_four_mul_inversiveInvariant ha₁ (C₂ := -C₂)
      (by rw [neg_a, ha₂, neg_zero])
    rw [inversiveInvariant_neg_right] at h2
    nlinarith [sq_nonneg (C₁.b - (-C₂).b), sq_nonneg (C₁.c - (-C₂).c)]
  constructor
  · rintro ⟨hgt, hlt⟩ hzero
    rw [hzero] at hsq
    nlinarith
  · intro hne
    have hpos : 0 < (C₁.b * C₂.c - C₂.b * C₁.c) ^ 2 := sq_pos_of_ne_zero hne
    rw [hsq] at hpos
    constructor <;> nlinarith

/-- For three oriented straight lines (`a₁ = a₂ = a₃ = 0`), `Δ_{bc}² = 16 Q₁ Q₂ Q₃`. -/
theorem deltaBC_sq_eq_of_lines {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (ha₃ : C₃.a = 0) :
    deltaBC C₁ C₂ C₃ ^ 2 =
      16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ := by
  have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by linear_combination C₁.norm_eq + C₁.d * ha₁
  have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by linear_combination C₂.norm_eq + C₂.d * ha₂
  have hn₃ : C₃.b ^ 2 + C₃.c ^ 2 = 1 := by linear_combination C₃.norm_eq + C₃.d * ha₃
  have hd12 : C₁.b * C₂.b + C₁.c * C₂.c = 1 - 2 * inversiveInvariant C₁ C₂ := by
    linarith [two_mul_inversiveInvariant_of_lines ha₁ ha₂]
  have hd23 : C₂.b * C₃.b + C₂.c * C₃.c = 1 - 2 * inversiveInvariant C₂ C₃ := by
    linarith [two_mul_inversiveInvariant_of_lines ha₂ ha₃]
  have hd31 : C₃.b * C₁.b + C₃.c * C₁.c = 1 - 2 * inversiveInvariant C₃ C₁ := by
    linarith [two_mul_inversiveInvariant_of_lines ha₃ ha₁]
  have hpoly : -deltaBC C₁ C₂ C₃ ^ 2 =
      (C₁.b ^ 2 + C₁.c ^ 2 - 1) * ((C₂.b ^ 2 + C₂.c ^ 2 - 1) * (C₃.b ^ 2 + C₃.c ^ 2 - 1) -
        (C₂.b * C₃.b + C₂.c * C₃.c - 1) ^ 2) -
      (C₁.b * C₂.b + C₁.c * C₂.c - 1) *
        ((C₁.b * C₂.b + C₁.c * C₂.c - 1) * (C₃.b ^ 2 + C₃.c ^ 2 - 1) -
          (C₂.b * C₃.b + C₂.c * C₃.c - 1) * (C₃.b * C₁.b + C₃.c * C₁.c - 1)) +
      (C₃.b * C₁.b + C₃.c * C₁.c - 1) *
        ((C₁.b * C₂.b + C₁.c * C₂.c - 1) * (C₂.b * C₃.b + C₂.c * C₃.c - 1) -
          (C₂.b ^ 2 + C₂.c ^ 2 - 1) * (C₃.b * C₁.b + C₃.c * C₁.c - 1)) := by
    rw [deltaBC_eq]
    ring
  rw [hn₁, hn₂, hn₃, hd12, hd23, hd31] at hpoly
  linear_combination -hpoly

/-- For three oriented straight lines, `Δ_{bc} = 0` holds if and only if at least two of the lines
are parallel and equally directed (`IsTangent`). -/
theorem deltaBC_eq_zero_iff_of_lines {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) :
    deltaBC C₁ C₂ C₃ = 0 ↔
      IsTangent C₁ C₂ ∨ IsTangent C₂ C₃ ∨ IsTangent C₃ C₁ := by
  have hsq := deltaBC_sq_eq_of_lines ha₁ ha₂ ha₃
  rw [← sq_eq_zero_iff, hsq]
  simp only [mul_eq_zero, isTangent_iff, OfNat.ofNat_ne_zero, false_or]
  tauto

/-- Linear form of oriented tangency `IsTangent C₀ C₁`:
`2 b₁ b₀ + 2 c₁ c₀ - a₁ d₀ - d₁ a₀ = 2`. -/
theorem isTangent_iff_linear_eq (C₀ C₁ : OrientedCircle) :
    IsTangent C₀ C₁ ↔
      2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.a * C₀.d - C₁.d * C₀.a = 2 := by
  rw [isTangent_iff, inversiveInvariant_def]
  constructor <;> intro h <;> linarith

/-- Linear form of oriented tangency to an oriented line `C₁` (`C₁.a = 0`):
`2 b₁ b₀ + 2 c₁ c₀ - d₁ a₀ = 2`. -/
theorem isTangent_of_line_right_iff {C₀ C₁ : OrientedCircle} (ha₁ : C₁.a = 0) :
    IsTangent C₀ C₁ ↔ 2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.d * C₀.a = 2 := by
  rw [isTangent_iff_linear_eq, ha₁, zero_mul, sub_zero]

/-- Equivalence between simultaneous oriented tangency of `C₀` to three lines `C₁, C₂, C₃`
(`a₁ = a₂ = a₃ = 0`) and the `3×3` linear system `2 bᵢ b₀ + 2 cᵢ c₀ - dᵢ a₀ = 2`. -/
theorem threeLinesSystem_equiv {C₀ C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (ha₃ : C₃.a = 0) :
    (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
      (2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.d * C₀.a = 2) ∧
        (2 * C₂.b * C₀.b + 2 * C₂.c * C₀.c - C₂.d * C₀.a = 2) ∧
        (2 * C₃.b * C₀.b + 2 * C₃.c * C₀.c - C₃.d * C₀.a = 2) := by
  rw [isTangent_of_line_right_iff ha₁, isTangent_of_line_right_iff ha₂,
    isTangent_of_line_right_iff ha₃]

private lemma threeLines_cramer_coeffs {C₀ C₁ C₂ C₃ : OrientedCircle}
    (h1 : 2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.d * C₀.a = 2)
    (h2 : 2 * C₂.b * C₀.b + 2 * C₂.c * C₀.c - C₂.d * C₀.a = 2)
    (h3 : 2 * C₃.b * C₀.b + 2 * C₃.c * C₀.c - C₃.d * C₀.a = 2) :
    delta1 C₁ C₂ C₃ * C₀.a = 2 * deltaBC C₁ C₂ C₃ ∧
      delta1 C₁ C₂ C₃ * C₀.b = -deltaCD C₁ C₂ C₃ ∧
      delta1 C₁ C₂ C₃ * C₀.c = deltaBD C₁ C₂ C₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [delta1_eq, deltaBC_eq]
    linear_combination
      (C₂.b * C₃.c - C₃.b * C₂.c) * h1 -
      (C₁.b * C₃.c - C₃.b * C₁.c) * h2 +
      (C₁.b * C₂.c - C₂.b * C₁.c) * h3
  · rw [delta1_eq, deltaCD_eq]
    linear_combination
      (-(C₂.c * C₃.d - C₃.c * C₂.d) * h1 +
       (C₁.c * C₃.d - C₃.c * C₁.d) * h2 -
       (C₁.c * C₂.d - C₂.c * C₁.d) * h3) / 2
  · rw [delta1_eq, deltaBD_eq]
    linear_combination
      ((C₂.b * C₃.d - C₃.b * C₂.d) * h1 -
       (C₁.b * C₃.d - C₃.b * C₁.d) * h2 +
       (C₁.b * C₂.d - C₂.b * C₁.d) * h3) / 2

/-- Normalization identity `b₀² + c₀² - a₀ d₀ = 1` for the coefficients of
`threeLinesSolution`. -/
theorem threeLinesSolution_norm {C₁ C₂ C₃ : OrientedCircle} (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 +
      (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 -
      (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃) *
        (((-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 +
            (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 - 1) /
          (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃)) = 1 := by
  have ha₀ : 2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hbc) hd1
  rw [mul_div_cancel₀ _ ha₀]
  ring

/-- The unique oriented Apollonius circle tangent to three oriented straight lines `(C₁, C₂, C₃)`
when `Δ₁ ≠ 0` and `Δ_{bc} ≠ 0`, with coefficients `a₀ = 2 Δ_{bc} / Δ₁`, `b₀ = -Δ_{cd} / Δ₁`,
`c₀ = Δ_{bd} / Δ₁`, and `d₀ = (b₀² + c₀² - 1) / a₀`. -/
def threeLinesSolution (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) : OrientedCircle :=
  mkCoeffs
    (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
    (-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
    (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
    (((-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 +
        (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 - 1) /
      (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃))
    (threeLinesSolution_norm hd1 hbc)

/-- Definitional expansion of `threeLinesSolution` via `OrientedCircle.mkCoeffs`. -/
theorem threeLinesSolution_def (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    threeLinesSolution C₁ C₂ C₃ hd1 hbc =
      mkCoeffs
        (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
        (-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
        (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃)
        (((-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 +
            (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 - 1) /
          (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃))
        (threeLinesSolution_norm hd1 hbc) := by
  rfl

@[simp, grind =]
theorem threeLinesSolution_a (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).a = 2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
  rw [threeLinesSolution_def, mkCoeffs_a]

@[simp, grind =]
theorem threeLinesSolution_b (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).b = -deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
  rw [threeLinesSolution_def, mkCoeffs_b]

@[simp, grind =]
theorem threeLinesSolution_c (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).c = deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
  rw [threeLinesSolution_def, mkCoeffs_c]

@[simp, grind =]
theorem threeLinesSolution_d (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).d =
      ((-deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 +
          (deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃) ^ 2 - 1) /
        (2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃) := by
  rw [threeLinesSolution_def, mkCoeffs_d]

/-- Simplified rational formula `(Δ_{bd}² + Δ_{cd}² - Δ₁²) / (2 Δ₁ Δ_{bc})` for
`(threeLinesSolution C₁ C₂ C₃ hd1 hbc).d`. -/
theorem threeLinesSolution_d_eq (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).d =
      (deltaBD C₁ C₂ C₃ ^ 2 + deltaCD C₁ C₂ C₃ ^ 2 - delta1 C₁ C₂ C₃ ^ 2) /
        (2 * delta1 C₁ C₂ C₃ * deltaBC C₁ C₂ C₃) := by
  rw [threeLinesSolution_d]
  field_simp [hd1, hbc]
  ring

/-- The curvature `a₀ = 2 Δ_{bc} / Δ₁` of `threeLinesSolution` is nonzero. -/
theorem threeLinesSolution_a_ne_zero (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).a ≠ 0 := by
  rw [threeLinesSolution_a]
  exact div_ne_zero (mul_ne_zero two_ne_zero hbc) hd1

/-- Center `(Δ_{cd} / (2 Δ_{bc}), -Δ_{bd} / (2 Δ_{bc}))` of `threeLinesSolution`. -/
theorem threeLinesSolution_center (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).center =
      WithLp.toLp 2 ![deltaCD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃),
        -(deltaBD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃))] := by
  ext i
  fin_cases i
  · change (threeLinesSolution C₁ C₂ C₃ hd1 hbc).center 0 =
      deltaCD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃)
    rw [center_apply_zero, threeLinesSolution_a, threeLinesSolution_b]
    field_simp [hd1, hbc]
  · change (threeLinesSolution C₁ C₂ C₃ hd1 hbc).center 1 =
      -(deltaBD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃))
    rw [center_apply_one, threeLinesSolution_a, threeLinesSolution_c]
    field_simp [hd1, hbc]

/-- Euclidean radius `|Δ₁| / (2 |Δ_{bc}|)` of `threeLinesSolution`. -/
theorem threeLinesSolution_radius (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (threeLinesSolution C₁ C₂ C₃ hd1 hbc).toSphere.radius =
      |delta1 C₁ C₂ C₃| / (2 * |deltaBC C₁ C₂ C₃|) := by
  rw [toSphere_def, threeLinesSolution_a, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), inv_div]

/-- Simultaneously reversing all three lines reverses `threeLinesSolution`. -/
theorem threeLinesSolution_neg_all (C₁ C₂ C₃ : OrientedCircle) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0)
    (hd1' : delta1 (-C₁) (-C₂) (-C₃) ≠ 0) (hbc' : deltaBC (-C₁) (-C₂) (-C₃) ≠ 0) :
    threeLinesSolution (-C₁) (-C₂) (-C₃) hd1' hbc' = -threeLinesSolution C₁ C₂ C₃ hd1 hbc := by
  have hbc_eq : deltaBC (-C₁) (-C₂) (-C₃) = deltaBC C₁ C₂ C₃ := by
    rw [deltaBC_eq, deltaBC_eq]; simp
  have hbd_eq : deltaBD (-C₁) (-C₂) (-C₃) = deltaBD C₁ C₂ C₃ := by
    rw [deltaBD_eq, deltaBD_eq]; simp
  have hcd_eq : deltaCD (-C₁) (-C₂) (-C₃) = deltaCD C₁ C₂ C₃ := by
    rw [deltaCD_eq, deltaCD_eq]; simp
  have hd1_eq : delta1 (-C₁) (-C₂) (-C₃) = -delta1 C₁ C₂ C₃ := by simp
  apply ext_coeffs
  · rw [threeLinesSolution_a, neg_a, threeLinesSolution_a, hbc_eq, hd1_eq, div_neg]
  · rw [threeLinesSolution_b, neg_b, threeLinesSolution_b, hcd_eq, hd1_eq]
    field_simp [hd1]
  · rw [threeLinesSolution_c, neg_c, threeLinesSolution_c, hbd_eq, hd1_eq, div_neg]
  · rw [threeLinesSolution_d_eq, neg_d, threeLinesSolution_d_eq, hbc_eq, hbd_eq, hcd_eq, hd1_eq]
    field_simp [hd1, hbc]

private lemma delta_four_row_syzygy_fst (C₁ C₂ C₃ : OrientedCircle) :
    -C₁.b * deltaCD C₁ C₂ C₃ + C₁.c * deltaBD C₁ C₂ C₃ - C₁.d * deltaBC C₁ C₂ C₃ =
      delta1 C₁ C₂ C₃ := by
  rw [delta1_eq, deltaBC_eq, deltaBD_eq, deltaCD_eq]
  ring

/-- `threeLinesSolution C₁ C₂ C₃ hd1 hbc` is oriented-tangent to all three straight lines
`C₁, C₂, C₃`. -/
theorem threeLinesSolution_isTangent {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    IsTangent (threeLinesSolution C₁ C₂ C₃ hd1 hbc) C₁ ∧
      IsTangent (threeLinesSolution C₁ C₂ C₃ hd1 hbc) C₂ ∧
      IsTangent (threeLinesSolution C₁ C₂ C₃ hd1 hbc) C₃ := by
  rw [threeLinesSystem_equiv ha₁ ha₂ ha₃, threeLinesSolution_a, threeLinesSolution_b,
    threeLinesSolution_c]
  have hs₁ := delta_four_row_syzygy_fst C₁ C₂ C₃
  have hs₂ := delta_four_row_syzygy_fst C₂ C₃ C₁
  rw [deltaCD_cycle, deltaBD_cycle, deltaBC_cycle, delta1_cycle] at hs₂
  have hs₃ : -C₃.b * deltaCD C₁ C₂ C₃ + C₃.c * deltaBD C₁ C₂ C₃ - C₃.d * deltaBC C₁ C₂ C₃ =
      delta1 C₁ C₂ C₃ := by
    have h := delta_four_row_syzygy_fst C₃ C₁ C₂
    rwa [deltaCD_cycle, deltaBD_cycle, deltaBC_cycle, delta1_cycle,
      deltaCD_cycle, deltaBD_cycle, deltaBC_cycle, delta1_cycle] at h
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd1]; linarith [hs₁]
  · field_simp [hd1]; linarith [hs₂]
  · field_simp [hd1]; linarith [hs₃]

/-- Complete solution and uniqueness for the oriented three-lines Apollonius problem when
`Δ₁ ≠ 0` and `Δ_{bc} ≠ 0`: an oriented circle `C₀` is tangent to `C₁, C₂, C₃` if and only if
`C₀ = threeLinesSolution C₁ C₂ C₃ hd1 hbc`. -/
theorem threeLines_apollonius_iff {C₀ C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
      C₀ = threeLinesSolution C₁ C₂ C₃ hd1 hbc := by
  constructor
  · intro hT
    rcases (threeLinesSystem_equiv ha₁ ha₂ ha₃).mp hT with ⟨h1, h2, h3⟩
    obtain ⟨ha, hb, hc⟩ := threeLines_cramer_coeffs h1 h2 h3
    have ha₀ : C₀.a = 2 * deltaBC C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
      field_simp [hd1]; linarith
    have hb₀ : C₀.b = -deltaCD C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
      field_simp [hd1]; linarith
    have hc₀ : C₀.c = deltaBD C₁ C₂ C₃ / delta1 C₁ C₂ C₃ := by
      field_simp [hd1]; linarith
    have ha_ne : C₀.a ≠ 0 := by
      rw [ha₀]; exact div_ne_zero (mul_ne_zero two_ne_zero hbc) hd1
    have hd₀ : C₀.d = (C₀.b ^ 2 + C₀.c ^ 2 - 1) / C₀.a := by
      have hn := C₀.norm_eq
      field_simp [ha_ne]
      linarith
    apply ext_coeffs
    · rw [threeLinesSolution_a, ha₀]
    · rw [threeLinesSolution_b, hb₀]
    · rw [threeLinesSolution_c, hc₀]
    · rw [threeLinesSolution_d, hd₀, ha₀, hb₀, hc₀]
  · rintro rfl
    exact threeLinesSolution_isTangent ha₁ ha₂ ha₃ hd1 hbc

/-- Non-existence when `Δ₁ ≠ 0` and `Δ_{bc} = 0`: if at least two of the three straight lines are
parallel and equally directed while `Δ₁ ≠ 0`, no oriented circle is tangent to all three. -/
theorem not_exists_threeLines_of_deltaBC_eq_zero {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hbc : deltaBC C₁ C₂ C₃ = 0) :
    ¬ ∃ C₀ : OrientedCircle, IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ := by
  rintro ⟨C₀, hT₁, hT₂, hT₃⟩
  rcases (threeLinesSystem_equiv ha₁ ha₂ ha₃).mp ⟨hT₁, hT₂, hT₃⟩ with ⟨h1, h2, h3⟩
  obtain ⟨ha, -, -⟩ := threeLines_cramer_coeffs h1 h2 h3
  rw [hbc, mul_zero] at ha
  have ha₀ : C₀.a = 0 := (mul_eq_zero.mp ha).resolve_left hd1
  obtain ⟨hb₁, hc₁⟩ := (isTangent_of_lines_iff ha₀ ha₁).mp hT₁
  obtain ⟨hb₂, hc₂⟩ := (isTangent_of_lines_iff ha₀ ha₂).mp hT₂
  obtain ⟨hb₃, hc₃⟩ := (isTangent_of_lines_iff ha₀ ha₃).mp hT₃
  apply hd1
  rw [delta1_eq, ← hb₁, ← hb₂, ← hb₃, ← hc₁, ← hc₂, ← hc₃]
  ring

/-- Non-existence when `Δ_{bc} ≠ 0` and `Δ₁ = 0`: if three straight lines concur at a finite point
with no two parallel and equally directed, no oriented circle is tangent to all three. -/
theorem not_exists_threeLines_of_delta1_eq_zero {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hbc : deltaBC C₁ C₂ C₃ ≠ 0)
    (hd1 : delta1 C₁ C₂ C₃ = 0) :
    ¬ ∃ C₀ : OrientedCircle, IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃ := by
  rintro ⟨C₀, hT⟩
  rcases (threeLinesSystem_equiv ha₁ ha₂ ha₃).mp hT with ⟨h1, h2, h3⟩
  obtain ⟨ha, -, -⟩ := threeLines_cramer_coeffs h1 h2 h3
  rw [hd1, zero_mul] at ha
  exact hbc (by linarith)

private lemma not_unique_of_two_lines {C₀ C₁ C₃ : OrientedCircle} (ha₀ : C₀.a ≠ 0)
    (ha₁ : C₁.a = 0) (ha₃ : C₃.a = 0) (hT₁ : IsTangent C₀ C₁) (hT₃ : IsTangent C₀ C₃) :
    ∃ C₀' : OrientedCircle, C₀' ≠ C₀ ∧ IsTangent C₀' C₁ ∧ IsTangent C₀' C₃ := by
  have he₁ := (isTangent_of_line_right_iff ha₁).mp hT₁
  have he₃ := (isTangent_of_line_right_iff ha₃).mp hT₃
  by_cases hcross : C₁.b * C₃.c - C₃.b * C₁.c = 0
  · have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by linear_combination C₁.norm_eq + C₁.d * ha₁
    have hker₃ : C₃.b * (-C₁.c) + C₃.c * C₁.b = 0 := by linarith
    let b' := C₀.b - C₁.c
    let c' := C₀.c + C₁.b
    let d' := (b' ^ 2 + c' ^ 2 - 1) / C₀.a
    have hn' : b' ^ 2 + c' ^ 2 - C₀.a * d' = 1 := by
      dsimp only [d']; rw [mul_div_cancel₀ _ ha₀]; ring
    let C₀' := mkCoeffs C₀.a b' c' d' hn'
    refine ⟨C₀', ?_, ?_, ?_⟩
    · intro heq
      have hb : C₀'.b = C₀.b := congrArg OrientedCircle.b heq
      have hc : C₀'.c = C₀.c := congrArg OrientedCircle.c heq
      rw [mkCoeffs_b] at hb; rw [mkCoeffs_c] at hc
      have hc₁0 : C₁.c = 0 := by dsimp only [b'] at hb; linarith
      have hb₁0 : C₁.b = 0 := by dsimp only [c'] at hc; linarith
      rw [hb₁0, hc₁0] at hn₁; norm_num at hn₁
    · rw [isTangent_of_line_right_iff ha₁, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
      dsimp only [b', c']; linarith
    · rw [isTangent_of_line_right_iff ha₃, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
      dsimp only [b', c']; linarith
  · let δa := 2 * (C₁.b * C₃.c - C₃.b * C₁.c)
    let δb := C₁.d * C₃.c - C₃.d * C₁.c
    let δc := C₃.d * C₁.b - C₁.d * C₃.b
    have hδa : δa ≠ 0 := mul_ne_zero two_ne_zero hcross
    let s : ℝ := if C₀.a + δa = 0 then -1 else 1
    have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
    have ha' : C₀.a + s * δa ≠ 0 := by
      dsimp only [s]
      split_ifs with h
      · intro h2; apply hδa; linarith
      · simpa using h
    let a' := C₀.a + s * δa
    let b' := C₀.b + s * δb
    let c' := C₀.c + s * δc
    let d' := (b' ^ 2 + c' ^ 2 - 1) / a'
    have hn' : b' ^ 2 + c' ^ 2 - a' * d' = 1 := by
      dsimp only [d']; rw [mul_div_cancel₀ _ ha']; ring
    let C₀' := mkCoeffs a' b' c' d' hn'
    refine ⟨C₀', ?_, ?_, ?_⟩
    · intro heq
      have ha_eq : C₀'.a = C₀.a := congrArg OrientedCircle.a heq
      rw [mkCoeffs_a] at ha_eq
      exact mul_ne_zero hs_ne hδa (by dsimp only [a'] at ha_eq; linarith)
    · rw [isTangent_of_line_right_iff ha₁, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
      dsimp only [a', b', c', δa, δb, δc]
      linear_combination he₁
    · rw [isTangent_of_line_right_iff ha₃, mkCoeffs_a, mkCoeffs_b, mkCoeffs_c]
      dsimp only [a', b', c', δa, δb, δc]
      linear_combination he₃

private lemma eq_of_lines_isTangent_of_proper_tangent {C₀ C₁ C₂ : OrientedCircle}
    (ha₀ : C₀.a ≠ 0) (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0) (h12 : IsTangent C₁ C₂)
    (hT₁ : IsTangent C₀ C₁) (hT₂ : IsTangent C₀ C₂) : C₁ = C₂ := by
  obtain ⟨hb, hc⟩ := (isTangent_of_lines_iff ha₁ ha₂).mp h12
  have he₁ := (isTangent_of_line_right_iff ha₁).mp hT₁
  have he₂ := (isTangent_of_line_right_iff ha₂).mp hT₂
  have hd : C₁.d = C₂.d := by
    apply mul_right_cancel₀ ha₀
    linear_combination -he₁ + he₂ + 2 * C₀.b * hb + 2 * C₀.c * hc
  exact ext_coeffs (ha₁.trans ha₂.symm) hb hc hd

/-- Necessary and sufficient condition for a unique oriented Apollonius circle tangent to three
oriented straight lines `C₁, C₂, C₃`: a unique solution exists if and only if `Δ₁ ≠ 0` and
`Δ_{bc} ≠ 0`. -/
theorem existsUnique_threeLines_iff {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) :
    (∃! C₀ : OrientedCircle, IsTangent C₀ C₁ ∧ IsTangent C₀ C₂ ∧ IsTangent C₀ C₃) ↔
      delta1 C₁ C₂ C₃ ≠ 0 ∧ deltaBC C₁ C₂ C₃ ≠ 0 := by
  constructor
  · rintro ⟨C₀, hT, huniq⟩
    by_cases ha₀ : C₀.a = 0
    · exfalso
      obtain ⟨hb₁, hc₁⟩ := (isTangent_of_lines_iff ha₀ ha₁).mp hT.1
      obtain ⟨hb₂, hc₂⟩ := (isTangent_of_lines_iff ha₀ ha₂).mp hT.2.1
      obtain ⟨hb₃, hc₃⟩ := (isTangent_of_lines_iff ha₀ ha₃).mp hT.2.2
      have hn : C₀.b ^ 2 + C₀.c ^ 2 - 0 * (C₀.d + 1) = 1 := by
        have h := C₀.norm_eq; rw [ha₀] at h; linarith
      let C₀' := mkCoeffs 0 C₀.b C₀.c (C₀.d + 1) hn
      have hne : C₀' ≠ C₀ := by
        intro heq
        have hd : C₀'.d = C₀.d := congrArg OrientedCircle.d heq
        rw [mkCoeffs_d] at hd; linarith
      have hT₁' : IsTangent C₀' C₁ := (isTangent_of_lines_iff (mkCoeffs_a ..) ha₁).mpr
        ⟨by rw [mkCoeffs_b, hb₁], by rw [mkCoeffs_c, hc₁]⟩
      have hT₂' : IsTangent C₀' C₂ := (isTangent_of_lines_iff (mkCoeffs_a ..) ha₂).mpr
        ⟨by rw [mkCoeffs_b, hb₂], by rw [mkCoeffs_c, hc₂]⟩
      have hT₃' : IsTangent C₀' C₃ := (isTangent_of_lines_iff (mkCoeffs_a ..) ha₃).mpr
        ⟨by rw [mkCoeffs_b, hb₃], by rw [mkCoeffs_c, hc₃]⟩
      exact hne (huniq C₀' ⟨hT₁', hT₂', hT₃'⟩)
    · by_cases hbc : deltaBC C₁ C₂ C₃ = 0
      · exfalso
        rcases (deltaBC_eq_zero_iff_of_lines ha₁ ha₂ ha₃).mp hbc with h12 | h23 | h31
        · have heq := eq_of_lines_isTangent_of_proper_tangent ha₀ ha₁ ha₂ h12 hT.1 hT.2.1
          obtain ⟨C₀', hne, hT₁', hT₃'⟩ := not_unique_of_two_lines ha₀ ha₁ ha₃ hT.1 hT.2.2
          exact hne (huniq C₀' ⟨hT₁', heq ▸ hT₁', hT₃'⟩)
        · have heq := eq_of_lines_isTangent_of_proper_tangent ha₀ ha₂ ha₃ h23 hT.2.1 hT.2.2
          obtain ⟨C₀', hne, hT₁', hT₂'⟩ := not_unique_of_two_lines ha₀ ha₁ ha₂ hT.1 hT.2.1
          exact hne (huniq C₀' ⟨hT₁', hT₂', heq ▸ hT₂'⟩)
        · have heq := eq_of_lines_isTangent_of_proper_tangent ha₀ ha₃ ha₁ h31 hT.2.2 hT.1
          obtain ⟨C₀', hne, hT₂', hT₃'⟩ := not_unique_of_two_lines ha₀ ha₂ ha₃ hT.2.1 hT.2.2
          exact hne (huniq C₀' ⟨heq ▸ hT₃', hT₂', hT₃'⟩)
      · refine ⟨?_, hbc⟩
        intro hd1
        exact not_exists_threeLines_of_delta1_eq_zero ha₁ ha₂ ha₃ hbc hd1 ⟨C₀, hT⟩
  · rintro ⟨hd1, hbc⟩
    refine ⟨threeLinesSolution C₁ C₂ C₃ hd1 hbc,
      threeLinesSolution_isTangent ha₁ ha₂ ha₃ hd1 hbc, fun C₀ hT => ?_⟩
    exact (threeLines_apollonius_iff ha₁ ha₂ ha₃ hd1 hbc).mp hT

end ThreeLines

/-! ### Section 3: Line Intersections, Concurrency, Triangle Area, and Four Classical Solutions -/

section TriangleAndFourSolutions

/-- Intersection point of two non-parallel oriented lines `C₁, C₂` (`a₁ = a₂ = 0`,
`b₁ c₂ - b₂ c₁ ≠ 0`). -/
def lineInter (C₁ C₂ : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(C₁.c * C₂.d - C₂.c * C₁.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c)),
      (C₂.b * C₁.d - C₁.b * C₂.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c))]

/-- Definitional unfolding of `lineInter`. -/
theorem lineInter_def (C₁ C₂ : OrientedCircle) :
    lineInter C₁ C₂ =
      WithLp.toLp 2
        ![(C₁.c * C₂.d - C₂.c * C₁.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c)),
          (C₂.b * C₁.d - C₁.b * C₂.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c))] := by
  rfl

@[simp, grind =]
theorem lineInter_apply_zero (C₁ C₂ : OrientedCircle) :
    lineInter C₁ C₂ 0 =
      (C₁.c * C₂.d - C₂.c * C₁.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c)) := by
  rfl

@[simp, grind =]
theorem lineInter_apply_one (C₁ C₂ : OrientedCircle) :
    lineInter C₁ C₂ 1 =
      (C₂.b * C₁.d - C₁.b * C₂.d) / (2 * (C₁.b * C₂.c - C₂.b * C₁.c)) := by
  rfl

/-- Symmetry of `lineInter`. -/
theorem lineInter_comm (C₁ C₂ : OrientedCircle) :
    lineInter C₂ C₁ = lineInter C₁ C₂ := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, lineInter_apply_zero,
    lineInter_apply_one]
  · rw [show C₂.c * C₁.d - C₁.c * C₂.d = -(C₁.c * C₂.d - C₂.c * C₁.d) by ring,
      show 2 * (C₂.b * C₁.c - C₁.b * C₂.c) = -(2 * (C₁.b * C₂.c - C₂.b * C₁.c)) by ring,
      neg_div_neg_eq]
  · rw [show C₁.b * C₂.d - C₂.b * C₁.d = -(C₂.b * C₁.d - C₁.b * C₂.d) by ring,
      show 2 * (C₂.b * C₁.c - C₁.b * C₂.c) = -(2 * (C₁.b * C₂.c - C₂.b * C₁.c)) by ring,
      neg_div_neg_eq]

@[simp]
theorem lineInter_neg_left (C₁ C₂ : OrientedCircle) :
    lineInter (-C₁) C₂ = lineInter C₁ C₂ := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, lineInter_apply_zero,
    lineInter_apply_one, neg_b, neg_c, neg_d]
  · rw [show -C₁.c * C₂.d - C₂.c * -C₁.d = -(C₁.c * C₂.d - C₂.c * C₁.d) by ring,
      show 2 * (-C₁.b * C₂.c - C₂.b * -C₁.c) = -(2 * (C₁.b * C₂.c - C₂.b * C₁.c)) by ring,
      neg_div_neg_eq]
  · rw [show C₂.b * -C₁.d - -C₁.b * C₂.d = -(C₂.b * C₁.d - C₁.b * C₂.d) by ring,
      show 2 * (-C₁.b * C₂.c - C₂.b * -C₁.c) = -(2 * (C₁.b * C₂.c - C₂.b * C₁.c)) by ring,
      neg_div_neg_eq]

@[simp]
theorem lineInter_neg_right (C₁ C₂ : OrientedCircle) :
    lineInter C₁ (-C₂) = lineInter C₁ C₂ := by
  rw [lineInter_comm, lineInter_neg_left, lineInter_comm]

/-- Evaluation of an oriented line `C₃` (`C₃.a = 0`) at `lineInter C₁ C₂` equals
`-Δ₁(C₁, C₂, C₃) / (b₁ c₂ - b₂ c₁)`. -/
theorem eval_lineInter {C₁ C₂ C₃ : OrientedCircle} (ha₃ : C₃.a = 0)
    (hcross : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) :
    C₃.eval (lineInter C₁ C₂) = -delta1 C₁ C₂ C₃ / (C₁.b * C₂.c - C₂.b * C₁.c) := by
  have h2 : 2 * (C₁.b * C₂.c - C₂.b * C₁.c) ≠ 0 := mul_ne_zero two_ne_zero hcross
  rw [eq_div_iff hcross]
  apply mul_right_cancel₀ (two_ne_zero' ℝ)
  calc C₃.eval (lineInter C₁ C₂) * (C₁.b * C₂.c - C₂.b * C₁.c) * 2
      = 2 * C₃.b * (lineInter C₁ C₂ 0 * (2 * (C₁.b * C₂.c - C₂.b * C₁.c))) +
          2 * C₃.c * (lineInter C₁ C₂ 1 * (2 * (C₁.b * C₂.c - C₂.b * C₁.c))) +
          2 * C₃.d * (C₁.b * C₂.c - C₂.b * C₁.c) := by
        rw [eval_def, ha₃, zero_mul, zero_add]; ring
    _ = 2 * C₃.b * (C₁.c * C₂.d - C₂.c * C₁.d) +
          2 * C₃.c * (C₂.b * C₁.d - C₁.b * C₂.d) +
          2 * C₃.d * (C₁.b * C₂.c - C₂.b * C₁.c) := by
        rw [lineInter_apply_zero, lineInter_apply_one, div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2]
    _ = -delta1 C₁ C₂ C₃ * 2 := by rw [delta1_eq]; ring

/-- `lineInter C₁ C₂` lies on `C₁` when `C₁.a = 0` and `b₁ c₂ - b₂ c₁ ≠ 0`. -/
theorem lineInter_mem_left {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a = 0)
    (hcross : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) :
    lineInter C₁ C₂ ∈ C₁ := by
  rw [mem_iff_eval_eq_zero, eval_lineInter ha₁ hcross]
  have hd1 : delta1 C₁ C₂ C₁ = 0 := by rw [delta1_eq]; ring
  rw [hd1, neg_zero, zero_div]

/-- `lineInter C₁ C₂` lies on `C₂` when `C₂.a = 0` and `b₁ c₂ - b₂ c₁ ≠ 0`. -/
theorem lineInter_mem_right {C₁ C₂ : OrientedCircle} (ha₂ : C₂.a = 0)
    (hcross : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) :
    lineInter C₁ C₂ ∈ C₂ := by
  rw [lineInter_comm]
  exact lineInter_mem_left ha₂ (by intro h; exact hcross (by linarith))

/-- Uniqueness of the intersection point `lineInter C₁ C₂` of two non-parallel lines. -/
theorem mem_and_mem_iff_eq_lineInter {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (hcross : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ C₁ ∧ p ∈ C₂ ↔ p = lineInter C₁ C₂ := by
  constructor
  · rintro ⟨hp₁, hp₂⟩
    rw [mem_iff_eval_eq_zero, eval_def, ha₁, zero_mul, zero_add] at hp₁
    rw [mem_iff_eval_eq_zero, eval_def, ha₂, zero_mul, zero_add] at hp₂
    have h2 : 2 * (C₁.b * C₂.c - C₂.b * C₁.c) ≠ 0 := mul_ne_zero two_ne_zero hcross
    ext i
    fin_cases i
    · change p 0 = lineInter C₁ C₂ 0
      rw [lineInter_apply_zero, eq_div_iff h2]
      linear_combination C₂.c * hp₁ - C₁.c * hp₂
    · change p 1 = lineInter C₁ C₂ 1
      rw [lineInter_apply_one, eq_div_iff h2]
      linear_combination -C₂.b * hp₁ + C₁.b * hp₂
  · rintro rfl
    exact ⟨lineInter_mem_left ha₁ hcross, lineInter_mem_right ha₂ hcross⟩

/-- If three straight lines share a common finite point `p`, then `Δ₁ = 0`. -/
theorem delta1_eq_zero_of_common_point {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p ∈ C₁) (hp₂ : p ∈ C₂) (hp₃ : p ∈ C₃) :
    delta1 C₁ C₂ C₃ = 0 := by
  rw [mem_iff_eval_eq_zero, eval_def, ha₁, zero_mul, zero_add] at hp₁
  rw [mem_iff_eval_eq_zero, eval_def, ha₂, zero_mul, zero_add] at hp₂
  rw [mem_iff_eval_eq_zero, eval_def, ha₃, zero_mul, zero_add] at hp₃
  rw [delta1_eq]
  linear_combination
    -(C₂.b * C₃.c - C₃.b * C₂.c) * hp₁ +
    (C₁.b * C₃.c - C₃.b * C₁.c) * hp₂ -
    (C₁.b * C₂.c - C₂.b * C₁.c) * hp₃

/-- Geometric characterization of `Δ₁ = 0` for three straight lines with `Δ_{bc} ≠ 0`:
the three lines concur at a finite point `p` if and only if `Δ₁ = 0`. -/
theorem exists_common_point_of_lines_iff {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hbc : deltaBC C₁ C₂ C₃ ≠ 0) :
    (∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧ p ∈ C₃) ↔
      delta1 C₁ C₂ C₃ = 0 := by
  constructor
  · rintro ⟨p, hp₁, hp₂, hp₃⟩
    exact delta1_eq_zero_of_common_point ha₁ ha₂ ha₃ hp₁ hp₂ hp₃
  · intro hd1
    have hor : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0 ∨
        C₂.b * C₃.c - C₃.b * C₂.c ≠ 0 ∨
        C₃.b * C₁.c - C₁.b * C₃.c ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨h12, h23, h31⟩
      apply hbc
      rw [deltaBC_eq, h12, h23, h31]
      ring
    rcases hor with h12 | h23 | h31
    · refine ⟨lineInter C₁ C₂, lineInter_mem_left ha₁ h12, lineInter_mem_right ha₂ h12, ?_⟩
      rw [mem_iff_eval_eq_zero, eval_lineInter ha₃ h12, hd1, neg_zero, zero_div]
    · refine ⟨lineInter C₂ C₃, ?_, lineInter_mem_left ha₂ h23, lineInter_mem_right ha₃ h23⟩
      rw [mem_iff_eval_eq_zero, eval_lineInter ha₁ h23, delta1_cycle, hd1, neg_zero, zero_div]
    · refine ⟨lineInter C₃ C₁, lineInter_mem_right ha₁ h31, ?_, lineInter_mem_left ha₃ h31⟩
      have hd1' : delta1 C₃ C₁ C₂ = 0 := by
        rw [← delta1_cycle C₃ C₁ C₂]; exact hd1
      rw [mem_iff_eval_eq_zero, eval_lineInter ha₂ h31, hd1', neg_zero, zero_div]

/-- Signed area formula for the triangle bounded by three pairwise non-parallel lines `C₁, C₂, C₃`
with vertices `A₁ = lineInter C₂ C₃`, `A₂ = lineInter C₃ C₁`, `A₃ = lineInter C₁ C₂`. -/
theorem threeLines_signed_triangle_area {C₁ C₂ C₃ : OrientedCircle}
    (h12 : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) (h23 : C₂.b * C₃.c - C₃.b * C₂.c ≠ 0)
    (h31 : C₃.b * C₁.c - C₁.b * C₃.c ≠ 0) :
    let A₁ := lineInter C₂ C₃
    let A₂ := lineInter C₃ C₁
    let A₃ := lineInter C₁ C₂
    ((A₂ 0 - A₁ 0) * (A₃ 1 - A₁ 1) - (A₂ 1 - A₁ 1) * (A₃ 0 - A₁ 0)) / 2 =
      delta1 C₁ C₂ C₃ ^ 2 /
        (8 * ((C₁.b * C₂.c - C₂.b * C₁.c) *
          (C₂.b * C₃.c - C₃.b * C₂.c) *
          (C₃.b * C₁.c - C₁.b * C₃.c))) := by
  dsimp only
  set D₁₂ := C₁.b * C₂.c - C₂.b * C₁.c
  set D₂₃ := C₂.b * C₃.c - C₃.b * C₂.c
  set D₃₁ := C₃.b * C₁.c - C₁.b * C₃.c
  have h2_12 : 2 * D₁₂ ≠ 0 := mul_ne_zero two_ne_zero h12
  have h2_23 : 2 * D₂₃ ≠ 0 := mul_ne_zero two_ne_zero h23
  have h2_31 : 2 * D₃₁ ≠ 0 := mul_ne_zero two_ne_zero h31
  have h8 : 8 * (D₁₂ * D₂₃ * D₃₁) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h12 h23) h31)
  rw [eq_div_iff h8]
  have hx₁ : lineInter C₂ C₃ 0 * (2 * D₂₃) = C₂.c * C₃.d - C₃.c * C₂.d := by
    rw [lineInter_apply_zero, div_mul_cancel₀ _ h2_23]
  have hy₁ : lineInter C₂ C₃ 1 * (2 * D₂₃) = C₃.b * C₂.d - C₂.b * C₃.d := by
    rw [lineInter_apply_one, div_mul_cancel₀ _ h2_23]
  have hx₂ : lineInter C₃ C₁ 0 * (2 * D₃₁) = C₃.c * C₁.d - C₁.c * C₃.d := by
    rw [lineInter_apply_zero, div_mul_cancel₀ _ h2_31]
  have hy₂ : lineInter C₃ C₁ 1 * (2 * D₃₁) = C₁.b * C₃.d - C₃.b * C₁.d := by
    rw [lineInter_apply_one, div_mul_cancel₀ _ h2_31]
  have hx₃ : lineInter C₁ C₂ 0 * (2 * D₁₂) = C₁.c * C₂.d - C₂.c * C₁.d := by
    rw [lineInter_apply_zero, div_mul_cancel₀ _ h2_12]
  have hy₃ : lineInter C₁ C₂ 1 * (2 * D₁₂) = C₂.b * C₁.d - C₁.b * C₂.d := by
    rw [lineInter_apply_one, div_mul_cancel₀ _ h2_12]
  have h4_23 : 4 * D₂₃ ≠ 0 := mul_ne_zero (by norm_num) h23
  have hlhs :
      ((lineInter C₃ C₁ 0 - lineInter C₂ C₃ 0) * (lineInter C₁ C₂ 1 - lineInter C₂ C₃ 1) -
          (lineInter C₃ C₁ 1 - lineInter C₂ C₃ 1) * (lineInter C₁ C₂ 0 - lineInter C₂ C₃ 0)) / 2 *
        (8 * (D₁₂ * D₂₃ * D₃₁)) * (4 * D₂₃) =
      ((lineInter C₃ C₁ 0 * (2 * D₃₁)) * (2 * D₂₃) -
          (lineInter C₂ C₃ 0 * (2 * D₂₃)) * (2 * D₃₁)) *
        ((lineInter C₁ C₂ 1 * (2 * D₁₂)) * (2 * D₂₃) -
          (lineInter C₂ C₃ 1 * (2 * D₂₃)) * (2 * D₁₂)) -
      ((lineInter C₃ C₁ 1 * (2 * D₃₁)) * (2 * D₂₃) -
          (lineInter C₂ C₃ 1 * (2 * D₂₃)) * (2 * D₃₁)) *
        ((lineInter C₁ C₂ 0 * (2 * D₁₂)) * (2 * D₂₃) -
          (lineInter C₂ C₃ 0 * (2 * D₂₃)) * (2 * D₁₂)) := by ring
  apply mul_right_cancel₀ h4_23
  rw [hlhs, hx₁, hy₁, hx₂, hy₂, hx₃, hy₃, delta1_eq]
  dsimp only [D₁₂, D₂₃, D₃₁]
  ring

/-- Unsigned area of the triangle bounded by three pairwise non-parallel lines `C₁, C₂, C₃`:
`S = Δ₁² / (8 |(b₁ c₂ - b₂ c₁)(b₂ c₃ - b₃ c₂)(b₃ c₁ - b₁ c₃)|)`. -/
theorem threeLines_triangle_area {C₁ C₂ C₃ : OrientedCircle}
    (h12 : C₁.b * C₂.c - C₂.b * C₁.c ≠ 0) (h23 : C₂.b * C₃.c - C₃.b * C₂.c ≠ 0)
    (h31 : C₃.b * C₁.c - C₁.b * C₃.c ≠ 0) :
    let A₁ := lineInter C₂ C₃
    let A₂ := lineInter C₃ C₁
    let A₃ := lineInter C₁ C₂
    |(A₂ 0 - A₁ 0) * (A₃ 1 - A₁ 1) - (A₂ 1 - A₁ 1) * (A₃ 0 - A₁ 0)| / 2 =
      delta1 C₁ C₂ C₃ ^ 2 /
        (8 * |(C₁.b * C₂.c - C₂.b * C₁.c) *
          (C₂.b * C₃.c - C₃.b * C₂.c) *
          (C₃.b * C₁.c - C₁.b * C₃.c)|) := by
  have hs := threeLines_signed_triangle_area h12 h23 h31
  dsimp only at hs ⊢
  have habs := congrArg abs hs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  rw [habs, abs_div, abs_of_nonneg (sq_nonneg _), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8)]

/-- Cross product `b₁ c₂ - b₂ c₁ = sin(τ₂ - τ₁)` for two lines `ofLinePointAngle pᵢ τᵢ`. -/
theorem ofLinePointAngle_lineCross (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (τ₁ τ₂ : ℝ) :
    (ofLinePointAngle p₁ τ₁).b * (ofLinePointAngle p₂ τ₂).c -
      (ofLinePointAngle p₂ τ₂).b * (ofLinePointAngle p₁ τ₁).c =
      Real.sin (τ₂ - τ₁) := by
  rw [ofLinePointAngle_b, ofLinePointAngle_c, ofLinePointAngle_b, ofLinePointAngle_c,
    Real.sin_sub]
  ring

/-- Identity `sin²(τ₂ - τ₁) = 4 Q₁₂ (1 - Q₁₂)` for two oriented lines `ofLinePointAngle pᵢ τᵢ`. -/
theorem sin_sq_sub_eq_inversiveInvariant_ofLinePointAngle
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) (τ₁ τ₂ : ℝ) :
    Real.sin (τ₂ - τ₁) ^ 2 =
      4 * inversiveInvariant (ofLinePointAngle p₁ τ₁) (ofLinePointAngle p₂ τ₂) *
        (1 - inversiveInvariant (ofLinePointAngle p₁ τ₁) (ofLinePointAngle p₂ τ₂)) := by
  rw [← ofLinePointAngle_lineCross p₁ p₂ τ₁ τ₂]
  exact lineCross_sq_eq_inversiveInvariant (ofLinePointAngle_a p₁ τ₁) (ofLinePointAngle_a p₂ τ₂)

/-- Angle form of the area of the triangle bounded by three pairwise non-parallel lines
`Cᵢ = ofLinePointAngle pᵢ τᵢ`:
`S = Δ₁² / (8 |sin(τ₂ - τ₁) sin(τ₃ - τ₂) sin(τ₁ - τ₃)|)`. -/
theorem threeLines_triangle_area_ofLinePointAngle (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    {τ₁ τ₂ τ₃ : ℝ} (h12 : Real.sin (τ₂ - τ₁) ≠ 0) (h23 : Real.sin (τ₃ - τ₂) ≠ 0)
    (h31 : Real.sin (τ₁ - τ₃) ≠ 0) :
    let C₁ := ofLinePointAngle p₁ τ₁
    let C₂ := ofLinePointAngle p₂ τ₂
    let C₃ := ofLinePointAngle p₃ τ₃
    let A₁ := lineInter C₂ C₃
    let A₂ := lineInter C₃ C₁
    let A₃ := lineInter C₁ C₂
    |(A₂ 0 - A₁ 0) * (A₃ 1 - A₁ 1) - (A₂ 1 - A₁ 1) * (A₃ 0 - A₁ 0)| / 2 =
      delta1 C₁ C₂ C₃ ^ 2 /
        (8 * |Real.sin (τ₂ - τ₁) * Real.sin (τ₃ - τ₂) * Real.sin (τ₁ - τ₃)|) := by
  dsimp only
  have hc12 : (ofLinePointAngle p₁ τ₁).b * (ofLinePointAngle p₂ τ₂).c -
      (ofLinePointAngle p₂ τ₂).b * (ofLinePointAngle p₁ τ₁).c ≠ 0 := by
    rwa [ofLinePointAngle_lineCross]
  have hc23 : (ofLinePointAngle p₂ τ₂).b * (ofLinePointAngle p₃ τ₃).c -
      (ofLinePointAngle p₃ τ₃).b * (ofLinePointAngle p₂ τ₂).c ≠ 0 := by
    rwa [ofLinePointAngle_lineCross]
  have hc31 : (ofLinePointAngle p₃ τ₃).b * (ofLinePointAngle p₁ τ₁).c -
      (ofLinePointAngle p₁ τ₁).b * (ofLinePointAngle p₃ τ₃).c ≠ 0 := by
    rwa [ofLinePointAngle_lineCross]
  have h := threeLines_triangle_area hc12 hc23 hc31
  dsimp only at h
  rwa [ofLinePointAngle_lineCross, ofLinePointAngle_lineCross, ofLinePointAngle_lineCross] at h

/-- Concrete `3-4-5` right-triangle witness (`y = 0`, `x = 0`, `3x + 4y = 6`, vertices `(0, 3/2)`,
`(2, 0)`, `(0, 0)`) verifying that the true triangle area is `3/2 = Δ₁² / (8 |sin Ψ₁ sin Ψ₂
sin Ψ₃|)`, whereas replacing `8` by `4` yields `3 ≠ 3/2`. -/
theorem threeLines_triangle_area_errata_witness :
    let C₁ := mkCoeffs 0 0 (-1) 0 (by norm_num)
    let C₂ := mkCoeffs 0 1 0 0 (by norm_num)
    let C₃ := mkCoeffs 0 (3 / 5) (4 / 5) (-12 / 5) (by norm_num)
    let A₁ := lineInter C₂ C₃
    let A₂ := lineInter C₃ C₁
    let A₃ := lineInter C₁ C₂
    |(A₂ 0 - A₁ 0) * (A₃ 1 - A₁ 1) - (A₂ 1 - A₁ 1) * (A₃ 0 - A₁ 0)| / 2 = 3 / 2 ∧
      delta1 C₁ C₂ C₃ ^ 2 /
        (8 * |(C₁.b * C₂.c - C₂.b * C₁.c) *
          (C₂.b * C₃.c - C₃.b * C₂.c) *
          (C₃.b * C₁.c - C₁.b * C₃.c)|) = 3 / 2 ∧
      delta1 C₁ C₂ C₃ ^ 2 /
        (4 * |(C₁.b * C₂.c - C₂.b * C₁.c) *
          (C₂.b * C₃.c - C₃.b * C₂.c) *
          (C₃.b * C₁.c - C₁.b * C₃.c)|) ≠ 3 / 2 := by
  dsimp only
  simp only [lineInter_apply_zero, lineInter_apply_one, delta1_eq, mkCoeffs_b, mkCoeffs_c,
    mkCoeffs_d]
  norm_num

/-- Positivity consequence `Δ_{bc} ≠ 0` when three straight lines have `0 < Qᵢ` on all pairs. -/
theorem deltaBC_ne_zero_of_lines_pos {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hQ₁ : 0 < inversiveInvariant C₁ C₂)
    (hQ₂ : 0 < inversiveInvariant C₂ C₃) (hQ₃ : 0 < inversiveInvariant C₃ C₁) :
    deltaBC C₁ C₂ C₃ ≠ 0 := by
  intro hzero
  have hsq := deltaBC_sq_eq_of_lines ha₁ ha₂ ha₃
  rw [hzero, sq, zero_mul] at hsq
  have hpos : 0 < 16 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
      inversiveInvariant C₃ C₁ := by positivity
  linarith

private lemma toSphere_ne_of_tangent_mismatch {S S' K₁ K₂ : OrientedCircle}
    (hS : S.a ≠ 0) (hS' : S'.a ≠ 0)
    (hdiff :
      (IsTangent S K₁ ∧ IsCounterTangent S' K₁) ∨ (IsCounterTangent S K₁ ∧ IsTangent S' K₁))
    (hsame : IsTangent S K₂ ∧ IsTangent S' K₂) :
    S.toSphere ≠ S'.toSphere := by
  intro heq
  have hset : (S : Set (EuclideanSpace ℝ (Fin 2))) = S' := by
    rw [coe_eq_toSphere_of_ne_zero hS, coe_eq_toSphere_of_ne_zero hS', heq]
  rcases (coe_eq_coe_iff S S').mp hset with rfl | hneg
  · rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [isTangent_iff.mp h1, isCounterTangent_iff.mp h2]
    · linarith [isCounterTangent_iff.mp h1, isTangent_iff.mp h2]
  · have h1 := isTangent_iff.mp hsame.1
    have h2 := isTangent_iff.mp hsame.2
    rw [hneg, inversiveInvariant_neg_left, h2] at h1
    linarith

/-- For three non-concurrent, pairwise non-parallel straight lines (`a₁ = a₂ = a₃ = 0`, `Δ₁ ≠ 0`,
`0 < Qᵢ < 1`), the four reversals `(C₁, C₂, C₃)`, `(-C₁, C₂, C₃)`, `(C₁, -C₂, C₃)`,
`(C₁, C₂, -C₃)` yield four oriented proper circles whose underlying Euclidean circles (`toSphere`,
the classical incircle and three excircles) are pairwise distinct and exhaust every oriented
circle that is tangent or counter-tangent to each of `C₁, C₂, C₃`. -/
theorem threeLines_nonoriented_four_solutions {C₁ C₂ C₃ : OrientedCircle} (ha₁ : C₁.a = 0)
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) (hd1 : delta1 C₁ C₂ C₃ ≠ 0)
    (hQ₁ : 0 < inversiveInvariant C₁ C₂ ∧ inversiveInvariant C₁ C₂ < 1)
    (hQ₂ : 0 < inversiveInvariant C₂ C₃ ∧ inversiveInvariant C₂ C₃ < 1)
    (hQ₃ : 0 < inversiveInvariant C₃ C₁ ∧ inversiveInvariant C₃ C₁ < 1) :
    have ha₁' : (-C₁).a = 0 := by rw [neg_a, ha₁, neg_zero]
    have ha₂' : (-C₂).a = 0 := by rw [neg_a, ha₂, neg_zero]
    have ha₃' : (-C₃).a = 0 := by rw [neg_a, ha₃, neg_zero]
    have hd1₁ : delta1 (-C₁) C₂ C₃ ≠ 0 := by simp [hd1]
    have hd1₂ : delta1 C₁ (-C₂) C₃ ≠ 0 := by simp [hd1]
    have hd1₃ : delta1 C₁ C₂ (-C₃) ≠ 0 := by simp [hd1]
    have hbc₀ : deltaBC C₁ C₂ C₃ ≠ 0 :=
      deltaBC_ne_zero_of_lines_pos ha₁ ha₂ ha₃ hQ₁.1 hQ₂.1 hQ₃.1
    have hbc₁ : deltaBC (-C₁) C₂ C₃ ≠ 0 :=
      deltaBC_ne_zero_of_lines_pos ha₁' ha₂ ha₃
        (by rw [inversiveInvariant_neg_left]; linarith) hQ₂.1
        (by rw [inversiveInvariant_neg_right]; linarith)
    have hbc₂ : deltaBC C₁ (-C₂) C₃ ≠ 0 :=
      deltaBC_ne_zero_of_lines_pos ha₁ ha₂' ha₃
        (by rw [inversiveInvariant_neg_right]; linarith)
        (by rw [inversiveInvariant_neg_left]; linarith) hQ₃.1
    have hbc₃ : deltaBC C₁ C₂ (-C₃) ≠ 0 :=
      deltaBC_ne_zero_of_lines_pos ha₁ ha₂ ha₃' hQ₁.1
        (by rw [inversiveInvariant_neg_right]; linarith)
        (by rw [inversiveInvariant_neg_left]; linarith)
    let S₀ := threeLinesSolution C₁ C₂ C₃ hd1 hbc₀
    let S₁ := threeLinesSolution (-C₁) C₂ C₃ hd1₁ hbc₁
    let S₂ := threeLinesSolution C₁ (-C₂) C₃ hd1₂ hbc₂
    let S₃ := threeLinesSolution C₁ C₂ (-C₃) hd1₃ hbc₃
    (IsTangent S₀ C₁ ∧ IsTangent S₀ C₂ ∧ IsTangent S₀ C₃) ∧
      (IsCounterTangent S₁ C₁ ∧ IsTangent S₁ C₂ ∧ IsTangent S₁ C₃) ∧
      (IsTangent S₂ C₁ ∧ IsCounterTangent S₂ C₂ ∧ IsTangent S₂ C₃) ∧
      (IsTangent S₃ C₁ ∧ IsTangent S₃ C₂ ∧ IsCounterTangent S₃ C₃) ∧
      List.Pairwise (· ≠ ·) [S₀.toSphere, S₁.toSphere, S₂.toSphere, S₃.toSphere] ∧
      ∀ C₀ : OrientedCircle,
        (IsTangent C₀ C₁ ∨ IsCounterTangent C₀ C₁) →
        (IsTangent C₀ C₂ ∨ IsCounterTangent C₀ C₂) →
        (IsTangent C₀ C₃ ∨ IsCounterTangent C₀ C₃) →
        C₀.toSphere = S₀.toSphere ∨ C₀.toSphere = S₁.toSphere ∨
          C₀.toSphere = S₂.toSphere ∨ C₀.toSphere = S₃.toSphere := by
  intro ha₁' ha₂' ha₃' hd1₁ hd1₂ hd1₃ hbc₀ hbc₁ hbc₂ hbc₃ S₀ S₁ S₂ S₃
  have hT₀ := threeLinesSolution_isTangent ha₁ ha₂ ha₃ hd1 hbc₀
  have hT₁ := threeLinesSolution_isTangent ha₁' ha₂ ha₃ hd1₁ hbc₁
  have hT₂ := threeLinesSolution_isTangent ha₁ ha₂' ha₃ hd1₂ hbc₂
  have hT₃ := threeLinesSolution_isTangent ha₁ ha₂ ha₃' hd1₃ hbc₃
  have hS₀ : IsTangent S₀ C₁ ∧ IsTangent S₀ C₂ ∧ IsTangent S₀ C₃ := hT₀
  have hS₁ : IsCounterTangent S₁ C₁ ∧ IsTangent S₁ C₂ ∧ IsTangent S₁ C₃ :=
    ⟨(isCounterTangent_iff_isTangent_neg_right S₁ C₁).mpr hT₁.1, hT₁.2.1, hT₁.2.2⟩
  have hS₂ : IsTangent S₂ C₁ ∧ IsCounterTangent S₂ C₂ ∧ IsTangent S₂ C₃ :=
    ⟨hT₂.1, (isCounterTangent_iff_isTangent_neg_right S₂ C₂).mpr hT₂.2.1, hT₂.2.2⟩
  have hS₃ : IsTangent S₃ C₁ ∧ IsTangent S₃ C₂ ∧ IsCounterTangent S₃ C₃ :=
    ⟨hT₃.1, hT₃.2.1, (isCounterTangent_iff_isTangent_neg_right S₃ C₃).mpr hT₃.2.2⟩
  have haS₀ := threeLinesSolution_a_ne_zero C₁ C₂ C₃ hd1 hbc₀
  have haS₁ := threeLinesSolution_a_ne_zero (-C₁) C₂ C₃ hd1₁ hbc₁
  have haS₂ := threeLinesSolution_a_ne_zero C₁ (-C₂) C₃ hd1₂ hbc₂
  have haS₃ := threeLinesSolution_a_ne_zero C₁ C₂ (-C₃) hd1₃ hbc₃
  have h01 := toSphere_ne_of_tangent_mismatch haS₀ haS₁ (Or.inl ⟨hS₀.1, hS₁.1⟩) ⟨hS₀.2.1, hS₁.2.1⟩
  have h02 := toSphere_ne_of_tangent_mismatch haS₀ haS₂ (Or.inl ⟨hS₀.2.1, hS₂.2.1⟩) ⟨hS₀.1, hS₂.1⟩
  have h03 := toSphere_ne_of_tangent_mismatch haS₀ haS₃ (Or.inl ⟨hS₀.2.2, hS₃.2.2⟩) ⟨hS₀.1, hS₃.1⟩
  have h12_ne := toSphere_ne_of_tangent_mismatch haS₁ haS₂ (Or.inr ⟨hS₁.1, hS₂.1⟩)
    ⟨hS₁.2.2, hS₂.2.2⟩
  have h13_ne := toSphere_ne_of_tangent_mismatch haS₁ haS₃ (Or.inr ⟨hS₁.1, hS₃.1⟩)
    ⟨hS₁.2.1, hS₃.2.1⟩
  have h23_ne := toSphere_ne_of_tangent_mismatch haS₂ haS₃ (Or.inr ⟨hS₂.2.1, hS₃.2.1⟩)
    ⟨hS₂.1, hS₃.1⟩
  have hexh_pos : ∀ K : OrientedCircle, IsTangent K C₁ →
      (IsTangent K C₂ ∨ IsCounterTangent K C₂) →
      (IsTangent K C₃ ∨ IsCounterTangent K C₃) →
      K.toSphere = S₀.toSphere ∨ K.toSphere = S₁.toSphere ∨
        K.toSphere = S₂.toSphere ∨ K.toSphere = S₃.toSphere := by
    intro K h1 h2 h3
    rcases h2 with h2t | h2c <;> rcases h3 with h3t | h3c
    · left; rw [(threeLines_apollonius_iff ha₁ ha₂ ha₃ hd1 hbc₀).mp ⟨h1, h2t, h3t⟩]
    · right; right; right
      have h3' := (isCounterTangent_iff_isTangent_neg_right K C₃).mp h3c
      rw [(threeLines_apollonius_iff ha₁ ha₂ ha₃' hd1₃ hbc₃).mp ⟨h1, h2t, h3'⟩]
    · right; right; left
      have h2' := (isCounterTangent_iff_isTangent_neg_right K C₂).mp h2c
      rw [(threeLines_apollonius_iff ha₁ ha₂' ha₃ hd1₂ hbc₂).mp ⟨h1, h2', h3t⟩]
    · right; left
      have hK1 : IsTangent (-K) (-C₁) := by
        rw [isTangent_iff, inversiveInvariant_neg_neg, ← isTangent_iff]; exact h1
      have hK2 : IsTangent (-K) C₂ := (isCounterTangent_iff_isTangent_neg_left K C₂).mp h2c
      have hK3 : IsTangent (-K) C₃ := (isCounterTangent_iff_isTangent_neg_left K C₃).mp h3c
      have heq := (threeLines_apollonius_iff ha₁' ha₂ ha₃ hd1₁ hbc₁).mp ⟨hK1, hK2, hK3⟩
      rw [← neg_toSphere K, heq]
  refine ⟨hS₀, hS₁, hS₂, hS₃, ?_, ?_⟩
  · simp only [ne_eq, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self,
      and_true]
    exact ⟨⟨h01, h02, h03⟩, ⟨h12_ne, h13_ne⟩, h23_ne⟩
  · intro C₀ h1 h2 h3
    rcases h1 with h1t | h1c
    · exact hexh_pos C₀ h1t h2 h3
    · rw [← neg_toSphere C₀]
      apply hexh_pos (-C₀) ((isCounterTangent_iff_isTangent_neg_left C₀ C₁).mp h1c)
      · rcases h2 with h2t | h2c
        · right; rw [isCounterTangent_iff, inversiveInvariant_neg_left, isTangent_iff.mp h2t]
          ring
        · left; exact (isCounterTangent_iff_isTangent_neg_left C₀ C₂).mp h2c
      · rcases h3 with h3t | h3c
        · right; rw [isCounterTangent_iff, inversiveInvariant_neg_left, isTangent_iff.mp h3t]
          ring
        · left; exact (isCounterTangent_iff_isTangent_neg_left C₀ C₃).mp h3c

end TriangleAndFourSolutions

end Papers.arxiv_2601_05795
