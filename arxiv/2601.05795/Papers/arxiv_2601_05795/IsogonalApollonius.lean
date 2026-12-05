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
# Isogonal Apollonius Problem, Similarity Axis, and Pencil Classification

Complete formalization of the isogonal generalization of the oriented Apollonius problem from
Alexey Kurnosenko, *"Apollonius problem in terms of oriented circles"* (`arXiv:2601.05795v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_05795.IsIsogonal`, `sys3Iso_iff`, `solveLinIso_of_sys3Iso`,
  `isoMain_of_sys3Iso`: isogonal system `1 - 2 Q(Cᵢ, C₀) = c₀` (allowing both real `|c₀| ≤ 1`
  and imaginary `|c₀| > 1` angles), Cramer system, and unconditional quadratic curvature equation.
* `Papers.arxiv_2601_05795.similarityCenter_mem_similarityAxis_fst` (`_snd`, `_thd`),
  `tripleG_eq_zero_iff_deltas`: pairwise similarity centers lie on the similarity axis.
* `Papers.arxiv_2601_05795.isoGeneralSolution`, `isoGeneral_iff`, `isoGeneralSolution_neg_eq`:
  complete `U ≠ 0` solver and orientation-reversal duality `C₀⁺(c₀) = -C₀⁻(-c₀)`.
* Yaglom's Theorem XVI and pencil classification (`G ≠ 0`):
  `isogonal_radicalAxis_eval_eq`, `isogonal_radicalAxis_eq_similarityAxis`,
  `isogonal_centers_perp_similarityAxis`, `isogonal_radiusSq_sub_distSq_similarityAxis`,
  `isogonal_elliptic_common_points`, `isogonal_parabolic_tangent_point`, and
  `isogonal_hyperbolic_disjoint`.
* `U = 0` isogonal cases: `isogonal_pencil_orth_iff`, `isoOnePtSolution`, `isoOnePt_iff`,
  `isoOnePt_no_solution_zero`, `isoOnePt_inversiveInvariant`, `isoOnePt_hyperbolic_angle`,
  and `isoUZero_VZero_classification`.
* Three-lines isogonal family: `isoThreeLinesSolution`, `isoThreeLines_no_solution_zero`,
  `isoThreeLines_iff`, and `isoThreeLinesSolution_center`.
* `G = 0` classification: `tripleG_eq_zero_of_all_a_eq`,
  `tripleG_eq_zero_of_two_parallel_lines`, `tripleG_eq_zero_distinct_a`, and
  `eq_of_isTangent_and_a_eq`.

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`, lines 1778–2272):
  - Yaglom's Theorem XVI and similarity centers/axis: lines 1808–1949.
  - Isogonal system `\eqref{sys3ISO}`, Cramer relations `\eqref{SolveLinI}`, quadratic equation
    `\eqref{IsoMain}`: lines 1954–2009.
  - General `U ≠ 0` solutions, reversal duality, and pencil type `F²`: lines 2015–2064.
  - `U = 0` pencil/orthogonal and `\eqref{OnePT}` hyperbolic pencil: lines 2069–2130.
  - Three-lines isogonal concentric family: lines 2135–2162.
  - `G = 0` configuration cases (1)–(4): lines 2168–2268.

## Formalization Notes

* In `ApolRE.tex` lines 2047–2052, the prose labels `2 F` as the distance between the two common
  points of the isogonal pencil while writing `F² = (U - 4 Q₁ Q₂ Q₃) / (4 G)`. Since the
  radius-squared minus squared distance to the similarity axis equals `(U - 4 Q₁ Q₂ Q₃) / G =
  4 F²`, the squared distance between the two common points is `4 (U - 4 Q₁ Q₂ Q₃) / G = (4 F)²`
  (distance `4 F`, not `2 F`). The sign classification (`< 0`, `= 0`, `> 0`) is exact.
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 1: Isogonal System, Cramer Relations, and Fundamental Identities -/

section IsogonalSystem

/-- A circle `C₀` is isogonal to `(C₁, C₂, C₃)` with cosine parameter `c₀` if
`1 - 2 Q(Cᵢ, C₀) = c₀` for `i = 1, 2, 3`, admitting both real angles (`|c₀| ≤ 1`,
`c₀ = cos Ψ₀`) and imaginary angles (`|c₀| > 1`). -/
def IsIsogonal (C₀ C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) : Prop :=
  1 - 2 * inversiveInvariant C₁ C₀ = c₀ ∧
    1 - 2 * inversiveInvariant C₂ C₀ = c₀ ∧
    1 - 2 * inversiveInvariant C₃ C₀ = c₀

/-- Definitional unfolding of `IsIsogonal`. -/
theorem isIsogonal_def (C₀ C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ =
      (1 - 2 * inversiveInvariant C₁ C₀ = c₀ ∧
        1 - 2 * inversiveInvariant C₂ C₀ = c₀ ∧
        1 - 2 * inversiveInvariant C₃ C₀ = c₀) := by rfl

@[simp, grind =]
theorem isIsogonal_iff {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ} :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔
      1 - 2 * inversiveInvariant C₁ C₀ = c₀ ∧
        1 - 2 * inversiveInvariant C₂ C₀ = c₀ ∧
        1 - 2 * inversiveInvariant C₃ C₀ = c₀ := by rfl

private lemma one_sub_two_inversiveInvariant_eq (X Y : OrientedCircle) :
    1 - 2 * inversiveInvariant X Y = X.b * Y.b + X.c * Y.c - (X.a * Y.d + Y.a * X.d) / 2 := by
  rw [inversiveInvariant_def]; ring

/-- Linear system equivalent to `IsIsogonal`:
`2 bᵢ b₀ + 2 cᵢ c₀' - aᵢ d₀ - dᵢ a₀ = 2 c₀` for `i = 1, 2, 3`. -/
theorem sys3Iso_iff (C₀ C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔
      (2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.a * C₀.d - C₁.d * C₀.a = 2 * c₀) ∧
      (2 * C₂.b * C₀.b + 2 * C₂.c * C₀.c - C₂.a * C₀.d - C₂.d * C₀.a = 2 * c₀) ∧
      (2 * C₃.b * C₀.b + 2 * C₃.c * C₀.c - C₃.a * C₀.d - C₃.d * C₀.a = 2 * c₀) := by
  simp only [isIsogonal_iff, one_sub_two_inversiveInvariant_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma linSys_comb {C₁ C₂ C₃ : OrientedCircle} {ra rb rc rd rhs : ℝ}
    (h1 : 2 * C₁.b * rb + 2 * C₁.c * rc - C₁.a * rd - C₁.d * ra = 2 * rhs)
    (h2 : 2 * C₂.b * rb + 2 * C₂.c * rc - C₂.a * rd - C₂.d * ra = 2 * rhs)
    (h3 : 2 * C₃.b * rb + 2 * C₃.c * rc - C₃.a * rd - C₃.d * ra = 2 * rhs) (α₁ α₂ α₃ : ℝ) :
    α₁ * (2 * C₁.b * rb + 2 * C₁.c * rc - C₁.a * rd - C₁.d * ra - 2 * rhs) +
    α₂ * (2 * C₂.b * rb + 2 * C₂.c * rc - C₂.a * rd - C₂.d * ra - 2 * rhs) +
    α₃ * (2 * C₃.b * rb + 2 * C₃.c * rc - C₃.a * rd - C₃.d * ra - 2 * rhs) = 0 := by
  rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]; ring

private lemma cramer_of_linSys {C₁ C₂ C₃ : OrientedCircle} {ra rb rc rd rhs : ℝ}
    (h1 : 2 * C₁.b * rb + 2 * C₁.c * rc - C₁.a * rd - C₁.d * ra = 2 * rhs)
    (h2 : 2 * C₂.b * rb + 2 * C₂.c * rc - C₂.a * rd - C₂.d * ra = 2 * rhs)
    (h3 : 2 * C₃.b * rb + 2 * C₃.c * rc - C₃.a * rd - C₃.d * ra = 2 * rhs) :
    rb * delta4 C₁ C₂ C₃ = ra * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * rhs ∧
    rc * delta4 C₁ C₂ C₃ = ra * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * rhs ∧
    rd * delta4 C₁ C₂ C₃ = ra * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * rhs := by
  refine ⟨?_, ?_, ?_⟩
  · have hc := linSys_comb h1 h2 h3 ((C₂.a * C₃.c - C₃.a * C₂.c) / 2)
      (-(C₁.a * C₃.c - C₃.a * C₁.c) / 2) ((C₁.a * C₂.c - C₂.a * C₁.c) / 2)
    rw [delta4_eq, delta2_eq, deltaAC_eq]; linear_combination -hc
  · have hc := linSys_comb h1 h2 h3 (-(C₂.a * C₃.b - C₃.a * C₂.b) / 2)
      ((C₁.a * C₃.b - C₃.a * C₁.b) / 2) (-(C₁.a * C₂.b - C₂.a * C₁.b) / 2)
    rw [delta4_eq, delta3_eq, deltaAB_eq]; linear_combination -hc
  · have hc := linSys_comb h1 h2 h3 (C₂.b * C₃.c - C₃.b * C₂.c)
      (-(C₁.b * C₃.c - C₃.b * C₁.c)) (C₁.b * C₂.c - C₂.b * C₁.c)
    rw [delta4_eq, delta1_eq, deltaBC_eq]; linear_combination -hc

/-- Cramer elimination relations for any solution of `IsIsogonal`
(valid unconditionally, even when `Δ₄ = 0`). -/
theorem solveLinIso_of_sys3Iso {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    C₀.b * delta4 C₁ C₂ C₃ = C₀.a * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀ ∧
    C₀.c * delta4 C₁ C₂ C₃ = C₀.a * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀ ∧
    C₀.d * delta4 C₁ C₂ C₃ = C₀.a * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀ := by
  rcases (sys3Iso_iff C₀ C₁ C₂ C₃ c₀).mp h with ⟨h1, h2, h3⟩
  exact cramer_of_linSys h1 h2 h3

private lemma hom_linSys_prop {C₁ C₂ C₃ : OrientedCircle} {ra rb rc rd : ℝ}
    (h1 : 2 * C₁.b * rb + 2 * C₁.c * rc - C₁.a * rd - C₁.d * ra = 0)
    (h2 : 2 * C₂.b * rb + 2 * C₂.c * rc - C₂.a * rd - C₂.d * ra = 0)
    (h3 : 2 * C₃.b * rb + 2 * C₃.c * rc - C₃.a * rd - C₃.d * ra = 0)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) :
    ∃ t : ℝ, ra = t * delta4 C₁ C₂ C₃ ∧ rb = t * delta2 C₁ C₂ C₃ ∧
      rc = t * delta3 C₁ C₂ C₃ ∧ rd = t * delta1 C₁ C₂ C₃ := by
  have hr1 : 2 * C₁.b * rb + 2 * C₁.c * rc - C₁.a * rd - C₁.d * ra = 2 * 0 := by linarith
  have hr2 : 2 * C₂.b * rb + 2 * C₂.c * rc - C₂.a * rd - C₂.d * ra = 2 * 0 := by linarith
  have hr3 : 2 * C₃.b * rb + 2 * C₃.c * rc - C₃.a * rd - C₃.d * ra = 2 * 0 := by linarith
  rcases cramer_of_linSys hr1 hr2 hr3 with ⟨e4b, e4c, e4d⟩
  have e2c : rc * delta2 C₁ C₂ C₃ = rb * delta3 C₁ C₂ C₃ := by
    have hc := linSys_comb hr1 hr2 hr3 (C₂.a * C₃.d - C₃.a * C₂.d)
      (-(C₁.a * C₃.d - C₃.a * C₁.d)) (C₁.a * C₂.d - C₂.a * C₁.d)
    rw [delta2_eq, delta3_eq]; linear_combination hc / 4
  have e2d : rd * delta2 C₁ C₂ C₃ = rb * delta1 C₁ C₂ C₃ := by
    have hc := linSys_comb hr1 hr2 hr3 (C₂.c * C₃.d - C₃.c * C₂.d)
      (-(C₁.c * C₃.d - C₃.c * C₁.d)) (C₁.c * C₂.d - C₂.c * C₁.d)
    rw [delta2_eq, delta1_eq]; linear_combination hc / 2
  have e3d : rd * delta3 C₁ C₂ C₃ = rc * delta1 C₁ C₂ C₃ := by
    have hc := linSys_comb hr1 hr2 hr3 (C₂.b * C₃.d - C₃.b * C₂.d)
      (-(C₁.b * C₃.d - C₃.b * C₁.d)) (C₁.b * C₂.d - C₂.b * C₁.d)
    rw [delta3_eq, delta1_eq]; linear_combination -hc / 2
  by_cases hd4 : delta4 C₁ C₂ C₃ ≠ 0
  · refine ⟨ra / delta4 C₁ C₂ C₃, ?_, ?_, ?_, ?_⟩ <;> field_simp [hd4] <;> linarith
  · push Not at hd4
    by_cases hd2 : delta2 C₁ C₂ C₃ ≠ 0
    · refine ⟨rb / delta2 C₁ C₂ C₃, ?_, ?_, ?_, ?_⟩ <;> field_simp [hd2] <;> linarith
    · push Not at hd2
      have hd3 : delta3 C₁ C₂ C₃ ≠ 0 := by
        intro hd3; have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
        rw [hd4, hd2, hd3] at h4U; exact hU (by linarith)
      refine ⟨rc / delta3 C₁ C₂ C₃, ?_, ?_, ?_, ?_⟩ <;> field_simp [hd3] <;> linarith

private lemma isIsogonal_shift_prop {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) (hU : tripleU C₁ C₂ C₃ ≠ 0) :
    ∃ t : ℝ,
      tripleU C₁ C₂ C₃ * C₀.a = c₀ * tripleV C₁ C₂ C₃ + t * delta4 C₁ C₂ C₃ ∧
      tripleU C₁ C₂ C₃ * C₀.b = c₀ * tripleVb C₁ C₂ C₃ + t * delta2 C₁ C₂ C₃ ∧
      tripleU C₁ C₂ C₃ * C₀.c = c₀ * tripleVc C₁ C₂ C₃ + t * delta3 C₁ C₂ C₃ ∧
      tripleU C₁ C₂ C₃ * C₀.d = c₀ * tripleVd C₁ C₂ C₃ + t * delta1 C₁ C₂ C₃ := by
  rcases (sys3Iso_iff C₀ C₁ C₂ C₃ c₀).mp h with ⟨hs1, hs2, hs3⟩
  let ra := tripleU C₁ C₂ C₃ * C₀.a - c₀ * tripleV C₁ C₂ C₃
  let rb := tripleU C₁ C₂ C₃ * C₀.b - c₀ * tripleVb C₁ C₂ C₃
  let rc := tripleU C₁ C₂ C₃ * C₀.c - c₀ * tripleVc C₁ C₂ C₃
  let rd := tripleU C₁ C₂ C₃ * C₀.d - c₀ * tripleVd C₁ C₂ C₃
  obtain ⟨t, hta, htb, htc, htd⟩ := hom_linSys_prop (ra := ra) (rb := rb) (rc := rc) (rd := rd)
    (by dsimp only [ra, rb, rc, rd]
        linear_combination tripleU C₁ C₂ C₃ * hs1 - c₀ * tripleV_pairing_fst C₁ C₂ C₃)
    (by dsimp only [ra, rb, rc, rd]
        linear_combination tripleU C₁ C₂ C₃ * hs2 - c₀ * tripleV_pairing_snd C₁ C₂ C₃)
    (by dsimp only [ra, rb, rc, rd]
        linear_combination tripleU C₁ C₂ C₃ * hs3 - c₀ * tripleV_pairing_thd C₁ C₂ C₃) hU
  exact ⟨t, by linarith, by linarith, by linarith, by linarith⟩

/-- Unconditional Minkowski pairing identity `-Δ₂ Δ_{ac} + Δ₃ Δ_{ab} + Δ₄ Δ_{bc} = -4 V`. -/
theorem delta_dot_simAxis_eq (C₁ C₂ C₃ : OrientedCircle) :
    -delta2 C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + delta3 C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ +
      delta4 C₁ C₂ C₃ * deltaBC C₁ C₂ C₃ = -4 * tripleV C₁ C₂ C₃ := by
  let pairL := fun (X Y Z : OrientedCircle) => X.b * (Y.b - Z.b) + X.c * (Y.c - Z.c) -
    (X.a * (Y.d - Z.d) + X.d * (Y.a - Z.a)) / 2
  have hcb : -delta2 C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + delta3 C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ +
      delta4 C₁ C₂ C₃ * deltaBC C₁ C₂ C₃ =
      C₁.a * (pairL C₂ C₂ C₁ * pairL C₃ C₃ C₁ - pairL C₂ C₃ C₁ * pairL C₃ C₂ C₁) -
      C₂.a * (pairL C₁ C₂ C₁ * pairL C₃ C₃ C₁ - pairL C₁ C₃ C₁ * pairL C₃ C₂ C₁) +
      C₃.a * (pairL C₁ C₂ C₁ * pairL C₂ C₃ C₁ - pairL C₁ C₃ C₁ * pairL C₂ C₂ C₁) := by
    simp only [pairL, delta2_eq, delta3_eq, delta4_eq, deltaAB_eq, deltaAC_eq, deltaBC_eq]; ring
  have hp12 : pairL C₁ C₂ C₁ = -2 * inversiveInvariant C₁ C₂ := by
    simp only [pairL, inversiveInvariant_def]; linarith [C₁.norm_eq]
  have hp13 : pairL C₁ C₃ C₁ = -2 * inversiveInvariant C₃ C₁ := by
    simp only [pairL, inversiveInvariant_def]; linarith [C₁.norm_eq]
  have hp22 : pairL C₂ C₂ C₁ = 2 * inversiveInvariant C₁ C₂ := by
    simp only [pairL, inversiveInvariant_def]; linarith [C₂.norm_eq]
  have hp23 : pairL C₂ C₃ C₁ = 2 * inversiveInvariant C₁ C₂ - 2 * inversiveInvariant C₂ C₃ := by
    simp only [pairL, inversiveInvariant_def]; ring
  have hp32 : pairL C₃ C₂ C₁ = 2 * inversiveInvariant C₃ C₁ - 2 * inversiveInvariant C₂ C₃ := by
    simp only [pairL, inversiveInvariant_def]; ring
  have hp33 : pairL C₃ C₃ C₁ = 2 * inversiveInvariant C₃ C₁ := by
    simp only [pairL, inversiveInvariant_def]; linarith [C₃.norm_eq]
  rw [hcb, hp12, hp13, hp22, hp23, hp32, hp33, tripleV_def]
  simp only [tripleWeight_def]; ring

/-- Quadratic curvature equation `U a₀² - 2 V c₀ a₀ + W' = 0`, valid
unconditionally for every solution `C₀` of `IsIsogonal C₀ C₁ C₂ C₃ c₀` (including `Δ₄ = 0`
and `U = 0`). -/
theorem isoMain_of_sys3Iso {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    tripleU C₁ C₂ C₃ * C₀.a ^ 2 - 2 * tripleV C₁ C₂ C₃ * c₀ * C₀.a +
      isoWPrime C₁ C₂ C₃ c₀ = 0 := by
  rcases solveLinIso_of_sys3Iso h with ⟨hb, hc, hd⟩
  by_cases hd4 : delta4 C₁ C₂ C₃ ≠ 0
  · have hsq : delta4 C₁ C₂ C₃ ^ 2 * (C₀.b ^ 2 + C₀.c ^ 2 - C₀.a * C₀.d - 1) = 0 := by
      rw [C₀.norm_eq]; ring
    rw [isoWPrime_eq_tripleG]
    have hexp : 4 * (tripleU C₁ C₂ C₃ * C₀.a ^ 2 - 2 * tripleV C₁ C₂ C₃ * c₀ * C₀.a +
        (tripleG C₁ C₂ C₃ * c₀ ^ 2 - delta4 C₁ C₂ C₃ ^ 2 / 4)) = 0 := by
      linear_combination
        hsq - (C₀.b * delta4 C₁ C₂ C₃ + (C₀.a * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀)) * hb -
        (C₀.c * delta4 C₁ C₂ C₃ + (C₀.a * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀)) * hc +
        C₀.a * delta4 C₁ C₂ C₃ * hd + C₀.a ^ 2 * four_mul_tripleU_eq_deltas C₁ C₂ C₃ -
        2 * C₀.a * c₀ * delta_dot_simAxis_eq C₁ C₂ C₃ +
        4 * c₀ ^ 2 * tripleG_eq_deltas C₁ C₂ C₃
    linarith
  · push Not at hd4
    by_cases hU : tripleU C₁ C₂ C₃ = 0
    · have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃; rw [hU, hd4] at h4U
      have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃; rw [hU, hd4] at hVW
      have hd2 : delta2 C₁ C₂ C₃ = 0 := by
        nlinarith [sq_nonneg (delta2 C₁ C₂ C₃), sq_nonneg (delta3 C₁ C₂ C₃)]
      have hd3 : delta3 C₁ C₂ C₃ = 0 := by
        nlinarith [sq_nonneg (delta2 C₁ C₂ C₃), sq_nonneg (delta3 C₁ C₂ C₃)]
      have hV : tripleV C₁ C₂ C₃ = 0 := by nlinarith [sq_nonneg (tripleV C₁ C₂ C₃)]
      rw [hd4, hd2] at hb; rw [hd4, hd3] at hc; rw [isoWPrime_eq_tripleG, hU, hV, hd4]
      have hGc : tripleG C₁ C₂ C₃ * c₀ ^ 2 = 0 := by
        linear_combination c₀ ^ 2 * tripleG_eq_deltas C₁ C₂ C₃ +
          deltaAC C₁ C₂ C₃ * c₀ * hb / 4 - deltaAB C₁ C₂ C₃ * c₀ * hc / 4
      linarith
    · obtain ⟨t, hta, -, -, -⟩ := isIsogonal_shift_prop h hU
      rw [hd4, mul_zero, add_zero] at hta
      have hdisc := isoDisc_identity C₁ C₂ C₃ c₀; rw [hd4] at hdisc
      have hmul : tripleU C₁ C₂ C₃ *
          (tripleU C₁ C₂ C₃ * C₀.a ^ 2 - 2 * tripleV C₁ C₂ C₃ * c₀ * C₀.a +
            isoWPrime C₁ C₂ C₃ c₀) = 0 := by
        linear_combination (tripleU C₁ C₂ C₃ * C₀.a - c₀ * tripleV C₁ C₂ C₃) * hta - hdisc
      exact (mul_eq_zero.mp hmul).resolve_left hU

end IsogonalSystem

/-! ### Section 2: Similarity Centers and the Similarity Axis -/

section SimilarityAxis

/-- Pairwise similarity center `M₁₂` lies on the similarity axis whenever `a₁ ≠ a₂`. -/
theorem similarityCenter_mem_similarityAxis_fst {C₁ C₂ C₃ : OrientedCircle} (hne : C₁.a ≠ C₂.a) :
    similarityAxisEval C₁ C₂ C₃ (similarityCenter C₁ C₂) = 0 := by
  have hdiff : C₁.a - C₂.a ≠ 0 := sub_ne_zero.mpr hne
  rw [similarityAxisEval_def, similarityCenter_apply_zero, similarityCenter_apply_one,
    deltaAC_eq, deltaAB_eq, deltaBC_eq]
  field_simp [hdiff]; ring

/-- Pairwise similarity center `M₂₃` lies on the similarity axis whenever `a₂ ≠ a₃`. -/
theorem similarityCenter_mem_similarityAxis_snd {C₁ C₂ C₃ : OrientedCircle} (hne : C₂.a ≠ C₃.a) :
    similarityAxisEval C₁ C₂ C₃ (similarityCenter C₂ C₃) = 0 := by
  have h := similarityCenter_mem_similarityAxis_fst (C₁ := C₂) (C₂ := C₃) (C₃ := C₁) hne
  rw [similarityAxisEval_def, deltaAC_cycle, deltaAB_cycle, deltaBC_cycle] at h
  rwa [similarityAxisEval_def]

/-- Pairwise similarity center `M₃₁` lies on the similarity axis whenever `a₃ ≠ a₁`. -/
theorem similarityCenter_mem_similarityAxis_thd {C₁ C₂ C₃ : OrientedCircle} (hne : C₃.a ≠ C₁.a) :
    similarityAxisEval C₁ C₂ C₃ (similarityCenter C₃ C₁) = 0 := by
  have h := similarityCenter_mem_similarityAxis_snd (C₁ := C₂) (C₂ := C₃) (C₃ := C₁) hne
  rw [similarityAxisEval_def, deltaAC_cycle, deltaAB_cycle, deltaBC_cycle] at h
  rwa [similarityAxisEval_def]

/-- `G = 0` holds iff the similarity-axis direction vector `(Δ_{ac}, -Δ_{ab})` vanishes. -/
theorem tripleG_eq_zero_iff_deltas (C₁ C₂ C₃ : OrientedCircle) :
    tripleG C₁ C₂ C₃ = 0 ↔ deltaAB C₁ C₂ C₃ = 0 ∧ deltaAC C₁ C₂ C₃ = 0 := by
  rw [tripleG_eq_deltas]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg (deltaAB C₁ C₂ C₃), sq_nonneg (deltaAC C₁ C₂ C₃)],
           by nlinarith [sq_nonneg (deltaAB C₁ C₂ C₃), sq_nonneg (deltaAC C₁ C₂ C₃)]⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

end SimilarityAxis

/-! ### Section 3: General `U ≠ 0` Isogonal Solver and Yaglom's Theorem XVI -/

section GeneralIsogonal

private lemma isoGeneralSolution_norm_eq (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((c₀ * tripleVb C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta2 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃) ^ 2 +
      ((c₀ * tripleVc C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta3 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃) ^ 2 -
      ((c₀ * tripleV C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta4 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃) *
        ((c₀ * tripleVd C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta1 C₁ C₂ C₃) /
          tripleU C₁ C₂ C₃) = 1 := by
  set sd := s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀)
  have hsd2 : sd ^ 2 = isoDisc C₁ C₂ C₃ c₀ := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp only [sd]; rw [mul_pow, hs2, one_mul, Real.sq_sqrt hD]
  field_simp [hU]
  linear_combination c₀ ^ 2 * tripleV_norm_eq C₁ C₂ C₃ +
    2 * c₀ * sd * tripleV_lorentz_delta C₁ C₂ C₃ -
    sd ^ 2 * four_mul_tripleU_eq_deltas C₁ C₂ C₃ +
    4 * tripleU C₁ C₂ C₃ * hsd2 + 4 * tripleU C₁ C₂ C₃ * isoDisc_def C₁ C₂ C₃ c₀

/-- General `U ≠ 0` isogonal solution circle `C₀^±(c₀)`. -/
def isoGeneralSolution (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀)
    (s : ℝ) (hs : s = 1 ∨ s = -1) : OrientedCircle :=
  let S := s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀)
  mkCoeffs ((c₀ * tripleV C₁ C₂ C₃ + S * delta4 C₁ C₂ C₃) / tripleU C₁ C₂ C₃)
    ((c₀ * tripleVb C₁ C₂ C₃ + S * delta2 C₁ C₂ C₃) / tripleU C₁ C₂ C₃)
    ((c₀ * tripleVc C₁ C₂ C₃ + S * delta3 C₁ C₂ C₃) / tripleU C₁ C₂ C₃)
    ((c₀ * tripleVd C₁ C₂ C₃ + S * delta1 C₁ C₂ C₃) / tripleU C₁ C₂ C₃)
    (isoGeneralSolution_norm_eq C₁ C₂ C₃ c₀ hU hD s hs)

theorem isoGeneralSolution_a (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs).a =
      (c₀ * tripleV C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta4 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃ := by rw [isoGeneralSolution, mkCoeffs_a]

theorem isoGeneralSolution_b (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs).b =
      (c₀ * tripleVb C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta2 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃ := by rw [isoGeneralSolution, mkCoeffs_b]

theorem isoGeneralSolution_c (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs).c =
      (c₀ * tripleVc C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta3 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃ := by rw [isoGeneralSolution, mkCoeffs_c]

theorem isoGeneralSolution_d (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs).d =
      (c₀ * tripleVd C₁ C₂ C₃ + s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta1 C₁ C₂ C₃) /
        tripleU C₁ C₂ C₃ := by rw [isoGeneralSolution, mkCoeffs_d]

/-- Every `isoGeneralSolution` satisfies `IsIsogonal C₀ C₁ C₂ C₃ c₀`. -/
theorem isoGeneralSolution_isIsogonal (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsIsogonal (isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs) C₁ C₂ C₃ c₀ := by
  rw [sys3Iso_iff, isoGeneralSolution_a, isoGeneralSolution_b, isoGeneralSolution_c,
    isoGeneralSolution_d]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hU]; linear_combination c₀ * tripleV_pairing_fst C₁ C₂ C₃ -
      s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta_row_syzygy_fst C₁ C₂ C₃
  · field_simp [hU]; linear_combination c₀ * tripleV_pairing_snd C₁ C₂ C₃ -
      s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta_row_syzygy_snd C₁ C₂ C₃
  · field_simp [hU]; linear_combination c₀ * tripleV_pairing_thd C₁ C₂ C₃ -
      s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) * delta_row_syzygy_thd C₁ C₂ C₃

/-- Complete classification of `IsIsogonal` solutions for `U ≠ 0`: solutions exist iff
`0 ≤ isoDisc C₁ C₂ C₃ c₀`, and are precisely the two branches `s = ±1` of
`isoGeneralSolution`. -/
theorem isoGeneral_iff {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (hU : tripleU C₁ C₂ C₃ ≠ 0) :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔
      ∃ (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1),
        C₀ = isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs := by
  constructor
  · intro h
    obtain ⟨t, ha, hb, hc, hd⟩ := isIsogonal_shift_prop h hU
    have ht2 : t ^ 2 = isoDisc C₁ C₂ C₃ c₀ := by
      have hU2 : tripleU C₁ C₂ C₃ ^ 2 * (C₀.b ^ 2 + C₀.c ^ 2 - C₀.a * C₀.d - 1) = 0 := by
        rw [C₀.norm_eq]; ring
      have h4Ut : 4 * tripleU C₁ C₂ C₃ * (t ^ 2 - isoDisc C₁ C₂ C₃ c₀) = 0 := by
        linear_combination hU2 -
          (tripleU C₁ C₂ C₃ * C₀.b + (c₀ * tripleVb C₁ C₂ C₃ + t * delta2 C₁ C₂ C₃)) * hb -
          (tripleU C₁ C₂ C₃ * C₀.c + (c₀ * tripleVc C₁ C₂ C₃ + t * delta3 C₁ C₂ C₃)) * hc +
          tripleU C₁ C₂ C₃ * C₀.a * hd + (c₀ * tripleVd C₁ C₂ C₃ + t * delta1 C₁ C₂ C₃) * ha -
          c₀ ^ 2 * tripleV_norm_eq C₁ C₂ C₃ - 2 * c₀ * t * tripleV_lorentz_delta C₁ C₂ C₃ +
          t ^ 2 * four_mul_tripleU_eq_deltas C₁ C₂ C₃ -
          4 * tripleU C₁ C₂ C₃ * isoDisc_def C₁ C₂ C₃ c₀
      linarith [(mul_eq_zero.mp h4Ut).resolve_left (mul_ne_zero (by norm_num) hU)]
    have hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀ := by rw [← ht2]; positivity
    have hcases : t = Real.sqrt (isoDisc C₁ C₂ C₃ c₀) ∨
        t = -Real.sqrt (isoDisc C₁ C₂ C₃ c₀) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt hD, ht2])
    have mkEq : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1), t = s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀) →
        C₀ = isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs := fun s hs ht => by
      apply ext_coeffs <;> simp only [isoGeneralSolution_a, isoGeneralSolution_b,
        isoGeneralSolution_c, isoGeneralSolution_d] <;> rw [← ht] <;> field_simp [hU] <;> linarith
    rcases hcases with ht | ht
    · exact ⟨hD, 1, Or.inl rfl, mkEq 1 (Or.inl rfl) (by linarith)⟩
    · exact ⟨hD, -1, Or.inr rfl, mkEq (-1) (Or.inr rfl) (by linarith)⟩
  · rintro ⟨hD, s, hs, rfl⟩; exact isoGeneralSolution_isIsogonal C₁ C₂ C₃ c₀ hU hD s hs

/-- Reversal symmetry `C₀⁺(c₀) = -C₀⁻(-c₀)`. -/
theorem isoGeneralSolution_neg_eq (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    have hDneg : 0 ≤ isoDisc C₁ C₂ C₃ (-c₀) := by rwa [isoDisc_def, neg_sq, ← isoDisc_def]
    have hsneg : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    isoGeneralSolution C₁ C₂ C₃ c₀ hU hD s hs =
      -isoGeneralSolution C₁ C₂ C₃ (-c₀) hU hDneg (-s) hsneg := by
  intro hDneg hsneg
  have hDeq : isoDisc C₁ C₂ C₃ (-c₀) = isoDisc C₁ C₂ C₃ c₀ := by
    rw [isoDisc_def, isoDisc_def]; ring
  apply ext_coeffs <;> simp only [neg_a, neg_b, neg_c, neg_d, isoGeneralSolution_a,
    isoGeneralSolution_b, isoGeneralSolution_c, isoGeneralSolution_d, hDeq] <;> ring

/-- Yaglom's Theorem XVI (algebraic form): the radical-axis linear combination of any two
solutions `C₀₁, C₀₂` in the `U ≠ 0` isogonal family is a scalar multiple of the similarity axis
form `similarityAxisEval C₁ C₂ C₃ p`. -/
theorem isogonal_radicalAxis_eval_eq (C₁ C₂ C₃ : OrientedCircle) (c₁ c₂ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD₁ : 0 ≤ isoDisc C₁ C₂ C₃ c₁) (hD₂ : 0 ≤ isoDisc C₁ C₂ C₃ c₂)
    (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let C₀₁ := isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁
    let C₀₂ := isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂
    C₀₁.a * C₀₂.eval p - C₀₂.a * C₀₁.eval p =
      2 * (c₁ * (s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)) -
        c₂ * (s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁))) / tripleU C₁ C₂ C₃ *
        similarityAxisEval C₁ C₂ C₃ p := by
  intro C₀₁ C₀₂
  rw [eval_def, eval_def, similarityAxisEval_def]
  simp only [C₀₁, C₀₂, isoGeneralSolution_a, isoGeneralSolution_b, isoGeneralSolution_c,
    isoGeneralSolution_d]
  set S₁ := s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁)
  set S₂ := s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)
  field_simp [hU]
  linear_combination (c₁ * S₂ - c₂ * S₁) *
    (2 * p 0 * tripleBV_b C₁ C₂ C₃ + 2 * p 1 * tripleBV_c C₁ C₂ C₃ + tripleBV_d C₁ C₂ C₃)

/-- Yaglom's Theorem XVI (set equality): whenever two `U ≠ 0` isogonal solutions have a
well-defined radical axis (`0 < radAxisNormSq C₀₁ C₀₂`), that radical axis coincides with the
similarity axis `{p | similarityAxisEval C₁ C₂ C₃ p = 0}`. -/
theorem isogonal_radicalAxis_eq_similarityAxis (C₁ C₂ C₃ : OrientedCircle) (c₁ c₂ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD₁ : 0 ≤ isoDisc C₁ C₂ C₃ c₁) (hD₂ : 0 ≤ isoDisc C₁ C₂ C₃ c₂)
    (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hpos : 0 < radAxisNormSq (isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁)
      (isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂)) :
    (radicalAxis (isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁)
      (isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂) hpos :
        Set (EuclideanSpace ℝ (Fin 2))) =
      {p | similarityAxisEval C₁ C₂ C₃ p = 0} := by
  set C₀₁ := isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁
  set C₀₂ := isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂
  set detCS := c₁ * (s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)) -
    c₂ * (s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁))
  have hdetne : detCS ≠ 0 := by
    intro h0
    have hev : ∀ p, (radicalAxis C₀₁ C₀₂ hpos).eval p = 0 := fun p => by
      rw [eval_radicalAxis, isogonal_radicalAxis_eval_eq]
      change 2 * detCS / tripleU C₁ C₂ C₃ * similarityAxisEval C₁ C₂ C₃ p / _ = 0
      rw [h0]; simp
    have hnorm := (radicalAxis C₀₁ C₀₂ hpos).norm_eq; rw [radicalAxis_a] at hnorm
    have hzero := hev 0; rw [eval_def, radicalAxis_a] at hzero
    simp only [PiLp.zero_apply, norm_zero, sq, mul_zero, add_zero, zero_add] at hzero
    have he1 := hev (WithLp.toLp 2 ![1, 0]); have he2 := hev (WithLp.toLp 2 ![0, 1])
    rw [eval_def, radicalAxis_a, hzero] at he1 he2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero,
      mul_one, mul_zero] at he1 he2
    nlinarith
  have hsqrtpos : 0 < Real.sqrt (radAxisNormSq C₀₁ C₀₂) := Real.sqrt_pos.mpr hpos
  ext p
  rw [mem_coe_iff, mem_iff_eval_eq_zero, eval_radicalAxis, Set.mem_ofPred_eq,
    isogonal_radicalAxis_eval_eq]
  change 2 * detCS / tripleU C₁ C₂ C₃ * similarityAxisEval C₁ C₂ C₃ p /
    Real.sqrt (radAxisNormSq C₀₁ C₀₂) = 0 ↔ similarityAxisEval C₁ C₂ C₃ p = 0
  have hfac : 2 * detCS / tripleU C₁ C₂ C₃ ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hdetne) hU
  rw [div_eq_zero_iff, mul_eq_zero]; simp [hfac, hsqrtpos.ne']

/-- Yaglom's Theorem XVI (centers line): when `Δ₄ ≠ 0`, the center of every circle `C₀`
(`C₀.a ≠ 0`) solving `IsIsogonal C₀ C₁ C₂ C₃ c₀` lies on the perpendicular dropped from
`radicalCenter C₁ C₂ C₃` to the similarity axis `x Δ_{ac} - y Δ_{ab} + Δ_{bc} = 0`. -/
theorem isogonal_centers_perp_similarityAxis {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (ha0 : C₀.a ≠ 0) (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    deltaAB C₁ C₂ C₃ * (C₀.center 0 - radicalCenter C₁ C₂ C₃ 0) +
      deltaAC C₁ C₂ C₃ * (C₀.center 1 - radicalCenter C₁ C₂ C₃ 1) = 0 := by
  rcases solveLinIso_of_sys3Iso h with ⟨hb, hc, -⟩
  rw [center_apply_zero, center_apply_one, radicalCenter_apply_zero, radicalCenter_apply_one]
  field_simp [ha0, hd4]
  linear_combination -deltaAB C₁ C₂ C₃ * hb - deltaAC C₁ C₂ C₃ * hc

/-! #### Pencil Type and Focal Chord Distance (`G ≠ 0`) -/

private def deltaAD (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  (C₁.a * C₂.d - C₂.a * C₁.d) + (C₂.a * C₃.d - C₃.a * C₂.d) + (C₃.a * C₁.d - C₁.a * C₃.d)

private lemma isogonal_diff_eliminations {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    (2 * deltaAB C₁ C₂ C₃ * C₀.b + 2 * deltaAC C₁ C₂ C₃ * C₀.c = deltaAD C₁ C₂ C₃ * C₀.a) ∧
    (2 * deltaBC C₁ C₂ C₃ * C₀.b - deltaAC C₁ C₂ C₃ * C₀.d + deltaCD C₁ C₂ C₃ * C₀.a = 0) ∧
    (2 * deltaBC C₁ C₂ C₃ * C₀.c + deltaAB C₁ C₂ C₃ * C₀.d - deltaBD C₁ C₂ C₃ * C₀.a = 0) := by
  rcases (sys3Iso_iff C₀ C₁ C₂ C₃ c₀).mp h with ⟨h1, h2, h3⟩
  have hd21 : 2 * (C₂.b - C₁.b) * C₀.b + 2 * (C₂.c - C₁.c) * C₀.c -
      (C₂.a - C₁.a) * C₀.d - (C₂.d - C₁.d) * C₀.a = 0 := by linarith
  have hd31 : 2 * (C₃.b - C₁.b) * C₀.b + 2 * (C₃.c - C₁.c) * C₀.c -
      (C₃.a - C₁.a) * C₀.d - (C₃.d - C₁.d) * C₀.a = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaAB_eq, deltaAC_eq, deltaAD]
    linear_combination (C₂.a - C₁.a) * hd31 - (C₃.a - C₁.a) * hd21
  · rw [deltaBC_eq, deltaAC_eq, deltaCD_eq]
    linear_combination (C₃.c - C₁.c) * hd21 - (C₂.c - C₁.c) * hd31
  · rw [deltaBC_eq, deltaAB_eq, deltaBD_eq]
    linear_combination (C₂.b - C₁.b) * hd31 - (C₃.b - C₁.b) * hd21

private lemma diff_gram_det_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaBC C₁ C₂ C₃ ^ 2 - deltaAD C₁ C₂ C₃ ^ 2 / 4 +
      deltaAB C₁ C₂ C₃ * deltaBD C₁ C₂ C₃ + deltaAC C₁ C₂ C₃ * deltaCD C₁ C₂ C₃ =
      -4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
  let uA := C₂.a - C₁.a; let uB := C₂.b - C₁.b; let uC := C₂.c - C₁.c; let uD := C₂.d - C₁.d
  let vA := C₃.a - C₁.a; let vB := C₃.b - C₁.b; let vC := C₃.c - C₁.c; let vD := C₃.d - C₁.d
  let luu := uB ^ 2 + uC ^ 2 - uA * uD
  let lvv := vB ^ 2 + vC ^ 2 - vA * vD
  let luv := uB * vB + uC * vC - (uA * vD + vA * uD) / 2
  have h1 : luu = 4 * inversiveInvariant C₁ C₂ := by
    have hn1 := C₁.norm_eq; have hn2 := C₂.norm_eq
    simp only [luu, uA, uB, uC, uD, inversiveInvariant_def]; linarith
  have h2 : lvv = 4 * inversiveInvariant C₃ C₁ := by
    have hn1 := C₁.norm_eq; have hn3 := C₃.norm_eq
    simp only [lvv, vA, vB, vC, vD, inversiveInvariant_def]; linarith
  have h3 : luv = 2 * (inversiveInvariant C₁ C₂ + inversiveInvariant C₃ C₁ -
      inversiveInvariant C₂ C₃) := by
    have hn1 := C₁.norm_eq
    simp only [luv, uA, uB, uC, uD, vA, vB, vC, vD, inversiveInvariant_def]; linarith
  have hgram : luu * lvv - luv ^ 2 =
      -4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
    rw [h1, h2, h3, tripleU_def]; ring
  rw [← hgram]
  simp only [luu, lvv, luv, uA, uB, uC, uD, vA, vB, vC, vD,
    deltaBC_eq, deltaAD, deltaAB_eq, deltaBD_eq, deltaAC_eq, deltaCD_eq]
  ring

private def simAxisFoot (C₁ C₂ C₃ : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(2 * deltaBC C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + deltaAD C₁ C₂ C₃ * deltaAB C₁ C₂ C₃) /
        (8 * tripleG C₁ C₂ C₃),
       (2 * deltaBC C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ - deltaAD C₁ C₂ C₃ * deltaAC C₁ C₂ C₃) /
        (8 * tripleG C₁ C₂ C₃)]

private def simAxisPoint (C₁ C₂ C₃ : OrientedCircle) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![simAxisFoot C₁ C₂ C₃ 0 + t * deltaAB C₁ C₂ C₃,
      simAxisFoot C₁ C₂ C₃ 1 + t * deltaAC C₁ C₂ C₃]

private lemma simAxisPoint_mem_similarityAxis {C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0) (t : ℝ) :
    similarityAxisEval C₁ C₂ C₃ (simAxisPoint C₁ C₂ C₃ t) = 0 := by
  have hG8 : 8 * tripleG C₁ C₂ C₃ ≠ 0 := mul_ne_zero (by norm_num) hG
  apply mul_left_cancel₀ hG8
  have hL : 8 * tripleG C₁ C₂ C₃ * similarityAxisEval C₁ C₂ C₃ (simAxisPoint C₁ C₂ C₃ t) =
      2 * deltaBC C₁ C₂ C₃ *
        (4 * tripleG C₁ C₂ C₃ - (deltaAB C₁ C₂ C₃ ^ 2 + deltaAC C₁ C₂ C₃ ^ 2)) := by
    rw [similarityAxisEval_def]
    simp only [simAxisPoint, simAxisFoot, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hG8]; ring
  rw [hL, mul_zero]; linear_combination 8 * deltaBC C₁ C₂ C₃ * tripleG_eq_deltas C₁ C₂ C₃

private lemma exists_simAxisPoint_of_eval_zero {C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : similarityAxisEval C₁ C₂ C₃ p = 0) :
    ∃ t : ℝ, p = simAxisPoint C₁ C₂ C₃ t := by
  have hG4 : 4 * tripleG C₁ C₂ C₃ ≠ 0 := mul_ne_zero (by norm_num) hG
  have h4G : deltaAB C₁ C₂ C₃ ^ 2 + deltaAC C₁ C₂ C₃ ^ 2 = 4 * tripleG C₁ C₂ C₃ := by
    linarith [tripleG_eq_deltas C₁ C₂ C₃]
  let p₀ := simAxisPoint C₁ C₂ C₃ 0
  have hp₀ : similarityAxisEval C₁ C₂ C₃ p₀ = 0 := simAxisPoint_mem_similarityAxis hG 0
  have hdiff : (p 0 - p₀ 0) * deltaAC C₁ C₂ C₃ - (p 1 - p₀ 1) * deltaAB C₁ C₂ C₃ = 0 := by
    rw [similarityAxisEval_def] at hp hp₀; linarith
  refine ⟨((p 0 - p₀ 0) * deltaAB C₁ C₂ C₃ + (p 1 - p₀ 1) * deltaAC C₁ C₂ C₃) /
    (4 * tripleG C₁ C₂ C₃), ?_⟩
  ext i; fin_cases i
  · change p 0 = simAxisFoot C₁ C₂ C₃ 0 +
      ((p 0 - p₀ 0) * deltaAB C₁ C₂ C₃ + (p 1 - p₀ 1) * deltaAC C₁ C₂ C₃) /
      (4 * tripleG C₁ C₂ C₃) * deltaAB C₁ C₂ C₃
    simp only [p₀, simAxisPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero] at *
    field_simp [hG4]
    linear_combination -(p 0 - simAxisFoot C₁ C₂ C₃ 0) * h4G + deltaAC C₁ C₂ C₃ * hdiff
  · change p 1 = simAxisFoot C₁ C₂ C₃ 1 +
      ((p 0 - p₀ 0) * deltaAB C₁ C₂ C₃ + (p 1 - p₀ 1) * deltaAC C₁ C₂ C₃) /
      (4 * tripleG C₁ C₂ C₃) * deltaAC C₁ C₂ C₃
    simp only [p₀, simAxisPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero] at *
    field_simp [hG4]
    linear_combination -(p 1 - simAxisFoot C₁ C₂ C₃ 1) * h4G - deltaAB C₁ C₂ C₃ * hdiff

private lemma simAxisPoint_eval_expanded {C₀ C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0) (t : ℝ) :
    let u := -(2 * deltaBC C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ + deltaAD C₁ C₂ C₃ * deltaAB C₁ C₂ C₃)
    let v := 2 * deltaBC C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ - deltaAD C₁ C₂ C₃ * deltaAC C₁ C₂ C₃
    64 * tripleG C₁ C₂ C₃ ^ 2 * C₀.eval (simAxisPoint C₁ C₂ C₃ t) =
      C₀.a * ((u + 8 * tripleG C₁ C₂ C₃ * t * deltaAB C₁ C₂ C₃) ^ 2 +
        (v + 8 * tripleG C₁ C₂ C₃ * t * deltaAC C₁ C₂ C₃) ^ 2) +
      16 * tripleG C₁ C₂ C₃ *
        (C₀.b * (u + 8 * tripleG C₁ C₂ C₃ * t * deltaAB C₁ C₂ C₃) +
          C₀.c * (v + 8 * tripleG C₁ C₂ C₃ * t * deltaAC C₁ C₂ C₃)) +
      64 * tripleG C₁ C₂ C₃ ^ 2 * C₀.d := by
  have hnorm : ‖simAxisPoint C₁ C₂ C₃ t‖ ^ 2 =
      simAxisPoint C₁ C₂ C₃ t 0 ^ 2 + simAxisPoint C₁ C₂ C₃ t 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [eval_def, hnorm]
  simp only [simAxisPoint, simAxisFoot, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hG]; ring

private lemma eval_simAxisPoint_of_isIsogonal {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (hG : tripleG C₁ C₂ C₃ ≠ 0) (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) (t : ℝ) :
    C₀.eval (simAxisPoint C₁ C₂ C₃ t) =
      C₀.a * (4 * tripleG C₁ C₂ C₃ * t ^ 2 -
        (tripleU C₁ C₂ C₃ -
          4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
            inversiveInvariant C₃ C₁) / tripleG C₁ C₂ C₃) := by
  rcases isogonal_diff_eliminations h with ⟨he1, he2, he3⟩
  have hgram := diff_gram_det_eq C₁ C₂ C₃
  have hL := simAxisPoint_eval_expanded (C₀ := C₀) hG t
  set dab := deltaAB C₁ C₂ C₃; set dac := deltaAC C₁ C₂ C₃
  set dbc := deltaBC C₁ C₂ C₃; set dad := deltaAD C₁ C₂ C₃; set G := tripleG C₁ C₂ C₃
  have h4G : dab ^ 2 + dac ^ 2 = 4 * G := by linarith [tripleG_eq_deltas C₁ C₂ C₃]
  have hsq : (-(2 * dbc * dac + dad * dab)) ^ 2 + (2 * dbc * dab - dad * dac) ^ 2 =
      4 * G * (4 * dbc ^ 2 + dad ^ 2) := by
    linear_combination (4 * dbc ^ 2 + dad ^ 2) * h4G
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hG) : 64 * G ^ 2 ≠ 0)
  have hR : 64 * G ^ 2 * (C₀.a * (4 * G * t ^ 2 - (tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) / G)) =
      256 * G ^ 3 * C₀.a * t ^ 2 - 64 * G * C₀.a * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
    field_simp [hG]; ring
  rw [hL, hR]
  linear_combination
    (64 * G ^ 2 * t - 8 * G * dad) * he1 - 16 * G * dac * he2 + 16 * G * dab * he3 +
    16 * G * C₀.a * hgram + C₀.a * hsq +
    (64 * G ^ 2 * C₀.a * t ^ 2 - 16 * G * C₀.a * dad * t - 16 * G * C₀.d) * h4G

/-- Radius-squared minus squared distance from `C₀.center` to the similarity axis equals
`(U - 4 Q₁ Q₂ Q₃) / G` for every circle `C₀` (`C₀.a ≠ 0`) in the isogonal family when `G ≠ 0`. -/
theorem isogonal_radiusSq_sub_distSq_similarityAxis {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (hG : tripleG C₁ C₂ C₃ ≠ 0) (ha0 : C₀.a ≠ 0) (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    1 / C₀.a ^ 2 - similarityAxisEval C₁ C₂ C₃ C₀.center ^ 2 / (4 * tripleG C₁ C₂ C₃) =
      (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        tripleG C₁ C₂ C₃ := by
  have hev0 := eval_simAxisPoint_of_isIsogonal hG h 0
  rcases isogonal_diff_eliminations h with ⟨he1, -, -⟩
  have hL0 := simAxisPoint_eval_expanded (C₀ := C₀) hG 0
  have hfoot : C₀.eval (simAxisPoint C₁ C₂ C₃ 0) =
      C₀.a * (similarityAxisEval C₁ C₂ C₃ C₀.center ^ 2 / (4 * tripleG C₁ C₂ C₃) -
        1 / C₀.a ^ 2) := by
    set dab := deltaAB C₁ C₂ C₃; set dac := deltaAC C₁ C₂ C₃
    set dbc := deltaBC C₁ C₂ C₃; set dad := deltaAD C₁ C₂ C₃; set G := tripleG C₁ C₂ C₃
    have h4G : dab ^ 2 + dac ^ 2 = 4 * G := by linarith [tripleG_eq_deltas C₁ C₂ C₃]
    have hsq : (-(2 * dbc * dac + dad * dab)) ^ 2 + (2 * dbc * dab - dad * dac) ^ 2 =
        4 * G * (4 * dbc ^ 2 + dad ^ 2) := by
      linear_combination (4 * dbc ^ 2 + dad ^ 2) * h4G
    have hcross : (C₀.a * dbc - C₀.b * dac + C₀.c * dab) ^ 2 + (C₀.b * dab + C₀.c * dac) ^ 2 =
        4 * G * (C₀.b ^ 2 + C₀.c ^ 2) + C₀.a ^ 2 * dbc ^ 2 +
          2 * C₀.a * dbc * (-C₀.b * dac + C₀.c * dab) := by
      linear_combination (C₀.b ^ 2 + C₀.c ^ 2) * h4G
    apply mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hG)) ha0 : 64 * G ^ 2 * C₀.a ≠ 0)
    have hR : 64 * G ^ 2 * C₀.a *
        (C₀.a * (similarityAxisEval C₁ C₂ C₃ C₀.center ^ 2 / (4 * G) - 1 / C₀.a ^ 2)) =
        16 * G * (C₀.a * dbc - C₀.b * dac + C₀.c * dab) ^ 2 - 64 * G ^ 2 := by
      rw [similarityAxisEval_def, center_apply_zero, center_apply_one]
      field_simp [ha0, hG]; ring
    rw [hR]
    linear_combination C₀.a * hL0 + C₀.a ^ 2 * hsq - 16 * G * hcross +
      4 * G * (2 * C₀.b * dab + 2 * C₀.c * dac - dad * C₀.a) * he1 - 64 * G ^ 2 * C₀.norm_eq
  rw [hev0] at hfoot; linarith [mul_left_cancel₀ ha0 hfoot]

/-- Elliptic pencil (`U - 4 Q₁ Q₂ Q₃ > 0`, `G ≠ 0`): there exist two distinct points `p₁, p₂`
on the similarity axis lying on every circle `C₀` solving `IsIsogonal C₀ C₁ C₂ C₃ c₀` (for any
`c₀`), at squared distance `dist p₁ p₂ ^ 2 = 4 (U - 4 Q₁ Q₂ Q₃) / G`. -/
theorem isogonal_elliptic_common_points {C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0)
    (hpos : 0 < tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) :
    ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      p₁ ≠ p₂ ∧ similarityAxisEval C₁ C₂ C₃ p₁ = 0 ∧ similarityAxisEval C₁ C₂ C₃ p₂ = 0 ∧
      dist p₁ p₂ ^ 2 = 4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        tripleG C₁ C₂ C₃ ∧
      ∀ (C₀ : OrientedCircle) (c₀ : ℝ), IsIsogonal C₀ C₁ C₂ C₃ c₀ → p₁ ∈ C₀ ∧ p₂ ∈ C₀ := by
  have hGpos : 0 < tripleG C₁ C₂ C₃ := lt_of_le_of_ne (tripleG_nonneg C₁ C₂ C₃) hG.symm
  let t0 := Real.sqrt ((tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
      (4 * tripleG C₁ C₂ C₃ ^ 2))
  have ht0_sq : t0 ^ 2 = (tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
      (4 * tripleG C₁ C₂ C₃ ^ 2) := Real.sq_sqrt (by positivity)
  have hdist : dist (simAxisPoint C₁ C₂ C₃ t0) (simAxisPoint C₁ C₂ C₃ (-t0)) ^ 2 =
      4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        tripleG C₁ C₂ C₃ := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp only [simAxisPoint, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hstep : (simAxisFoot C₁ C₂ C₃ 0 + t0 * deltaAB C₁ C₂ C₃ -
          (simAxisFoot C₁ C₂ C₃ 0 + -t0 * deltaAB C₁ C₂ C₃)) ^ 2 +
        (simAxisFoot C₁ C₂ C₃ 1 + t0 * deltaAC C₁ C₂ C₃ -
          (simAxisFoot C₁ C₂ C₃ 1 + -t0 * deltaAC C₁ C₂ C₃)) ^ 2 =
        16 * tripleG C₁ C₂ C₃ * t0 ^ 2 := by
      linear_combination -16 * t0 ^ 2 * tripleG_eq_deltas C₁ C₂ C₃
    rw [hstep, ht0_sq]; field_simp [hG]; ring
  have hne : simAxisPoint C₁ C₂ C₃ t0 ≠ simAxisPoint C₁ C₂ C₃ (-t0) := by
    intro heq; rw [heq, dist_self] at hdist
    have hrhs : 0 < 4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        tripleG C₁ C₂ C₃ := by positivity
    linarith
  refine ⟨simAxisPoint C₁ C₂ C₃ t0, simAxisPoint C₁ C₂ C₃ (-t0), hne,
    simAxisPoint_mem_similarityAxis hG t0, simAxisPoint_mem_similarityAxis hG (-t0), hdist, ?_⟩
  intro C₀ c₀ hiso
  refine ⟨?_, ?_⟩ <;>
    (rw [mem_iff_eval_eq_zero, eval_simAxisPoint_of_isIsogonal hG hiso]; try rw [neg_sq]
     rw [ht0_sq]; field_simp [hG]; ring)

/-- Parabolic pencil (`U - 4 Q₁ Q₂ Q₃ = 0`, `G ≠ 0`): there is a unique point `p₀` on the
similarity axis lying on every isogonal circle `C₀`, and every circle with `C₀.a ≠ 0` meets the
similarity axis solely at `p₀` (tangent to the similarity axis). -/
theorem isogonal_parabolic_tangent_point {C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0)
    (hzero : tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ = 0) :
    ∃ p₀ : EuclideanSpace ℝ (Fin 2),
      similarityAxisEval C₁ C₂ C₃ p₀ = 0 ∧
      ∀ (C₀ : OrientedCircle) (c₀ : ℝ), IsIsogonal C₀ C₁ C₂ C₃ c₀ →
        p₀ ∈ C₀ ∧ (C₀.a ≠ 0 → ∀ p : EuclideanSpace ℝ (Fin 2),
          similarityAxisEval C₁ C₂ C₃ p = 0 → p ∈ C₀ → p = p₀) := by
  refine ⟨simAxisPoint C₁ C₂ C₃ 0, simAxisPoint_mem_similarityAxis hG 0, ?_⟩
  intro C₀ c₀ hiso
  refine ⟨?_, ?_⟩
  · rw [mem_iff_eval_eq_zero, eval_simAxisPoint_of_isIsogonal hG hiso 0, hzero]; simp
  · intro ha0 p hpAx hpC
    obtain ⟨t, rfl⟩ := exists_simAxisPoint_of_eval_zero hG hpAx
    rw [mem_iff_eval_eq_zero, eval_simAxisPoint_of_isIsogonal hG hiso t, hzero] at hpC
    simp only [zero_div, sub_zero] at hpC
    have ht0 : t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith :
      C₀.a * (4 * tripleG C₁ C₂ C₃) * t ^ 2 = 0)).resolve_left
      (mul_ne_zero ha0 (mul_ne_zero (by norm_num) hG)))
    rw [ht0]

private lemma sign_sqrt_isoDisc_sq {C₁ C₂ C₃ : OrientedCircle} {c₀ s : ℝ}
    (hD : 0 ≤ isoDisc C₁ C₂ C₃ c₀) (hs : s = 1 ∨ s = -1) :
    (s * Real.sqrt (isoDisc C₁ C₂ C₃ c₀)) ^ 2 = isoDisc C₁ C₂ C₃ c₀ := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [mul_pow, hs2, one_mul, Real.sq_sqrt hD]

/-- Inversive-invariant identity for two `U ≠ 0` isogonal solutions:
`(1 - 2 Q(C₀₁, C₀₂))² - 1 = -4 (U - 4 Q₁ Q₂ Q₃) (c₁ S₂ - c₂ S₁)² / U²`. -/
theorem isogonal_pair_inversiveInvariant_sq (C₁ C₂ C₃ : OrientedCircle) (c₁ c₂ : ℝ)
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD₁ : 0 ≤ isoDisc C₁ C₂ C₃ c₁) (hD₂ : 0 ≤ isoDisc C₁ C₂ C₃ c₂)
    (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let C₀₁ := isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁
    let C₀₂ := isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂
    let S₁ := s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁)
    let S₂ := s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)
    (1 - 2 * inversiveInvariant C₀₁ C₀₂) ^ 2 - 1 =
      -4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) *
        (c₁ * S₂ - c₂ * S₁) ^ 2 / tripleU C₁ C₂ C₃ ^ 2 := by
  intro C₀₁ C₀₂ S₁ S₂
  set A := tripleU C₁ C₂ C₃ -
    4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁
  have hdot : 1 - 2 * inversiveInvariant C₀₁ C₀₂ =
      (c₁ * c₂ * A + 4 * S₁ * S₂) / tripleU C₁ C₂ C₃ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hU)
    have hL : tripleU C₁ C₂ C₃ ^ 2 * (1 - 2 * inversiveInvariant C₀₁ C₀₂) =
        (c₁ * tripleVb C₁ C₂ C₃ + S₁ * delta2 C₁ C₂ C₃) *
          (c₂ * tripleVb C₁ C₂ C₃ + S₂ * delta2 C₁ C₂ C₃) +
        (c₁ * tripleVc C₁ C₂ C₃ + S₁ * delta3 C₁ C₂ C₃) *
          (c₂ * tripleVc C₁ C₂ C₃ + S₂ * delta3 C₁ C₂ C₃) -
        ((c₁ * tripleV C₁ C₂ C₃ + S₁ * delta4 C₁ C₂ C₃) *
            (c₂ * tripleVd C₁ C₂ C₃ + S₂ * delta1 C₁ C₂ C₃) +
          (c₂ * tripleV C₁ C₂ C₃ + S₂ * delta4 C₁ C₂ C₃) *
            (c₁ * tripleVd C₁ C₂ C₃ + S₁ * delta1 C₁ C₂ C₃)) / 2 := by
      rw [one_sub_two_inversiveInvariant_eq]
      simp only [C₀₁, C₀₂, isoGeneralSolution_a, isoGeneralSolution_b, isoGeneralSolution_c,
        isoGeneralSolution_d]
      change tripleU C₁ C₂ C₃ ^ 2 * (((c₁ * tripleVb C₁ C₂ C₃ + S₁ * delta2 C₁ C₂ C₃) / _) *
          ((c₂ * tripleVb C₁ C₂ C₃ + S₂ * delta2 C₁ C₂ C₃) / _) +
        ((c₁ * tripleVc C₁ C₂ C₃ + S₁ * delta3 C₁ C₂ C₃) / _) *
          ((c₂ * tripleVc C₁ C₂ C₃ + S₂ * delta3 C₁ C₂ C₃) / _) -
        (((c₁ * tripleV C₁ C₂ C₃ + S₁ * delta4 C₁ C₂ C₃) / _) *
            ((c₂ * tripleVd C₁ C₂ C₃ + S₂ * delta1 C₁ C₂ C₃) / _) +
          ((c₂ * tripleV C₁ C₂ C₃ + S₂ * delta4 C₁ C₂ C₃) / _) *
            ((c₁ * tripleVd C₁ C₂ C₃ + S₁ * delta1 C₁ C₂ C₃) / _)) / 2) = _
      field_simp [hU]
    have hR : tripleU C₁ C₂ C₃ ^ 2 * ((c₁ * c₂ * A + 4 * S₁ * S₂) / tripleU C₁ C₂ C₃) =
        tripleU C₁ C₂ C₃ * (c₁ * c₂ * A + 4 * S₁ * S₂) := by field_simp [hU]
    rw [hL, hR]
    linear_combination c₁ * c₂ * tripleV_norm_eq C₁ C₂ C₃ +
      (c₁ * S₂ + c₂ * S₁) * tripleV_lorentz_delta C₁ C₂ C₃ -
      S₁ * S₂ * four_mul_tripleU_eq_deltas C₁ C₂ C₃
  have hnorm1 : c₁ ^ 2 * A + 4 * S₁ ^ 2 = tripleU C₁ C₂ C₃ := by
    rw [show S₁ ^ 2 = _ from sign_sqrt_isoDisc_sq hD₁ hs₁, isoDisc_def]; simp only [A]; ring
  have hnorm2 : c₂ ^ 2 * A + 4 * S₂ ^ 2 = tripleU C₁ C₂ C₃ := by
    rw [show S₂ ^ 2 = _ from sign_sqrt_isoDisc_sq hD₂ hs₂, isoDisc_def]; simp only [A]; ring
  rw [hdot]; field_simp [hU]
  linear_combination (c₂ ^ 2 * A + 4 * S₂ ^ 2) * hnorm1 + tripleU C₁ C₂ C₃ * hnorm2

private lemma isoGeneralSolution_eq_or_neg_of_det_zero {C₁ C₂ C₃ : OrientedCircle} {c₁ c₂ : ℝ}
    (hU : tripleU C₁ C₂ C₃ ≠ 0) (hD₁ : 0 ≤ isoDisc C₁ C₂ C₃ c₁) (hD₂ : 0 ≤ isoDisc C₁ C₂ C₃ c₂)
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h0 : c₁ * (s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)) -
      c₂ * (s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁)) = 0) :
    isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁ =
      isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂ ∨
    isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁ =
      -isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂ := by
  set S₁ := s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁)
  set S₂ := s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)
  set A := tripleU C₁ C₂ C₃ -
    4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁
  have hnorm1 : c₁ ^ 2 * A + 4 * S₁ ^ 2 = tripleU C₁ C₂ C₃ := by
    rw [show S₁ ^ 2 = _ from sign_sqrt_isoDisc_sq hD₁ hs₁, isoDisc_def]; simp only [A]; ring
  have hnorm2 : c₂ ^ 2 * A + 4 * S₂ ^ 2 = tripleU C₁ C₂ C₃ := by
    rw [show S₂ ^ 2 = _ from sign_sqrt_isoDisc_sq hD₂ hs₂, isoDisc_def]; simp only [A]; ring
  have hc12_sq : c₁ ^ 2 = c₂ ^ 2 := by
    have hdiff : (c₁ ^ 2 - c₂ ^ 2) * tripleU C₁ C₂ C₃ = 0 := by
      linear_combination c₂ ^ 2 * hnorm1 - c₁ ^ 2 * hnorm2 + 4 * (c₁ * S₂ + c₂ * S₁) * h0
    linarith [(mul_eq_zero.mp hdiff).resolve_right hU]
  have hS12_sq : S₁ ^ 2 = S₂ ^ 2 := by
    have : 4 * (S₁ ^ 2 - S₂ ^ 2) = 0 := by linear_combination hnorm1 - hnorm2 - A * hc12_sq
    linarith
  have mkPos : c₁ = c₂ → S₁ = S₂ →
      isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁ =
        isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂ := fun hc hS => by
    apply ext_coeffs <;>
      simp only [isoGeneralSolution_a, isoGeneralSolution_b, isoGeneralSolution_c,
        isoGeneralSolution_d] <;>
      change (_ + S₁ * _) / _ = (_ + S₂ * _) / _ <;> rw [hc, hS]
  have mkNeg : c₁ = -c₂ → S₁ = -S₂ →
      isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁ =
        -isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂ := fun hc hS => by
    apply ext_coeffs <;>
      simp only [neg_a, neg_b, neg_c, neg_d, isoGeneralSolution_a, isoGeneralSolution_b,
        isoGeneralSolution_c, isoGeneralSolution_d] <;>
      change (_ + S₁ * _) / _ = -((_ + S₂ * _) / _) <;> (rw [hc, hS]; ring)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc12_sq with hc | hc <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hS12_sq with hS | hS
  · exact Or.inl (mkPos hc hS)
  · rcases mul_eq_zero.mp (by rw [hc, hS] at h0; linarith : c₂ * S₂ = 0) with hc2 | hS2
    · exact Or.inr (mkNeg (by linarith) hS)
    · exact Or.inl (mkPos hc (by linarith))
  · rcases mul_eq_zero.mp (by rw [hc, hS] at h0; linarith : c₂ * S₂ = 0) with hc2 | hS2
    · exact Or.inl (mkPos (by linarith) hS)
    · exact Or.inr (mkNeg hc (by linarith))
  · exact Or.inr (mkNeg hc hS)

private lemma disjoint_of_one_lt_abs_cos {X Y : OrientedCircle}
    (hgt : 1 < |1 - 2 * inversiveInvariant X Y|) :
    Disjoint (X : Set (EuclideanSpace ℝ (Fin 2))) Y := by
  refine disjoint_of_inversiveInvariant_notMem_Icc ?_
  rcases lt_abs.mp hgt with hpos | hneg <;> [left; right] <;> linarith

/-- Hyperbolic pencil (`U - 4 Q₁ Q₂ Q₃ < 0`, `G ≠ 0`): every circle (`C₀.a ≠ 0`) in the isogonal
family is disjoint from the similarity axis, and any two non-coinciding circles `C₀₁, C₀₂`
(`C₀₁ ≠ C₀₂`, `C₀₁ ≠ -C₀₂`) in the `U ≠ 0` family are strictly disjoint with
`1 < |1 - 2 Q(C₀₁, C₀₂)|`. -/
theorem isogonal_hyperbolic_disjoint {C₁ C₂ C₃ : OrientedCircle}
    (hG : tripleG C₁ C₂ C₃ ≠ 0)
    (hneg : tripleU C₁ C₂ C₃ -
      4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ < 0) :
    (∀ (C₀ : OrientedCircle) (c₀ : ℝ), IsIsogonal C₀ C₁ C₂ C₃ c₀ → C₀.a ≠ 0 →
      ∀ p : EuclideanSpace ℝ (Fin 2), similarityAxisEval C₁ C₂ C₃ p = 0 → p ∉ C₀) ∧
    (∀ (hU : tripleU C₁ C₂ C₃ ≠ 0) (c₁ c₂ : ℝ)
      (hD₁ : 0 ≤ isoDisc C₁ C₂ C₃ c₁) (hD₂ : 0 ≤ isoDisc C₁ C₂ C₃ c₂)
      (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1),
      let C₀₁ := isoGeneralSolution C₁ C₂ C₃ c₁ hU hD₁ s₁ hs₁
      let C₀₂ := isoGeneralSolution C₁ C₂ C₃ c₂ hU hD₂ s₂ hs₂
      C₀₁ ≠ C₀₂ → C₀₁ ≠ -C₀₂ →
      1 < |1 - 2 * inversiveInvariant C₀₁ C₀₂| ∧
        Disjoint (C₀₁ : Set (EuclideanSpace ℝ (Fin 2))) C₀₂) := by
  have hGpos : 0 < tripleG C₁ C₂ C₃ := lt_of_le_of_ne (tripleG_nonneg C₁ C₂ C₃) hG.symm
  refine ⟨?_, ?_⟩
  · intro C₀ c₀ hiso ha0 p hpAx hpC
    obtain ⟨t, rfl⟩ := exists_simAxisPoint_of_eval_zero hG hpAx
    rw [mem_iff_eval_eq_zero, eval_simAxisPoint_of_isIsogonal hG hiso t] at hpC
    have h1 : 0 ≤ 4 * tripleG C₁ C₂ C₃ * t ^ 2 := by positivity
    have h2 : (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) /
        tripleG C₁ C₂ C₃ < 0 := div_neg_of_neg_of_pos hneg hGpos
    exact (mul_ne_zero ha0 (by linarith)) hpC
  · intro hU c₁ c₂ hD₁ hD₂ s₁ s₂ hs₁ hs₂ C₀₁ C₀₂ hne hne_neg
    set S₁ := s₁ * Real.sqrt (isoDisc C₁ C₂ C₃ c₁)
    set S₂ := s₂ * Real.sqrt (isoDisc C₁ C₂ C₃ c₂)
    have hdetne : c₁ * S₂ - c₂ * S₁ ≠ 0 := fun h0 =>
      (isoGeneralSolution_eq_or_neg_of_det_zero hU hD₁ hD₂ hs₁ hs₂ h0).elim hne hne_neg
    have hsq := isogonal_pair_inversiveInvariant_sq C₁ C₂ C₃ c₁ c₂ hU hD₁ hD₂ s₁ s₂ hs₁ hs₂
    have h1 : 0 < -4 * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
      linarith
    have h2 : 0 < (c₁ * S₂ - c₂ * S₁) ^ 2 := sq_pos_of_ne_zero hdetne
    have h3 : 0 < tripleU C₁ C₂ C₃ ^ 2 := sq_pos_of_ne_zero hU
    have hrhs : 0 < (1 - 2 * inversiveInvariant C₀₁ C₀₂) ^ 2 - 1 := by
      rw [hsq]; exact div_pos (mul_pos h1 h2) h3
    have habs : 1 < |1 - 2 * inversiveInvariant C₀₁ C₀₂| := by
      have hgt1 : 1 ^ 2 < |1 - 2 * inversiveInvariant C₀₁ C₀₂| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (1 - 2 * inversiveInvariant C₀₁ C₀₂)]
    exact ⟨habs, disjoint_of_one_lt_abs_cos habs⟩

end GeneralIsogonal

/-! ### Section 4: `U = 0` Isogonal Cases -/

section UZeroIsogonal

/-- Coinciding / coaxal pencil case: if `C₃` is a linear combination of `C₁` and `C₂` in
`(a, b, c, d)`-space, then `V = 0`, `Δ₄ = 0`, `W'(0) = 0` (so the curvature equation
reduces to `0 = 0` for `c₀ = 0`), and `IsIsogonal C₀ C₁ C₂ C₃ 0` holds iff
`C₀` is orthogonal to `C₁` and `C₂`. -/
theorem isogonal_pencil_orth_iff {C₀ C₁ C₂ C₃ : OrientedCircle} {w₁ w₂ : ℝ}
    (ha : C₃.a = w₁ * C₁.a + w₂ * C₂.a) (hb : C₃.b = w₁ * C₁.b + w₂ * C₂.b)
    (hc : C₃.c = w₁ * C₁.c + w₂ * C₂.c) (hd : C₃.d = w₁ * C₁.d + w₂ * C₂.d) :
    tripleV C₁ C₂ C₃ = 0 ∧ delta4 C₁ C₂ C₃ = 0 ∧ isoWPrime C₁ C₂ C₃ 0 = 0 ∧
      (IsIsogonal C₀ C₁ C₂ C₃ 0 ↔
        inversiveInvariant C₁ C₀ = 1 / 2 ∧ inversiveInvariant C₂ C₀ = 1 / 2) := by
  obtain ⟨-, -, -, hd4, hU⟩ := deltas_zero_of_linear_comb ha hb hc hd
  have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃; rw [hU, hd4] at hVW
  have hV : tripleV C₁ C₂ C₃ = 0 := by nlinarith [sq_nonneg (tripleV C₁ C₂ C₃)]
  have hWp : isoWPrime C₁ C₂ C₃ 0 = 0 := by rw [isoWPrime_def, hd4]; ring
  refine ⟨hV, hd4, hWp, ?_⟩
  rw [isIsogonal_iff]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rw [inversiveInvariant_def] at h1 h2 ⊢; rw [ha, hb, hc, hd]
    linear_combination -2 * w₁ * h1 - 2 * w₂ * h2

private lemma isoOnePtSolution_norm_eq (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    let a0 := isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀)
    ((a0 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 +
      ((a0 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 -
      a0 * ((a0 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) = 1 := by
  intro a0
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃; rw [hU] at h4U
  have ha0_eq : 2 * tripleV C₁ C₂ C₃ * c₀ * a0 = isoWPrime C₁ C₂ C₃ c₀ :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hV) hc₀)
  field_simp [hd4]
  linear_combination -a0 ^ 2 * h4U + 2 * a0 * c₀ * delta_dot_simAxis_eq C₁ C₂ C₃ -
    4 * c₀ ^ 2 * tripleG_eq_deltas C₁ C₂ C₃ - 4 * isoWPrime_eq_tripleG C₁ C₂ C₃ c₀ - 4 * ha0_eq

/-- Unique isogonal solution circle when `U = 0`, `Δ₄ ≠ 0`, `V ≠ 0`, and `c₀ ≠ 0`,
valid even when `W' = 0`
(giving a line `a₀ = 0`). -/
def isoOnePtSolution (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) : OrientedCircle :=
  let a0 := isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀)
  mkCoeffs a0
    ((a0 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃)
    ((a0 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃)
    ((a0 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃)
    (isoOnePtSolution_norm_eq C₁ C₂ C₃ c₀ hU hd4 hV hc₀)

theorem isoOnePtSolution_a (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoOnePtSolution C₁ C₂ C₃ c₀ hU hd4 hV hc₀).a =
      isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀) := by rw [isoOnePtSolution, mkCoeffs_a]

theorem isoOnePtSolution_b (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoOnePtSolution C₁ C₂ C₃ c₀ hU hd4 hV hc₀).b =
      ((isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀)) * delta2 C₁ C₂ C₃ -
        deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃ := by rw [isoOnePtSolution, mkCoeffs_b]

theorem isoOnePtSolution_c (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoOnePtSolution C₁ C₂ C₃ c₀ hU hd4 hV hc₀).c =
      ((isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀)) * delta3 C₁ C₂ C₃ +
        deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃ := by rw [isoOnePtSolution, mkCoeffs_c]

theorem isoOnePtSolution_d (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoOnePtSolution C₁ C₂ C₃ c₀ hU hd4 hV hc₀).d =
      ((isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀)) * delta1 C₁ C₂ C₃ -
        2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃ := by rw [isoOnePtSolution, mkCoeffs_d]

private lemma isIsogonal_of_cramer_mk {C₁ C₂ C₃ : OrientedCircle} {a0 c₀ : ℝ}
    (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hnorm : ((a0 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 +
      ((a0 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 -
      a0 * ((a0 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) = 1) :
    IsIsogonal
      (mkCoeffs a0
        ((a0 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃)
        ((a0 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃)
        ((a0 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) hnorm)
      C₁ C₂ C₃ c₀ := by
  have hrow : (-C₁.b * deltaAC C₁ C₂ C₃ + C₁.c * deltaAB C₁ C₂ C₃ + C₁.a * deltaBC C₁ C₂ C₃ =
        delta4 C₁ C₂ C₃) ∧
      (-C₂.b * deltaAC C₁ C₂ C₃ + C₂.c * deltaAB C₁ C₂ C₃ + C₂.a * deltaBC C₁ C₂ C₃ =
        delta4 C₁ C₂ C₃) ∧
      (-C₃.b * deltaAC C₁ C₂ C₃ + C₃.c * deltaAB C₁ C₂ C₃ + C₃.a * deltaBC C₁ C₂ C₃ =
        delta4 C₁ C₂ C₃) := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [deltaAC_eq, deltaAB_eq, deltaBC_eq, delta4_eq]; ring)
  rw [sys3Iso_iff]; simp only [mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd4]; linear_combination -a0 * delta_row_syzygy_fst C₁ C₂ C₃ + 2 * c₀ * hrow.1
  · field_simp [hd4]; linear_combination -a0 * delta_row_syzygy_snd C₁ C₂ C₃ + 2 * c₀ * hrow.2.1
  · field_simp [hd4]; linear_combination -a0 * delta_row_syzygy_thd C₁ C₂ C₃ + 2 * c₀ * hrow.2.2

/-- Uniqueness and existence when `U = 0`, `Δ₄ ≠ 0`, `V ≠ 0`, and
`c₀ ≠ 0`): `IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔ C₀ = isoOnePtSolution ...`. -/
theorem isoOnePt_iff {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔ C₀ = isoOnePtSolution C₁ C₂ C₃ c₀ hU hd4 hV hc₀ := by
  refine ⟨fun h => ?_, fun h => h ▸ isIsogonal_of_cramer_mk hd4 _⟩
  have hmain := isoMain_of_sys3Iso h; rw [hU] at hmain
  have h2Vc : 2 * tripleV C₁ C₂ C₃ * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hV) hc₀
  have ha0 : C₀.a = isoWPrime C₁ C₂ C₃ c₀ / (2 * tripleV C₁ C₂ C₃ * c₀) := by
    field_simp [h2Vc]; linarith
  rcases solveLinIso_of_sys3Iso h with ⟨hb, hc, hd⟩
  apply ext_coeffs <;>
    simp only [isoOnePtSolution_a, isoOnePtSolution_b, isoOnePtSolution_c, isoOnePtSolution_d]
  · exact ha0
  · rw [← ha0]; field_simp [hd4]; linarith
  · rw [← ha0]; field_simp [hd4]; linarith
  · rw [← ha0]; field_simp [hd4]; linarith

/-- When `U = 0` and `Δ₄ ≠ 0`, there is no orthogonal (`c₀ = 0`) solution. -/
theorem isoOnePt_no_solution_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    ¬ ∃ C₀ : OrientedCircle, IsIsogonal C₀ C₁ C₂ C₃ 0 := by
  rintro ⟨C₀, h⟩
  have hmain := isoMain_of_sys3Iso h; rw [hU, isoWPrime_def] at hmain
  exact hd4 (sq_eq_zero_iff.mp (by linarith))

/-- Exact intersection-angle cosine formula for two solutions in the `U = 0, Δ₄ ≠ 0, V ≠ 0`
isogonal pencil: `1 - 2 Q(C₀(c₁), C₀(c₂)) = (c₁ / c₂ + c₂ / c₁) / 2`. -/
theorem isoOnePt_inversiveInvariant (C₁ C₂ C₃ : OrientedCircle) (c₁ c₂ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    1 - 2 * inversiveInvariant
        (isoOnePtSolution C₁ C₂ C₃ c₁ hU hd4 hV hc₁)
        (isoOnePtSolution C₁ C₂ C₃ c₂ hU hd4 hV hc₂) =
      (c₁ / c₂ + c₂ / c₁) / 2 := by
  set a1 := isoWPrime C₁ C₂ C₃ c₁ / (2 * tripleV C₁ C₂ C₃ * c₁)
  set a2 := isoWPrime C₁ C₂ C₃ c₂ / (2 * tripleV C₁ C₂ C₃ * c₂)
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃; rw [hU] at h4U
  have ha1 : 2 * tripleV C₁ C₂ C₃ * c₁ * a1 = isoWPrime C₁ C₂ C₃ c₁ :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hV) hc₁)
  have ha2 : 2 * tripleV C₁ C₂ C₃ * c₂ * a2 = isoWPrime C₁ C₂ C₃ c₂ :=
    mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hV) hc₂)
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd4)) hc₁) hc₂ :
      2 * delta4 C₁ C₂ C₃ ^ 2 * c₁ * c₂ ≠ 0)
  have hL : 2 * delta4 C₁ C₂ C₃ ^ 2 * c₁ * c₂ *
      (1 - 2 * inversiveInvariant
        (isoOnePtSolution C₁ C₂ C₃ c₁ hU hd4 hV hc₁)
        (isoOnePtSolution C₁ C₂ C₃ c₂ hU hd4 hV hc₂)) =
      2 * c₁ * c₂ *
        ((a1 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₁) *
            (a2 * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₂) +
          (a1 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₁) *
            (a2 * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₂) -
          (a1 * delta4 C₁ C₂ C₃ * (a2 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₂) +
            a2 * delta4 C₁ C₂ C₃ * (a1 * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₁)) / 2) := by
    rw [one_sub_two_inversiveInvariant_eq, isoOnePtSolution_a, isoOnePtSolution_b,
      isoOnePtSolution_c, isoOnePtSolution_d, isoOnePtSolution_a, isoOnePtSolution_b,
      isoOnePtSolution_c, isoOnePtSolution_d]
    change 2 * delta4 C₁ C₂ C₃ ^ 2 * c₁ * c₂ *
      (((a1 * _ - _) / _) * ((a2 * _ - _) / _) + ((a1 * _ + _) / _) * ((a2 * _ + _) / _) -
        (a1 * ((a2 * _ - _) / _) + a2 * ((a1 * _ - _) / _)) / 2) = _
    field_simp [hd4]
  have hR : 2 * delta4 C₁ C₂ C₃ ^ 2 * c₁ * c₂ * ((c₁ / c₂ + c₂ / c₁) / 2) =
      delta4 C₁ C₂ C₃ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) := by field_simp [hc₁, hc₂]
  rw [hL, hR]
  linear_combination -2 * c₁ * c₂ * a1 * a2 * h4U +
    2 * c₁ * c₂ * (a1 * c₂ + a2 * c₁) * delta_dot_simAxis_eq C₁ C₂ C₃ -
    8 * c₁ ^ 2 * c₂ ^ 2 * tripleG_eq_deltas C₁ C₂ C₃ -
    4 * c₂ ^ 2 * (ha1 + isoWPrime_eq_tripleG C₁ C₂ C₃ c₁) -
    4 * c₁ ^ 2 * (ha2 + isoWPrime_eq_tripleG C₁ C₂ C₃ c₂)

/-- Any two distinct non-reverse solutions in the `U = 0, Δ₄ ≠ 0, V ≠ 0` isogonal pencil
satisfy `1 < |1 - 2 Q(C₀(c₁), C₀(c₂))|` and are disjoint (hyperbolic pencil). -/
theorem isoOnePt_hyperbolic_angle (C₁ C₂ C₃ : OrientedCircle) (c₁ c₂ : ℝ)
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0)
    (hV : tripleV C₁ C₂ C₃ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hne : c₁ ≠ c₂) (hne_neg : c₁ ≠ -c₂) :
    1 < |1 - 2 * inversiveInvariant
        (isoOnePtSolution C₁ C₂ C₃ c₁ hU hd4 hV hc₁)
        (isoOnePtSolution C₁ C₂ C₃ c₂ hU hd4 hV hc₂)| ∧
      Disjoint (isoOnePtSolution C₁ C₂ C₃ c₁ hU hd4 hV hc₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (isoOnePtSolution C₁ C₂ C₃ c₂ hU hd4 hV hc₂) := by
  have heq := isoOnePt_inversiveInvariant C₁ C₂ C₃ c₁ c₂ hU hd4 hV hc₁ hc₂
  have hsqne : c₁ ^ 2 - c₂ ^ 2 ≠ 0 := fun h0 =>
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : c₁ ^ 2 = c₂ ^ 2)).elim hne hne_neg
  have hsq : ((c₁ / c₂ + c₂ / c₁) / 2) ^ 2 - 1 =
      (c₁ ^ 2 - c₂ ^ 2) ^ 2 / (4 * c₁ ^ 2 * c₂ ^ 2) := by
    field_simp [hc₁, hc₂]; ring
  have hgt : 1 < |1 - 2 * inversiveInvariant
      (isoOnePtSolution C₁ C₂ C₃ c₁ hU hd4 hV hc₁)
      (isoOnePtSolution C₁ C₂ C₃ c₂ hU hd4 hV hc₂)| := by
    rw [heq]
    have hpos : 0 < (c₁ ^ 2 - c₂ ^ 2) ^ 2 / (4 * c₁ ^ 2 * c₂ ^ 2) :=
      div_pos (sq_pos_of_ne_zero hsqne) (by positivity)
    have hgt1 : 1 < |(c₁ / c₂ + c₂ / c₁) / 2| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg ((c₁ / c₂ + c₂ / c₁) / 2)]
  exact ⟨hgt, disjoint_of_one_lt_abs_cos hgt⟩

private lemma tripleW_nonneg_of_U_eq_zero_of_Q1_eq_zero {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (h1 : inversiveInvariant C₁ C₂ = 0) :
    0 ≤ tripleW C₁ C₂ C₃ := by
  have hU' := tripleU_def C₁ C₂ C₃; rw [hU, h1] at hU'
  have hq : inversiveInvariant C₂ C₃ = inversiveInvariant C₃ C₁ := by
    linarith [sq_eq_zero_iff.mp (by linarith :
      (inversiveInvariant C₂ C₃ - inversiveInvariant C₃ C₁) ^ 2 = 0)]
  rw [tripleW_def, h1, hq]
  have heq : C₁.a * inversiveInvariant C₃ C₁ *
        (C₁.a * inversiveInvariant C₃ C₁ - 2 * C₂.a * inversiveInvariant C₃ C₁) +
      C₂.a * inversiveInvariant C₃ C₁ * (C₂.a * inversiveInvariant C₃ C₁ - 2 * C₃.a * 0) +
      C₃.a * 0 * (C₃.a * 0 - 2 * C₁.a * inversiveInvariant C₃ C₁) =
      (inversiveInvariant C₃ C₁ * (C₁.a - C₂.a)) ^ 2 := by ring
  rw [heq]; positivity

/-- Complete `U = 0, Δ₄ ≠ 0, V = 0` classification: necessarily `G ≥ Δ₄² / 4 > 0`; solutions exist
iff `G c₀² = Δ₄² / 4`, in which case every real curvature `a₀` gives a unique circle in a
one-parameter family. -/
theorem isoUZero_VZero_classification {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ = 0) (hd4 : delta4 C₁ C₂ C₃ ≠ 0) (hV : tripleV C₁ C₂ C₃ = 0) :
    delta4 C₁ C₂ C₃ ^ 2 / 4 ≤ tripleG C₁ C₂ C₃ ∧
    (∀ c₀ : ℝ, tripleG C₁ C₂ C₃ * c₀ ^ 2 ≠ delta4 C₁ C₂ C₃ ^ 2 / 4 →
      ¬ ∃ C₀ : OrientedCircle, IsIsogonal C₀ C₁ C₂ C₃ c₀) ∧
    (∀ c₀ : ℝ, tripleG C₁ C₂ C₃ * c₀ ^ 2 = delta4 C₁ C₂ C₃ ^ 2 / 4 →
      ∀ a₀ : ℝ, ∃! C₀ : OrientedCircle, C₀.a = a₀ ∧ IsIsogonal C₀ C₁ C₂ C₃ c₀) := by
  have hW_nonneg : 0 ≤ tripleW C₁ C₂ C₃ := by
    have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃; rw [hU, hV] at hVW
    have hQprod : inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ *
        inversiveInvariant C₃ C₁ = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hd4)
    rcases mul_eq_zero.mp hQprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact tripleW_nonneg_of_U_eq_zero_of_Q1_eq_zero hU h1
      · rw [← tripleW_cycle]
        exact tripleW_nonneg_of_U_eq_zero_of_Q1_eq_zero (by rwa [tripleU_cycle]) h2
    · rw [← tripleW_cycle, ← tripleW_cycle]
      exact tripleW_nonneg_of_U_eq_zero_of_Q1_eq_zero (by rwa [tripleU_cycle, tripleU_cycle]) h3
  have hWG : tripleW C₁ C₂ C₃ + delta4 C₁ C₂ C₃ ^ 2 / 4 = tripleG C₁ C₂ C₃ := by
    linarith [isoWPrime_def C₁ C₂ C₃ 1, isoWPrime_eq_tripleG C₁ C₂ C₃ 1]
  refine ⟨by linarith, ?_, ?_⟩
  · intro c₀ hne ⟨C₀, h⟩
    have hmain := isoMain_of_sys3Iso h; rw [hU, hV, isoWPrime_eq_tripleG] at hmain
    exact hne (by linarith)
  · intro c₀ heq a₀
    have hnorm : ((a₀ * delta2 C₁ C₂ C₃ - deltaAC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 +
        ((a₀ * delta3 C₁ C₂ C₃ + deltaAB C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) ^ 2 -
        a₀ * ((a₀ * delta1 C₁ C₂ C₃ - 2 * deltaBC C₁ C₂ C₃ * c₀) / delta4 C₁ C₂ C₃) = 1 := by
      have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃; rw [hU] at h4U
      have h4V := delta_dot_simAxis_eq C₁ C₂ C₃; rw [hV] at h4V
      field_simp [hd4]
      linear_combination -a₀ ^ 2 * h4U + 2 * a₀ * c₀ * h4V -
        4 * c₀ ^ 2 * tripleG_eq_deltas C₁ C₂ C₃ + 4 * heq
    refine ⟨_, ⟨mkCoeffs_a .., isIsogonal_of_cramer_mk hd4 hnorm⟩, ?_⟩
    rintro C₀ ⟨ha0, hiso⟩
    rcases solveLinIso_of_sys3Iso hiso with ⟨hb, hc, hd⟩
    apply ext_coeffs <;> simp only [mkCoeffs_a, mkCoeffs_b, mkCoeffs_c, mkCoeffs_d]
    · exact ha0
    · rw [ha0] at hb; field_simp [hd4]; linarith
    · rw [ha0] at hc; field_simp [hd4]; linarith
    · rw [ha0] at hd; field_simp [hd4]; linarith

end UZeroIsogonal

/-! ### Section 5: Three-Lines Isogonal Problem -/

section ThreeLinesIsogonal

private lemma isoThreeLinesSolution_norm_eq (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    let a0 := 2 * deltaBC C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
    let b0 := -(deltaCD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃)
    let c0' := deltaBD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
    b0 ^ 2 + c0' ^ 2 - a0 * ((b0 ^ 2 + c0' ^ 2 - 1) / a0) = 1 := by
  intro a0 b0 c0'
  have ha0 : a0 ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hdbc) hc₀) hd1
  field_simp [ha0]; ring

/-- Unique isogonal solution circle for three lines (`a₁ = a₂ = a₃ = 0`, `Δ₁ ≠ 0`, `Δ_{bc} ≠ 0`,
`c₀ ≠ 0`). -/
def isoThreeLinesSolution (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    OrientedCircle :=
  let a0 := 2 * deltaBC C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
  let b0 := -(deltaCD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃)
  let c0' := deltaBD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
  mkCoeffs a0 b0 c0' ((b0 ^ 2 + c0' ^ 2 - 1) / a0)
    (isoThreeLinesSolution_norm_eq C₁ C₂ C₃ c₀ hd1 hdbc hc₀)

theorem isoThreeLinesSolution_a (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).a =
      2 * deltaBC C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃ := by rw [isoThreeLinesSolution, mkCoeffs_a]

theorem isoThreeLinesSolution_b (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).b =
      -(deltaCD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃) := by rw [isoThreeLinesSolution, mkCoeffs_b]

theorem isoThreeLinesSolution_c (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).c =
      deltaBD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃ := by rw [isoThreeLinesSolution, mkCoeffs_c]

theorem isoThreeLinesSolution_d (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    let a0 := 2 * deltaBC C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
    let b0 := -(deltaCD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃)
    let c0' := deltaBD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃
    (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).d = (b0 ^ 2 + c0' ^ 2 - 1) / a0 := by
  rw [isoThreeLinesSolution, mkCoeffs_d]

private lemma threeLines_cramer {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (ha1 : C₁.a = 0) (ha2 : C₂.a = 0) (ha3 : C₃.a = 0) (h : IsIsogonal C₀ C₁ C₂ C₃ c₀) :
    C₀.a * delta1 C₁ C₂ C₃ = 2 * deltaBC C₁ C₂ C₃ * c₀ ∧
    C₀.b * delta1 C₁ C₂ C₃ = -deltaCD C₁ C₂ C₃ * c₀ ∧
    C₀.c * delta1 C₁ C₂ C₃ = deltaBD C₁ C₂ C₃ * c₀ := by
  rcases (sys3Iso_iff C₀ C₁ C₂ C₃ c₀).mp h with ⟨h1, h2, h3⟩
  rw [ha1, zero_mul, sub_zero] at h1; rw [ha2, zero_mul, sub_zero] at h2
  rw [ha3, zero_mul, sub_zero] at h3
  have lcomb : ∀ α₁ α₂ α₃ : ℝ,
      α₁ * (2 * C₁.b * C₀.b + 2 * C₁.c * C₀.c - C₁.d * C₀.a - 2 * c₀) +
      α₂ * (2 * C₂.b * C₀.b + 2 * C₂.c * C₀.c - C₂.d * C₀.a - 2 * c₀) +
      α₃ * (2 * C₃.b * C₀.b + 2 * C₃.c * C₀.c - C₃.d * C₀.a - 2 * c₀) = 0 := fun α₁ α₂ α₃ => by
    rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, sub_eq_zero.mpr h3]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hc := lcomb (C₂.b * C₃.c - C₃.b * C₂.c) (-(C₁.b * C₃.c - C₃.b * C₁.c))
      (C₁.b * C₂.c - C₂.b * C₁.c)
    rw [delta1_eq, deltaBC_eq]; linear_combination hc
  · have hc := lcomb (C₂.c * C₃.d - C₃.c * C₂.d) (-(C₁.c * C₃.d - C₃.c * C₁.d))
      (C₁.c * C₂.d - C₂.c * C₁.d)
    rw [delta1_eq, deltaCD_eq]; linear_combination -hc / 2
  · have hc := lcomb (C₂.b * C₃.d - C₃.b * C₂.d) (-(C₁.b * C₃.d - C₃.b * C₁.d))
      (C₁.b * C₂.d - C₂.b * C₁.d)
    rw [delta1_eq, deltaBD_eq]; linear_combination hc / 2

/-- For three non-concurrent lines (`Δ₁ ≠ 0`), there is no orthogonal (`c₀ = 0`) isogonal circle
or line. -/
theorem isoThreeLines_no_solution_zero {C₁ C₂ C₃ : OrientedCircle}
    (ha1 : C₁.a = 0) (ha2 : C₂.a = 0) (ha3 : C₃.a = 0) (hd1 : delta1 C₁ C₂ C₃ ≠ 0) :
    ¬ ∃ C₀ : OrientedCircle, IsIsogonal C₀ C₁ C₂ C₃ 0 := by
  rintro ⟨C₀, h⟩
  rcases threeLines_cramer ha1 ha2 ha3 h with ⟨ha, hb, hc⟩
  simp only [mul_zero] at ha hb hc
  have hn := C₀.norm_eq
  rw [(mul_eq_zero.mp ha).resolve_right hd1, (mul_eq_zero.mp hb).resolve_right hd1,
    (mul_eq_zero.mp hc).resolve_right hd1] at hn
  norm_num at hn

/-- Complete characterization of isogonal solutions for three lines (`a₁ = a₂ = a₃ = 0`,
`Δ₁ ≠ 0`, `Δ_{bc} ≠ 0`, `c₀ ≠ 0`). -/
theorem isoThreeLines_iff {C₀ C₁ C₂ C₃ : OrientedCircle} {c₀ : ℝ}
    (ha1 : C₁.a = 0) (ha2 : C₂.a = 0) (ha3 : C₃.a = 0)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    IsIsogonal C₀ C₁ C₂ C₃ c₀ ↔ C₀ = isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀ := by
  constructor
  · intro h
    rcases threeLines_cramer ha1 ha2 ha3 h with ⟨ha, hb, hc⟩
    have ha0 : C₀.a = 2 * deltaBC C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃ := by field_simp [hd1]; linarith
    have hb0 : C₀.b = -(deltaCD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃) := by field_simp [hd1]; linarith
    have hc0' : C₀.c = deltaBD C₁ C₂ C₃ * c₀ / delta1 C₁ C₂ C₃ := by field_simp [hd1]; linarith
    have ha0_ne : C₀.a ≠ 0 := by
      rw [ha0]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hdbc) hc₀) hd1
    have hd0 : C₀.d = (C₀.b ^ 2 + C₀.c ^ 2 - 1) / C₀.a := by
      have hn := C₀.norm_eq; field_simp [ha0_ne]; linarith
    apply ext_coeffs <;> simp only [isoThreeLinesSolution_a, isoThreeLinesSolution_b,
      isoThreeLinesSolution_c, isoThreeLinesSolution_d]
    · exact ha0
    · exact hb0
    · exact hc0'
    · rw [← ha0, ← hb0, ← hc0']; exact hd0
  · rintro rfl
    rw [sys3Iso_iff, ha1, ha2, ha3, isoThreeLinesSolution_a, isoThreeLinesSolution_b,
      isoThreeLinesSolution_c]
    simp only [zero_mul, sub_zero]
    refine ⟨?_, ?_, ?_⟩ <;>
      (field_simp [hd1]; rw [delta1_eq, deltaBC_eq, deltaBD_eq, deltaCD_eq]; ring)

/-- Concentricity of the three-lines isogonal family: the center of
`isoThreeLinesSolution` is `(Δ_{cd} / (2 Δ_{bc}), -Δ_{bd} / (2 Δ_{bc}))`, independent of `c₀`. -/
theorem isoThreeLinesSolution_center (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ)
    (hd1 : delta1 C₁ C₂ C₃ ≠ 0) (hdbc : deltaBC C₁ C₂ C₃ ≠ 0) (hc₀ : c₀ ≠ 0) :
    (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).center =
      WithLp.toLp 2 ![deltaCD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃),
        -(deltaBD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃))] := by
  ext i; fin_cases i
  · change (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).center 0 =
      deltaCD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃)
    rw [center_apply_zero, isoThreeLinesSolution_b, isoThreeLinesSolution_a]
    field_simp [hd1, hdbc, hc₀]
  · change (isoThreeLinesSolution C₁ C₂ C₃ c₀ hd1 hdbc hc₀).center 1 =
      -(deltaBD C₁ C₂ C₃ / (2 * deltaBC C₁ C₂ C₃))
    rw [center_apply_one, isoThreeLinesSolution_c, isoThreeLinesSolution_a]
    field_simp [hd1, hdbc, hc₀]

end ThreeLinesIsogonal

/-! ### Section 6: Classification of Configurations with Undefined Similarity Axis (`G = 0`) -/

section GZeroClassification

/-- If all three curvatures coincide (`a₁ = a₂ = a₃`),
then `G = 0`. -/
theorem tripleG_eq_zero_of_all_a_eq {C₁ C₂ C₃ : OrientedCircle}
    (h12 : C₁.a = C₂.a) (h23 : C₂.a = C₃.a) : tripleG C₁ C₂ C₃ = 0 := by
  rw [tripleG_def, h12, h23]; ring

/-- If `C₁, C₂` are two parallel equally-directed lines
(`a₁ = a₂ = 0`, `Q(C₁, C₂) = 0`), then `G = 0`, and when `a₃ ≠ 0` the two defined similarity
centers `M₁₃` and `M₂₃` coincide. -/
theorem tripleG_eq_zero_of_two_parallel_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha1 : C₁.a = 0) (ha2 : C₂.a = 0) (hQ1 : inversiveInvariant C₁ C₂ = 0) :
    tripleG C₁ C₂ C₃ = 0 ∧ (C₃.a ≠ 0 → similarityCenter C₁ C₃ = similarityCenter C₂ C₃) := by
  have hn1 := C₁.norm_eq; have hn2 := C₂.norm_eq
  rw [ha1, zero_mul, sub_zero] at hn1; rw [ha2, zero_mul, sub_zero] at hn2
  rw [inversiveInvariant_def, ha1, ha2] at hQ1
  have hsq : (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 0 := by linarith
  have hb : C₁.b = C₂.b := by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
  have hc : C₁.c = C₂.c := by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
  refine ⟨by rw [tripleG_eq_deltas, deltaAB_eq, deltaAC_eq, ha1, ha2, hb, hc]; ring, fun _ => ?_⟩
  ext i; fin_cases i
  · change similarityCenter C₁ C₃ 0 = similarityCenter C₂ C₃ 0
    simp [similarityCenter_apply_zero, ha1, ha2, hb]
  · change similarityCenter C₁ C₃ 1 = similarityCenter C₂ C₃ 1
    simp [similarityCenter_apply_one, ha1, ha2, hc]

private lemma similarityCenter_eq_of_deltas_zero {C₁ C₂ C₃ : OrientedCircle}
    (h12 : C₁.a ≠ C₂.a) (h23 : C₂.a ≠ C₃.a)
    (hdab : deltaAB C₁ C₂ C₃ = 0) (hdac : deltaAC C₁ C₂ C₃ = 0) :
    similarityCenter C₁ C₂ = similarityCenter C₂ C₃ := by
  have hd12 : C₁.a - C₂.a ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : C₂.a - C₃.a ≠ 0 := sub_ne_zero.mpr h23
  ext i; fin_cases i
  · change similarityCenter C₁ C₂ 0 = similarityCenter C₂ C₃ 0
    rw [similarityCenter_apply_zero, similarityCenter_apply_zero]
    rw [deltaAB_eq] at hdab; field_simp [hd12, hd23]; linarith
  · change similarityCenter C₁ C₂ 1 = similarityCenter C₂ C₃ 1
    rw [similarityCenter_apply_one, similarityCenter_apply_one]
    rw [deltaAC_eq] at hdac; field_simp [hd12, hd23]; linarith

/-- When all three curvatures are distinct
(`a₁ ≠ a₂`, `a₂ ≠ a₃`, `a₃ ≠ a₁`) and `G = 0`, all three similarity centers coincide,
`P_⊥ = 0`, `Δ₄ = 0`, `V = 0`, and the cleared-denominator invariant proportions
`a₃ (a₁ - a₂)² Q₂ = a₁ (a₂ - a₃)² Q₁` and `a₃ (a₁ - a₂)² Q₃ = a₂ (a₁ - a₃)² Q₁` hold
(even when `a₃ = 0`). -/
theorem tripleG_eq_zero_distinct_a {C₁ C₂ C₃ : OrientedCircle}
    (h12 : C₁.a ≠ C₂.a) (h23 : C₂.a ≠ C₃.a) (h31 : C₃.a ≠ C₁.a)
    (hG : tripleG C₁ C₂ C₃ = 0) :
    similarityCenter C₁ C₂ = similarityCenter C₂ C₃ ∧
    similarityCenter C₂ C₃ = similarityCenter C₃ C₁ ∧
    triplePPerp C₁ C₂ C₃ = 0 ∧ delta4 C₁ C₂ C₃ = 0 ∧
    C₃.a * (C₁.a - C₂.a) ^ 2 * inversiveInvariant C₂ C₃ =
      C₁.a * (C₂.a - C₃.a) ^ 2 * inversiveInvariant C₁ C₂ ∧
    C₃.a * (C₁.a - C₂.a) ^ 2 * inversiveInvariant C₃ C₁ =
      C₂.a * (C₁.a - C₃.a) ^ 2 * inversiveInvariant C₁ C₂ ∧
    tripleV C₁ C₂ C₃ = 0 := by
  have hd12 : C₁.a - C₂.a ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : C₂.a - C₃.a ≠ 0 := sub_ne_zero.mpr h23
  rcases (tripleG_eq_zero_iff_deltas C₁ C₂ C₃).mp hG with ⟨hdab, hdac⟩
  have hM12_23 := similarityCenter_eq_of_deltas_zero h12 h23 hdab hdac
  have hM23_31 := similarityCenter_eq_of_deltas_zero h23 h31
    (by rwa [deltaAB_cycle]) (by rwa [deltaAC_cycle])
  set Q₁ := inversiveInvariant C₁ C₂; set Q₂ := inversiveInvariant C₂ C₃
  set Q₃ := inversiveInvariant C₃ C₁
  have hQ3 : Q₃ = Q₁ * (C₁.a - C₃.a) / (C₁.a - C₂.a) + Q₂ * (C₁.a - C₃.a) / (C₂.a - C₃.a) := by
    rw [tripleG_def] at hG
    change Q₁ * (C₁.a - C₃.a) * (C₂.a - C₃.a) + Q₂ * (C₂.a - C₁.a) * (C₃.a - C₁.a) +
      Q₃ * (C₃.a - C₂.a) * (C₁.a - C₂.a) = 0 at hG
    field_simp [hd12, hd23]; linarith
  have hP_id : (C₁.a - C₂.a) ^ 2 * (C₂.a - C₃.a) ^ 2 * triplePPerp C₁ C₂ C₃ =
      -(C₃.a * Q₂ * (C₁.a - C₂.a) ^ 2 - C₁.a * Q₁ * (C₂.a - C₃.a) ^ 2) ^ 2 := by
    rw [triplePPerp_def]
    change (C₁.a - C₂.a) ^ 2 * (C₂.a - C₃.a) ^ 2 *
        (C₁.a ^ 2 * (1 - Q₂) * Q₂ + C₂.a ^ 2 * (1 - Q₃) * Q₃ + C₃.a ^ 2 * (1 - Q₁) * Q₁ +
          C₁.a * C₂.a * (Q₁ - Q₃ - Q₂ + 2 * Q₃ * Q₂) +
          C₂.a * C₃.a * (Q₂ - Q₁ - Q₃ + 2 * Q₁ * Q₃) +
          C₃.a * C₁.a * (Q₃ - Q₂ - Q₁ + 2 * Q₂ * Q₁)) = _
    rw [hQ3]; field_simp [hd12, hd23]; ring
  have hP_nn : 0 ≤ (C₁.a - C₂.a) ^ 2 * (C₂.a - C₃.a) ^ 2 * triplePPerp C₁ C₂ C₃ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (triplePPerp_nonneg C₁ C₂ C₃)
  have hsq0 : C₃.a * Q₂ * (C₁.a - C₂.a) ^ 2 - C₁.a * Q₁ * (C₂.a - C₃.a) ^ 2 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hP0 : triplePPerp C₁ C₂ C₃ = 0 := by
    rw [hsq0] at hP_id
    exact (mul_eq_zero.mp (by linarith)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hd12) (pow_ne_zero 2 hd23))
  have hd4 : delta4 C₁ C₂ C₃ = 0 :=
    sq_eq_zero_iff.mp (by linarith [four_mul_triplePPerp_eq_delta4_sq C₁ C₂ C₃])
  have hrel2 : C₃.a * (C₁.a - C₂.a) ^ 2 * Q₂ = C₁.a * (C₂.a - C₃.a) ^ 2 * Q₁ := by linarith
  have hrel3 : C₃.a * (C₁.a - C₂.a) ^ 2 * Q₃ = C₂.a * (C₁.a - C₃.a) ^ 2 * Q₁ := by
    apply mul_left_cancel₀ (mul_ne_zero hd12 hd23)
    have hL : (C₁.a - C₂.a) * (C₂.a - C₃.a) * (C₃.a * (C₁.a - C₂.a) ^ 2 * Q₃) =
        C₃.a * (C₁.a - C₂.a) ^ 2 *
          (Q₁ * (C₁.a - C₃.a) * (C₂.a - C₃.a) + Q₂ * (C₁.a - C₃.a) * (C₁.a - C₂.a)) := by
      rw [hQ3]; field_simp [hd12, hd23]
    rw [hL]; linear_combination (C₁.a - C₂.a) * (C₁.a - C₃.a) * hrel2
  have hV : tripleV C₁ C₂ C₃ = 0 := by
    rw [tripleV_def, tripleWeight_def, tripleWeight_def, tripleWeight_def]
    change C₁.a * (Q₂ * (Q₂ - Q₃ - Q₁)) + C₂.a * (Q₃ * (Q₃ - Q₁ - Q₂)) +
      C₃.a * (Q₁ * (Q₁ - Q₂ - Q₃)) = 0
    have hG0 : Q₁ * (C₁.a - C₃.a) * (C₂.a - C₃.a) + Q₂ * (C₂.a - C₁.a) * (C₃.a - C₁.a) +
        Q₃ * (C₃.a - C₂.a) * (C₁.a - C₂.a) = 0 := by rwa [tripleG_def] at hG
    by_cases ha3 : C₃.a = 0
    · rw [ha3] at hrel2 hG0
      have ha1 : C₁.a ≠ 0 := fun h => h31 (ha3.trans h.symm)
      have ha2 : C₂.a ≠ 0 := fun h => h23 (h.trans ha3.symm)
      have hQ1 : Q₁ = 0 := (mul_eq_zero.mp (by linarith : C₁.a * C₂.a ^ 2 * Q₁ = 0)).resolve_left
        (mul_ne_zero ha1 (pow_ne_zero 2 ha2))
      rw [hQ1] at hG0
      have h12Q : C₁.a * Q₂ - C₂.a * Q₃ = 0 :=
        (mul_eq_zero.mp (by linarith : (C₁.a - C₂.a) * (C₁.a * Q₂ - C₂.a * Q₃) = 0)).resolve_left
          hd12
      rw [ha3, hQ1]; linear_combination (Q₂ - Q₃) * h12Q
    · have hq2 : Q₂ = Q₁ * C₁.a * (C₂.a - C₃.a) ^ 2 / (C₃.a * (C₁.a - C₂.a) ^ 2) := by
        field_simp [ha3, hd12]; linarith
      have hq3 : Q₃ = Q₁ * C₂.a * (C₁.a - C₃.a) ^ 2 / (C₃.a * (C₁.a - C₂.a) ^ 2) := by
        field_simp [ha3, hd12]; linarith
      rw [hq2, hq3]; field_simp [ha3, hd12]; ring
  exact ⟨hM12_23, hM23_31, hP0, hd4, hrel2, hrel3, hV⟩

/-- Oriented tangency `Q(C₁, C₂) = 0` together with equal
nonzero curvature `a₁ = a₂ ≠ 0` forces `C₁ = C₂`. -/
theorem eq_of_isTangent_and_a_eq {C₁ C₂ : OrientedCircle}
    (hT : IsTangent C₁ C₂) (ha : C₁.a = C₂.a) (hne : C₁.a ≠ 0) : C₁ = C₂ := by
  rw [isTangent_iff, inversiveInvariant_def] at hT
  have hn1 := C₁.norm_eq; have hn2 := C₂.norm_eq
  have hsq : (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 0 := by
    linear_combination hn1 + hn2 + 4 * hT + (C₁.d - C₂.d) * ha
  have hb : C₁.b = C₂.b := by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
  have hc : C₁.c = C₂.c := by nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
  have hd : C₁.d = C₂.d := by
    apply mul_left_cancel₀ hne
    linear_combination -hn1 + hn2 + (C₁.b + C₂.b) * hb + (C₁.c + C₂.c) * hc - C₂.d * ha
  exact ext_coeffs ha hb hc hd

end GZeroClassification

end Papers.arxiv_2601_05795
