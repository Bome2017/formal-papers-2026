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
# Appendix Classifications: Vanishing of `U`, Sharp Bound `U ≥ -1/4`, and Common Perpendiculars

Complete formalization of the Appendix classifications in Alexey Kurnosenko,
*"Apollonius problem in terms of oriented circles"* (`arXiv:2601.05795v1`), proved under
standard Lean axioms over `EuclideanGeometry.OrientedCircle` and `CurvatureElement`.

## Main declarations

* Configuration predicates `AreAllLines`, `AreConcentric`, `HasCoincidentPair`,
  `AreInvertibleToLines`, `AreInvertibleToConcentric`, and their geometric bridges
  (`areInvertibleToLines_iff_circle`, `areInvertibleToLines_iff_common_point`,
  `areInvertibleToConcentric_iff_circle`).
* Forward and explicit canonical-form `U` formulas (`intersectingLines_tripleU`,
  `parallelLines_tripleU_of_eq`, `parallelLines_tripleU_of_add_pi`, `concentricPair_tripleU`),
  Poncelet limiting-point inversion (`exists_inversion_concentric_of_disjoint`), and the full
  equivalence `tripleU_eq_zero_iff`.
* Sharp lower bound `neg_one_fourth_le_tripleU` (`-1 / 4 ≤ tripleU C₁ C₂ C₃`), pairwise-orthogonal
  equality characterization `tripleU_eq_neg_one_fourth_iff`, and non-realizability of triples of
  invariants with `U < -1 / 4` (`exists_tripleUPoly_lt_neg_one_fourth`,
  `not_exists_orientedCircle_of_tripleUPoly_lt_neg_one_fourth`).
* Common perpendicular predicate `HasCommonPerpLine`, its geometric circle-center and line-normal
  characterizations, the three geometric `P_⊥` formulas (`triplePPerp_eq_heron`,
  `triplePPerp_eq_two_circles_one_line`, `triplePPerp_eq_one_circle_two_lines`), the determinant
  corollary `delta4_eq_zero_iff`, and `triplePPerp_eq_zero_iff_commonPerp`.

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Appendix Statement 1 (`\ref{stm:Ueq0}`, lines 2280–2564): `tripleU_eq_zero_iff` together with
    its forward substitutions and canonical-form proof formulas.
  - Appendix Note (`U ≥ -1/4`, lines 2566–2582): `neg_one_fourth_le_tripleU`,
    `tripleU_eq_neg_one_fourth_iff`, and non-realizability when `U < -1/4`.
  - Appendix Statement 2 (`\ref{stm:Perp}`, lines 2584–2730) and Corollary (`\Delta_4 = 0`,
    lines 2732–2750): `triplePPerp_nonneg` (in `Defs.lean`), `triplePPerp_eq_heron`,
    `triplePPerp_eq_two_circles_one_line`, `triplePPerp_eq_one_circle_two_lines`,
    `triplePPerp_eq_zero_iff_commonPerp`, and `delta4_eq_zero_iff`.

## Formalization Notes

* `ApolRE.tex` lines 2422–2423 (`arXiv:2601.05795v1`): in the intersecting-lines configuration
  `C₁ = {0, 0, -α, 0}`, `C₂ = {0, 0, α, 0}`, `C₃ = {-l₃ sin τ₃, l₃ cos τ₃, τ₃, k₃}`, the paper
  writes `2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ + α)` and `2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ - α)`, swapping
  `τ₃ + α` and `τ₃ - α` under the cyclic convention `(Q₁, Q₂, Q₃) = (Q₁₂, Q₂₃, Q₃₁)`. The true
  identities are `2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ - α)`
  (`intersectingLines_two_mul_inversiveInvariant_snd`) and `2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ + α)`
  (`intersectingLines_two_mul_inversiveInvariant_thd`); because `U` is symmetric in `Q₂` and `Q₃`,
  the resulting formula for `U` is unaffected.
* `ApolRE.tex` lines 2483 and 2487 (`arXiv:2601.05795v1`): for two parallel (`τ₂ = τ₁`) or
  counter-parallel (`τ₂ = τ₁ + π`) lines paired with a circle of curvature `k₃`, the paper writes
  `U = k₃² (l₁ ± l₂)²`, omitting the factor `/ 4` from dividing
  `4 U = Δ₂² + Δ₃² = k₃² (l₁ ± l₂)²`. The true identities are `U = k₃² (l₁ - l₂)² / 4`
  (`parallelLines_tripleU_of_eq`) and `U = k₃² (l₁ + l₂)² / 4`
  (`parallelLines_tripleU_of_add_pi`), whose vanishing locus (`k₃ = 0` or `l₁ = ±l₂`) is
  unchanged.
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 1: Configuration Predicates and Forward Vanishing of `U` -/

section ConfigurationPredicates

/-- All three oriented circles have zero curvature, i.e., are oriented straight lines. -/
def AreAllLines (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  C₁.a = 0 ∧ C₂.a = 0 ∧ C₃.a = 0

/-- Definitional unfolding of `AreAllLines`. -/
theorem areAllLines_def (C₁ C₂ C₃ : OrientedCircle) :
    AreAllLines C₁ C₂ C₃ = (C₁.a = 0 ∧ C₂.a = 0 ∧ C₃.a = 0) := by rfl

@[simp, grind =]
theorem areAllLines_iff {C₁ C₂ C₃ : OrientedCircle} :
    AreAllLines C₁ C₂ C₃ ↔ C₁.a = 0 ∧ C₂.a = 0 ∧ C₃.a = 0 := by rfl

/-- All three oriented circles are genuine circles (`aᵢ ≠ 0`) sharing a common Euclidean
center. -/
def AreConcentric (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  C₁.a ≠ 0 ∧ C₂.a ≠ 0 ∧ C₃.a ≠ 0 ∧ C₁.center = C₂.center ∧ C₂.center = C₃.center

/-- Definitional unfolding of `AreConcentric`. -/
theorem areConcentric_def (C₁ C₂ C₃ : OrientedCircle) :
    AreConcentric C₁ C₂ C₃ =
      (C₁.a ≠ 0 ∧ C₂.a ≠ 0 ∧ C₃.a ≠ 0 ∧ C₁.center = C₂.center ∧ C₂.center = C₃.center) := by rfl

@[simp, grind =]
theorem areConcentric_iff {C₁ C₂ C₃ : OrientedCircle} :
    AreConcentric C₁ C₂ C₃ ↔
      C₁.a ≠ 0 ∧ C₂.a ≠ 0 ∧ C₃.a ≠ 0 ∧ C₁.center = C₂.center ∧ C₂.center = C₃.center := by rfl

/-- At least two of the three oriented circles have the same underlying point locus (i.e., agree
up to orientation reversal). -/
def HasCoincidentPair (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ ∨
    (C₂ : Set (EuclideanSpace ℝ (Fin 2))) = C₃ ∨
    (C₃ : Set (EuclideanSpace ℝ (Fin 2))) = C₁

/-- Definitional unfolding of `HasCoincidentPair`. -/
theorem hasCoincidentPair_def (C₁ C₂ C₃ : OrientedCircle) :
    HasCoincidentPair C₁ C₂ C₃ =
      ((C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ ∨
        (C₂ : Set (EuclideanSpace ℝ (Fin 2))) = C₃ ∨
        (C₃ : Set (EuclideanSpace ℝ (Fin 2))) = C₁) := by rfl

@[simp, grind =]
theorem hasCoincidentPair_iff {C₁ C₂ C₃ : OrientedCircle} :
    HasCoincidentPair C₁ C₂ C₃ ↔
      (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ ∨
        (C₂ : Set (EuclideanSpace ℝ (Fin 2))) = C₃ ∨
        (C₃ : Set (EuclideanSpace ℝ (Fin 2))) = C₁ := by rfl

/-- Three oriented circles are straight lines or can be simultaneously inverted into straight
lines. -/
def AreInvertibleToLines (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  AreAllLines C₁ C₂ C₃ ∨
    ∃ Cstar : OrientedCircle,
      AreAllLines (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃)

/-- Definitional unfolding of `AreInvertibleToLines`. -/
theorem areInvertibleToLines_def (C₁ C₂ C₃ : OrientedCircle) :
    AreInvertibleToLines C₁ C₂ C₃ =
      (AreAllLines C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle,
          AreAllLines (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃)) := by rfl

@[simp, grind =]
theorem areInvertibleToLines_iff {C₁ C₂ C₃ : OrientedCircle} :
    AreInvertibleToLines C₁ C₂ C₃ ↔
      AreAllLines C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle,
          AreAllLines (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) := by rfl

/-- Three oriented circles are concentric or can be simultaneously inverted into concentric
circles. -/
def AreInvertibleToConcentric (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  AreConcentric C₁ C₂ C₃ ∨
    ∃ Cstar : OrientedCircle,
      AreConcentric (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃)

/-- Definitional unfolding of `AreInvertibleToConcentric`. -/
theorem areInvertibleToConcentric_def (C₁ C₂ C₃ : OrientedCircle) :
    AreInvertibleToConcentric C₁ C₂ C₃ =
      (AreConcentric C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle,
          AreConcentric (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃)) := by rfl

@[simp, grind =]
theorem areInvertibleToConcentric_iff {C₁ C₂ C₃ : OrientedCircle} :
    AreInvertibleToConcentric C₁ C₂ C₃ ↔
      AreConcentric C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle,
          AreConcentric (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) := by rfl

private lemma fin2_norm_sq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma coe_invertIn_eq_iff (Cstar C₁ C₂ : OrientedCircle) :
    ((invertIn Cstar C₁ : OrientedCircle) : Set (EuclideanSpace ℝ (Fin 2))) =
      invertIn Cstar C₂ ↔ (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ := by
  rw [coe_eq_coe_iff, coe_eq_coe_iff]
  constructor
  · rintro (h | h)
    · left
      calc C₁ = invertIn Cstar (invertIn Cstar C₁) := (invertIn_invertIn Cstar C₁).symm
        _ = invertIn Cstar (invertIn Cstar C₂) := by rw [h]
        _ = C₂ := invertIn_invertIn Cstar C₂
    · right
      calc C₁ = invertIn Cstar (invertIn Cstar C₁) := (invertIn_invertIn Cstar C₁).symm
        _ = invertIn Cstar (-invertIn Cstar C₂) := by rw [h]
        _ = invertIn Cstar (invertIn Cstar (-C₂)) := by rw [← invertIn_neg_circle Cstar C₂]
        _ = -C₂ := invertIn_invertIn Cstar (-C₂)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (invertIn_neg_circle Cstar C₂)

private lemma rigidMotion_injective (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Function.Injective (rigidMotion t θ) := by
  intro C₁ C₂ h
  apply (rigidMotionEquiv t θ).injective
  rw [rigidMotionEquiv_apply, rigidMotionEquiv_apply, h]

private lemma coe_rigidMotion_eq_iff (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (C₁ C₂ : OrientedCircle) :
    ((rigidMotion t θ C₁ : OrientedCircle) : Set (EuclideanSpace ℝ (Fin 2))) =
      rigidMotion t θ C₂ ↔ (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ := by
  rw [coe_eq_coe_iff, coe_eq_coe_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (rigidMotion_injective t θ h)
    · right
      apply rigidMotion_injective t θ
      simpa [rigidMotion_neg] using h
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (rigidMotion_neg t θ C₂)

/-- Restricting the inverting circle `Cstar` in `AreInvertibleToLines` to genuine circles
(`Cstar.a ≠ 0`) yields an equivalent predicate, since line reflection preserves `a = 0`. -/
theorem areInvertibleToLines_iff_circle (C₁ C₂ C₃ : OrientedCircle) :
    AreInvertibleToLines C₁ C₂ C₃ ↔
      AreAllLines C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle, Cstar.a ≠ 0 ∧
          AreAllLines (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) := by
  rw [areInvertibleToLines_iff]
  constructor
  · rintro (h | ⟨Cstar, h⟩)
    · exact Or.inl h
    · by_cases ha : Cstar.a = 0
      · rw [areAllLines_iff] at h ⊢
        simp only [invertIn_a, ha, mul_zero, zero_sub, neg_eq_zero] at h
        exact Or.inl h
      · exact Or.inr ⟨Cstar, ha, h⟩
  · rintro (h | ⟨Cstar, -, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Cstar, h⟩

/-- Geometric characterization of `AreInvertibleToLines`: either all three circles are already
straight lines, or all three pass through a common finite point in the plane. -/
theorem areInvertibleToLines_iff_common_point (C₁ C₂ C₃ : OrientedCircle) :
    AreInvertibleToLines C₁ C₂ C₃ ↔
      AreAllLines C₁ C₂ C₃ ∨
        ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧ p ∈ C₃ := by
  rw [areInvertibleToLines_iff_circle]
  constructor
  · rintro (h | ⟨Cstar, ha, h⟩)
    · exact Or.inl h
    · rw [areAllLines_iff, invertIn_a_eq_zero_iff ha, invertIn_a_eq_zero_iff ha,
        invertIn_a_eq_zero_iff ha] at h
      exact Or.inr ⟨Cstar.center, h⟩
  · rintro (h | ⟨p, hp₁, hp₂, hp₃⟩)
    · exact Or.inl h
    · let Cstar := ofCenterCurvature p 1 one_ne_zero
      have ha : Cstar.a ≠ 0 := by simp [Cstar]
      refine Or.inr ⟨Cstar, ha, ?_⟩
      rw [areAllLines_iff, invertIn_a_eq_zero_iff ha, invertIn_a_eq_zero_iff ha,
        invertIn_a_eq_zero_iff ha]
      simpa [Cstar] using ⟨hp₁, hp₂, hp₃⟩

private lemma center_invertIn_line_eq_iff {Cstar C₁ C₂ : OrientedCircle} (hs : Cstar.a = 0)
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) :
    (invertIn Cstar C₁).center = (invertIn Cstar C₂).center ↔ C₁.center = C₂.center := by
  have hns : Cstar.b ^ 2 + Cstar.c ^ 2 = 1 := by
    have h := Cstar.norm_eq; rw [hs, zero_mul, sub_zero] at h; exact h
  have h0 : ∀ C : OrientedCircle, C.a ≠ 0 →
      (invertIn Cstar C).center 0 =
        C.center 0 -
          2 * (C.center 0 * Cstar.b + C.center 1 * Cstar.c + Cstar.d / 2) * Cstar.b := by
    intro C hCa
    have hsC : 2 * (1 - 2 * inversiveInvariant C Cstar) =
        2 * (C.b * Cstar.b + C.c * Cstar.c) - C.a * Cstar.d := by
      rw [inversiveInvariant_def, hs]; ring
    rw [center_apply_zero, invertIn_a, hs, mul_zero, zero_sub, invertIn_b, hsC,
      center_apply_zero, center_apply_one]
    field_simp [hCa]
    ring
  have h1 : ∀ C : OrientedCircle, C.a ≠ 0 →
      (invertIn Cstar C).center 1 =
        C.center 1 -
          2 * (C.center 0 * Cstar.b + C.center 1 * Cstar.c + Cstar.d / 2) * Cstar.c := by
    intro C hCa
    have hsC : 2 * (1 - 2 * inversiveInvariant C Cstar) =
        2 * (C.b * Cstar.b + C.c * Cstar.c) - C.a * Cstar.d := by
      rw [inversiveInvariant_def, hs]; ring
    rw [center_apply_one, invertIn_a, hs, mul_zero, zero_sub, invertIn_c, hsC,
      center_apply_zero, center_apply_one]
    field_simp [hCa]
    ring
  constructor
  · intro hcen
    have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hcen
    have hy := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hcen
    dsimp only at hx hy
    rw [h0 C₁ ha₁, h0 C₂ ha₂] at hx
    rw [h1 C₁ ha₁, h1 C₂ ha₂] at hy
    set dx := C₁.center 0 - C₂.center 0
    set dy := C₁.center 1 - C₂.center 1
    have hdx : dx - 2 * (dx * Cstar.b + dy * Cstar.c) * Cstar.b = 0 := by
      dsimp [dx, dy]; linarith
    have hdy : dy - 2 * (dx * Cstar.b + dy * Cstar.c) * Cstar.c = 0 := by
      dsimp [dx, dy]; linarith
    have hdot : dx * Cstar.b + dy * Cstar.c = 0 := by
      linear_combination -(Cstar.b * hdx + Cstar.c * hdy) -
        2 * (dx * Cstar.b + dy * Cstar.c) * hns
    ext i; fin_cases i
    · dsimp; linarith [show dx = 0 by rw [hdot] at hdx; linarith]
    · dsimp; linarith [show dy = 0 by rw [hdot] at hdy; linarith]
  · intro hcen
    ext i; fin_cases i
    · dsimp; rw [h0 C₁ ha₁, h0 C₂ ha₂, hcen]
    · dsimp; rw [h1 C₁ ha₁, h1 C₂ ha₂, hcen]

/-- Restricting the inverting circle `Cstar` in `AreInvertibleToConcentric` to genuine circles
(`Cstar.a ≠ 0`) yields an equivalent predicate, since line reflection is an Euclidean isometry. -/
theorem areInvertibleToConcentric_iff_circle (C₁ C₂ C₃ : OrientedCircle) :
    AreInvertibleToConcentric C₁ C₂ C₃ ↔
      AreConcentric C₁ C₂ C₃ ∨
        ∃ Cstar : OrientedCircle, Cstar.a ≠ 0 ∧
          AreConcentric (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) := by
  rw [areInvertibleToConcentric_iff]
  constructor
  · rintro (h | ⟨Cstar, h⟩)
    · exact Or.inl h
    · by_cases ha : Cstar.a = 0
      · rw [areConcentric_iff] at h ⊢
        have ha₁ : C₁.a ≠ 0 := by
          have := h.1; simp only [invertIn_a, ha, mul_zero, zero_sub, neg_ne_zero] at this
          exact this
        have ha₂ : C₂.a ≠ 0 := by
          have := h.2.1; simp only [invertIn_a, ha, mul_zero, zero_sub, neg_ne_zero] at this
          exact this
        have ha₃ : C₃.a ≠ 0 := by
          have := h.2.2.1; simp only [invertIn_a, ha, mul_zero, zero_sub, neg_ne_zero] at this
          exact this
        exact Or.inl ⟨ha₁, ha₂, ha₃,
          (center_invertIn_line_eq_iff ha ha₁ ha₂).mp h.2.2.2.1,
          (center_invertIn_line_eq_iff ha ha₂ ha₃).mp h.2.2.2.2⟩
      · exact Or.inr ⟨Cstar, ha, h⟩
  · rintro (h | ⟨Cstar, -, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Cstar, h⟩

/-- If all three oriented circles are straight lines, then `U = 0`. -/
theorem tripleU_eq_zero_of_areAllLines {C₁ C₂ C₃ : OrientedCircle}
    (h : AreAllLines C₁ C₂ C₃) : tripleU C₁ C₂ C₃ = 0 := by
  rcases h with ⟨ha₁, ha₂, ha₃⟩
  have hd2 : delta2 C₁ C₂ C₃ = 0 := by rw [delta2_eq, ha₁, ha₂, ha₃]; ring
  have hd3 : delta3 C₁ C₂ C₃ = 0 := by rw [delta3_eq, ha₁, ha₂, ha₃]; ring
  have hd4 : delta4 C₁ C₂ C₃ = 0 := by rw [delta4_eq, ha₁, ha₂, ha₃]; ring
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
  rw [hd2, hd3, hd4] at h4U
  linarith

/-- Forward Case 1: if three circles are straight lines or invertible to straight lines, then
`U = 0`. -/
theorem tripleU_eq_zero_of_areInvertibleToLines {C₁ C₂ C₃ : OrientedCircle}
    (h : AreInvertibleToLines C₁ C₂ C₃) : tripleU C₁ C₂ C₃ = 0 := by
  rcases h with h | ⟨Cstar, h⟩
  · exact tripleU_eq_zero_of_areAllLines h
  · rw [← tripleU_invertIn Cstar]
    exact tripleU_eq_zero_of_areAllLines h

/-- Inversive invariant of two concentric genuine circles:
`Q(C₁, C₂) = -(a₂ - a₁)² / (4 a₁ a₂)`. -/
theorem inversiveInvariant_of_concentric {C₁ C₂ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (hcen : C₁.center = C₂.center) :
    inversiveInvariant C₁ C₂ = -(C₂.a - C₁.a) ^ 2 / (4 * C₁.a * C₂.a) := by
  rw [inversiveInvariant_of_curvature_ne_zero ha₁ ha₂, hcen, dist_self]
  ring

/-- If all three oriented circles are concentric genuine circles, then `U = 0`. -/
theorem tripleU_eq_zero_of_areConcentric {C₁ C₂ C₃ : OrientedCircle}
    (h : AreConcentric C₁ C₂ C₃) : tripleU C₁ C₂ C₃ = 0 := by
  rcases h with ⟨ha₁, ha₂, ha₃, h12, h23⟩
  have hq1 := inversiveInvariant_of_concentric ha₁ ha₂ h12
  have hq2 := inversiveInvariant_of_concentric ha₂ ha₃ h23
  have hq3 := inversiveInvariant_of_concentric ha₃ ha₁ (h12.trans h23).symm
  rw [tripleU_def, hq1, hq2, hq3]
  field_simp [ha₁, ha₂, ha₃]
  ring

/-- Forward Case 2: if three circles are concentric or invertible to concentric circles, then
`U = 0`. -/
theorem tripleU_eq_zero_of_areInvertibleToConcentric {C₁ C₂ C₃ : OrientedCircle}
    (h : AreInvertibleToConcentric C₁ C₂ C₃) : tripleU C₁ C₂ C₃ = 0 := by
  rcases h with h | ⟨Cstar, h⟩
  · exact tripleU_eq_zero_of_areConcentric h
  · rw [← tripleU_invertIn Cstar]
    exact tripleU_eq_zero_of_areConcentric h

private lemma tripleU_eq_zero_of_coe_eq_fst_snd {C₁ C₂ C₃ : OrientedCircle}
    (h : (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂) : tripleU C₁ C₂ C₃ = 0 := by
  rcases (coe_eq_coe_iff C₁ C₂).mp h with rfl | rfl
  · rw [tripleU_def, inversiveInvariant_self, inversiveInvariant_comm C₃ C₁]
    ring
  · rw [tripleU_neg_fst, tripleU_def, inversiveInvariant_self, inversiveInvariant_comm C₃ C₂]
    ring

/-- Forward Case 3: if two of the three circles coincide as point sets, then `U = 0`. -/
theorem tripleU_eq_zero_of_hasCoincidentPair {C₁ C₂ C₃ : OrientedCircle}
    (h : HasCoincidentPair C₁ C₂ C₃) : tripleU C₁ C₂ C₃ = 0 := by
  rcases h with h12 | h23 | h31
  · exact tripleU_eq_zero_of_coe_eq_fst_snd h12
  · rw [← tripleU_cycle]
    exact tripleU_eq_zero_of_coe_eq_fst_snd h23
  · rw [tripleU_cycle]
    exact tripleU_eq_zero_of_coe_eq_fst_snd h31

end ConfigurationPredicates

/-! ### Section 2: Explicit Canonical-Form Formulas for `U` -/

section CanonicalFormulas

private lemma polarElement_coeffs (l τ k : ℝ) :
    let C := (CurvatureElement.mk
      (WithLp.toLp 2 ![-l * Real.sin τ, l * Real.cos τ]) τ k).toOrientedCircle
    C.a = k ∧ C.b = (1 + k * l) * Real.sin τ ∧ C.c = -(1 + k * l) * Real.cos τ ∧
      C.d = l * (2 + k * l) := by
  dsimp only
  refine ⟨CurvatureElement.toOrientedCircle_a _, ?_, ?_, ?_⟩
  · rw [CurvatureElement.toOrientedCircle_b]; simp; ring
  · rw [CurvatureElement.toOrientedCircle_c]; simp; ring
  · rw [CurvatureElement.toOrientedCircle_d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (k * l ^ 2 + 2 * l) * Real.sin_sq_add_cos_sq τ

private lemma originCentered_coeffs {a : ℝ} (ha : a ≠ 0) :
    let C := (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a⁻¹)]) 0 a).toOrientedCircle
    C.a = a ∧ C.b = 0 ∧ C.c = 0 ∧ C.d = -(a⁻¹) := by
  dsimp only
  refine ⟨CurvatureElement.toOrientedCircle_a _, ?_, ?_, ?_⟩
  · rw [CurvatureElement.toOrientedCircle_b]; simp
  · rw [CurvatureElement.toOrientedCircle_c]; simp; field_simp [ha]; ring
  · rw [CurvatureElement.toOrientedCircle_d]; simp; field_simp [ha]; ring

/-- For two lines `C₁ = {0, 0, -α, 0}` and `C₂ = {0, 0, α, 0}` intersecting at the origin,
`Q₁ = sin² α`. -/
theorem intersectingLines_inversiveInvariant_fst (α : ℝ) :
    inversiveInvariant (ofLinePointAngle 0 (-α)) (ofLinePointAngle 0 α) = Real.sin α ^ 2 := by
  rw [inversiveInvariant_def]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c, ofLinePointAngle_d,
    PiLp.zero_apply, mul_zero, Real.sin_neg, Real.cos_neg]
  linear_combination -Real.sin_sq_add_cos_sq α / 2

/-- Corrected formula for `2 Q₂ = 2 Q(C₂, C₃)` in the intersecting-lines normal form:
`2 Q₂ = 1 - (1 + k₃ l₃) cos(τ₃ - α)` (whereas `ApolRE.tex:2422` writes `cos(τ₃ + α)`). -/
theorem intersectingLines_two_mul_inversiveInvariant_snd (α l₃ τ₃ k₃ : ℝ) :
    2 * inversiveInvariant (ofLinePointAngle 0 α)
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        k₃).toOrientedCircle =
      1 - (1 + k₃ * l₃) * Real.cos (τ₃ - α) := by
  obtain ⟨ha₃, hb₃, hc₃, hd₃⟩ := polarElement_coeffs l₃ τ₃ k₃
  rw [inversiveInvariant_def, ha₃, hb₃, hc₃, hd₃]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c, ofLinePointAngle_d,
    PiLp.zero_apply, mul_zero, sub_zero, zero_mul, add_zero]
  rw [Real.cos_sub]
  ring

/-- Corrected formula for `2 Q₃ = 2 Q(C₃, C₁)` in the intersecting-lines normal form:
`2 Q₃ = 1 - (1 + k₃ l₃) cos(τ₃ + α)` (whereas `ApolRE.tex:2423` writes `cos(τ₃ - α)`). -/
theorem intersectingLines_two_mul_inversiveInvariant_thd (α l₃ τ₃ k₃ : ℝ) :
    2 * inversiveInvariant
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        k₃).toOrientedCircle
      (ofLinePointAngle 0 (-α)) =
      1 - (1 + k₃ * l₃) * Real.cos (τ₃ + α) := by
  obtain ⟨ha₃, hb₃, hc₃, hd₃⟩ := polarElement_coeffs l₃ τ₃ k₃
  rw [inversiveInvariant_def, ha₃, hb₃, hc₃, hd₃]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c, ofLinePointAngle_d,
    PiLp.zero_apply, mul_zero, sub_zero, zero_mul, add_zero, Real.sin_neg, Real.cos_neg]
  rw [Real.cos_add]
  ring

private lemma tripleU_eq_deltas_div_four (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ C₃ =
      (delta2 C₁ C₂ C₃ ^ 2 + delta3 C₁ C₂ C₃ ^ 2 -
        delta1 C₁ C₂ C₃ * delta4 C₁ C₂ C₃) / 4 := by
  linarith [four_mul_tripleU_eq_deltas C₁ C₂ C₃]

/-- Invariant `U` in the intersecting-lines normal form:
`U = k₃ l₃ (2 + k₃ l₃) cos² α sin² α`. -/
theorem intersectingLines_tripleU (α l₃ τ₃ k₃ : ℝ) :
    tripleU (ofLinePointAngle 0 (-α)) (ofLinePointAngle 0 α)
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        k₃).toOrientedCircle =
      k₃ * l₃ * (2 + k₃ * l₃) * Real.cos α ^ 2 * Real.sin α ^ 2 := by
  obtain ⟨ha₃, hb₃, hc₃, hd₃⟩ := polarElement_coeffs l₃ τ₃ k₃
  rw [tripleU_eq_deltas_div_four, delta1_eq, delta2_eq, delta3_eq, delta4_eq,
    ha₃, hb₃, hc₃, hd₃]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c, ofLinePointAngle_d,
    PiLp.zero_apply, mul_zero, Real.sin_neg, Real.cos_neg]
  ring

private lemma linePolar_d (l τ : ℝ) :
    (ofLinePointAngle (WithLp.toLp 2 ![-l * Real.sin τ, l * Real.cos τ]) τ).d = 2 * l := by
  rw [ofLinePointAngle_d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination 2 * l * Real.sin_sq_add_cos_sq τ

/-- Corrected formula for `U` when `C₁` and `C₂` are parallel equally-directed lines (`τ₂ = τ₁`):
`U = C₃.a² (l₁ - l₂)² / 4` (noting that `ApolRE.tex:2483` omits `/ 4`). -/
theorem parallelLines_tripleU_of_eq (l₁ l₂ τ₁ : ℝ) (C₃ : OrientedCircle) :
    tripleU
      (ofLinePointAngle (WithLp.toLp 2 ![-l₁ * Real.sin τ₁, l₁ * Real.cos τ₁]) τ₁)
      (ofLinePointAngle (WithLp.toLp 2 ![-l₂ * Real.sin τ₁, l₂ * Real.cos τ₁]) τ₁)
      C₃ = C₃.a ^ 2 * (l₁ - l₂) ^ 2 / 4 := by
  rw [tripleU_eq_deltas_div_four, delta1_eq, delta2_eq, delta3_eq, delta4_eq,
    linePolar_d l₁ τ₁, linePolar_d l₂ τ₁]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c]
  linear_combination C₃.a ^ 2 * (l₁ - l₂) ^ 2 * Real.sin_sq_add_cos_sq τ₁ / 4

/-- Corrected formula for `U` when `C₁` and `C₂` are counter-parallel lines (`τ₂ = τ₁ + π`):
`U = C₃.a² (l₁ + l₂)² / 4` (noting that `ApolRE.tex:2483` omits `/ 4`). -/
theorem parallelLines_tripleU_of_add_pi (l₁ l₂ τ₁ : ℝ) (C₃ : OrientedCircle) :
    tripleU
      (ofLinePointAngle (WithLp.toLp 2 ![-l₁ * Real.sin τ₁, l₁ * Real.cos τ₁]) τ₁)
      (ofLinePointAngle (WithLp.toLp 2 ![-l₂ * Real.sin (τ₁ + Real.pi),
        l₂ * Real.cos (τ₁ + Real.pi)]) (τ₁ + Real.pi))
      C₃ = C₃.a ^ 2 * (l₁ + l₂) ^ 2 / 4 := by
  rw [tripleU_eq_deltas_div_four, delta1_eq, delta2_eq, delta3_eq, delta4_eq,
    linePolar_d l₁ τ₁, linePolar_d l₂ (τ₁ + Real.pi)]
  simp only [ofLinePointAngle_a, ofLinePointAngle_b, ofLinePointAngle_c,
    Real.sin_add_pi, Real.cos_add_pi]
  linear_combination C₃.a ^ 2 * (l₁ + l₂) ^ 2 * Real.sin_sq_add_cos_sq τ₁ / 4

/-- Inversive invariant `Q₁` for two origin-centered circles `{0, -a₁⁻¹, 0, a₁}` and
`{0, -a₂⁻¹, 0, a₂}` (`a₁, a₂ ≠ 0`): `Q₁ = -(a₁ - a₂)² / (4 a₁ a₂)`. -/
theorem concentricPair_inversiveInvariant_fst {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    inversiveInvariant
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₁⁻¹)]) 0 a₁).toOrientedCircle
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₂⁻¹)]) 0 a₂).toOrientedCircle =
      -(a₁ - a₂) ^ 2 / (4 * a₁ * a₂) := by
  obtain ⟨h1a, h1b, h1c, h1d⟩ := originCentered_coeffs ha₁
  obtain ⟨h2a, h2b, h2c, h2d⟩ := originCentered_coeffs ha₂
  rw [inversiveInvariant_def, h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d]
  field_simp [ha₁, ha₂]
  ring

/-- Inversive invariant `Q₂ = Q(C₂, C₃)` for an origin-centered circle `{0, -a₂⁻¹, 0, a₂}` and
`C₃ = {-l₃ sin τ₃, l₃ cos τ₃, τ₃, a₃}`:
`Q₂ = (1 + a₂ l₃)(a₂ a₃ l₃ + 2 a₂ - a₃) / (4 a₂)`. -/
theorem concentricPair_inversiveInvariant_snd {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (l₃ τ₃ a₃ : ℝ) :
    inversiveInvariant
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₂⁻¹)]) 0 a₂).toOrientedCircle
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        a₃).toOrientedCircle =
      (1 + a₂ * l₃) * (a₂ * a₃ * l₃ + 2 * a₂ - a₃) / (4 * a₂) := by
  obtain ⟨h2a, h2b, h2c, h2d⟩ := originCentered_coeffs ha₂
  obtain ⟨h3a, h3b, h3c, h3d⟩ := polarElement_coeffs l₃ τ₃ a₃
  rw [inversiveInvariant_def, h2a, h2b, h2c, h2d, h3a, h3b, h3c, h3d]
  field_simp [ha₂]
  ring

/-- Inversive invariant `Q₃ = Q(C₃, C₁)` for `C₃ = {-l₃ sin τ₃, l₃ cos τ₃, τ₃, a₃}` and an
origin-centered circle `{0, -a₁⁻¹, 0, a₁}`:
`Q₃ = (1 + a₁ l₃)(a₁ a₃ l₃ + 2 a₁ - a₃) / (4 a₁)`. -/
theorem concentricPair_inversiveInvariant_thd {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (l₃ τ₃ a₃ : ℝ) :
    inversiveInvariant
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        a₃).toOrientedCircle
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₁⁻¹)]) 0 a₁).toOrientedCircle =
      (1 + a₁ * l₃) * (a₁ * a₃ * l₃ + 2 * a₁ - a₃) / (4 * a₁) := by
  rw [inversiveInvariant_comm]
  exact concentricPair_inversiveInvariant_snd ha₁ l₃ τ₃ a₃

/-- Invariant `U` in the concentric-pair normal form (`a₁, a₂ ≠ 0`):
`U = (1 + a₃ l₃)² (a₁ - a₂)² (a₁ + a₂)² / (16 a₁² a₂²)`. -/
theorem concentricPair_tripleU {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (l₃ τ₃ a₃ : ℝ) :
    tripleU
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₁⁻¹)]) 0 a₁).toOrientedCircle
      (CurvatureElement.mk (WithLp.toLp 2 ![0, -(a₂⁻¹)]) 0 a₂).toOrientedCircle
      (CurvatureElement.mk (WithLp.toLp 2 ![-l₃ * Real.sin τ₃, l₃ * Real.cos τ₃]) τ₃
        a₃).toOrientedCircle =
      (1 + a₃ * l₃) ^ 2 * (a₁ - a₂) ^ 2 * (a₁ + a₂) ^ 2 / (16 * a₁ ^ 2 * a₂ ^ 2) := by
  obtain ⟨h1a, h1b, h1c, h1d⟩ := originCentered_coeffs ha₁
  obtain ⟨h2a, h2b, h2c, h2d⟩ := originCentered_coeffs ha₂
  obtain ⟨h3a, h3b, h3c, h3d⟩ := polarElement_coeffs l₃ τ₃ a₃
  rw [tripleU_eq_deltas_div_four, delta1_eq, delta2_eq, delta3_eq, delta4_eq,
    h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d, h3a, h3b, h3c, h3d]
  field_simp [ha₁, ha₂]
  linear_combination
    16 * (1 + a₃ * l₃) ^ 2 * (a₁ - a₂) ^ 2 * (a₁ + a₂) ^ 2 * Real.sin_sq_add_cos_sq τ₃

end CanonicalFormulas

/-! ### Section 3: Limiting-Point Inversion and Full `U = 0` Classification -/

section UZeroClassification

private lemma exists_polar_curvatureElement (C : OrientedCircle) :
    ∃ l τ : ℝ,
      (CurvatureElement.mk (WithLp.toLp 2 ![-l * Real.sin τ, l * Real.cos τ]) τ
        C.a).toOrientedCircle = C := by
  by_cases hbc : C.b ^ 2 + C.c ^ 2 = 0
  · have hb : C.b = 0 := by nlinarith [sq_nonneg C.b, sq_nonneg C.c]
    have hc : C.c = 0 := by nlinarith [sq_nonneg C.b, sq_nonneg C.c]
    refine ⟨C.signedDist 0, 0, ?_⟩
    simpa [neg_mul] using C.origin_centered_toOrientedCircle hb hc 0
  · refine ⟨C.signedDist 0, C.closestAngle, ?_⟩
    have h := C.closestElement_toOrientedCircle hbc
    rw [closestElement_def] at h
    simpa [neg_mul] using h

private lemma eval_invertIn_center {Cstar : OrientedCircle} (ha : Cstar.a ≠ 0)
    (C : OrientedCircle) :
    (invertIn Cstar C).eval Cstar.center = -(C.a / Cstar.a ^ 2) := by
  have h1 := invertIn_a Cstar C
  have h2 := invertIn_a_eq_of_ne_zero ha C
  have hs : 2 * (1 - 2 * inversiveInvariant C Cstar) =
      C.a / Cstar.a - Cstar.a * C.eval Cstar.center := by
    field_simp [ha]
    linear_combination h1.symm.trans h2
  have hCstar : Cstar.eval Cstar.center = -Cstar.a⁻¹ := by
    rw [eval_eq_curvature_mul_power ha, Sphere.power, toSphere_def]
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      inv_pow, sq_abs]
    field_simp [ha]
  rw [eval_invertIn, hs, hCstar]
  field_simp [ha]
  ring

private lemma areInvertibleToLines_of_invertIn {Cstar C₁ C₂ C₃ : OrientedCircle}
    (ha : Cstar.a ≠ 0)
    (h : AreInvertibleToLines (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃)) :
    AreInvertibleToLines C₁ C₂ C₃ := by
  rcases (areInvertibleToLines_iff_common_point _ _ _).mp h with hall | ⟨p, hp₁, hp₂, hp₃⟩
  · exact Or.inr ⟨Cstar, hall⟩
  · by_cases hp : p = Cstar.center
    · subst hp
      rw [mem_iff_eval_eq_zero, eval_invertIn_center ha] at hp₁ hp₂ hp₃
      have has : Cstar.a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      refine Or.inl ⟨?_, ?_, ?_⟩
      · exact (div_eq_zero_iff.mp (neg_eq_zero.mp hp₁)).resolve_right has
      · exact (div_eq_zero_iff.mp (neg_eq_zero.mp hp₂)).resolve_right has
      · exact (div_eq_zero_iff.mp (neg_eq_zero.mp hp₃)).resolve_right has
    · rw [mem_invertIn_iff_inversion ha C₁ hp] at hp₁
      rw [mem_invertIn_iff_inversion ha C₂ hp] at hp₂
      rw [mem_invertIn_iff_inversion ha C₃ hp] at hp₃
      exact (areInvertibleToLines_iff_common_point C₁ C₂ C₃).mpr
        (Or.inr ⟨inversion Cstar.center |Cstar.a|⁻¹ p, hp₁, hp₂, hp₃⟩)

/-- Poncelet limiting-point inversion: if `C₁` and `C₂` are disjoint (`Q₁ < 0` or `1 < Q₁`) and
possess a radical axis (`0 < radAxisNormSq C₁ C₂`), there exists a genuine circle `Cstar` such
that `invertIn Cstar C₁` and `invertIn Cstar C₂` are concentric genuine circles. -/
theorem exists_inversion_concentric_of_disjoint {C₁ C₂ : OrientedCircle}
    (hQ : inversiveInvariant C₁ C₂ < 0 ∨ 1 < inversiveInvariant C₁ C₂)
    (hrad : 0 < radAxisNormSq C₁ C₂) :
    ∃ Cstar : OrientedCircle, Cstar.a ≠ 0 ∧
      (invertIn Cstar C₁).a ≠ 0 ∧ (invertIn Cstar C₂).a ≠ 0 ∧
      (invertIn Cstar C₁).center = (invertIn Cstar C₂).center := by
  set c := 1 - 2 * inversiveInvariant C₁ C₂
  have hc_sq : 1 < c ^ 2 := by
    dsimp [c]
    rcases hQ with h | h <;> nlinarith
  set s := Real.sqrt (c ^ 2 - 1)
  have hs_sq : s ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by linarith)
  set t := -c + s
  have ht_quad : t ^ 2 + 2 * c * t + 1 = 0 := by
    dsimp [t]; linear_combination hs_sq
  have ht_ne : t ≠ 0 := by
    intro h0; rw [h0] at ht_quad; norm_num at ht_quad
  set den := t * C₁.a + C₂.a
  have hprod_den : den * ((-c - s) * C₁.a + C₂.a) = radAxisNormSq C₁ C₂ := by
    rw [radAxisNormSq_def]
    dsimp [den, t, c]
    linear_combination -C₁.a ^ 2 * hs_sq
  have hden : den ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod_den
    linarith
  let L : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-(t * C₁.b + C₂.b) / den, -(t * C₁.c + C₂.c) / den]
  have hL0 : t * C₁.b + C₂.b = -den * L 0 := by
    simp only [L, Matrix.cons_val_zero]; field_simp [hden]
  have hL1 : t * C₁.c + C₂.c = -den * L 1 := by
    simp only [L, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hden]
  have hnorm_comb : (t * C₁.b + C₂.b) ^ 2 + (t * C₁.c + C₂.c) ^ 2 -
      den * (t * C₁.d + C₂.d) = 0 := by
    have hn₁ := C₁.norm_eq
    have hn₂ := C₂.norm_eq
    have hdot : 2 * (C₁.b * C₂.b + C₁.c * C₂.c) - C₁.a * C₂.d - C₂.a * C₁.d = 2 * c := by
      dsimp [c]; rw [inversiveInvariant_def]; ring
    dsimp [den]
    linear_combination t ^ 2 * hn₁ + hn₂ + t * hdot + ht_quad
  have hLd : t * C₁.d + C₂.d = den * (L 0 ^ 2 + L 1 ^ 2) := by
    apply mul_left_cancel₀ hden
    rw [hL0, hL1] at hnorm_comb
    linear_combination -hnorm_comb
  have heval_comb : t * C₁.eval L + C₂.eval L = 0 := by
    rw [eval_def, eval_def, fin2_norm_sq]
    have hden_def : t * C₁.a + C₂.a = den := rfl
    linear_combination (L 0 ^ 2 + L 1 ^ 2) * hden_def + 2 * L 0 * hL0 + 2 * L 1 * hL1 + hLd
  have hdisj := Set.disjoint_left.mp (disjoint_of_inversiveInvariant_notMem_Icc hQ)
  let Cstar := ofCenterCurvature L 1 one_ne_zero
  have hcs_a : Cstar.a = 1 := ofCenterCurvature_a L one_ne_zero
  have hcs_ne : Cstar.a ≠ 0 := by rw [hcs_a]; exact one_ne_zero
  have hcs_cen : Cstar.center = L := ofCenterCurvature_center L one_ne_zero
  have ha₁' : (invertIn Cstar C₁).a ≠ 0 := by
    intro h0
    have hmem₁ : L ∈ C₁ := by
      rwa [invertIn_a_eq_zero_iff hcs_ne, hcs_cen] at h0
    have hmem₂ : L ∈ C₂ := by
      rw [mem_iff_eval_eq_zero] at hmem₁ ⊢
      rw [hmem₁, mul_zero, zero_add] at heval_comb
      exact heval_comb
    exact hdisj hmem₁ hmem₂
  have ha₂' : (invertIn Cstar C₂).a ≠ 0 := by
    intro h0
    have hmem₂ : L ∈ C₂ := by
      rwa [invertIn_a_eq_zero_iff hcs_ne, hcs_cen] at h0
    have hmem₁ : L ∈ C₁ := by
      rw [mem_iff_eval_eq_zero] at hmem₂ ⊢
      rw [hmem₂, add_zero] at heval_comb
      exact (mul_eq_zero.mp heval_comb).resolve_left ht_ne
    exact hdisj hmem₁ hmem₂
  have hs_comb : t * (2 * (1 - 2 * inversiveInvariant C₁ Cstar)) +
      2 * (1 - 2 * inversiveInvariant C₂ Cstar) = den := by
    rw [inversiveInvariant_def C₁ Cstar, inversiveInvariant_def C₂ Cstar]
    have hcs_b : Cstar.b = -L 0 := by simp [Cstar]
    have hcs_c : Cstar.c = -L 1 := by simp [Cstar]
    have hcs_d : Cstar.d = L 0 ^ 2 + L 1 ^ 2 - 1 := by simp [Cstar]
    rw [hcs_a, hcs_b, hcs_c, hcs_d]
    have hden_def : t * C₁.a + C₂.a = den := rfl
    linear_combination -2 * L 0 * hL0 - 2 * L 1 * hL1 -
      (L 0 ^ 2 + L 1 ^ 2 - 1) * hden_def - hLd
  have ha_comb : t * (invertIn Cstar C₁).a + (invertIn Cstar C₂).a = 0 := by
    rw [invertIn_a, invertIn_a, hcs_a]
    have hden_def : t * C₁.a + C₂.a = den := rfl
    linear_combination hs_comb - hden_def
  have hb_comb : t * (invertIn Cstar C₁).b + (invertIn Cstar C₂).b = 0 := by
    rw [invertIn_b, invertIn_b, show Cstar.b = -L 0 by simp [Cstar]]
    linear_combination (-L 0) * hs_comb - hL0
  have hc_comb : t * (invertIn Cstar C₁).c + (invertIn Cstar C₂).c = 0 := by
    rw [invertIn_c, invertIn_c, show Cstar.c = -L 1 by simp [Cstar]]
    linear_combination (-L 1) * hs_comb - hL1
  refine ⟨Cstar, hcs_ne, ha₁', ha₂', ?_⟩
  ext i; fin_cases i
  · dsimp
    rw [center_apply_zero, center_apply_zero, neg_inj, div_eq_div_iff ha₁' ha₂']
    have ha₂_eq : (invertIn Cstar C₂).a = -(t * (invertIn Cstar C₁).a) := by linarith
    have hb₂_eq : (invertIn Cstar C₂).b = -(t * (invertIn Cstar C₁).b) := by linarith
    rw [ha₂_eq, hb₂_eq]; ring
  · dsimp
    rw [center_apply_one, center_apply_one, neg_inj, div_eq_div_iff ha₁' ha₂']
    have ha₂_eq : (invertIn Cstar C₂).a = -(t * (invertIn Cstar C₁).a) := by linarith
    have hc₂_eq : (invertIn Cstar C₂).c = -(t * (invertIn Cstar C₁).c) := by linarith
    rw [ha₂_eq, hc₂_eq]; ring

private lemma uZero_of_intersecting_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (hlo : 0 < inversiveInvariant C₁ C₂) (hhi : inversiveInvariant C₁ C₂ < 1)
    (hU : tripleU C₁ C₂ C₃ = 0) :
    AreInvertibleToLines C₁ C₂ C₃ := by
  obtain ⟨t, θ, α, hC₁, hC₂⟩ := exists_rigidMotion_intersecting_lines ha₁ ha₂ hlo hhi
  obtain ⟨l₃, τ₃, hC₃⟩ := exists_polar_curvatureElement (rigidMotion t θ C₃)
  have hQ₁ : inversiveInvariant C₁ C₂ = Real.sin α ^ 2 := by
    rw [← inversiveInvariant_rigidMotion t θ C₁ C₂, hC₁, hC₂,
      intersectingLines_inversiveInvariant_fst]
  have hsin_ne : Real.sin α ^ 2 ≠ 0 := by linarith
  have hcos_ne : Real.cos α ^ 2 ≠ 0 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hU_eq : C₃.a * l₃ * (2 + C₃.a * l₃) * Real.cos α ^ 2 * Real.sin α ^ 2 = 0 := by
    have hU' := tripleU_rigidMotion t θ C₁ C₂ C₃
    rw [hU, hC₁, hC₂, ← hC₃, rigidMotion_a, intersectingLines_tripleU] at hU'
    exact hU'
  have hprod : C₃.a * (l₃ * (2 + C₃.a * l₃)) = 0 := by
    have h1 : C₃.a * l₃ * (2 + C₃.a * l₃) * Real.cos α ^ 2 = 0 :=
      (mul_eq_zero.mp hU_eq).resolve_right hsin_ne
    have h2 : C₃.a * l₃ * (2 + C₃.a * l₃) = 0 :=
      (mul_eq_zero.mp h1).resolve_right hcos_ne
    linarith
  rcases mul_eq_zero.mp hprod with ha₃ | hd₃
  · exact Or.inl ⟨ha₁, ha₂, ha₃⟩
  · have hmem₁ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rigidMotion t θ C₁ := by
      rw [hC₁, mem_iff_eval_eq_zero, eval_def, ofLinePointAngle_a, ofLinePointAngle_d]
      simp
    have hmem₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rigidMotion t θ C₂ := by
      rw [hC₂, mem_iff_eval_eq_zero, eval_def, ofLinePointAngle_a, ofLinePointAngle_d]
      simp
    have hmem₃ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rigidMotion t θ C₃ := by
      obtain ⟨-, -, -, hd⟩ := polarElement_coeffs l₃ τ₃ (rigidMotion t θ C₃).a
      rw [hC₃, rigidMotion_a] at hd
      simp [mem_iff_eval_eq_zero, eval_def, hd, hd₃]
    rw [mem_rigidMotion_iff] at hmem₁ hmem₂ hmem₃
    exact (areInvertibleToLines_iff_common_point C₁ C₂ C₃).mpr
      (Or.inr ⟨planarRot (-θ) (0 - t), hmem₁, hmem₂, hmem₃⟩)

private lemma uZero_of_parallel_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a = 0) (ha₂ : C₂.a = 0)
    (hpar : inversiveInvariant C₁ C₂ = 0 ∨ inversiveInvariant C₁ C₂ = 1)
    (hU : tripleU C₁ C₂ C₃ = 0) :
    AreAllLines C₁ C₂ C₃ ∨ (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ := by
  obtain ⟨t, θ, τ₂, hτ₂, hC₁, hC₂⟩ := exists_rigidMotion_parallel_lines ha₁ ha₂ hpar
  set l₁ := C₁.signedDist 0
  set l₂ := C₂.signedDist 0
  have hp₁ : WithLp.toLp 2 ![0, l₁] =
      WithLp.toLp 2 ![-l₁ * Real.sin 0, l₁ * Real.cos 0] := by
    ext i; fin_cases i <;> simp
  rcases hτ₂ with rfl | rfl
  · have hp₂ : WithLp.toLp 2 ![-(l₂ * Real.sin 0), l₂ * Real.cos 0] =
        WithLp.toLp 2 ![-l₂ * Real.sin 0, l₂ * Real.cos 0] := by
      ext i; fin_cases i <;> simp
    have hU' := tripleU_rigidMotion t θ C₁ C₂ C₃
    rw [hU, hC₁, hC₂, hp₁, hp₂, parallelLines_tripleU_of_eq, rigidMotion_a] at hU'
    have hmul : C₃.a ^ 2 * (l₁ - l₂) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ha₃_sq | hl_sq
    · exact Or.inl ⟨ha₁, ha₂, sq_eq_zero_iff.mp ha₃_sq⟩
    · right
      rw [← coe_rigidMotion_eq_iff t θ, coe_eq_coe_iff]
      left
      rw [hC₁, hC₂, hp₁, hp₂, sub_eq_zero.mp (sq_eq_zero_iff.mp hl_sq)]
  · have hC₂' : rigidMotion t θ C₂ =
        ofLinePointAngle (WithLp.toLp 2 ![-l₂ * Real.sin (0 + Real.pi),
          l₂ * Real.cos (0 + Real.pi)]) (0 + Real.pi) := by
      rw [hC₂]
      congr 1
      · ext i; fin_cases i <;> simp
      · ring
    have hU' := tripleU_rigidMotion t θ C₁ C₂ C₃
    rw [hU, hC₁, hp₁, hC₂', parallelLines_tripleU_of_add_pi, rigidMotion_a] at hU'
    have hmul : C₃.a ^ 2 * (l₁ + l₂) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with ha₃_sq | hl_sq
    · exact Or.inl ⟨ha₁, ha₂, sq_eq_zero_iff.mp ha₃_sq⟩
    · right
      rw [← coe_rigidMotion_eq_iff t θ, coe_eq_coe_iff]
      right
      have hl_eq : l₁ = -l₂ := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hl_sq)
      rw [hC₁, hC₂]
      apply ext_coeffs <;> simp [hl_eq]

private lemma uZero_of_concentric_pair {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (hcen : C₁.center = C₂.center)
    (hU : tripleU C₁ C₂ C₃ = 0) :
    AreConcentric C₁ C₂ C₃ ∨ (C₁ : Set (EuclideanSpace ℝ (Fin 2))) = C₂ := by
  obtain ⟨t, hC₁, hC₂⟩ := exists_rigidMotion_concentric ha₁ ha₂ hcen
  obtain ⟨l₃, τ₃, hC₃⟩ := exists_polar_curvatureElement (rigidMotion t 0 C₃)
  have hU' := tripleU_rigidMotion t 0 C₁ C₂ C₃
  rw [hU, hC₁, hC₂, ← hC₃, rigidMotion_a, concentricPair_tripleU ha₁ ha₂] at hU'
  have hden : 16 * C₁.a ^ 2 * C₂.a ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₁)) (pow_ne_zero 2 ha₂)
  have hnum : (1 + C₃.a * l₃) ^ 2 * ((C₁.a - C₂.a) ^ 2 * (C₁.a + C₂.a) ^ 2) = 0 := by
    have := (div_eq_zero_iff.mp hU').resolve_right hden
    linarith
  rcases mul_eq_zero.mp hnum with h3 | h12
  · left
    have h1l : 1 + C₃.a * l₃ = 0 := sq_eq_zero_iff.mp h3
    have ha₃ : C₃.a ≠ 0 := by
      intro h0; rw [h0, zero_mul, add_zero] at h1l; exact one_ne_zero h1l
    obtain ⟨-, hb₃', hc₃', -⟩ := polarElement_coeffs l₃ τ₃ C₃.a
    rw [← rigidMotion_a t 0 C₃, hC₃, rigidMotion_a, h1l] at hb₃' hc₃'
    simp only [zero_mul, neg_zero] at hb₃' hc₃'
    obtain ⟨-, hb₁', hc₁', -⟩ := originCentered_coeffs ha₁
    rw [← hC₁] at hb₁' hc₁'
    have hcen13 : C₁.center = C₃.center := by
      rw [rigidMotion_b, Real.cos_zero, Real.sin_zero] at hb₁' hb₃'
      rw [rigidMotion_c, Real.cos_zero, Real.sin_zero] at hc₁' hc₃'
      have hb₁ : C₁.b = C₁.a * t 0 := by linarith
      have hc₁ : C₁.c = C₁.a * t 1 := by linarith
      have hb₃ : C₃.b = C₃.a * t 0 := by linarith
      have hc₃ : C₃.c = C₃.a * t 1 := by linarith
      ext i; fin_cases i
      · dsimp; rw [center_apply_zero, center_apply_zero, hb₁, hb₃]
        field_simp [ha₁, ha₃]
      · dsimp; rw [center_apply_one, center_apply_one, hc₁, hc₃]
        field_simp [ha₁, ha₃]
    exact ⟨ha₁, ha₂, ha₃, hcen, hcen.symm.trans hcen13⟩
  · right
    rw [← coe_rigidMotion_eq_iff t 0, coe_eq_coe_iff]
    rcases mul_eq_zero.mp h12 with hsub | hadd
    · left
      have heq : C₁.a = C₂.a := sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      rw [hC₁, hC₂, heq]
    · right
      have heq : C₁.a = -C₂.a := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hadd)
      obtain ⟨h1a, h1b, h1c, h1d⟩ := originCentered_coeffs ha₁
      obtain ⟨h2a, h2b, h2c, h2d⟩ := originCentered_coeffs ha₂
      rw [hC₁, hC₂]
      apply ext_coeffs
      · rw [neg_a, h1a, h2a, heq]
      · rw [neg_b, h1b, h2b, neg_zero]
      · rw [neg_c, h1c, h2c, neg_zero]
      · rw [neg_d, h1d, h2d, heq, neg_inv]; ring

private lemma uZero_of_disjoint_fst_snd {C₁ C₂ C₃ : OrientedCircle}
    (hQ : inversiveInvariant C₁ C₂ < 0 ∨ 1 < inversiveInvariant C₁ C₂)
    (hU : tripleU C₁ C₂ C₃ = 0) :
    AreInvertibleToConcentric C₁ C₂ C₃ ∨ HasCoincidentPair C₁ C₂ C₃ := by
  rcases eq_or_lt_of_le (radAxisNormSq_nonneg C₁ C₂) with hrad0 | hrad_pos
  · rcases (radAxisNormSq_eq_zero_iff C₁ C₂).mp hrad0.symm with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂, hcen⟩
    · exfalso
      have hn₁ : C₁.b ^ 2 + C₁.c ^ 2 = 1 := by
        have h := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at h; exact h
      have hn₂ : C₂.b ^ 2 + C₂.c ^ 2 = 1 := by
        have h := C₂.norm_eq; rw [ha₂, zero_mul, sub_zero] at h; exact h
      have h2Q := two_mul_inversiveInvariant_of_lines ha₁ ha₂
      rcases hQ with hlt | hgt
      · nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
      · nlinarith [sq_nonneg (C₁.b + C₂.b), sq_nonneg (C₁.c + C₂.c)]
    · rcases uZero_of_concentric_pair ha₁ ha₂ hcen hU with hconc | hcoinc
      · exact Or.inl (Or.inl hconc)
      · exact Or.inr (Or.inl hcoinc)
  · obtain ⟨Cstar, -, ha₁', ha₂', hcen'⟩ :=
      exists_inversion_concentric_of_disjoint hQ hrad_pos
    have hU' : tripleU (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) = 0 := by
      rwa [tripleU_invertIn]
    rcases uZero_of_concentric_pair ha₁' ha₂' hcen' hU' with hconc | hcoinc
    · exact Or.inl (Or.inr ⟨Cstar, hconc⟩)
    · exact Or.inr (Or.inl ((coe_invertIn_eq_iff Cstar C₁ C₂).mp hcoinc))

private lemma uZero_of_common_point_parallel {C₁ C₂ C₃ : OrientedCircle}
    {p : EuclideanSpace ℝ (Fin 2)} (hp₁ : p ∈ C₁) (hp₂ : p ∈ C₂)
    (hpar : inversiveInvariant C₁ C₂ = 0 ∨ inversiveInvariant C₁ C₂ = 1)
    (hU : tripleU C₁ C₂ C₃ = 0) :
    AreInvertibleToLines C₁ C₂ C₃ ∨ HasCoincidentPair C₁ C₂ C₃ := by
  let Cstar := ofCenterCurvature p 1 one_ne_zero
  have hcs : Cstar.a ≠ 0 := by simp [Cstar]
  have ha₁' : (invertIn Cstar C₁).a = 0 :=
    (invertIn_a_eq_zero_iff hcs C₁).mpr (by simpa [Cstar] using hp₁)
  have ha₂' : (invertIn Cstar C₂).a = 0 :=
    (invertIn_a_eq_zero_iff hcs C₂).mpr (by simpa [Cstar] using hp₂)
  have hpar' : inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) = 0 ∨
      inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) = 1 := by
    rwa [inversiveInvariant_invertIn]
  have hU' : tripleU (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) = 0 := by
    rwa [tripleU_invertIn]
  rcases uZero_of_parallel_lines ha₁' ha₂' hpar' hU' with hall | hcoinc
  · exact Or.inl (Or.inr ⟨Cstar, hall⟩)
  · exact Or.inr (Or.inl ((coe_invertIn_eq_iff Cstar C₁ C₂).mp hcoinc))

/-- **Appendix Statement 1** (`U = 0` classification): `tripleU C₁ C₂ C₃ = 0` if and only if
the three oriented circles are straight lines or invertible to straight lines, are concentric or
invertible to concentric circles, or contain a coincident pair. -/
theorem tripleU_eq_zero_iff (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ C₃ = 0 ↔
      AreInvertibleToLines C₁ C₂ C₃ ∨
        AreInvertibleToConcentric C₁ C₂ C₃ ∨
        HasCoincidentPair C₁ C₂ C₃ := by
  constructor
  · intro hU
    set Q₁ := inversiveInvariant C₁ C₂
    rcases lt_trichotomy Q₁ 0 with hQ_neg | hQ_zero | hQ_pos
    · exact Or.inr (uZero_of_disjoint_fst_snd (Or.inl hQ_neg) hU)
    · rcases (isTangent_iff_geometric C₁ C₂).mp (isTangent_iff.mpr hQ_zero) with
          ⟨ha₁, ha₂, -, -⟩ | ⟨p, hp₁, hp₂, -, -⟩
      · rcases uZero_of_parallel_lines ha₁ ha₂ (Or.inl hQ_zero) hU with hall | hcoinc
        · exact Or.inl (Or.inl hall)
        · exact Or.inr (Or.inr (Or.inl hcoinc))
      · rcases uZero_of_common_point_parallel hp₁ hp₂ (Or.inl hQ_zero) hU with hlines | hcoinc
        · exact Or.inl hlines
        · exact Or.inr (Or.inr hcoinc)
    · rcases lt_trichotomy Q₁ 1 with hQ_lt1 | hQ_one | hQ_gt1
      · obtain ⟨p, hp₁, hp₂⟩ := exists_mem_of_inversiveInvariant_mem_Ioo hQ_pos hQ_lt1
        let Cstar := ofCenterCurvature p 1 one_ne_zero
        have hcs : Cstar.a ≠ 0 := by simp [Cstar]
        have ha₁' : (invertIn Cstar C₁).a = 0 :=
          (invertIn_a_eq_zero_iff hcs C₁).mpr (by simpa [Cstar] using hp₁)
        have ha₂' : (invertIn Cstar C₂).a = 0 :=
          (invertIn_a_eq_zero_iff hcs C₂).mpr (by simpa [Cstar] using hp₂)
        have hlo' : 0 < inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) := by
          rwa [inversiveInvariant_invertIn]
        have hhi' : inversiveInvariant (invertIn Cstar C₁) (invertIn Cstar C₂) < 1 := by
          rwa [inversiveInvariant_invertIn]
        have hU' : tripleU (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) = 0 := by
          rwa [tripleU_invertIn]
        exact Or.inl (areInvertibleToLines_of_invertIn hcs
          (uZero_of_intersecting_lines ha₁' ha₂' hlo' hhi' hU'))
      · rcases (isCounterTangent_iff_geometric C₁ C₂).mp (isCounterTangent_iff.mpr hQ_one) with
            ⟨ha₁, ha₂, -, -⟩ | ⟨p, hp₁, hp₂, -, -⟩
        · rcases uZero_of_parallel_lines ha₁ ha₂ (Or.inr hQ_one) hU with hall | hcoinc
          · exact Or.inl (Or.inl hall)
          · exact Or.inr (Or.inr (Or.inl hcoinc))
        · rcases uZero_of_common_point_parallel hp₁ hp₂ (Or.inr hQ_one) hU with hlines | hcoinc
          · exact Or.inl hlines
          · exact Or.inr (Or.inr hcoinc)
      · exact Or.inr (uZero_of_disjoint_fst_snd (Or.inr hQ_gt1) hU)
  · rintro (hlines | hconc | hcoinc)
    · exact tripleU_eq_zero_of_areInvertibleToLines hlines
    · exact tripleU_eq_zero_of_areInvertibleToConcentric hconc
    · exact tripleU_eq_zero_of_hasCoincidentPair hcoinc

end UZeroClassification

/-! ### Section 4: Sharp Lower Bound `U ≥ -1/4` and Non-Realizability -/

section LowerBoundU

/-- Algebraic polynomial defining `U` on arbitrary real triples `(q₁, q₂, q₃)`. -/
def tripleUPoly (q₁ q₂ q₃ : ℝ) : ℝ :=
  q₁ * (q₁ - 2 * q₂) + q₂ * (q₂ - 2 * q₃) + q₃ * (q₃ - 2 * q₁) + 4 * q₁ * q₂ * q₃

/-- Definitional unfolding of `tripleUPoly`. -/
theorem tripleUPoly_def (q₁ q₂ q₃ : ℝ) :
    tripleUPoly q₁ q₂ q₃ =
      q₁ * (q₁ - 2 * q₂) + q₂ * (q₂ - 2 * q₃) + q₃ * (q₃ - 2 * q₁) + 4 * q₁ * q₂ * q₃ := by rfl

theorem tripleU_eq_tripleUPoly (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ C₃ =
      tripleUPoly (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
        (inversiveInvariant C₃ C₁) :=
  tripleU_def C₁ C₂ C₃

private lemma cos_sq_le_one_of_tripleU_neg {C₁ C₂ C₃ : OrientedCircle}
    (hU : tripleU C₁ C₂ C₃ < 0) :
    0 ≤ 1 - (1 - 2 * inversiveInvariant C₃ C₁) ^ 2 := by
  set c₃ := 1 - 2 * inversiveInvariant C₃ C₁
  set Δ₁ := delta1 C₁ C₂ C₃
  set Δ₂ := delta2 C₁ C₂ C₃
  set Δ₃ := delta3 C₁ C₂ C₃
  set Δ₄ := delta4 C₁ C₂ C₃
  have h4U : Δ₂ ^ 2 + Δ₃ ^ 2 - Δ₁ * Δ₄ < 0 := by
    linarith [four_mul_tripleU_eq_deltas C₁ C₂ C₃]
  set z₀ := (Δ₄ + Δ₁) / 2
  set z₃ := (Δ₄ - Δ₁) / 2
  have hz_lt : Δ₂ ^ 2 + Δ₃ ^ 2 + z₃ ^ 2 < z₀ ^ 2 := by
    dsimp [z₀, z₃]; linarith
  have hz₀_pos : 0 < z₀ ^ 2 :=
    lt_of_le_of_lt (by positivity) hz_lt
  set w_a := C₃.a - c₃ * C₁.a
  set w_b := C₃.b - c₃ * C₁.b
  set w_c := C₃.c - c₃ * C₁.c
  set w_d := C₃.d - c₃ * C₁.d
  set w₀ := (w_a + w_d) / 2
  set w₃ := (w_a - w_d) / 2
  have hw_norm : w_b ^ 2 + w_c ^ 2 + w₃ ^ 2 - w₀ ^ 2 = 1 - c₃ ^ 2 := by
    have hn₁ := C₁.norm_eq
    have hn₃ := C₃.norm_eq
    have hdot : 2 * (C₃.b * C₁.b + C₃.c * C₁.c) - C₃.a * C₁.d - C₁.a * C₃.d = 2 * c₃ := by
      dsimp [c₃]; rw [inversiveInvariant_def]; ring
    dsimp [w_a, w_b, w_c, w_d, w₀, w₃]
    linear_combination hn₃ + c₃ ^ 2 * hn₁ - c₃ * hdot
  have horth : z₀ * w₀ = Δ₂ * w_b + Δ₃ * w_c + z₃ * w₃ := by
    have hs₁ := delta_row_syzygy_fst C₁ C₂ C₃
    have hs₃ := delta_row_syzygy_thd C₁ C₂ C₃
    dsimp [z₀, z₃, w_a, w_b, w_c, w_d, w₀, w₃, Δ₁, Δ₂, Δ₃, Δ₄]
    linear_combination (hs₃ - c₃ * hs₁) / 2
  have hcs : (Δ₂ * w_b + Δ₃ * w_c + z₃ * w₃) ^ 2 ≤
      (Δ₂ ^ 2 + Δ₃ ^ 2 + z₃ ^ 2) * (w_b ^ 2 + w_c ^ 2 + w₃ ^ 2) := by
    nlinarith [sq_nonneg (Δ₂ * w_c - Δ₃ * w_b), sq_nonneg (Δ₂ * w₃ - z₃ * w_b),
      sq_nonneg (Δ₃ * w₃ - z₃ * w_c)]
  have hmul_le : z₀ ^ 2 * w₀ ^ 2 ≤ z₀ ^ 2 * (w_b ^ 2 + w_c ^ 2 + w₃ ^ 2) := by
    calc z₀ ^ 2 * w₀ ^ 2
        = (z₀ * w₀) ^ 2 := by ring
      _ = (Δ₂ * w_b + Δ₃ * w_c + z₃ * w₃) ^ 2 := by rw [horth]
      _ ≤ (Δ₂ ^ 2 + Δ₃ ^ 2 + z₃ ^ 2) * (w_b ^ 2 + w_c ^ 2 + w₃ ^ 2) := hcs
      _ ≤ z₀ ^ 2 * (w_b ^ 2 + w_c ^ 2 + w₃ ^ 2) :=
          mul_le_mul_of_nonneg_right hz_lt.le (by positivity)
  have hw_le : w₀ ^ 2 ≤ w_b ^ 2 + w_c ^ 2 + w₃ ^ 2 :=
    le_of_mul_le_mul_left hmul_le hz₀_pos
  linarith

private lemma four_mul_tripleU_add_one_eq_sos (C₁ C₂ C₃ : OrientedCircle) :
    let c₁ := 1 - 2 * inversiveInvariant C₁ C₂
    let c₂ := 1 - 2 * inversiveInvariant C₂ C₃
    let c₃ := 1 - 2 * inversiveInvariant C₃ C₁
    4 * tripleU C₁ C₂ C₃ + 1 = (c₁ - c₂ * c₃) ^ 2 + c₂ ^ 2 * (1 - c₃ ^ 2) + c₃ ^ 2 := by
  dsimp only
  rw [four_mul_tripleU_eq_cos]
  ring

/-- Sharp lower bound on `U`: for any three oriented circles, `-1 / 4 ≤ tripleU C₁ C₂ C₃`. -/
theorem neg_one_fourth_le_tripleU (C₁ C₂ C₃ : OrientedCircle) :
    -1 / 4 ≤ tripleU C₁ C₂ C₃ := by
  by_cases hU : tripleU C₁ C₂ C₃ < 0
  · have hc₃ := cos_sq_le_one_of_tripleU_neg hU
    have hsos := four_mul_tripleU_add_one_eq_sos C₁ C₂ C₃
    dsimp only at hsos
    have hnonneg : 0 ≤ (1 - 2 * inversiveInvariant C₁ C₂ -
          (1 - 2 * inversiveInvariant C₂ C₃) * (1 - 2 * inversiveInvariant C₃ C₁)) ^ 2 +
        (1 - 2 * inversiveInvariant C₂ C₃) ^ 2 *
          (1 - (1 - 2 * inversiveInvariant C₃ C₁) ^ 2) +
        (1 - 2 * inversiveInvariant C₃ C₁) ^ 2 := by
      positivity
    linarith
  · linarith

/-- Equality `tripleU C₁ C₂ C₃ = -1 / 4` holds if and only if all three circles are pairwise
orthogonal (`Q₁ = Q₂ = Q₃ = 1 / 2`). -/
theorem tripleU_eq_neg_one_fourth_iff (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ C₃ = -1 / 4 ↔
      inversiveInvariant C₁ C₂ = 1 / 2 ∧
        inversiveInvariant C₂ C₃ = 1 / 2 ∧
        inversiveInvariant C₃ C₁ = 1 / 2 := by
  constructor
  · intro hU
    have hneg : tripleU C₁ C₂ C₃ < 0 := by linarith
    have hc₃_le := cos_sq_le_one_of_tripleU_neg hneg
    have hsos := four_mul_tripleU_add_one_eq_sos C₁ C₂ C₃
    dsimp only at hsos
    rw [hU] at hsos
    set c₁ := 1 - 2 * inversiveInvariant C₁ C₂
    set c₂ := 1 - 2 * inversiveInvariant C₂ C₃
    set c₃ := 1 - 2 * inversiveInvariant C₃ C₁
    have ht1 : 0 ≤ (c₁ - c₂ * c₃) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ c₂ ^ 2 * (1 - c₃ ^ 2) := mul_nonneg (sq_nonneg _) hc₃_le
    have ht3 : 0 ≤ c₃ ^ 2 := sq_nonneg _
    have hc₃_zero : c₃ = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [hc₃_zero] at hsos
    have h12 : c₁ ^ 2 + c₂ ^ 2 = 0 := by linear_combination -hsos
    have hc₁_zero : c₁ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    have hc₂_zero : c₂ = 0 := by nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [c₁] at hc₁_zero; linarith
    · dsimp [c₂] at hc₂_zero; linarith
    · dsimp [c₃] at hc₃_zero; linarith
  · rintro ⟨hq₁, hq₂, hq₃⟩
    rw [tripleU_def, hq₁, hq₂, hq₃]
    norm_num

/-- Algebraic values `U < -1 / 4` do exist as abstract real triples `(q₁, q₂, q₃)`. -/
theorem exists_tripleUPoly_lt_neg_one_fourth :
    ∃ q₁ q₂ q₃ : ℝ, tripleUPoly q₁ q₂ q₃ < -1 / 4 := by
  refine ⟨-1 / 2, -1 / 2, -1 / 2, ?_⟩
  rw [tripleUPoly_def]
  norm_num

/-- No triple of `OrientedCircle`s (with any curvatures) can realize `(q₁, q₂, q₃)` when
`tripleUPoly q₁ q₂ q₃ < -1 / 4`. -/
theorem not_exists_orientedCircle_of_tripleUPoly_lt_neg_one_fourth {q₁ q₂ q₃ : ℝ}
    (h : tripleUPoly q₁ q₂ q₃ < -1 / 4) :
    ¬ ∃ C₁ C₂ C₃ : OrientedCircle,
      inversiveInvariant C₁ C₂ = q₁ ∧
        inversiveInvariant C₂ C₃ = q₂ ∧
        inversiveInvariant C₃ C₁ = q₃ := by
  rintro ⟨C₁, C₂, C₃, rfl, rfl, rfl⟩
  linarith [neg_one_fourth_le_tripleU C₁ C₂ C₃, tripleU_eq_tripleUPoly C₁ C₂ C₃]

end LowerBoundU

/-! ### Section 5: Common Perpendiculars, `P_⊥` Formulas, and `Δ₄ = 0` Corollary -/

section CommonPerpendicular

/-- Three oriented circles admit a common perpendicular straight line (`L.a = 0` orthogonal to all
three, i.e., `Q(Cᵢ, L) = 1 / 2`). -/
def HasCommonPerpLine (C₁ C₂ C₃ : OrientedCircle) : Prop :=
  ∃ L : OrientedCircle, L.a = 0 ∧
    inversiveInvariant C₁ L = 1 / 2 ∧
    inversiveInvariant C₂ L = 1 / 2 ∧
    inversiveInvariant C₃ L = 1 / 2

/-- Definitional unfolding of `HasCommonPerpLine`. -/
theorem hasCommonPerpLine_def (C₁ C₂ C₃ : OrientedCircle) :
    HasCommonPerpLine C₁ C₂ C₃ =
      (∃ L : OrientedCircle, L.a = 0 ∧
        inversiveInvariant C₁ L = 1 / 2 ∧
        inversiveInvariant C₂ L = 1 / 2 ∧
        inversiveInvariant C₃ L = 1 / 2) := by rfl

@[simp, grind =]
theorem hasCommonPerpLine_iff {C₁ C₂ C₃ : OrientedCircle} :
    HasCommonPerpLine C₁ C₂ C₃ ↔
      ∃ L : OrientedCircle, L.a = 0 ∧
        inversiveInvariant C₁ L = 1 / 2 ∧
        inversiveInvariant C₂ L = 1 / 2 ∧
        inversiveInvariant C₃ L = 1 / 2 := by rfl

/-- Linear equation characterizing orthogonality `Q(C, L) = 1 / 2` between an arbitrary oriented
circle `C` and an oriented line `L` (`L.a = 0`). -/
theorem inversiveInvariant_line_eq_half_iff_linear (C : OrientedCircle) {L : OrientedCircle}
    (hL : L.a = 0) :
    inversiveInvariant C L = 1 / 2 ↔ C.a * L.d - 2 * (C.b * L.b + C.c * L.c) = 0 := by
  rw [inversiveInvariant_def, hL, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- Geometric characterization: an oriented line `L` (`L.a = 0`) is orthogonal to a genuine circle
`C` (`C.a ≠ 0`) if and only if `L` passes through `C.center`. -/
theorem inversiveInvariant_line_eq_half_iff_center_mem {C L : OrientedCircle}
    (hC : C.a ≠ 0) (hL : L.a = 0) :
    inversiveInvariant C L = 1 / 2 ↔ C.center ∈ L := by
  rw [inversiveInvariant_line_eq_half_iff_linear C hL, mem_iff_eval_eq_zero, eval_def, hL,
    zero_mul, zero_add, center_apply_zero, center_apply_one]
  constructor
  · intro h
    have h' : 2 * (L.b * -(C.b / C.a) + L.c * -(C.c / C.a)) + L.d =
        (C.a * L.d - 2 * (C.b * L.b + C.c * L.c)) / C.a := by
      field_simp [hC]; ring
    rw [h', h, zero_div]
  · intro h
    have h' : C.a * L.d - 2 * (C.b * L.b + C.c * L.c) =
        C.a * (2 * (L.b * -(C.b / C.a) + L.c * -(C.c / C.a)) + L.d) := by
      field_simp [hC]; ring
    rw [h', h, mul_zero]

/-- Geometric characterization: two oriented lines `C` and `L` (`C.a = 0`, `L.a = 0`) satisfy
`Q(C, L) = 1 / 2` if and only if their unit normal vectors `(b, c)` are orthogonal. -/
theorem inversiveInvariant_lines_eq_half_iff {C L : OrientedCircle}
    (hC : C.a = 0) (hL : L.a = 0) :
    inversiveInvariant C L = 1 / 2 ↔ C.b * L.b + C.c * L.c = 0 := by
  rw [inversiveInvariant_line_eq_half_iff_linear C hL, hC, zero_mul, zero_sub]
  constructor <;> intro h <;> linarith

/-- Intercenter distance squared formula for two genuine circles (`a₁, a₂ ≠ 0`):
`dist C₁.center C₂.center ^ 2 = (a₁² + a₂² - 2 a₁ a₂ (1 - 2 Q₁₂)) / (a₁² a₂²)`. -/
theorem intercenter_dist_sq_eq {C₁ C₂ : OrientedCircle} (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) :
    dist C₁.center C₂.center ^ 2 =
      (C₁.a ^ 2 + C₂.a ^ 2 - 2 * C₁.a * C₂.a * (1 - 2 * inversiveInvariant C₁ C₂)) /
        (C₁.a ^ 2 * C₂.a ^ 2) := by
  have hQ := inversiveInvariant_of_curvature_ne_zero ha₁ ha₂
  rw [hQ]
  field_simp [ha₁, ha₂]
  ring

/-- **Statement 2, Case 1 (Heron's formula)**: when all three curvatures are nonzero, `P_⊥` equals
`a₁² a₂² a₃²` times the squared area of the triangle formed by the intercenter distances
`L₁ = dist O₁ O₂`, `L₂ = dist O₂ O₃`, `L₃ = dist O₃ O₁`. -/
theorem triplePPerp_eq_heron {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a ≠ 0) :
    let L₁ := dist C₁.center C₂.center
    let L₂ := dist C₂.center C₃.center
    let L₃ := dist C₃.center C₁.center
    triplePPerp C₁ C₂ C₃ =
      C₁.a ^ 2 * C₂.a ^ 2 * C₃.a ^ 2 *
        ((L₁ + L₂ + L₃) * (L₂ + L₃ - L₁) * (L₃ + L₁ - L₂) * (L₁ + L₂ - L₃) / 16) := by
  dsimp only
  rw [triplePPerp_def,
    inversiveInvariant_of_curvature_ne_zero ha₁ ha₂,
    inversiveInvariant_of_curvature_ne_zero ha₂ ha₃,
    inversiveInvariant_of_curvature_ne_zero ha₃ ha₁]
  field_simp [ha₁, ha₂, ha₃]
  ring

/-- **Statement 2, Case 2 (two circles and one line)**: when `C₁.a ≠ 0`, `C₂.a ≠ 0`, and
`C₃.a = 0`, `P_⊥ = a₁² a₂² (L₁² - (D₁ - D₂)²) / 4`, where `L₁ = dist O₁ O₂` and `D₁, D₂` are the
signed distances from `O₁, O₂` to the line `C₃`. -/
theorem triplePPerp_eq_two_circles_one_line {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a = 0) :
    triplePPerp C₁ C₂ C₃ =
      C₁.a ^ 2 * C₂.a ^ 2 *
        (dist C₁.center C₂.center ^ 2 -
          (C₃.signedDist C₁.center - C₃.signedDist C₂.center) ^ 2) / 4 := by
  have hQ₁ := inversiveInvariant_of_curvature_ne_zero ha₁ ha₂
  have hQ₂ : inversiveInvariant C₂ C₃ = (1 + C₂.a * C₃.signedDist C₂.center) / 2 := by
    rw [inversiveInvariant_comm, inversiveInvariant_of_curvature_eq_zero_left ha₃ ha₂]
  have hQ₃ := inversiveInvariant_of_curvature_eq_zero_left ha₃ ha₁
  rw [triplePPerp_def, ha₃, hQ₁, hQ₂, hQ₃]
  field_simp [ha₁, ha₂]
  ring

/-- **Statement 2, Case 3 (one circle and two lines)**: when `C₂.a = 0` and `C₃.a = 0`,
`P_⊥ = a₁² Q₂₃ (1 - Q₂₃)`. -/
theorem triplePPerp_eq_one_circle_two_lines {C₁ C₂ C₃ : OrientedCircle}
    (ha₂ : C₂.a = 0) (ha₃ : C₃.a = 0) :
    triplePPerp C₁ C₂ C₃ =
      C₁.a ^ 2 * inversiveInvariant C₂ C₃ * (1 - inversiveInvariant C₂ C₃) := by
  rw [triplePPerp_def, ha₂, ha₃]
  ring

private lemma hasCommonPerpLine_cycle {C₁ C₂ C₃ : OrientedCircle}
    (h : HasCommonPerpLine C₁ C₂ C₃) : HasCommonPerpLine C₂ C₃ C₁ := by
  rcases h with ⟨L, hLa, h1, h2, h3⟩
  exact ⟨L, hLa, h2, h3, h1⟩

private lemma exists_commonPerpLine_of_delta4_eq_zero_fst {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (hd4 : delta4 C₁ C₂ C₃ = 0) :
    HasCommonPerpLine C₁ C₂ C₃ := by
  set β₂ := C₁.a * C₂.b - C₂.a * C₁.b
  set γ₂ := C₁.a * C₂.c - C₂.a * C₁.c
  set β₃ := C₁.a * C₃.b - C₃.a * C₁.b
  set γ₃ := C₁.a * C₃.c - C₃.a * C₁.c
  have hdet2 : β₂ * γ₃ - β₃ * γ₂ = 0 := by
    have h : β₂ * γ₃ - β₃ * γ₂ = C₁.a * delta4 C₁ C₂ C₃ := by
      dsimp [β₂, γ₂, β₃, γ₃]; rw [delta4_eq]; ring
    rw [h, hd4, mul_zero]
  have hu_ex : ∃ u₁ u₂ : ℝ, 0 < u₁ ^ 2 + u₂ ^ 2 ∧
      β₂ * u₁ + γ₂ * u₂ = 0 ∧ β₃ * u₁ + γ₃ * u₂ = 0 := by
    by_cases h2 : β₂ ^ 2 + γ₂ ^ 2 = 0
    · have hβ₂ : β₂ = 0 := by nlinarith [sq_nonneg β₂, sq_nonneg γ₂]
      have hγ₂ : γ₂ = 0 := by nlinarith [sq_nonneg β₂, sq_nonneg γ₂]
      by_cases h3 : β₃ ^ 2 + γ₃ ^ 2 = 0
      · have hβ₃ : β₃ = 0 := by nlinarith [sq_nonneg β₃, sq_nonneg γ₃]
        have hγ₃ : γ₃ = 0 := by nlinarith [sq_nonneg β₃, sq_nonneg γ₃]
        exact ⟨1, 0, by norm_num, by simp [hβ₂, hγ₂], by simp [hβ₃, hγ₃]⟩
      · refine ⟨-γ₃, β₃, ?_, by simp [hβ₂, hγ₂], by ring⟩
        have hnonneg : 0 ≤ (-γ₃) ^ 2 + β₃ ^ 2 := by positivity
        exact lt_of_le_of_ne hnonneg (by intro h0; apply h3; linarith)
    · refine ⟨-γ₂, β₂, ?_, by ring, by linear_combination hdet2⟩
      have hnonneg : 0 ≤ (-γ₂) ^ 2 + β₂ ^ 2 := by positivity
      exact lt_of_le_of_ne hnonneg (by intro h0; apply h2; linarith)
  obtain ⟨u₁, u₂, hu_pos, hu₂, hu₃⟩ := hu_ex
  set r := Real.sqrt (u₁ ^ 2 + u₂ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt hu_pos.le
  set u₀ := -(C₁.b * u₁ + C₁.c * u₂) / C₁.a
  have hnormL : (u₁ / r) ^ 2 + (u₂ / r) ^ 2 - 0 * (-2 * u₀ / r) = 1 := by
    field_simp [hr_ne]; linarith
  let L := mkCoeffs 0 (u₁ / r) (u₂ / r) (-2 * u₀ / r) hnormL
  refine ⟨L, mkCoeffs_a .., ?_, ?_, ?_⟩
  · rw [inversiveInvariant_line_eq_half_iff_linear C₁ (mkCoeffs_a ..)]
    simp only [mkCoeffs_b, mkCoeffs_c, mkCoeffs_d, u₀]
    field_simp [ha₁, hr_ne]
    ring
  · rw [inversiveInvariant_line_eq_half_iff_linear C₂ (mkCoeffs_a ..)]
    simp only [mkCoeffs_b, mkCoeffs_c, mkCoeffs_d, u₀]
    field_simp [ha₁, hr_ne]
    linear_combination -2 * hu₂
  · rw [inversiveInvariant_line_eq_half_iff_linear C₃ (mkCoeffs_a ..)]
    simp only [mkCoeffs_b, mkCoeffs_c, mkCoeffs_d, u₀]
    field_simp [ha₁, hr_ne]
    linear_combination -2 * hu₃

/-- **Appendix Corollary (`Δ₄ = 0` classification)**: `delta4 C₁ C₂ C₃ = 0` if and only if either
all three circles are straight lines (`a₁ = a₂ = a₃ = 0`) or the three circles have a common
perpendicular straight line. -/
theorem delta4_eq_zero_iff (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ C₂ C₃ = 0 ↔
      (C₁.a = 0 ∧ C₂.a = 0 ∧ C₃.a = 0) ∨ HasCommonPerpLine C₁ C₂ C₃ := by
  constructor
  · intro hd4
    by_cases ha₁ : C₁.a = 0
    · by_cases ha₂ : C₂.a = 0
      · by_cases ha₃ : C₃.a = 0
        · exact Or.inl ⟨ha₁, ha₂, ha₃⟩
        · right
          have hd4' : delta4 C₃ C₁ C₂ = 0 := by
            rw [delta4_cycle C₂ C₃ C₁, delta4_cycle C₁ C₂ C₃]; exact hd4
          exact hasCommonPerpLine_cycle
            (exists_commonPerpLine_of_delta4_eq_zero_fst ha₃ hd4')
      · right
        have hd4' : delta4 C₂ C₃ C₁ = 0 := by rwa [delta4_cycle]
        exact hasCommonPerpLine_cycle (hasCommonPerpLine_cycle
          (exists_commonPerpLine_of_delta4_eq_zero_fst ha₂ hd4'))
    · exact Or.inr (exists_commonPerpLine_of_delta4_eq_zero_fst ha₁ hd4)
  · rintro (⟨ha₁, ha₂, ha₃⟩ | ⟨L, hLa, h1, h2, h3⟩)
    · rw [delta4_eq, ha₁, ha₂, ha₃]; ring
    · rw [inversiveInvariant_line_eq_half_iff_linear C₁ hLa] at h1
      rw [inversiveInvariant_line_eq_half_iff_linear C₂ hLa] at h2
      rw [inversiveInvariant_line_eq_half_iff_linear C₃ hLa] at h3
      have hnL : L.b ^ 2 + L.c ^ 2 = 1 := by
        have h := L.norm_eq; rw [hLa, zero_mul, sub_zero] at h; exact h
      have hLb : delta4 C₁ C₂ C₃ * L.b = 0 := by
        rw [delta4_eq]
        linear_combination
          ((C₂.a * C₃.c - C₃.a * C₂.c) * h1 -
            (C₁.a * C₃.c - C₃.a * C₁.c) * h2 +
            (C₁.a * C₂.c - C₂.a * C₁.c) * h3) / 2
      have hLc : delta4 C₁ C₂ C₃ * L.c = 0 := by
        rw [delta4_eq]
        linear_combination
          -((C₂.a * C₃.b - C₃.a * C₂.b) * h1 -
            (C₁.a * C₃.b - C₃.a * C₁.b) * h2 +
            (C₁.a * C₂.b - C₂.a * C₁.b) * h3) / 2
      have hsq : delta4 C₁ C₂ C₃ ^ 2 = 0 := by
        linear_combination -delta4 C₁ C₂ C₃ ^ 2 * hnL +
          delta4 C₁ C₂ C₃ * L.b * hLb + delta4 C₁ C₂ C₃ * L.c * hLc
      exact sq_eq_zero_iff.mp hsq

/-- Equivalent `AreAllLines` form of `delta4_eq_zero_iff`. -/
theorem delta4_eq_zero_iff_lines_or_commonPerp (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ C₂ C₃ = 0 ↔ AreAllLines C₁ C₂ C₃ ∨ HasCommonPerpLine C₁ C₂ C₃ :=
  delta4_eq_zero_iff C₁ C₂ C₃

/-- **Appendix Statement 2 (`P_⊥ = 0` classification)**: when the three curvatures are not
simultaneously zero, `triplePPerp C₁ C₂ C₃ = 0` if and only if the three circles admit a common
perpendicular straight line. -/
theorem triplePPerp_eq_zero_iff_commonPerp {C₁ C₂ C₃ : OrientedCircle}
    (ha : C₁.a ≠ 0 ∨ C₂.a ≠ 0 ∨ C₃.a ≠ 0) :
    triplePPerp C₁ C₂ C₃ = 0 ↔ HasCommonPerpLine C₁ C₂ C₃ := by
  have h4 := four_mul_triplePPerp_eq_delta4_sq C₁ C₂ C₃
  have hiff : triplePPerp C₁ C₂ C₃ = 0 ↔ delta4 C₁ C₂ C₃ = 0 := by
    constructor
    · intro h0; exact sq_eq_zero_iff.mp (by linarith)
    · intro h0; rw [h0] at h4; linarith
  rw [hiff, delta4_eq_zero_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | hperp)
    · rcases ha with ha₁ | ha₂ | ha₃
      · exact False.elim (ha₁ h1)
      · exact False.elim (ha₂ h2)
      · exact False.elim (ha₃ h3)
    · exact hperp
  · exact Or.inr

/-- When all three circles have nonzero curvature, admitting a common perpendicular line is
equivalent to the collinearity of their three Euclidean centers (`O₁, O₂, O₃` lie on a common
oriented line `L`). -/
theorem hasCommonPerpLine_iff_collinear_centers {C₁ C₂ C₃ : OrientedCircle}
    (ha₁ : C₁.a ≠ 0) (ha₂ : C₂.a ≠ 0) (ha₃ : C₃.a ≠ 0) :
    HasCommonPerpLine C₁ C₂ C₃ ↔
      ∃ L : OrientedCircle, L.a = 0 ∧ C₁.center ∈ L ∧ C₂.center ∈ L ∧ C₃.center ∈ L := by
  rw [hasCommonPerpLine_iff]
  constructor
  · rintro ⟨L, hLa, h1, h2, h3⟩
    exact ⟨L, hLa,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₁ hLa).mp h1,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₂ hLa).mp h2,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₃ hLa).mp h3⟩
  · rintro ⟨L, hLa, h1, h2, h3⟩
    exact ⟨L, hLa,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₁ hLa).mpr h1,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₂ hLa).mpr h2,
      (inversiveInvariant_line_eq_half_iff_center_mem ha₃ hLa).mpr h3⟩

end CommonPerpendicular

end Papers.arxiv_2601_05795
