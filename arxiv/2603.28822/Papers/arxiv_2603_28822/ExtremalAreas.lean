module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Murad, "A Symmetric
   Polynomial Approach to Poncelet Triangles Inscribed in a circle and circumscribed about
   Central Conics", arXiv:2603.28822 (v1), https://arxiv.org/abs/2603.28822v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28822.CircumscribedProperties
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 7: Pedal-Circle Intersections and Explicit Area Formulas

Formalizes reflection symmetries, triangle area helpers, Lemma `lemm:7.1` (repaired), and the
explicit area formulas `eq:7.3` (`poncelet_focus_area_formula`) and `eq:6.6`
(`poncelet_center_area_formula`) of `arXiv:2603.28822v1` under standard Lean axioms.
The extremal area theorems (`thm:7.1`, `thm:7.2`, `cor:7.1`) live in
`Papers/arxiv_2603_28822/ExtremalAreaTheorems.lean`, and tangency ratio theorems (`thm:7.3`,
`thm:7.4`) live in `Papers/arxiv_2603_28822/ExtremalTangency.lean`.

## Source correspondence & errata

* `main.tex` (`arXiv:2603.28822v1`): Section 7 (`lemm:7.1`,
  `eq:7.3`, `eq:6.6`).
* Erratum repaired in this module:
  * `lemm:7.1`(b): the denominator `8c` lies outside the square root (not inside); moreover, at
    `e = √5` (`4 c^2 = 5 R^2`), the intersections of `S` with the auxiliary circle are the feet
    of the focus on the hyperbola asymptotes, so `S ∩ D.pedalCurve O = ∅`. A counterexample
    witness `lemma_7_1_b_unrepaired_not_mem_sphere` is proved below.
-/

public section

namespace Papers.arxiv_2603_28822

open Matrix EuclideanGeometry InnerProductSpace Complex
open scoped RealInnerProductSpace

section AreaAndSymmetryHelpers

/-- Auxiliary circle of a central conic `D`: centered at `D.center` with radius `D.semiMajor`. -/
noncomputable def auxCircle (D : CentralConic) : EuclideanGeometry.Sphere Plane where
  center := D.center
  radius := D.semiMajor

@[simp]
theorem auxCircle_center (D : CentralConic) : (auxCircle D).center = D.center := by rfl

@[simp]
theorem auxCircle_radius (D : CentralConic) : (auxCircle D).radius = D.semiMajor := by rfl

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectX (p : Plane) : Plane :=
  pt (p 0) (-p 1)

/-- Reflection across the `y`-axis `(x, y) ↦ (-x, y)`. -/
noncomputable def reflectY (p : Plane) : Plane :=
  pt (-p 0) (p 1)

@[simp]
theorem reflectX_apply_zero (p : Plane) : reflectX p 0 = p 0 := by simp [reflectX]

@[simp]
theorem reflectX_apply_one (p : Plane) : reflectX p 1 = -p 1 := by simp [reflectX]

@[simp]
theorem reflectY_apply_zero (p : Plane) : reflectY p 0 = -p 0 := by simp [reflectY]

@[simp]
theorem reflectY_apply_one (p : Plane) : reflectY p 1 = p 1 := by simp [reflectY]

theorem reflectX_invol (p : Plane) : reflectX (reflectX p) = p :=
  plane_ext (by simp) (by simp)

theorem reflectY_invol (p : Plane) : reflectY (reflectY p) = p :=
  plane_ext (by simp) (by simp)

/-- Reflection across the line through `M₀` in direction `v ≠ 0`. -/
noncomputable def reflectAcrossAxis (M₀ v p : Plane) : Plane :=
  M₀ + ((2 * ⟪p - M₀, v⟫ / ‖v‖ ^ 2) • v - (p - M₀))

theorem reflectAcrossAxis_def (M₀ v p : Plane) :
    reflectAcrossAxis M₀ v p = M₀ + ((2 * ⟪p - M₀, v⟫ / ‖v‖ ^ 2) • v - (p - M₀)) := by rfl

/-- Symmetry of a triangle with respect to the `x`-axis. -/
def IsSymmetricWrtXAxis (T : Affine.Triangle ℝ Plane) : Prop :=
  reflectX '' Set.range T.points = Set.range T.points

/-- Symmetry of a triangle with respect to the `y`-axis. -/
def IsSymmetricWrtYAxis (T : Affine.Triangle ℝ Plane) : Prop :=
  reflectY '' Set.range T.points = Set.range T.points

/-- Symmetry of a triangle with respect to the focal axis of a non-circular central conic `D`. -/
def IsSymmetricWrtFocalAxis (D : CentralConic) (T : Affine.Triangle ℝ Plane) : Prop :=
  ∃ F : Plane, D.IsFocus F ∧ F ≠ D.center ∧
    reflectAcrossAxis D.center (F - D.center) '' Set.range T.points = Set.range T.points

/-- Symmetry of a triangle with respect to the minor axis (perpendicular to the focal axis through
`D.center`) of a non-circular central conic `D`. -/
def IsSymmetricWrtMinorAxis (D : CentralConic) (T : Affine.Triangle ℝ Plane) : Prop :=
  ∃ F : Plane, D.IsFocus F ∧ F ≠ D.center ∧
    reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0)) '' Set.range T.points =
      Set.range T.points

@[simp]
theorem isSymmetricWrtXAxis_iff (T : Affine.Triangle ℝ Plane) :
    IsSymmetricWrtXAxis T ↔ reflectX '' Set.range T.points = Set.range T.points := Iff.rfl

@[simp]
theorem isSymmetricWrtYAxis_iff (T : Affine.Triangle ℝ Plane) :
    IsSymmetricWrtYAxis T ↔ reflectY '' Set.range T.points = Set.range T.points := Iff.rfl

@[simp]
theorem isSymmetricWrtFocalAxis_iff (D : CentralConic) (T : Affine.Triangle ℝ Plane) :
    IsSymmetricWrtFocalAxis D T ↔
      ∃ F : Plane, D.IsFocus F ∧ F ≠ D.center ∧
        reflectAcrossAxis D.center (F - D.center) '' Set.range T.points = Set.range T.points :=
  Iff.rfl

@[simp]
theorem isSymmetricWrtMinorAxis_iff (D : CentralConic) (T : Affine.Triangle ℝ Plane) :
    IsSymmetricWrtMinorAxis D T ↔
      ∃ F : Plane, D.IsFocus F ∧ F ≠ D.center ∧
        reflectAcrossAxis D.center (pt (-(F 1 - D.center 1)) (F 0 - D.center 0)) ''
          Set.range T.points = Set.range T.points :=
  Iff.rfl

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  by_cases h0 : x = 0
  · subst h0; rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (lt_of_le_of_ne hx (Ne.symm h0)), Real.rpow_one, Real.sqrt_eq_rpow]

/-- Positivity of the 2D Euclidean area of any nondegenerate triangle. -/
theorem triangle_volume_pos (T : Affine.Triangle ℝ Plane) : 0 < T.volume := by
  rw [T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
    ← interiorAngle_zero]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (dist_pos.mpr (vertices_ne T (by decide))))
    (dist_pos.mpr (vertices_ne T (by decide)))) (sin_interiorAngle_pos T 0)

/-- Exact 2D Euclidean area formula `T.volume = |(B - A) × (C - A)| / 2`. -/
theorem triangle_volume_eq_half_abs_det (T : Affine.Triangle ℝ Plane) :
    T.volume =
      |(T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)| / 2 := by
  let A := T.points 0; let B := T.points 1; let C := T.points 2
  have hv := T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [dist_comm (T.points 0) (T.points 2)] at hv
  have hcos := cos_interiorAngle_eq_inner T 0
  simp only [interiorAngle_zero] at hcos
  have hAB : 0 < dist B A := dist_pos.mpr (vertices_ne T (by decide))
  have hAC : 0 < dist C A := dist_pos.mpr (vertices_ne T (by decide))
  have hsin_sq : Real.sin (∠ B A C) ^ 2 = 1 - Real.cos (∠ B A C) ^ 2 := Real.sin_sq _
  have h4v : 4 * T.volume ^ 2 =
      ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 := by
    have hv_sq : 4 * T.volume ^ 2 =
        dist B A ^ 2 * dist C A ^ 2 * Real.sin (∠ B A C) ^ 2 := by
      rw [hv]; ring
    rw [hv_sq, hsin_sq, mul_sub, mul_one, hcos, div_pow, mul_pow]
    have hden : dist B A ^ 2 * dist C A ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hden]
    have hdB : dist B A ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := dist_sq_plane_eq B A
    have hdC : dist C A ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := dist_sq_plane_eq C A
    have hin : ⟪T.points 1 - T.points 0, T.points 2 - T.points 0⟫ =
        (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) := by
      rw [inner_plane_eq]; rfl
    rw [hdB, hdC, hin]; ring
  have hnn : 0 ≤ T.volume := (triangle_volume_pos T).le
  have hdet_sq : (2 * T.volume) ^ 2 =
      |(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| ^ 2 := by
    rw [sq_abs]; linarith
  have h2v : 2 * T.volume = |(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| := by
    nlinarith [abs_nonneg ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0))]
  linarith

private lemma poncelet_sphere_params' {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) :
    T.circumcenter = S.center ∧ T.circumradius = S.radius ∧ 0 < S.radius := by
  have h := (isInPonceletFamily_iff S D T).mp hT
  have hR : T.circumradius = S.radius := by
    simpa [Affine.Simplex.circumsphere_radius] using congr_arg EuclideanGeometry.Sphere.radius h.1
  exact ⟨by simpa [Affine.Simplex.circumsphere_center] using
    congr_arg EuclideanGeometry.Sphere.center h.1, hR, hR ▸ circumradius_pos T⟩

private lemma reindex_isInPonceletFamily' {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T) (σ : Equiv.Perm (Fin 3)) :
    IsInPonceletFamily S D (T.reindex σ) := by
  rw [isInPonceletFamily_iff] at hT ⊢
  refine ⟨by rw [Affine.Simplex.circumsphere_reindex]; exact hT.1, (isCircumscribed_iff _ D).mpr ?_⟩
  have hsub := (isCircumscribed_iff T D).mp hT.2
  have h0 := hsub 0; rw [sideline_zero] at h0
  have h1 := hsub 1; rw [sideline_one] at h1
  have h2 := hsub 2; rw [sideline_two] at h2
  have hline (a b : Fin 3) (hab : a ≠ b) : D.IsTangent line[ℝ, T.points a, T.points b] := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h0 | exact h1 | exact h2 |
      (rw [AffineSubspace.affineSpan_pair_comm]; first | exact h0 | exact h1 | exact h2)
  intro i; fin_cases i <;> dsimp <;> [rw [sideline_zero]; rw [sideline_one]; rw [sideline_two]] <;>
    exact hline _ _ (σ.symm.injective.ne (by decide))

private lemma volume_reindex (T : Affine.Triangle ℝ Plane) (σ : Equiv.Perm (Fin 3)) :
    (T.reindex σ).volume = T.volume := by
  rw [triangle_volume_eq_half_abs_det, triangle_volume_eq_half_abs_det]
  dsimp [Affine.Simplex.reindex]
  have hdet (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      |(T.points j 0 - T.points i 0) * (T.points k 1 - T.points i 1) -
        (T.points j 1 - T.points i 1) * (T.points k 0 - T.points i 0)| =
      |(T.points 1 0 - T.points 0 0) * (T.points 2 1 - T.points 0 1) -
        (T.points 1 1 - T.points 0 1) * (T.points 2 0 - T.points 0 0)| := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    all_goals (rw [abs_eq_abs]; first | (left; ring1) | (right; ring1))
  exact congr_arg (· / 2) (hdet (σ.symm 0) (σ.symm 1) (σ.symm 2)
    (σ.symm.injective.ne (by decide)) (σ.symm.injective.ne (by decide))
    (σ.symm.injective.ne (by decide)))

/-- Universal exact area formula for any triangle `T ∈ P(S, D)` in terms of any vertex
`p = T.points i` and any focus `F` of `D`. -/
theorem poncelet_volume_universal {S : EuclideanGeometry.Sphere Plane} {D : CentralConic}
    {T : Affine.Triangle ℝ Plane} (hT : IsInPonceletFamily S D T)
    {F : Plane} (hF : D.IsFocus F) (i : Fin 3) :
    let p := T.points i
    let O := S.center
    let F' := Equiv.pointReflection D.center F
    T.volume =
      4 * D.semiMajor *
        |quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) -
          (dotProduct (WithLp.ofLp (p - O)) (WithLp.ofLp (D.center - p))) ^ 2| *
        Real.sqrt (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) /
        (dist p F ^ 2 * dist p F' ^ 2) := by
  intro p O F'
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let T' := T.reindex σ
  have hT' : IsInPonceletFamily S D T' := reindex_isInPonceletFamily' hT σ
  have hp0 : T'.points 0 = p := by simp [T', σ, p]
  have hvol : T'.volume = T.volume := volume_reindex T σ
  rw [← hvol]
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params' hT'
  let R := S.radius
  have hTeq := (isInPonceletFamily_iff S D T').mp hT'
  have dp (k : Fin 3) : dist (T'.points k) O = R := by
    have hm := T'.mem_circumsphere k; rwa [hTeq.1, EuclideanGeometry.mem_sphere] at hm
  have hpR : dist p O = R := hp0 ▸ dp 0
  let u := toC (p - O)
  let w₁ := toC (T'.points 1 - O)
  let w₂ := toC (T'.points 2 - O)
  let m := toC (D.center - O)
  let f₀ := toC (F - D.center)
  have hu : u * star u = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, hpR]
  have hw1 : w₁ * star w₁ = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dp 1]
  have hw2 : w₂ * star w₂ = (R : ℂ) ^ 2 := by rw [toC_mul_star, ← dist_eq_norm, dp 2]
  have hu0 : u ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hu; have hre := congr_arg Complex.re hu; simp [sq] at hre
    nlinarith [sq_pos_of_pos hR]
  have hw10 : w₁ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hw1; have hre := congr_arg Complex.re hw1; simp [sq] at hre
    nlinarith [sq_pos_of_pos hR]
  have hw20 : w₂ ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hw2; have hre := congr_arg Complex.re hw2; simp [sq] at hre
    nlinarith [sq_pos_of_pos hR]
  have hsub := (isCircumscribed_iff T' D).mp hTeq.2
  have ht2 := hsub 2; rw [sideline_two, hp0] at ht2
  have ht1 := hsub 1; rw [sideline_one, hp0] at ht1
  have hpF1 : p ≠ F :=
    fun e ↦ focus_not_mem_of_isTangent hF ht2 (e ▸ left_mem_affineSpan_pair _ _ _)
  have hpF2 : p ≠ F' := fun e ↦ focus_not_mem_of_isTangent
    (CentralConic.isFocus_pointReflection_center hF) ht2 (e ▸ left_mem_affineSpan_pair _ _ _)
  have hup : u ≠ m + f₀ := fun h ↦ hpF1 ((sub_left_inj (a := O)).mp (toC_inj (by
    dsimp [u, m, f₀] at h; rw [h, ← toC_add]; congr 1; abel)))
  have hum : u ≠ m - f₀ := fun h ↦ hpF2 ((sub_left_inj (a := O)).mp (toC_inj (by
    dsimp [u, m, f₀] at h
    rw [h, ← toC_sub]; dsimp [F']
    rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; congr 1; abel)))
  let A := ponceletA R m f₀ u
  let B := ponceletB D.beta R m f₀ u
  let C := ponceletC R m f₀ u
  have hA : A ≠ 0 := ponceletA_ne_zero_of_ne_focus hR hu hup hum
  have hC : C ≠ 0 := ponceletC_ne_zero_of_ne_focus hR hup hum
  have hw12 : w₁ ≠ w₂ := fun e ↦ vertices_ne T' (by decide) (sub_left_inj.mp (toC_inj e))
  have hQ1 : ponceletQ D.beta R m f₀ u w₁ = 0 :=
    ((isTangent_line_iff_ponceletQ hF hR hpR (dp 1) (hp0 ▸ vertices_ne T' (by decide))).mp ht2).1
  have hQ2 : ponceletQ D.beta R m f₀ u w₂ = 0 := by
    rw [ponceletQ_symm]
    exact ((isTangent_line_iff_ponceletQ hF hR (dp 2) hpR
      (hp0 ▸ (vertices_ne T' (by decide)).symm)).mp ht1).1
  rw [ponceletQ_eq_quadratic] at hQ1 hQ2
  have hsum : A * (w₁ + w₂) + B = 0 :=
    (mul_eq_zero.mp (by linear_combination A * (hQ1 - hQ2) :
      A * (w₁ - w₂) * (A * (w₁ + w₂) + B) = 0)).resolve_left
      (mul_ne_zero hA (sub_ne_zero.mpr hw12))
  have hprod : A * (w₁ * w₂) - C = 0 :=
    (mul_eq_zero.mp (by linear_combination w₂ * hQ1 - w₁ * hQ2 :
      (w₁ - w₂) * (A * (w₁ * w₂) - C) = 0)).resolve_left (sub_ne_zero.mpr hw12)
  have hs_eq : w₁ + w₂ = -B / A := by field_simp [hA]; linear_combination hsum
  have hp_eq : w₁ * w₂ = C / A := by field_simp [hA]; linear_combination hprod
  let det : ℝ := (T'.points 1 0 - p 0) * (T'.points 2 1 - p 1) -
    (T'.points 1 1 - p 1) * (T'.points 2 0 - p 0)
  have hdet_im : det = ((w₂ - u) * star (w₁ - u)).im := by
    have h10 : (w₁ - u).re = T'.points 1 0 - p 0 := by simp [w₁, u, toC_re]
    have h11 : (w₁ - u).im = T'.points 1 1 - p 1 := by simp [w₁, u, toC_im]
    have h20 : (w₂ - u).re = T'.points 2 0 - p 0 := by simp [w₂, u, toC_re]
    have h21 : (w₂ - u).im = T'.points 2 1 - p 1 := by simp [w₂, u, toC_im]
    rw [show star (w₁ - u) = (starRingEnd ℂ) (w₁ - u) from rfl,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, h10, h11, h20, h21]
    dsimp [det]; ring
  have hsu : star u = (R : ℂ) ^ 2 / u := star_eq_sq_div_of_norm hR hu
  have hsw1 : star w₁ = (R : ℂ) ^ 2 / w₁ := star_eq_sq_div_of_norm hR hw1
  have hsw2 : star w₂ = (R : ℂ) ^ 2 / w₂ := star_eq_sq_div_of_norm hR hw2
  have h2i_det : 2 * Complex.I * (det : ℂ) =
      (R : ℂ) ^ 2 * (u - w₁) * (w₂ - u) * (w₂ - w₁) / (u * w₁ * w₂) := by
    have hsub_conj : 2 * Complex.I * (((w₂ - u) * star (w₁ - u)).im : ℂ) =
        (w₂ - u) * star (w₁ - u) - (w₁ - u) * star (w₂ - u) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [hdet_im, hsub_conj, star_sub, star_sub, hsu, hsw1, hsw2]
    field_simp [hu0, hw10, hw20]; ring
  have hdet_sq_c : -4 * ((det : ℂ) ^ 2) =
      (R : ℂ) ^ 4 * (ponceletQ D.beta R m f₀ u u) ^ 2 * (B ^ 2 - 4 * A * C) /
        (u ^ 2 * (A * C) ^ 2) := by
    have hsq := congr_arg (· ^ 2) h2i_det
    have hlhs : (2 * Complex.I * (det : ℂ)) ^ 2 = -4 * (det : ℂ) ^ 2 := by
      linear_combination 4 * (det : ℂ) ^ 2 * Complex.I_sq
    rw [hlhs] at hsq
    have hprod_u : (u - w₁) * (w₂ - u) = -(ponceletQ D.beta R m f₀ u u / A) := by
      rw [ponceletQ_eq_quadratic]
      have h1 : (u - w₁) * (w₂ - u) = -(u ^ 2 - (w₁ + w₂) * u + w₁ * w₂) := by ring
      rw [h1, hs_eq, hp_eq]; field_simp [hA]; dsimp [A, B, C]; ring
    have hdiff_sq : (w₂ - w₁) ^ 2 = (B ^ 2 - 4 * A * C) / A ^ 2 := by
      have h1 : (w₂ - w₁) ^ 2 = (w₁ + w₂) ^ 2 - 4 * (w₁ * w₂) := by ring
      rw [h1, hs_eq, hp_eq]; field_simp [hA]
    rw [hsq]
    have hnum : ((R : ℂ) ^ 2 * (u - w₁) * (w₂ - u) * (w₂ - w₁)) ^ 2 =
        (R : ℂ) ^ 4 * ((u - w₁) * (w₂ - u)) ^ 2 * (w₂ - w₁) ^ 2 := by ring
    have hden : (u * w₁ * w₂) ^ 2 = u ^ 2 * (w₁ * w₂) ^ 2 := by ring
    rw [div_pow, hnum, hden, hprod_u, hdiff_sq, hp_eq]
    field_simp [hu0, hA, hC]
  let P := quadEval2 D.invQuadForm (WithLp.ofLp (p - O)) -
    (dotProduct (WithLp.ofLp (p - O)) (WithLp.ofLp (D.center - p))) ^ 2
  let E := D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)
  let N := dist p F ^ 2 * dist p F' ^ 2
  have hQself : ponceletQ D.beta R m f₀ u u = 4 * u ^ 2 * (P : ℂ) :=
    ponceletQ_self_eq_iff hF hR hpR
  have hDisc : B ^ 2 - 4 * A * C = -16 * (R : ℂ) ^ 4 * u ^ 2 * (D.alpha : ℂ) * (E : ℂ) :=
    poncelet_discriminant_eq hF hR hpR
  have hN_eq : Complex.normSq (u - m - f₀) * Complex.normSq (u - m + f₀) = N := by
    have h1 : u - m - f₀ = toC (p - F) := by
      dsimp [u, m, f₀]; rw [← toC_sub, ← toC_sub]; congr 1; abel
    have h2 : u - m + f₀ = toC (p - F') := by
      dsimp [u, m, f₀, F']
      rw [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, ← toC_sub, ← toC_add]
      congr 1; abel
    rw [h1, h2, normSq_toC, normSq_toC, ← dist_eq_norm, ← dist_eq_norm]
  have hAC : A * C = (R : ℂ) ^ 4 * u ^ 2 * (N : ℂ) := by
    have h := poncelet_AC_eq hR m f₀ hu; rwa [hN_eq] at h
  have hN_pos : 0 < N := mul_pos (sq_pos_of_pos (dist_pos.mpr hpF1))
    (sq_pos_of_pos (dist_pos.mpr hpF2))
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  rw [hQself, hDisc, hAC] at hdet_sq_c
  have hdet_sq_c2 : ((det ^ 2 : ℝ) : ℂ) = ((64 * D.alpha * P ^ 2 * E / N ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h4 : (-4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [hdet_sq_c]
    field_simp [hR_ne, hu0, hN_ne]; ring
  have hdet_sq : det ^ 2 = 64 * D.alpha * P ^ 2 * E / N ^ 2 :=
    Complex.ofReal_injective hdet_sq_c2
  have hE_pos : 0 < E := (CentralConic.mem_exteriorRegion_iff D p).mp
    (hp0 ▸ (poncelet_triangle_vertex_properties hT' 0).1)
  have hvol_eq : T'.volume = |det| / 2 := by
    rw [triangle_volume_eq_half_abs_det, hp0]
  have hrhs_nn : 0 ≤ 4 * D.semiMajor * |P| * Real.sqrt E / N :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) D.semiMajor_pos.le)
      (abs_nonneg _)) (Real.sqrt_nonneg _)) hN_pos.le
  have hsq_eq : T'.volume ^ 2 = (4 * D.semiMajor * |P| * Real.sqrt E / N) ^ 2 := by
    rw [hvol_eq, div_pow, sq_abs, hdet_sq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      D.semiMajor_sq, sq_abs, Real.sq_sqrt hE_pos.le]
    ring
  nlinarith [(triangle_volume_pos T').le]

theorem standardConic_eq_conicAt {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    CentralConic.standardConic α β hα hβ = CentralConic.conicAt 0 α β hα hβ :=
  CentralConic.ext_locus (by
    ext p; rw [CentralConic.mem_standardConic_locus_iff, CentralConic.mem_conicAt_locus_iff]; simp)

theorem standardConic_invQuadForm {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (CentralConic.standardConic α β hα hβ).invQuadForm = Matrix.of ![![α, 0], ![0, β]] := by
  rw [standardConic_eq_conicAt]; exact CentralConic.conicAt_invQuadForm 0 hα hβ

theorem standardConic_quadForm {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    (CentralConic.standardConic α β hα hβ).quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] := by
  let D' := CentralConic.standardConic α β hα hβ
  have hi : D'.quadForm = D'.invQuadForm⁻¹ := by
    rw [CentralConic.invQuadForm_def, Matrix.nonsing_inv_nonsing_inv]
    exact isUnit_iff_ne_zero.mpr D'.det_ne_zero
  rw [hi, standardConic_invQuadForm, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [det_fin_two, adjugate_fin_two] <;> field_simp [hα.ne', hβ]

theorem standardConic_alpha {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).alpha = α := by
  rw [standardConic_eq_conicAt]; exact CentralConic.conicAt_alpha 0 hα hβ hβα

theorem standardConic_beta {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hβα : β ≤ α) :
    (CentralConic.standardConic α β hα hβ).beta = β := by
  rw [standardConic_eq_conicAt]; exact CentralConic.conicAt_beta 0 hα hβ hβα

theorem standardConic_isFocus {α β c : ℝ} (hα : 0 < α) (hβ : β ≠ 0) (hc : c ^ 2 = α - β) :
    (CentralConic.standardConic α β hα hβ).IsFocus (pt c 0) := by
  rw [CentralConic.isFocus_iff, CentralConic.standardConic_center, standardConic_invQuadForm]
  simp only [PiLp.zero_apply, pt_apply_zero, pt_apply_one, sub_zero, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by ring⟩

end AreaAndSymmetryHelpers

section PedalCircleIntersection

private lemma mem_pedalCurve_iff_invQuadForm_eq {D : CentralConic} {P Q : Plane} (hne : Q ≠ P) :
    Q ∈ D.pedalCurve P ↔
      quadEval2 D.invQuadForm (WithLp.ofLp (Q - P)) =
        (dotProduct (WithLp.ofLp (Q - P)) (WithLp.ofLp (D.center - Q))) ^ 2 ∧
      quadEval2 D.invQuadForm (WithLp.ofLp (Q - P)) ≠ 0 := by
  let n : Fin 2 → ℝ := WithLp.ofLp (Q - P)
  let q : Plane := Q + pt (-n 1) (n 0)
  have hnorm : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    change (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 ≠ 0
    rw [← dist_sq_plane_eq]; exact pow_ne_zero 2 (dist_pos.mpr hne).ne'
  have hQq : Q ≠ q := fun h ↦ hne (plane_ext
    (by have h1 := congr_arg (· 1) h; simp [q, n] at h1; linarith)
    (by have h0 := congr_arg (· 0) h; simp [q, n] at h0; linarith))
  have hL (x : Plane) : x ∈ line[ℝ, Q, q] ↔ dotProduct n (WithLp.ofLp (x - Q)) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]; constructor
    · rintro ⟨t, rfl⟩; rw [AffineMap.lineMap_apply_module]; simp [q, dotProduct, Fin.sum_univ_two]
      ring
    · intro hd; simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply] at hd
      refine ⟨(n 0 * (x 1 - Q 1) - n 1 * (x 0 - Q 0)) / (n 0 ^ 2 + n 1 ^ 2), ?_⟩
      rw [AffineMap.lineMap_apply_module]; apply plane_ext <;> simp [q] <;> field_simp [hnorm] <;>
        [linear_combination -n 0 * hd; linear_combination -n 1 * hd]
  have hfin : Module.finrank ℝ (line[ℝ, Q, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (sub_ne_zero.mpr hQq)
  have hn_ne : n ≠ 0 := fun h0 ↦ hnorm (by simp [h0])
  constructor
  · intro hQ
    obtain ⟨L, hLT, hQL, horth⟩ := (CentralConic.mem_pedalCurve_iff D P Q).mp hQ
    obtain ⟨p, hp⟩ := (CentralConic.isTangent_iff D L).mp hLT
    have hL_fin : Module.finrank ℝ L.direction = 1 :=
      ((CentralConic.isTangentAt_def D p L) ▸ hp).2.2.1
    have hL_eq : L = line[ℝ, Q, q] := by
      have hle : L ≤ line[ℝ, Q, q] := fun x hx ↦ by
        rw [hL x]
        have ho := horth x hx
        rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq] at ho
        simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]
        simp only [PiLp.sub_apply] at ho; linarith
      have hdir : L.direction = (line[ℝ, Q, q]).direction :=
        Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hL_fin, hfin])
      refine le_antisymm hle fun x hx ↦ ?_
      have hv : x -ᵥ Q ∈ L.direction := by
        rw [hdir]; exact AffineSubspace.vsub_mem_direction hx (left_mem_affineSpan_pair _ _ _)
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv hQL
    rw [hL_eq] at hLT
    exact (isTangent_of_normal_iff D hfin hn_ne hL).mp hLT
  · rintro ⟨heq, hne0⟩
    rw [CentralConic.mem_pedalCurve_iff]
    refine ⟨line[ℝ, Q, q], (isTangent_of_normal_iff D hfin hn_ne hL).mpr ⟨heq, hne0⟩,
      left_mem_affineSpan_pair _ _ _, fun x hx ↦ ?_⟩
    have h0 := (hL x).mp hx
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n] at h0
    rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]; simp only [PiLp.sub_apply]; linarith

/-- Complete characterization of the affine pedal curve of a central conic `D` with respect to a
focus `F`: it is the auxiliary circle `auxCircle D` punctured at the feet of `F` on the asymptotes
(empty puncture for an ellipse). -/
theorem mem_pedalCurve_focus_iff {D : CentralConic} {F : Plane} (hF : D.IsFocus F) (Q : Plane) :
    Q ∈ D.pedalCurve F ↔
      Q ∈ auxCircle D ∧ ⟪F -ᵥ Q, D.center -ᵥ Q⟫ ≠ 0 := by
  have hQF_of (hQ : Q ∈ auxCircle D) : Q ≠ F := fun e ↦ by
    subst e
    have h1 := EuclideanGeometry.mem_sphere.mp hQ
    rw [auxCircle_center, auxCircle_radius, D.dist_focus_center hF] at h1
    have hsq : D.linearEccentricity ^ 2 = D.semiMajor ^ 2 := by rw [h1]
    rw [D.linearEccentricity_sq, D.semiMajor_sq] at hsq
    exact D.beta_ne_zero (by linarith)
  constructor
  · intro hQ
    have hAux : Q ∈ auxCircle D :=
      EuclideanGeometry.mem_sphere.mpr (dist_eq_semiMajor_of_mem_pedalCurve_focus hF hQ)
    have ⟨heq, hne0⟩ := (mem_pedalCurve_iff_invQuadForm_eq (hQF_of hAux)).mp hQ
    refine ⟨hAux, fun h0 ↦ hne0 ?_⟩
    rw [heq]
    have hd : dotProduct (WithLp.ofLp (Q - F)) (WithLp.ofLp (D.center - Q)) = 0 := by
      rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq] at h0
      simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply]
      simp only [PiLp.sub_apply] at h0; linarith
    rw [hd, zero_pow (by norm_num)]
  · rintro ⟨hAux, hne0⟩
    have hQF := hQF_of hAux
    rw [mem_pedalCurve_iff_invQuadForm_eq hQF]
    let n : Fin 2 → ℝ := WithLp.ofLp (Q - F)
    have hinv : quadEval2 D.invQuadForm n =
        D.beta * (n 0 ^ 2 + n 1 ^ 2) +
          (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)) ^ 2 := by
      rw [quadEval2_apply, D.invQuadForm_eq_of_focus hF]; simp; ring
    have hf2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = D.alpha - D.beta := by
      rw [← dist_sq_plane_eq, D.dist_focus_center hF, D.linearEccentricity_sq]
    have hQ2 : (Q 0 - D.center 0) ^ 2 + (Q 1 - D.center 1) ^ 2 = D.alpha := by
      have h1 := EuclideanGeometry.mem_sphere.mp hAux
      rw [auxCircle_center, auxCircle_radius] at h1
      rw [← dist_sq_plane_eq, h1, D.semiMajor_sq]
    have hdot_eq : dotProduct n (WithLp.ofLp (D.center - Q)) =
        -(n 0 ^ 2 + n 1 ^ 2 + (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1))) := by
      simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n]; ring
    have hrel : n 0 ^ 2 + n 1 ^ 2 + 2 * (n 0 * (F 0 - D.center 0) + n 1 * (F 1 - D.center 1)) -
        D.beta = 0 := by
      have h0 : Q 0 - D.center 0 = n 0 + (F 0 - D.center 0) := by simp [n]
      have h1 : Q 1 - D.center 1 = n 1 + (F 1 - D.center 1) := by simp [n]
      rw [h0, h1] at hQ2; linear_combination hQ2 - hf2
    have heq : quadEval2 D.invQuadForm n = (dotProduct n (WithLp.ofLp (D.center - Q))) ^ 2 := by
      rw [hinv, hdot_eq, neg_sq]; linear_combination -(n 0 ^ 2 + n 1 ^ 2) * hrel
    refine ⟨heq, ?_⟩
    rw [heq]
    refine pow_ne_zero 2 fun h0 ↦ hne0 ?_
    rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]
    simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, n] at h0
    simp only [PiLp.sub_apply]; linarith

/-- Lemma `lemm:7.1` (coordinate-free, center-at-`O`): when `S.center = D.center`,
`S ∩ D.pedalCurve S.center` is nonempty iff `T ∈ P(S, D)` is obtuse. -/
theorem pedal_inter_circumsphere_nonempty_iff_obtuse_center
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hc : S.center = D.center) :
    ((S : Set Plane) ∩ D.pedalCurve S.center).Nonempty ↔ IsObtuseTriangle T := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params' hT
  obtain ⟨hEll, ha, hb⟩ := isEllipse_and_axes_of_poncelet_center hT hc
  rw [isObtuseTriangle_iff_lt_linearEccentricity_of_center hT hc]
  let c := D.linearEccentricity; let R := S.radius
  have hR' : 0 < R := hR
  constructor
  · rintro ⟨Q, hQS, hQP⟩
    rw [hc] at hQP
    have hle := dist_le_semiMajor_of_mem_pedalCurve_center hQP
    have hQR : dist Q D.center = R := by rw [← hc]; exact EuclideanGeometry.mem_sphere.mp hQS
    rw [hQR, ha, le_div_iff₀ (by positivity)] at hle
    have hne : S.radius ≠ D.linearEccentricity := fun e ↦ by
      have hbpos : 0 < D.semiMinor := D.semiMinor_pos
      rw [hb, e, sub_self, abs_zero, zero_div] at hbpos; linarith
    change S.radius * (2 * S.radius) ≤ S.radius ^ 2 + D.linearEccentricity ^ 2 at hle
    exact lt_of_le_of_ne (by nlinarith [D.linearEccentricity_nonneg]) hne
  · intro hRc
    have hc_pos : 0 < c := lt_trans hR' hRc
    have hc3 : c ^ 2 < 3 * R ^ 2 := poncelet_center_circumradius_ineq hT hc
    obtain ⟨F, hF⟩ := D.exists_focus
    let u : Plane := c⁻¹ • (F - D.center)
    let up : Plane := pt (-u 1) (u 0)
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hd2 : (F 0 - D.center 0) ^ 2 + (F 1 - D.center 1) ^ 2 = c ^ 2 := by
        rw [← dist_sq_plane_eq, D.dist_focus_center hF]
      simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      field_simp [hc_pos.ne']; linarith
    let x₀ := Real.sqrt ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) / (2 * c)
    let y₀ := Real.sqrt ((c ^ 2 - R ^ 2) * (3 * R ^ 2 + c ^ 2)) / (2 * c)
    have hx₀2 : x₀ ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * c ^ 2) := by
      dsimp [x₀]; rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]; ring
    have hy₀2 : y₀ ^ 2 = (c ^ 2 - R ^ 2) * (3 * R ^ 2 + c ^ 2) / (4 * c ^ 2) := by
      dsimp [y₀]
      rw [div_pow, Real.sq_sqrt (mul_nonneg (by nlinarith [hR', hc_pos]) (by positivity))]; ring
    have hxy : x₀ ^ 2 + y₀ ^ 2 = R ^ 2 := by
      rw [hx₀2, hy₀2]; field_simp [hc_pos.ne']; ring
    let Q := D.center + x₀ • u + y₀ • up
    have hQS : Q ∈ S := by
      rw [EuclideanGeometry.mem_sphere, hc, dist_eq_norm]
      have hsq : ‖Q - D.center‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_plane_eq]
        have h0 : (Q - D.center) 0 = x₀ * u 0 - y₀ * u 1 := by simp [Q, up]; ring
        have h1 : (Q - D.center) 1 = x₀ * u 1 + y₀ * u 0 := by simp [Q, up]; ring
        rw [h0, h1]
        linear_combination (x₀ ^ 2 + y₀ ^ 2) * hu2 + hxy
      exact (sq_eq_sq₀ (norm_nonneg _) hR'.le).mp hsq
    have hQne : Q ≠ D.center := fun h ↦ by
      have hd := EuclideanGeometry.mem_sphere.mp hQS
      rw [h, hc, dist_self] at hd; linarith
    have hβ : D.beta = (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) := by
      have h1 := D.semiMinor_sq
      rw [hb, abs_of_pos ((D.isEllipse_iff).mp hEll), div_pow, sq_abs] at h1
      dsimp [R, c]; rw [← h1]; ring
    have hQP : Q ∈ D.pedalCurve S.center := by
      rw [hc, mem_pedalCurve_iff_invQuadForm_eq hQne]
      have hn : quadEval2 D.invQuadForm (WithLp.ofLp (Q - D.center)) =
          D.beta * ((Q 0 - D.center 0) ^ 2 + (Q 1 - D.center 1) ^ 2) +
            ((Q 0 - D.center 0) * (F 0 - D.center 0) +
              (Q 1 - D.center 1) * (F 1 - D.center 1)) ^ 2 := by
        rw [quadEval2_apply, D.invQuadForm_eq_of_focus hF]; simp; ring
      have h0 : Q 0 - D.center 0 = x₀ * u 0 - y₀ * u 1 := by simp [Q, up]; ring
      have h1 : Q 1 - D.center 1 = x₀ * u 1 + y₀ * u 0 := by simp [Q, up]; ring
      have hf0 : F 0 - D.center 0 = c * u 0 := by
        simp [u]; field_simp [hc_pos.ne']
      have hf1 : F 1 - D.center 1 = c * u 1 := by
        simp [u]; field_simp [hc_pos.ne']
      have hqR2 : (Q 0 - D.center 0) ^ 2 + (Q 1 - D.center 1) ^ 2 = R ^ 2 := by
        rw [← dist_sq_plane_eq, ← hc]; exact congr_arg (· ^ 2) (EuclideanGeometry.mem_sphere.mp hQS)
      have hdot :
          dotProduct (WithLp.ofLp (Q - D.center)) (WithLp.ofLp (D.center - Q)) = -R ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply]; linarith
      have hqf : (Q 0 - D.center 0) * (F 0 - D.center 0) +
          (Q 1 - D.center 1) * (F 1 - D.center 1) = c * x₀ := by
        rw [h0, h1, hf0, hf1]; linear_combination c * x₀ * hu2
      rw [hn, hqR2, hqf, hdot, neg_sq, mul_pow, hx₀2, hβ]
      have heq : (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) * R ^ 2 +
          c ^ 2 * ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * c ^ 2)) = (R ^ 2) ^ 2 := by
        field_simp [hR'.ne', hc_pos.ne']; ring
      exact ⟨heq, heq ▸ by positivity⟩
    exact ⟨Q, hQS, hQP⟩

/-- Lemma `lemm:7.1` (coordinate-free, focus-at-`O`, auxiliary circle `Γ`):
when `D.IsFocus S.center`, `S ∩ auxCircle D` is nonempty iff `T ∈ P(S, D)` is obtuse. -/
theorem auxCircle_inter_circumsphere_nonempty_iff_obtuse_focus
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    ((S : Set Plane) ∩ (auxCircle D : Set Plane)).Nonempty ↔ IsObtuseTriangle T := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params' hT
  obtain ⟨ha, _⟩ := axes_of_poncelet_focus hT hF
  rw [isObtuseTriangle_iff_isHyperbola_of_focus hT hF, CentralConic.isHyperbola_iff]
  let c := D.linearEccentricity; let R := S.radius
  have hR' : 0 < R := hR
  have hβ : D.beta = R ^ 2 / 4 - c ^ 2 := by
    have h1 := D.linearEccentricity_sq; have h2 := D.semiMajor_sq
    rw [ha] at h2; linarith
  constructor
  · rintro ⟨Q, hQS, hQA⟩
    have hd1 : dist Q S.center = R := EuclideanGeometry.mem_sphere.mp hQS
    have hd2 : dist Q D.center = R / 2 := by
      have h := EuclideanGeometry.mem_sphere.mp hQA
      rwa [auxCircle_center, auxCircle_radius, ha] at h
    have hd3 : dist D.center S.center = c := (dist_comm _ _).trans (D.dist_focus_center hF)
    have hle : R ≤ R / 2 + c := by linarith [dist_triangle Q D.center S.center]
    have hne : R ≠ 2 * c := fun e ↦ D.beta_ne_zero (by rw [hβ, e]; ring)
    have hlt : R < 2 * c := lt_of_le_of_ne (by linarith) hne
    rw [hβ]; nlinarith [hR']
  · intro hβneg
    have h2c : R < 2 * c := by rw [hβ] at hβneg; nlinarith [D.linearEccentricity_nonneg]
    have hc_pos : 0 < c := by linarith
    have h3R : 2 * c < 3 * R := poncelet_focus_circumradius_ineq hT hF
    let u : Plane := c⁻¹ • (S.center - D.center)
    let up : Plane := pt (-u 1) (u 0)
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hd2 : (S.center 0 - D.center 0) ^ 2 + (S.center 1 - D.center 1) ^ 2 = c ^ 2 := by
        rw [← dist_sq_plane_eq, D.dist_focus_center hF]
      simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      field_simp [hc_pos.ne']; linarith
    let x₀ := -(3 * R ^ 2 - 4 * c ^ 2) / (8 * c)
    let y₀ := Real.sqrt (-(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c)) / (8 * c)
    have hrad : 0 ≤ -(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) := by
      have h1 : 0 < -(R - 2 * c) := by linarith
      have h2 : 0 < R + 2 * c := by linarith
      have h3 : 0 < 3 * R - 2 * c := by linarith
      have h4 : 0 < 3 * R + 2 * c := by linarith
      positivity
    have hy₀2 : y₀ ^ 2 = -(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) /
        (64 * c ^ 2) := by
      dsimp [y₀]; rw [div_pow, Real.sq_sqrt hrad]; ring
    have hxy : x₀ ^ 2 + y₀ ^ 2 = R ^ 2 / 4 := by
      dsimp [x₀]; rw [hy₀2]; field_simp [hc_pos.ne']; ring
    have hxyS : (x₀ - c) ^ 2 + y₀ ^ 2 = R ^ 2 := by
      dsimp [x₀]; rw [hy₀2]; field_simp [hc_pos.ne']; ring
    let Q := D.center + x₀ • u + y₀ • up
    have h0 : Q 0 - D.center 0 = x₀ * u 0 - y₀ * u 1 := by simp [Q, up]; ring
    have h1 : Q 1 - D.center 1 = x₀ * u 1 + y₀ * u 0 := by simp [Q, up]; ring
    have hs0 : S.center 0 - D.center 0 = c * u 0 := by simp [u]; field_simp [hc_pos.ne']
    have hs1 : S.center 1 - D.center 1 = c * u 1 := by simp [u]; field_simp [hc_pos.ne']
    refine ⟨Q, EuclideanGeometry.mem_sphere.mpr ?_, EuclideanGeometry.mem_sphere.mpr ?_⟩
    · have hsq : dist Q S.center ^ 2 = R ^ 2 := by
        rw [dist_sq_plane_eq]
        have hq0 : Q 0 - S.center 0 = (x₀ - c) * u 0 - y₀ * u 1 := by linarith
        have hq1 : Q 1 - S.center 1 = (x₀ - c) * u 1 + y₀ * u 0 := by linarith
        rw [hq0, hq1]; linear_combination ((x₀ - c) ^ 2 + y₀ ^ 2) * hu2 + hxyS
      exact (sq_eq_sq₀ dist_nonneg hR'.le).mp hsq
    · rw [auxCircle_center, auxCircle_radius, ha]
      have hsq : dist Q D.center ^ 2 = (R / 2) ^ 2 := by
        rw [dist_sq_plane_eq, h0, h1]
        have hxy' : x₀ ^ 2 + y₀ ^ 2 = (R / 2) ^ 2 := by linarith
        linear_combination (x₀ ^ 2 + y₀ ^ 2) * hu2 + hxy'
      exact (sq_eq_sq₀ dist_nonneg (half_pos hR').le).mp hsq

/-- Lemma `lemm:7.1` (coordinate-free, focus-at-`O`, affine pedal curve): when `D.IsFocus S.center`,
`S ∩ D.pedalCurve S.center` is nonempty iff `T ∈ P(S, D)` is obtuse AND `4 c^2 ≠ 5 R^2`
(i.e. `e ≠ √5`, where the auxiliary-circle intersections are the feet of the focus on the
hyperbola asymptotes). -/
theorem pedal_inter_circumsphere_nonempty_iff_obtuse_focus
    {S : EuclideanGeometry.Sphere Plane} {D : CentralConic} {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily S D T) (hF : D.IsFocus S.center) :
    ((S : Set Plane) ∩ D.pedalCurve S.center).Nonempty ↔
      IsObtuseTriangle T ∧ 4 * D.linearEccentricity ^ 2 ≠ 5 * S.radius ^ 2 := by
  obtain ⟨_, _, hR⟩ := poncelet_sphere_params' hT
  obtain ⟨ha, _⟩ := axes_of_poncelet_focus hT hF
  have hinner (Q : Plane) (hQS : Q ∈ S) (hQA : Q ∈ auxCircle D) :
      ⟪S.center -ᵥ Q, D.center -ᵥ Q⟫ = (5 * S.radius ^ 2 - 4 * D.linearEccentricity ^ 2) / 8 := by
    have hd1 : dist Q S.center ^ 2 = S.radius ^ 2 := by
      rw [EuclideanGeometry.mem_sphere.mp hQS]
    have hd2 : dist Q D.center ^ 2 = S.radius ^ 2 / 4 := by
      have h := EuclideanGeometry.mem_sphere.mp hQA
      rw [auxCircle_center, auxCircle_radius, ha] at h; rw [h]; ring
    have hd3 : dist S.center D.center ^ 2 = D.linearEccentricity ^ 2 := by
      rw [D.dist_focus_center hF]
    rw [dist_sq_plane_eq] at hd1 hd2 hd3
    rw [vsub_eq_sub, vsub_eq_sub, inner_plane_eq]
    simp only [PiLp.sub_apply]
    linarith [show (S.center 0 - D.center 0) ^ 2 + (S.center 1 - D.center 1) ^ 2 =
        ((S.center 0 - Q 0) - (D.center 0 - Q 0)) ^ 2 +
          ((S.center 1 - Q 1) - (D.center 1 - Q 1)) ^ 2 by ring]
  constructor
  · rintro ⟨Q, hQS, hQP⟩
    obtain ⟨hQA, hne⟩ := (mem_pedalCurve_focus_iff hF Q).mp hQP
    refine ⟨(auxCircle_inter_circumsphere_nonempty_iff_obtuse_focus hT hF).mp ⟨Q, hQS, hQA⟩, ?_⟩
    rw [hinner Q hQS hQA] at hne
    intro h5; apply hne; linarith
  · rintro ⟨hOb, h5⟩
    obtain ⟨Q, hQS, hQA⟩ :=
      (auxCircle_inter_circumsphere_nonempty_iff_obtuse_focus hT hF).mpr hOb
    refine ⟨Q, hQS, (mem_pedalCurve_focus_iff hF Q).mpr ⟨hQA, ?_⟩⟩
    rw [hinner Q hQS hQA]; intro h0; apply h5; linarith

/-- Lemma `lemm:7.1`(a) in standard form: for `D = standardConic ((R^2+c^2)^2/(4R^2))
((R^2-c^2)^2/(4R^2))` and `S = {center := 0, radius := R}` with `0 < R < c` and `c^2 < 3 R^2`,
`S ∩ D.pedalCurve 0 = {P_+, P_-, Q_+, Q_-}` with exact coordinates. -/
theorem pedal_inter_circumsphere_center_coords {R c : ℝ} (hR : 0 < R) (hRc : R < c)
    (hc3 : c ^ 2 < 3 * R ^ 2) :
    let α := (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2)
    let β := (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2)
    let D := CentralConic.standardConic α β (by positivity)
      (div_ne_zero (pow_ne_zero 2 (by nlinarith)) (by positivity))
    let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := R }
    let x₀ := Real.sqrt ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) / (2 * c)
    let y₀ := Real.sqrt (-(R - c) * (R + c) * (3 * R ^ 2 + c ^ 2)) / (2 * c)
    (S : Set Plane) ∩ D.pedalCurve 0 =
      {pt x₀ y₀, pt (-x₀) y₀, pt x₀ (-y₀), pt (-x₀) (-y₀)} := by
  intro α β D S x₀ y₀
  have hc : 0 < c := lt_trans hR hRc
  have hα : 0 < α := by positivity
  have hβ : 0 < β := div_pos (sq_pos_of_ne_zero (by nlinarith)) (by positivity)
  have hx0_sq : x₀ ^ 2 = (R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2) / (4 * c ^ 2) := by
    dsimp [x₀]; rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]; ring
  have hy0_sq : y₀ ^ 2 = -(R - c) * (R + c) * (3 * R ^ 2 + c ^ 2) / (4 * c ^ 2) := by
    dsimp [y₀]
    rw [div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))]
    ring
  have hxy : x₀ ^ 2 + y₀ ^ 2 = R ^ 2 := by
    rw [hx0_sq, hy0_sq]; field_simp [hc.ne']; ring
  have hD_inv : D.invQuadForm = Matrix.of ![![α, 0], ![0, β]] :=
    standardConic_invQuadForm hα hβ.ne'
  have hD_c : D.center = 0 := CentralConic.standardConic_center _ _ _ _
  ext p
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpS, hpP⟩
    have hp_dist : dist p 0 = R := EuclideanGeometry.mem_sphere.mp hpS
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by
      have h := congr_arg (· ^ 2) hp_dist
      rw [dist_sq_plane_eq] at h; simpa using h
    have hp_ne : p ≠ 0 := fun h ↦ by rw [h, dist_self] at hp_dist; linarith
    have ⟨heq, _⟩ := (mem_pedalCurve_iff_invQuadForm_eq hp_ne).mp hpP
    rw [sub_zero, hD_inv, hD_c, zero_sub, quadEval2_apply] at heq
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, WithLp.ofLp_neg, Pi.neg_apply] at heq
    have hped : α * p 0 ^ 2 + β * p 1 ^ 2 = R ^ 4 := by
      have hd : -(p 0 * p 0) + -(p 1 * p 1) = -R ^ 2 := by linarith
      nlinarith
    have hpx : p 0 ^ 2 = x₀ ^ 2 := by
      rw [hx0_sq]; dsimp [α, β] at hped
      have hpy : p 1 ^ 2 = R ^ 2 - p 0 ^ 2 := by linarith
      rw [hpy] at hped
      have hped' : (R ^ 2 + c ^ 2) ^ 2 * p 0 ^ 2 + (R ^ 2 - c ^ 2) ^ 2 * (R ^ 2 - p 0 ^ 2) =
          4 * R ^ 6 := by
        have h4 : 4 * R ^ 2 ≠ 0 := by positivity
        have h := congr_arg (· * (4 * R ^ 2)) hped
        field_simp [hR.ne'] at h; linarith
      have h4c : 4 * R ^ 2 * c ^ 2 * p 0 ^ 2 = R ^ 2 * ((R ^ 2 + c ^ 2) * (3 * R ^ 2 - c ^ 2)) := by
        linarith
      apply mul_left_cancel₀ (show 4 * R ^ 2 * c ^ 2 ≠ 0 by positivity)
      rw [h4c]; field_simp [hc.ne']
    have hpy : p 1 ^ 2 = y₀ ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpx with hx | hx <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpy with hy | hy
    · exact Or.inl (plane_ext (by simp [hx]) (by simp [hy]))
    · exact Or.inr (Or.inr (Or.inl (plane_ext (by simp [hx]) (by simp [hy]))))
    · exact Or.inr (Or.inl (plane_ext (by simp [hx]) (by simp [hy])))
    · exact Or.inr (Or.inr (Or.inr (plane_ext (by simp [hx]) (by simp [hy]))))
  · intro hp
    have hpx : p 0 ^ 2 = x₀ ^ 2 := by
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have hpy : p 1 ^ 2 = y₀ ^ 2 := by
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by rw [hpx, hpy, hxy]
    have hp_dist : dist p 0 = R := by
      have hsq : dist p 0 ^ 2 = R ^ 2 := by rw [dist_sq_plane_eq]; simpa using hp_sq
      exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
    have hp_ne : p ≠ 0 := fun h ↦ by rw [h, dist_self] at hp_dist; linarith
    refine ⟨EuclideanGeometry.mem_sphere.mpr hp_dist,
      (mem_pedalCurve_iff_invQuadForm_eq hp_ne).mpr ?_⟩
    rw [sub_zero, hD_inv, hD_c, zero_sub, quadEval2_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, WithLp.ofLp_neg, Pi.neg_apply]
    have hval : p 0 * (α * p 0 + 0 * p 1) + p 1 * (0 * p 0 + β * p 1) = R ^ 4 := by
      have h1 : p 0 * (α * p 0 + 0 * p 1) + p 1 * (0 * p 0 + β * p 1) =
          α * p 0 ^ 2 + β * p 1 ^ 2 := by ring
      rw [h1, hpx, hpy, hx0_sq, hy0_sq]; dsimp [α, β]; field_simp [hR.ne', hc.ne']; ring
    have hrhs : (p 0 * -p 0 + p 1 * -p 1) ^ 2 = R ^ 4 := by
      have h1 : p 0 * -p 0 + p 1 * -p 1 = -(p 0 ^ 2 + p 1 ^ 2) := by ring
      rw [h1, hp_sq]; ring
    exact ⟨hval.trans hrhs.symm, hval ▸ by positivity⟩

/-- Lemma `lemm:7.1`(b) (repaired) in standard form: for `D = standardConic (R^2/4) (R^2/4 - c^2)`
and `S = {center := pt c 0, radius := R}` with `0 < R < 2 c < 3 R`, `S ∩ auxCircle D = {P_+, P_-}`
with `P_± = (-(3R^2 - 4c^2)/(8c), ± √(-(R-2c)(R+2c)(3R-2c)(3R+2c))/(8c))`; the same holds for
`S ∩ D.pedalCurve (pt c 0)` whenever `4 c^2 ≠ 5 R^2`, whereas at `4 c^2 = 5 R^2` (`e = √5`),
`S ∩ D.pedalCurve (pt c 0) = ∅`. -/
theorem pedal_inter_circumsphere_focus_coords {R c : ℝ} (hR : 0 < R) (hRc : R < 2 * c)
    (hc3 : 2 * c < 3 * R) :
    let α := R ^ 2 / 4
    let β := R ^ 2 / 4 - c ^ 2
    let D := CentralConic.standardConic α β (by positivity)
      (by change R ^ 2 / 4 - c ^ 2 ≠ 0; nlinarith)
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let x₀ := -(3 * R ^ 2 - 4 * c ^ 2) / (8 * c)
    let y₀ := Real.sqrt (-(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c)) / (8 * c)
    (S : Set Plane) ∩ (auxCircle D : Set Plane) = {pt x₀ y₀, pt x₀ (-y₀)} ∧
      (4 * c ^ 2 ≠ 5 * R ^ 2 →
        (S : Set Plane) ∩ D.pedalCurve (pt c 0) = {pt x₀ y₀, pt x₀ (-y₀)}) ∧
      (4 * c ^ 2 = 5 * R ^ 2 → (S : Set Plane) ∩ D.pedalCurve (pt c 0) = ∅) := by
  intro α β D S x₀ y₀
  have hc : 0 < c := by linarith
  have hα : 0 < α := by positivity
  have hβ : β < 0 := by dsimp [β]; nlinarith
  have hD_α : D.alpha = α := standardConic_alpha hα hβ.ne (by dsimp [α, β]; linarith)
  have hD_a : D.semiMajor = R / 2 := by
    rw [D.semiMajor_def, hD_α]; dsimp [α]
    rw [show R ^ 2 / 4 = (R / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hD_c : D.center = 0 := CentralConic.standardConic_center _ _ _ _
  have hF : D.IsFocus (pt c 0) := standardConic_isFocus hα hβ.ne (by dsimp [α, β]; ring)
  have hrad : 0 ≤ -(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) := by
    have h1 : 0 < -(R - 2 * c) := by linarith
    have h2 : 0 < R + 2 * c := by linarith
    have h3 : 0 < 3 * R - 2 * c := by linarith
    have h4 : 0 < 3 * R + 2 * c := by linarith
    positivity
  have hy0_sq : y₀ ^ 2 = -(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) /
      (64 * c ^ 2) := by
    dsimp [y₀]; rw [div_pow, Real.sq_sqrt hrad]; ring
  have hxy : x₀ ^ 2 + y₀ ^ 2 = R ^ 2 / 4 := by
    dsimp [x₀]; rw [hy0_sq]; field_simp [hc.ne']; ring
  have hxyS : (x₀ - c) ^ 2 + y₀ ^ 2 = R ^ 2 := by
    dsimp [x₀]; rw [hy0_sq]; field_simp [hc.ne']; ring
  have hAux_eq : (S : Set Plane) ∩ (auxCircle D : Set Plane) = {pt x₀ y₀, pt x₀ (-y₀)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpS, hpA⟩
      have hdS : dist p S.center = R := EuclideanGeometry.mem_sphere.mp hpS
      have hdA : dist p 0 = R / 2 := by
        have h := EuclideanGeometry.mem_sphere.mp hpA
        rwa [auxCircle_center, auxCircle_radius, hD_c, hD_a] at h
      have hs1 : (p 0 - c) ^ 2 + p 1 ^ 2 = R ^ 2 := by
        have h := congr_arg (· ^ 2) hdS; rw [dist_sq_plane_eq] at h; simpa [S] using h
      have hs2 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 / 4 := by
        have h := congr_arg (· ^ 2) hdA; rw [dist_sq_plane_eq] at h
        simp only [PiLp.zero_apply, sub_zero] at h; linarith
      have hx : p 0 = x₀ := by
        dsimp [x₀]; apply mul_left_cancel₀ (show 8 * c ≠ 0 by positivity)
        have h1 : 8 * c * (-(3 * R ^ 2 - 4 * c ^ 2) / (8 * c)) = -(3 * R ^ 2 - 4 * c ^ 2) := by
          field_simp [hc.ne']
        rw [h1]; linarith
      have hy : p 1 ^ 2 = y₀ ^ 2 := by rw [hx] at hs2; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
      · exact Or.inl (plane_ext (by simp [hx]) (by simp [h]))
      · exact Or.inr (plane_ext (by simp [hx]) (by simp [h]))
    · rintro (rfl | rfl)
      · refine ⟨EuclideanGeometry.mem_sphere.mpr ?_, EuclideanGeometry.mem_sphere.mpr ?_⟩
        · have hsq : dist (pt x₀ y₀) S.center ^ 2 = R ^ 2 := by
            rw [dist_sq_plane_eq]; simpa [S] using hxyS
          exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
        · rw [auxCircle_center, auxCircle_radius, hD_c, hD_a]
          have hsq : dist (pt x₀ y₀) 0 ^ 2 = (R / 2) ^ 2 := by
            rw [dist_sq_plane_eq]; simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply,
              sub_zero]; rw [hxy]; ring
          exact (sq_eq_sq₀ dist_nonneg (half_pos hR).le).mp hsq
      · refine ⟨EuclideanGeometry.mem_sphere.mpr ?_, EuclideanGeometry.mem_sphere.mpr ?_⟩
        · have hsq : dist (pt x₀ (-y₀)) S.center ^ 2 = R ^ 2 := by
            rw [dist_sq_plane_eq]; simp only [S, pt_apply_zero, pt_apply_one, sub_zero, neg_sq]
            exact hxyS
          exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
        · rw [auxCircle_center, auxCircle_radius, hD_c, hD_a]
          have hsq : dist (pt x₀ (-y₀)) 0 ^ 2 = (R / 2) ^ 2 := by
            rw [dist_sq_plane_eq]; simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply,
              sub_zero, neg_sq]; rw [hxy]; ring
          exact (sq_eq_sq₀ dist_nonneg (half_pos hR).le).mp hsq
  have hinner (p : Plane) (hp : p ∈ (S : Set Plane) ∩ (auxCircle D : Set Plane)) :
      ⟪pt c 0 -ᵥ p, D.center -ᵥ p⟫ = (5 * R ^ 2 - 4 * c ^ 2) / 8 := by
    rw [hAux_eq] at hp
    rw [hD_c, vsub_eq_sub, vsub_eq_sub, inner_plane_eq]
    have h3 : c * x₀ = -(3 * R ^ 2 - 4 * c ^ 2) / 8 := by dsimp [x₀]; field_simp [hc.ne']
    rcases hp with rfl | rfl <;>
      · simp only [PiLp.sub_apply, PiLp.neg_apply, pt_apply_zero, pt_apply_one, zero_sub]
        linear_combination hxy - h3
  refine ⟨hAux_eq, fun h5 ↦ ?_, fun h5 ↦ ?_⟩
  · ext p; constructor
    · rintro ⟨hpS, hpP⟩
      exact hAux_eq ▸ ⟨hpS, ((mem_pedalCurve_focus_iff hF p).mp hpP).1⟩
    · intro hp
      have hp' : p ∈ (S : Set Plane) ∩ (auxCircle D : Set Plane) := hAux_eq.symm ▸ hp
      refine ⟨hp'.1, (mem_pedalCurve_focus_iff hF p).mpr ⟨hp'.2, ?_⟩⟩
      rw [hinner p hp']; intro h0; apply h5; linarith
  · ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpS hpP
    obtain ⟨hpA, hne⟩ := (mem_pedalCurve_focus_iff hF p).mp hpP
    rw [hinner p ⟨hpS, hpA⟩] at hne; apply hne; linarith

/-- Counterexample witness for the `lemm:7.1`(b) source erratum (`main.tex` L1331): placing `8c`
inside the square root gives a point not on `S` at `R = 3/2, c = 1`. -/
theorem lemma_7_1_b_unrepaired_not_mem_sphere :
    let R : ℝ := 3 / 2
    let c : ℝ := 1
    let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
    let x₀ := -(3 * R ^ 2 - 4 * c ^ 2) / (8 * c)
    let y_bad := Real.sqrt (-(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) /
      (8 * c))
    pt x₀ y_bad ∉ S := by
  intro R c S x₀ y_bad hmem
  rw [EuclideanGeometry.mem_sphere] at hmem
  have hsq : dist (pt x₀ y_bad) S.center ^ 2 = R ^ 2 := by rw [hmem]
  rw [dist_sq_plane_eq] at hsq
  simp only [S, pt_apply_zero, pt_apply_one, sub_zero] at hsq
  have hy2 : y_bad ^ 2 = -(R - 2 * c) * (R + 2 * c) * (3 * R - 2 * c) * (3 * R + 2 * c) /
      (8 * c) := Real.sq_sqrt (by dsimp only [R, c]; norm_num)
  rw [hy2] at hsq
  dsimp only [R, c, x₀] at hsq; norm_num at hsq

end PedalCircleIntersection

section ExplicitAreaFormulas

/-- Equation `eq:7.3`: explicit area formula for any triangle `T ∈ P(S, D)` with circumcenter at
the focus `(c, 0)` of `D = standardConic (R^2/4) (R^2/4 - c^2)`, in terms of the `x`-coordinate
of any vertex `T.points i`. -/
theorem poncelet_focus_area_formula {R c : ℝ} (hR : 0 < R) (_hc : 0 < c)
    (hβ : R ^ 2 / 4 - c ^ 2 ≠ 0) {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := pt c 0, radius := R }
      (CentralConic.standardConic (R ^ 2 / 4) (R ^ 2 / 4 - c ^ 2) (by positivity) hβ) T)
    (i : Fin 3) :
    let a := R / 2
    let e := c / a
    let x := T.points i 0
    T.volume = a * |(3 - e ^ 2) * a + 2 * e * x| * Real.sqrt (3 - 4 * e * x / (a + e * x)) := by
  intro a e x
  let α := R ^ 2 / 4; let β := R ^ 2 / 4 - c ^ 2
  let D := CentralConic.standardConic α β (by positivity) hβ
  let S : EuclideanGeometry.Sphere Plane := { center := pt c 0, radius := R }
  have hF : D.IsFocus (pt c 0) := standardConic_isFocus (by positivity) hβ (by dsimp [α, β]; ring)
  have hD_α : D.alpha = α := standardConic_alpha (by positivity) hβ (by dsimp [α, β]; nlinarith)
  have hD_β : D.beta = β := standardConic_beta (by positivity) hβ (by dsimp [α, β]; nlinarith)
  have hD_a : D.semiMajor = a := by
    rw [D.semiMajor_def, hD_α]; dsimp [α, a]
    rw [show R ^ 2 / 4 = (R / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hD_c : D.center = 0 := CentralConic.standardConic_center _ _ _ _
  have hD_inv : D.invQuadForm = Matrix.of ![![α, 0], ![0, β]] :=
    standardConic_invQuadForm (by positivity) hβ
  have hD_q : D.quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] :=
    standardConic_quadForm (by positivity) hβ
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have he_eq : c = a * e := by dsimp [e]; field_simp [ha_pos.ne']
  have hR_eq : R = 2 * a := by dsimp [a]; ring
  let p := T.points i; let y := p 1
  have hpS : (x - c) ^ 2 + y ^ 2 = R ^ 2 := by
    have hm := T.mem_circumsphere i
    rw [((isInPonceletFamily_iff S D T).mp hT).1, EuclideanGeometry.mem_sphere] at hm
    have hsq := congr_arg (· ^ 2) hm
    rw [dist_sq_plane_eq] at hsq; simpa [S, p, x, y] using hsq
  have hF' : Equiv.pointReflection D.center (pt c 0) = pt (-c) 0 := by
    rw [hD_c]; apply plane_ext <;> simp [Equiv.pointReflection_apply]
  have hd1 : dist p (pt c 0) ^ 2 = 4 * a ^ 2 := by
    rw [dist_sq_plane_eq]; simp only [pt_apply_zero, pt_apply_one, sub_zero]
    change (x - c) ^ 2 + y ^ 2 = 4 * a ^ 2; rw [hpS, hR_eq]; ring
  have hd2 : dist p (pt (-c) 0) ^ 2 = 4 * a * (a + e * x) := by
    rw [dist_sq_plane_eq]; simp only [pt_apply_zero, pt_apply_one, sub_neg_eq_add, sub_zero]
    change (x + c) ^ 2 + y ^ 2 = 4 * a * (a + e * x)
    have h1 : (x + c) ^ 2 + y ^ 2 = (x - c) ^ 2 + y ^ 2 + 4 * c * x := by ring
    rw [h1, hpS, hR_eq, he_eq]; ring
  have haex_pos : 0 < a + e * x := by
    have hp_ne : p ≠ pt (-c) 0 := fun heq ↦ by
      have hsub := (isCircumscribed_iff T D).mp ((isInPonceletFamily_iff S D T).mp hT).2
      have hF'_is : D.IsFocus (pt (-c) 0) := hF' ▸ CentralConic.isFocus_pointReflection_center hF
      fin_cases i
      · exact focus_not_mem_of_isTangent hF'_is (sideline_two T ▸ hsub 2)
          (heq ▸ left_mem_affineSpan_pair _ _ _)
      · exact focus_not_mem_of_isTangent hF'_is (sideline_two T ▸ hsub 2)
          (heq ▸ right_mem_affineSpan_pair _ _ _)
      · exact focus_not_mem_of_isTangent hF'_is (sideline_one T ▸ hsub 1)
          (heq ▸ left_mem_affineSpan_pair _ _ _)
    have hpos : 0 < dist p (pt (-c) 0) ^ 2 := sq_pos_of_pos (dist_pos.mpr hp_ne)
    rw [hd2] at hpos; nlinarith
  have hP : quadEval2 D.invQuadForm (WithLp.ofLp (p - S.center)) -
      (dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p))) ^ 2 =
      -4 * a ^ 3 * ((3 - e ^ 2) * a + 2 * e * x) := by
    rw [hD_inv, hD_c, zero_sub, quadEval2_apply]
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply,
      pt_apply_zero, pt_apply_one, sub_zero]
    change (x - c) * (α * (x - c) + 0 * y) + y * (0 * (x - c) + β * y) -
        ((x - c) * -x + y * -y) ^ 2 = -4 * a ^ 3 * ((3 - e ^ 2) * a + 2 * e * x)
    have hy2 : y ^ 2 = R ^ 2 - (x - c) ^ 2 := by linarith
    have hdot : (x - c) * -x + y * -y = -(R ^ 2 + c * (x - c)) := by linarith
    rw [hdot, neg_sq]; dsimp [α, β]
    linear_combination (R ^ 2 / 4 - c ^ 2) * hy2 -
      (show (x - c) * (R ^ 2 / 4 * (x - c)) + (R ^ 2 / 4 - c ^ 2) * (R ^ 2 - (x - c) ^ 2) -
        (R ^ 2 + c * (x - c)) ^ 2 = -4 * a ^ 3 * ((3 - e ^ 2) * a + 2 * e * x) by
        rw [hR_eq, he_eq]; ring).symm
  have hE : D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) =
      (3 * a - e * x) * (a + e * x) := by
    rw [hD_β, hD_q, hD_c, sub_zero, quadEval2_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change β * (x * (α⁻¹ * x + 0 * y) + y * (0 * x + β⁻¹ * y) - 1) =
      (3 * a - e * x) * (a + e * x)
    have hy2 : y ^ 2 = R ^ 2 - (x - c) ^ 2 := by linarith
    have hα_ne : α ≠ 0 := by positivity
    have hβ_ne : β ≠ 0 := hβ
    have h1 : β * (x * (α⁻¹ * x + 0 * y) + y * (0 * x + β⁻¹ * y) - 1) =
        β / α * x ^ 2 + y ^ 2 - β := by field_simp [hα_ne, hβ_ne]; ring
    rw [h1, hy2]; dsimp [α, β]; rw [hR_eq, he_eq]; field_simp [ha_pos.ne']; ring
  have h3_eq : 3 - 4 * e * x / (a + e * x) = (3 * a - e * x) / (a + e * x) := by
    field_simp [haex_pos.ne']; ring
  have hsqrt : Real.sqrt ((3 * a - e * x) * (a + e * x)) / (a + e * x) =
      Real.sqrt ((3 * a - e * x) / (a + e * x)) := by
    have hE_pos : 0 < (3 * a - e * x) * (a + e * x) := by
      rw [← hE]
      exact (CentralConic.mem_exteriorRegion_iff D p).mp
        (poncelet_triangle_vertex_properties hT i).1
    have h3a_nn : 0 ≤ 3 * a - e * x := by nlinarith
    rw [Real.sqrt_mul h3a_nn, Real.sqrt_div h3a_nn]
    have hsq : Real.sqrt (a + e * x) ≠ 0 := (Real.sqrt_pos.mpr haex_pos).ne'
    field_simp [haex_pos.ne', hsq]; rw [Real.sq_sqrt haex_pos.le]
  have huniv := poncelet_volume_universal hT hF i
  dsimp only at huniv
  have habs4 : |-4 * a ^ 3| = 4 * a ^ 3 := by
    rw [show (-4 : ℝ) * a ^ 3 = -(4 * a ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [huniv, hF', hD_a, hP, hE, hd1, hd2, h3_eq, ← hsqrt, abs_mul, habs4]
  field_simp [ha_pos.ne', haex_pos.ne']

/-- Equation `eq:6.6`: explicit area formula for any triangle `T ∈ P(S, D)` with circumcenter at
the center `0` of `D = standardConic ((R^2+c^2)^2/(4R^2)) ((R^2-c^2)^2/(4R^2))`, in terms of the
`x`-coordinate of any vertex `T.points i`. -/
theorem poncelet_center_area_formula {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (hRc : R ≠ c)
    {T : Affine.Triangle ℝ Plane}
    (hT : IsInPonceletFamily { center := 0, radius := R }
      (CentralConic.standardConic ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2))
        ((R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2)) (by positivity)
        (div_ne_zero (pow_ne_zero 2 (fun h0 ↦ hRc (by nlinarith))) (by positivity))) T)
    (i : Fin 3) :
    let x := T.points i 0
    T.volume =
      |(R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)| *
        Real.sqrt ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
        (4 * R ^ 2 * ((R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2)) := by
  intro x
  let α := (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2)
  let β := (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2)
  have hα : 0 < α := by positivity
  have hβ_pos : 0 < β := div_pos (sq_pos_of_ne_zero (fun h0 ↦ hRc (by nlinarith))) (by positivity)
  let D := CentralConic.standardConic α β hα hβ_pos.ne'
  let S : EuclideanGeometry.Sphere Plane := { center := 0, radius := R }
  have hβα : β ≤ α := by
    dsimp [α, β]; rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith
  have hF : D.IsFocus (pt c 0) := standardConic_isFocus hα hβ_pos.ne' (by
    dsimp [α, β]; field_simp [hR.ne']; ring)
  have hD_α : D.alpha = α := standardConic_alpha hα hβ_pos.ne' hβα
  have hD_β : D.beta = β := standardConic_beta hα hβ_pos.ne' hβα
  have hD_a : D.semiMajor = (R ^ 2 + c ^ 2) / (2 * R) := by
    rw [D.semiMajor_def, hD_α]; dsimp [α]
    rw [show (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) = ((R ^ 2 + c ^ 2) / (2 * R)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hD_c : D.center = 0 := CentralConic.standardConic_center _ _ _ _
  have hD_inv : D.invQuadForm = Matrix.of ![![α, 0], ![0, β]] :=
    standardConic_invQuadForm hα hβ_pos.ne'
  have hD_q : D.quadForm = Matrix.of ![![α⁻¹, 0], ![0, β⁻¹]] :=
    standardConic_quadForm hα hβ_pos.ne'
  let p := T.points i; let y := p 1
  have hpS : x ^ 2 + y ^ 2 = R ^ 2 := by
    have hm := T.mem_circumsphere i
    rw [((isInPonceletFamily_iff S D T).mp hT).1, EuclideanGeometry.mem_sphere] at hm
    have hsq := congr_arg (· ^ 2) hm
    rw [dist_sq_plane_eq] at hsq; simpa [S, p, x, y] using hsq
  have hF' : Equiv.pointReflection D.center (pt c 0) = pt (-c) 0 := by
    rw [hD_c]; apply plane_ext <;> simp [Equiv.pointReflection_apply]
  have hd_prod : dist p (pt c 0) ^ 2 * dist p (pt (-c) 0) ^ 2 =
      (R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2 := by
    rw [dist_sq_plane_eq, dist_sq_plane_eq]
    simp only [pt_apply_zero, pt_apply_one, sub_neg_eq_add, sub_zero]
    change ((x - c) ^ 2 + y ^ 2) * ((x + c) ^ 2 + y ^ 2) = (R ^ 2 + c ^ 2) ^ 2 - 4 * c ^ 2 * x ^ 2
    have h1 : (x - c) ^ 2 + y ^ 2 = R ^ 2 + c ^ 2 - 2 * c * x := by linarith
    have h2 : (x + c) ^ 2 + y ^ 2 = R ^ 2 + c ^ 2 + 2 * c * x := by linarith
    rw [h1, h2]; ring
  have hP : quadEval2 D.invQuadForm (WithLp.ofLp (p - S.center)) -
      (dotProduct (WithLp.ofLp (p - S.center)) (WithLp.ofLp (D.center - p))) ^ 2 =
      ((R ^ 2 - c ^ 2) ^ 2 - 4 * (R ^ 4 - c ^ 2 * x ^ 2)) / 4 := by
    rw [hD_inv, hD_c, show S.center = 0 from rfl, sub_zero, zero_sub, quadEval2_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_two, WithLp.ofLp_neg, Pi.neg_apply]
    change x * (α * x + 0 * y) + y * (0 * x + β * y) - (x * -x + y * -y) ^ 2 = _
    have hy2 : y ^ 2 = R ^ 2 - x ^ 2 := by linarith
    have hdot : x * -x + y * -y = -R ^ 2 := by linarith
    rw [hdot, neg_sq]; dsimp [α, β]
    have h1 : x * ((R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) * x + 0 * y) +
        y * (0 * x + (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) * y) =
        (R ^ 2 + c ^ 2) ^ 2 / (4 * R ^ 2) * x ^ 2 + (R ^ 2 - c ^ 2) ^ 2 / (4 * R ^ 2) * y ^ 2 := by
      ring
    rw [h1, hy2]; field_simp [hR.ne']; ring
  have hE : D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) =
      ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
        (4 * R ^ 2 * (R ^ 2 + c ^ 2) ^ 2) := by
    rw [hD_β, hD_q, hD_c, sub_zero, quadEval2_apply]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change β * (x * (α⁻¹ * x + 0 * y) + y * (0 * x + β⁻¹ * y) - 1) = _
    have hy2 : y ^ 2 = R ^ 2 - x ^ 2 := by linarith
    have h1 : β * (x * (α⁻¹ * x + 0 * y) + y * (0 * x + β⁻¹ * y) - 1) =
        β / α * x ^ 2 + y ^ 2 - β := by field_simp [hα.ne', hβ_pos.ne']; ring
    rw [h1, hy2]; dsimp [α, β]; field_simp [hR.ne', show R ^ 2 + c ^ 2 ≠ 0 by positivity]; ring
  have hE_pos : 0 < D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1) :=
    (CentralConic.mem_exteriorRegion_iff D p).mp (poncelet_triangle_vertex_properties hT i).1
  have hrad_nn : 0 ≤ (R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2 := by
    rw [hE] at hE_pos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hE_pos |>.le
  have hsqrt : Real.sqrt (D.beta * (quadEval2 D.quadForm (WithLp.ofLp (p - D.center)) - 1)) =
      Real.sqrt ((R ^ 2 + c ^ 2) ^ 3 * (3 * R ^ 2 - c ^ 2) - 16 * R ^ 4 * c ^ 2 * x ^ 2) /
        (2 * R * (R ^ 2 + c ^ 2)) := by
    rw [hE, Real.sqrt_div hrad_nn,
      show 4 * R ^ 2 * (R ^ 2 + c ^ 2) ^ 2 = (2 * R * (R ^ 2 + c ^ 2)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have huniv := poncelet_volume_universal hT hF i
  dsimp only at huniv
  rw [huniv, hF', hD_a, hP, hsqrt, hd_prod, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  field_simp [hR.ne', show R ^ 2 + c ^ 2 ≠ 0 by positivity]; ring

end ExplicitAreaFormulas

end Papers.arxiv_2603_28822
