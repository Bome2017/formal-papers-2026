module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "The sad life
   of lattice triangles", arXiv:2602.23392, https://arxiv.org/abs/2602.23392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23392.MainTheorems

/-!
# Figures and Examples from "The Sad Life of Lattice Triangles"

Exact formalization of all nine lattice triangle examples and figures from Aebi and Cairns,
*"The sad life of lattice triangles"* (`arXiv:2602.23392`):

- `fig1Triangle`: vertices $O, (2, 0), (2, 3)$ — $H = (2, 0)$ is a lattice point while
  $F = (1, 3/2)$ and $G = (4/3, 1)$ are not.
- `fig2Triangle`: vertices $O, (12, 0), (12, 18)$ (dilation by $6$ of `fig1Triangle`) —
  $F = (6, 9), G = (8, 6), H = (12, 0)$ are all lattice points, area is $108$, side sums are
  even, and circumradius $3\sqrt{13}$ is not an integer.
- `example1Triangle n hn`: vertices $O, (2, 0), (n, n)$ for $n \ge 1$ — area is $n$ and
  circumcenter is $(1, n - 1)$.
- `fig3Triangle`: vertices $O, (4, 2), (1, 5)$ — Euler line $y = 7/3$ contains no lattice points.
- `example3Triangle`: vertices $O, (19, 17), (11, 23)$ — circumradius $13$ and area $125$ are
  integers and side sums are even, yet none of $F, G, H$ is a lattice point.
- `fig4Triangle`: vertices $O, (6, 0), (8, 4)$ — $F = (3, 4)$ and $H = (8, -4)$ are lattice
  points, circumradius $5$ and area $12$ are integers, side sums are even, yet $G = (14/3, 4/3)$
  is not a lattice point.
- `example5Triangle`: vertices $O, (2, 0), (1, 3)$ — $G = (1, 1)$ is a lattice point, side sums
  are even, and area $3$ is an integer, yet $F = (1, 4/3)$ is not a lattice point.
- `example6Triangle`: vertices $O, (3, 3), (3, 18)$ — $G = (2, 7)$ and $H = (21, 0)$ are lattice
  points, yet $F = (-15/2, 21/2)$ is not a lattice point.
- `example7Triangle`: vertices $O, (12, 6), (12, 18)$ — $G = (8, 8)$ and $H = (21, 0)$ are
  lattice points, side sums are even, and area $72$ is an integer, yet $F = (3/2, 12)$ is not a
  lattice point.

## Main declarations

- `Papers.«arxiv-2602.23392».fig1Triangle`, `Papers.«arxiv-2602.23392».fig1Triangle_right_angle`,
  `Papers.«arxiv-2602.23392».fig2Triangle`,
  `Papers.«arxiv-2602.23392».fig2Triangle_eq_dilateTriangle_fig1Triangle`,
  `Papers.«arxiv-2602.23392».example1Triangle`,
  `Papers.«arxiv-2602.23392».exists_latticeTriangle_volume_eq_pos`,
  `Papers.«arxiv-2602.23392».fig3Triangle`,
  `Papers.«arxiv-2602.23392».fig3Triangle_mem_eulerLine_not_isLatticePoint`,
  `Papers.«arxiv-2602.23392».example3Triangle`, `Papers.«arxiv-2602.23392».fig4Triangle`,
  `Papers.«arxiv-2602.23392».example5Triangle`,
  `Papers.«arxiv-2602.23392».not_forall_circumcenter_isLatticePoint_of_even_side_coord_sum`,
  `Papers.«arxiv-2602.23392».example6Triangle`, `Papers.«arxiv-2602.23392».example7Triangle`
-/

@[expose] public section

open AlgebraicGeometry EuclideanGeometry

namespace Papers.arxiv_2602_23392

private lemma origin_circumcenter_and_radius_sq
    {x₁ y₁ x₂ y₂ : ℤ} {hdet : x₁ * y₂ - x₂ * y₁ ≠ 0} (cx cy r2 : ℝ) (hr2 : 0 ≤ r2)
    (h0 : cx ^ 2 + cy ^ 2 = r2)
    (h1 : ((x₁ : ℝ) - cx) ^ 2 + ((y₁ : ℝ) - cy) ^ 2 = r2)
    (h2 : ((x₂ : ℝ) - cx) ^ 2 + ((y₂ : ℝ) - cy) ^ 2 = r2) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter = !₂[cx, cy] ∧
      (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumradius ^ 2 = r2 := by
  refine circumcenter_eq_of_dist_sq_eq _ !₂[cx, cy] r2 hr2 fun i ↦ ?_
  rw [dist_sq_plane_eq]
  fin_cases i
  · simp [h0]
  · simp [h1]
  · simp [h2]

private lemma origin_centroid_eq {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).centroid =
      !₂[((x₁ : ℝ) + x₂) / 3, ((y₁ : ℝ) + y₂) / 3] := by
  ext j
  rw [centroid_coord]
  fin_cases j <;> simp

private lemma origin_orthocenter_eq {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    {cx cy : ℝ} (hF : (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter = !₂[cx, cy]) :
    (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).orthocenter =
      !₂[(x₁ : ℝ) + x₂ - 2 * cx, (y₁ : ℝ) + y₂ - 2 * cy] := by
  rw [orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter,
    three_smul_centroid_eq_sum, hF]
  ext j
  fin_cases j <;> simp

private lemma vec2_int_eq (a b : ℤ) :
    (!₂[(a : ℝ), (b : ℝ)] : EuclideanSpace ℝ (Fin 2)) = intToEuclidean 2 ![a, b] := by
  ext j; fin_cases j <;> simp

private lemma not_isLatticePoint_vec2_0 {p : EuclideanSpace ℝ (Fin 2)} {v : ℝ} (a b : ℤ)
    (hb : b ≠ 0) (hndvd : ¬ b ∣ a) (hp : p = !₂[(a : ℝ) / (b : ℝ), v]) :
    ¬ IsLatticePoint p :=
  not_isLatticePoint_of_coord_ne_int 0 (not_int_of_eq_div hb hndvd (by simp [hp]))

private lemma not_isLatticePoint_vec2_1 {p : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (a b : ℤ)
    (hb : b ≠ 0) (hndvd : ¬ b ∣ a) (hp : p = !₂[u, (a : ℝ) / (b : ℝ)]) :
    ¬ IsLatticePoint p :=
  not_isLatticePoint_of_coord_ne_int 1 (not_int_of_eq_div hb hndvd (by simp [hp]))

/-! ### Figure 1: Right Lattice Triangle with Lattice Orthocenter Only -/

/-- Figure 1 lattice triangle with vertices `O = (0, 0)`, `v₁ = (2, 0)`, `v₂ = (2, 3)`. -/
noncomputable def fig1Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 2 0 2 3 (by decide)

/-- `fig1Triangle` is a lattice triangle. -/
theorem fig1Triangle_isLattice : IsLatticeTriangle fig1Triangle :=
  isLatticeTriangle_originLatticeTriangle 2 0 2 3 (by decide)

/-- `fig1Triangle` is a right triangle at vertex `v₁ = (2, 0)`. -/
theorem fig1Triangle_right_angle :
    inner ℝ (fig1Triangle.points 0 - fig1Triangle.points 1)
      (fig1Triangle.points 2 - fig1Triangle.points 1) = 0 := by
  simp [fig1Triangle, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    originLatticeTriangle_points, intToEuclidean_apply]

/-- Circumcenter of `fig1Triangle` is `(1, 3/2)` and is not a lattice point. -/
theorem fig1Triangle_circumcenter :
    fig1Triangle.circumcenter = !₂[1, (3 : ℝ) / 2] ∧
      ¬ IsLatticePoint fig1Triangle.circumcenter := by
  have hF : fig1Triangle.circumcenter = !₂[1, (3 : ℝ) / 2] :=
    (origin_circumcenter_and_radius_sq (hdet := (by decide : (2 : ℤ) * 3 - 2 * 0 ≠ 0))
      1 ((3 : ℝ) / 2) ((13 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact ⟨hF, not_isLatticePoint_vec2_1 3 2 (by decide) (by decide) hF⟩

/-- Centroid of `fig1Triangle` is `(4/3, 1)` and is not a lattice point. -/
theorem fig1Triangle_centroid :
    fig1Triangle.centroid = !₂[(4 : ℝ) / 3, 1] ∧ ¬ IsLatticePoint fig1Triangle.centroid := by
  have hG : fig1Triangle.centroid = !₂[(4 : ℝ) / 3, 1] := by
    rw [fig1Triangle, origin_centroid_eq]
    ext j; fin_cases j <;> norm_num
  exact ⟨hG, not_isLatticePoint_vec2_0 4 3 (by decide) (by decide) hG⟩

/-- Orthocenter of `fig1Triangle` is the vertex `(2, 0)`, which is a lattice point. -/
theorem fig1Triangle_orthocenter :
    fig1Triangle.orthocenter = intToEuclidean 2 ![2, 0] ∧
      IsLatticePoint fig1Triangle.orthocenter := by
  have hH : fig1Triangle.orthocenter = intToEuclidean 2 ![2, 0] := by
    rw [fig1Triangle, origin_orthocenter_eq _ fig1Triangle_circumcenter.1, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  exact ⟨hH, hH ▸ isLatticePoint_intToEuclidean ![2, 0]⟩

/-- Squared circumradius of `fig1Triangle` is `13 / 4` (corresponding to circumradius
`√13 / 2` in Figure 1). -/
theorem fig1Triangle_circumradius_sq :
    fig1Triangle.circumradius ^ 2 = 13 / 4 :=
  (origin_circumcenter_and_radius_sq (hdet := (by decide : (2 : ℤ) * 3 - 2 * 0 ≠ 0))
    1 ((3 : ℝ) / 2) ((13 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-- The circumcenter, centroid, and orthocenter of `fig1Triangle` lie on the Euler line
`3 * x + 2 * y = 6`. -/
theorem fig1Triangle_euler_line {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ({fig1Triangle.circumcenter, fig1Triangle.centroid,
      fig1Triangle.orthocenter} : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 * p 0 + 2 * p 1 = 6 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [fig1Triangle_circumcenter.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [fig1Triangle_centroid.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [fig1Triangle_orthocenter.1]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### Figure 2: Dilation by 6 Where All Three Centers Are Lattice Points -/

/-- Figure 2 lattice triangle with vertices `O = (0, 0)`, `v₁ = (12, 0)`, `v₂ = (12, 18)`. -/
noncomputable def fig2Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 12 0 12 18 (by decide)

/-- `fig2Triangle` is a lattice triangle. -/
theorem fig2Triangle_isLattice : IsLatticeTriangle fig2Triangle :=
  isLatticeTriangle_originLatticeTriangle 12 0 12 18 (by decide)

/-- `fig2Triangle` is obtained from `fig1Triangle` by dilating by `6`. -/
theorem fig2Triangle_eq_dilateTriangle_fig1Triangle :
    fig2Triangle = dilateTriangle fig1Triangle (by norm_num : (6 : ℝ) ≠ 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fig2Triangle, fig1Triangle, originLatticeTriangle_points, dilateTriangle_points,
      intToEuclidean_apply] <;>
    norm_num

/-- Circumcenter of `fig2Triangle` is `(6, 9)` and is a lattice point. -/
theorem fig2Triangle_circumcenter :
    fig2Triangle.circumcenter = intToEuclidean 2 ![6, 9] ∧
      IsLatticePoint fig2Triangle.circumcenter := by
  have hF0 : fig2Triangle.circumcenter = !₂[6, 9] :=
    (origin_circumcenter_and_radius_sq (hdet := (by decide : (12 : ℤ) * 18 - 12 * 0 ≠ 0))
      6 9 117 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hF : fig2Triangle.circumcenter = intToEuclidean 2 ![6, 9] :=
    hF0.trans (vec2_int_eq 6 9)
  exact ⟨hF, hF ▸ isLatticePoint_intToEuclidean ![6, 9]⟩

/-- Centroid of `fig2Triangle` is `(8, 6)` and is a lattice point. -/
theorem fig2Triangle_centroid :
    fig2Triangle.centroid = intToEuclidean 2 ![8, 6] ∧ IsLatticePoint fig2Triangle.centroid := by
  have hG : fig2Triangle.centroid = intToEuclidean 2 ![8, 6] := by
    rw [fig2Triangle, origin_centroid_eq, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  exact ⟨hG, hG ▸ isLatticePoint_intToEuclidean ![8, 6]⟩

/-- Orthocenter of `fig2Triangle` is `(12, 0)` and is a lattice point. -/
theorem fig2Triangle_orthocenter :
    fig2Triangle.orthocenter = intToEuclidean 2 ![12, 0] ∧
      IsLatticePoint fig2Triangle.orthocenter := by
  have hH : fig2Triangle.orthocenter = intToEuclidean 2 ![12, 0] := by
    have hF0 : (originLatticeTriangle 12 0 12 18 (by decide)).circumcenter = !₂[6, 9] :=
      (origin_circumcenter_and_radius_sq (hdet := (by decide : (12 : ℤ) * 18 - 12 * 0 ≠ 0))
        6 9 117 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    rw [fig2Triangle, origin_orthocenter_eq _ hF0, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  exact ⟨hH, hH ▸ isLatticePoint_intToEuclidean ![12, 0]⟩

/-- `fig2Triangle` has integer area `108`, even side-vector coordinate sums, and non-integer
circumradius `3 * √13`. -/
theorem fig2Triangle_invariants :
    fig2Triangle.volume = 108 ∧
      Even ((12 : ℤ) + 0) ∧ Even ((12 : ℤ) + 18) ∧ Even (((12 : ℤ) - 12) + (18 - 0)) ∧
      fig2Triangle.circumradius = 3 * √13 ∧
      ¬ ∃ R : ℤ, fig2Triangle.circumradius = (R : ℝ) := by
  have hvol : fig2Triangle.volume = 108 := by
    rw [fig2Triangle, volume_originLatticeTriangle]
    norm_num
  have hr2 : fig2Triangle.circumradius ^ 2 = 117 :=
    (origin_circumcenter_and_radius_sq (hdet := (by decide : (12 : ℤ) * 18 - 12 * 0 ≠ 0))
      6 9 117 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hrad : fig2Triangle.circumradius = 3 * √13 := by
    have hr_nonneg : 0 ≤ fig2Triangle.circumradius := Affine.Simplex.circumradius_nonneg _
    rw [← sq_eq_sq₀ hr_nonneg (by positivity)]
    calc fig2Triangle.circumradius ^ 2 = 117 := hr2
      _ = 9 * 13 := by norm_num
      _ = 3 ^ 2 * (√13) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = (3 * √13) ^ 2 := by ring
  refine ⟨hvol, ⟨6, by ring⟩, ⟨15, by ring⟩, ⟨9, by ring⟩, hrad, ?_⟩
  rintro ⟨R, hR⟩
  have hsq : R ^ 2 = 117 := by
    have hsqR : (R : ℝ) ^ 2 = (117 : ℝ) := by rw [← hR, hr2]
    exact_mod_cast hsqR
  rcases le_or_gt R 10 with hle | hgt
  · rcases le_or_gt R (-11) with hle' | hgt'
    · nlinarith
    · nlinarith
  · nlinarith

/-- The circumcenter, centroid, and orthocenter of `fig2Triangle` lie on the Euler line
`3 * x + 2 * y = 36`. -/
theorem fig2Triangle_euler_line {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ({fig2Triangle.circumcenter, fig2Triangle.centroid,
      fig2Triangle.orthocenter} : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 * p 0 + 2 * p 1 = 36 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [fig2Triangle_circumcenter.1]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [fig2Triangle_centroid.1]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [fig2Triangle_orthocenter.1]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### Example 1: Infinite Family of Area `n` with Lattice Circumcenter -/

/-- Example 1 lattice triangle with vertices `O = (0, 0)`, `(2, 0)`, and `(n, n)` for `n ≥ 1`. -/
noncomputable def example1Triangle (n : ℕ) (hn : 0 < n) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 2 0 (n : ℤ) (n : ℤ) (by omega)

/-- For every positive integer `n`, `example1Triangle n hn` is a lattice triangle of area `n`
whose circumcenter `(1, n - 1)` is a lattice point. -/
theorem example1Triangle_properties (n : ℕ) (hn : 0 < n) :
    IsLatticeTriangle (example1Triangle n hn) ∧
      (example1Triangle n hn).volume = (n : ℝ) ∧
      (example1Triangle n hn).circumcenter = intToEuclidean 2 ![1, (n : ℤ) - 1] ∧
      IsLatticePoint (example1Triangle n hn).circumcenter := by
  have hdet : (2 : ℤ) * (n : ℤ) - (n : ℤ) * 0 ≠ 0 := by omega
  have hvol : (example1Triangle n hn).volume = (n : ℝ) := by
    rw [example1Triangle, volume_originLatticeTriangle]
    have habs : |(2 : ℤ) * (n : ℤ) - (n : ℤ) * 0| = 2 * (n : ℤ) := by
      rw [abs_of_nonneg (by omega)]
      ring
    rw [habs]
    push_cast
    ring
  have hr2_nonneg : 0 ≤ (1 : ℝ) + (((n : ℤ) : ℝ) - 1) ^ 2 := by positivity
  have hF0 := (origin_circumcenter_and_radius_sq (hdet := hdet)
    1 (((n : ℤ) : ℝ) - 1) (1 + (((n : ℤ) : ℝ) - 1) ^ 2) hr2_nonneg
    (by ring) (by ring) (by ring)).1
  have hF : (example1Triangle n hn).circumcenter = intToEuclidean 2 ![1, (n : ℤ) - 1] := by
    rw [example1Triangle, hF0, ← vec2_int_eq]
    simp
  exact ⟨isLatticeTriangle_originLatticeTriangle 2 0 (n : ℤ) (n : ℤ) hdet, hvol, hF,
    hF ▸ isLatticePoint_intToEuclidean ![1, (n : ℤ) - 1]⟩

/-- For every positive integer `n`, there exists a lattice triangle of area `n` whose circumcenter
is a lattice point. -/
theorem exists_latticeTriangle_volume_eq_pos (n : ℕ) (hn : 0 < n) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧ T.volume = (n : ℝ) ∧ IsLatticePoint T.circumcenter :=
  let h := example1Triangle_properties n hn
  ⟨example1Triangle n hn, h.1, h.2.1, h.2.2.2⟩

/-! ### Example 2 (Figure 3): Euler Line Containing No Lattice Points -/

/-- Figure 3 lattice triangle with vertices `O = (0, 0)`, `v₁ = (4, 2)`, `v₂ = (1, 5)`. -/
noncomputable def fig3Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 4 2 1 5 (by decide)

/-- `fig3Triangle` is a lattice triangle with centroid `(5/3, 7/3)`, circumcenter `(4/3, 7/3)`,
and orthocenter `(7/3, 7/3)`. -/
theorem fig3Triangle_centers :
    IsLatticeTriangle fig3Triangle ∧
      fig3Triangle.centroid = !₂[(5 : ℝ) / 3, 7 / 3] ∧
      fig3Triangle.circumcenter = !₂[(4 : ℝ) / 3, 7 / 3] ∧
      fig3Triangle.orthocenter = !₂[(7 : ℝ) / 3, 7 / 3] := by
  have hF : fig3Triangle.circumcenter = !₂[(4 : ℝ) / 3, 7 / 3] :=
    (origin_circumcenter_and_radius_sq (hdet := (by decide : (4 : ℤ) * 5 - 1 * 2 ≠ 0))
      ((4 : ℝ) / 3) ((7 : ℝ) / 3) ((65 : ℝ) / 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hG : fig3Triangle.centroid = !₂[(5 : ℝ) / 3, 7 / 3] := by
    rw [fig3Triangle, origin_centroid_eq]
    ext j; fin_cases j <;> norm_num
  have hH : fig3Triangle.orthocenter = !₂[(7 : ℝ) / 3, 7 / 3] := by
    rw [fig3Triangle, origin_orthocenter_eq _ hF]
    ext j; fin_cases j <;> norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 4 2 1 5 (by decide), hG, hF, hH⟩

/-- Every point on the Euler line of `fig3Triangle` has second coordinate `7/3` and is therefore
not a lattice point. -/
theorem fig3Triangle_eulerLine_no_latticePoint (t : ℝ) :
    ¬ IsLatticePoint ((1 - t) • fig3Triangle.circumcenter + t • fig3Triangle.orthocenter) := by
  obtain ⟨_, _, hF, hH⟩ := fig3Triangle_centers
  refine not_isLatticePoint_of_coord_ne_int 1
    (not_int_of_eq_div (a := 7) (b := 3) (by decide) (by decide) ?_)
  rw [hF, hH]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Canonical `AffineSubspace` form of Figure 3: every point on the Euler line
`line[ℝ, fig3Triangle.circumcenter, fig3Triangle.orthocenter]` fails to be a lattice point. -/
theorem fig3Triangle_mem_eulerLine_not_isLatticePoint {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ line[ℝ, fig3Triangle.circumcenter, fig3Triangle.orthocenter]) :
    ¬ IsLatticePoint p := by
  have hmem : p -ᵥ fig3Triangle.circumcenter ∈
      (line[ℝ, fig3Triangle.circumcenter, fig3Triangle.orthocenter]).direction :=
    AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ _ _)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  simp only [vsub_eq_sub] at ht
  have hp_eq : p = (1 - (-t)) • fig3Triangle.circumcenter + (-t) • fig3Triangle.orthocenter := by
    calc p = (p - fig3Triangle.circumcenter) + fig3Triangle.circumcenter :=
          (sub_add_cancel _ _).symm
      _ = t • (fig3Triangle.circumcenter - fig3Triangle.orthocenter) +
          fig3Triangle.circumcenter := by rw [← ht]
      _ = (1 - (-t)) • fig3Triangle.circumcenter + (-t) • fig3Triangle.orthocenter := by module
  rw [hp_eq]
  exact fig3Triangle_eulerLine_no_latticePoint (-t)

/-- The circumcenter, centroid, and orthocenter of `fig3Triangle` lie on the horizontal Euler
line `y = 7 / 3`. -/
theorem fig3Triangle_euler_line {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ({fig3Triangle.circumcenter, fig3Triangle.centroid,
      fig3Triangle.orthocenter} : Set (EuclideanSpace ℝ (Fin 2)))) :
    p 1 = 7 / 3 := by
  obtain ⟨_, hG, hF, hH⟩ := fig3Triangle_centers
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [hF]; simp
  · rw [hG]; simp
  · rw [hH]; simp

/-! ### Example 3: Integer Circumradius and Area, Even Side Sums, No Lattice Centers -/

/-- Example 3 lattice triangle with vertices `O = (0, 0)`, `v₁ = (19, 17)`, `v₂ = (11, 23)`. -/
noncomputable def example3Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 19 17 11 23 (by decide)

/-- `example3Triangle` has circumcenter `(39/5, 52/5)`, centroid `(10, 40/3)`, orthocenter
`(72/5, 96/5)`, area `125`, circumradius `13`, even side sums, and no lattice centers. -/
theorem example3Triangle_properties :
    IsLatticeTriangle example3Triangle ∧
      example3Triangle.circumcenter = !₂[(39 : ℝ) / 5, 52 / 5] ∧
      example3Triangle.centroid = !₂[10, (40 : ℝ) / 3] ∧
      example3Triangle.orthocenter = !₂[(72 : ℝ) / 5, 96 / 5] ∧
      example3Triangle.volume = 125 ∧
      example3Triangle.circumradius = 13 ∧
      Even ((19 : ℤ) + 17) ∧ Even ((11 : ℤ) + 23) ∧ Even (((11 : ℤ) - 19) + (23 - 17)) ∧
      ¬ IsLatticePoint example3Triangle.circumcenter ∧
      ¬ IsLatticePoint example3Triangle.centroid ∧
      ¬ IsLatticePoint example3Triangle.orthocenter := by
  have hFR : example3Triangle.circumcenter = !₂[(39 : ℝ) / 5, 52 / 5] ∧
      example3Triangle.circumradius ^ 2 = 169 :=
    origin_circumcenter_and_radius_sq
      (hdet := (by decide : (19 : ℤ) * 23 - 11 * 17 ≠ 0))
      ((39 : ℝ) / 5) ((52 : ℝ) / 5) 169 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF := hFR.1
  have hR : example3Triangle.circumradius = 13 := by
    rw [← sq_eq_sq₀ (Affine.Simplex.circumradius_nonneg _) (by norm_num), hFR.2]
    norm_num
  have hG : example3Triangle.centroid = !₂[10, (40 : ℝ) / 3] := by
    rw [example3Triangle, origin_centroid_eq]
    ext j; fin_cases j <;> norm_num
  have hH : example3Triangle.orthocenter = !₂[(72 : ℝ) / 5, 96 / 5] := by
    rw [example3Triangle, origin_orthocenter_eq _ hF]
    ext j; fin_cases j <;> norm_num
  have hvol : example3Triangle.volume = 125 := by
    rw [example3Triangle, volume_originLatticeTriangle]
    norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 19 17 11 23 (by decide),
    hF, hG, hH, hvol, hR, ⟨18, by ring⟩, ⟨17, by ring⟩, ⟨-1, by ring⟩,
    not_isLatticePoint_vec2_0 39 5 (by decide) (by decide) hF,
    not_isLatticePoint_vec2_1 40 3 (by decide) (by decide) hG,
    not_isLatticePoint_vec2_0 72 5 (by decide) (by decide) hH⟩

/-! ### Example 4 (Figure 4): Lattice Circumcenter and Orthocenter, Non-Lattice Centroid -/

/-- Figure 4 lattice triangle with vertices `O = (0, 0)`, `v₁ = (6, 0)`, `v₂ = (8, 4)`. -/
noncomputable def fig4Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 6 0 8 4 (by decide)

/-- `fig4Triangle` has centroid `(14/3, 4/3)` (not a lattice point), circumcenter `(3, 4)` (a
lattice point), orthocenter `(8, -4)` (a lattice point), circumradius `5`, area `12`, and even
side-vector coordinate sums. -/
theorem fig4Triangle_properties :
    IsLatticeTriangle fig4Triangle ∧
      fig4Triangle.centroid = !₂[(14 : ℝ) / 3, 4 / 3] ∧
      ¬ IsLatticePoint fig4Triangle.centroid ∧
      fig4Triangle.circumcenter = intToEuclidean 2 ![3, 4] ∧
      IsLatticePoint fig4Triangle.circumcenter ∧
      fig4Triangle.orthocenter = intToEuclidean 2 ![8, -4] ∧
      IsLatticePoint fig4Triangle.orthocenter ∧
      fig4Triangle.circumradius = 5 ∧
      fig4Triangle.volume = 12 ∧
      Even ((6 : ℤ) + 0) ∧ Even ((8 : ℤ) + 4) ∧ Even (((8 : ℤ) - 6) + (4 - 0)) := by
  have hFR : fig4Triangle.circumcenter = !₂[3, 4] ∧ fig4Triangle.circumradius ^ 2 = 25 :=
    origin_circumcenter_and_radius_sq
      (hdet := (by decide : (6 : ℤ) * 4 - 8 * 0 ≠ 0))
      3 4 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF0 := hFR.1
  have hF : fig4Triangle.circumcenter = intToEuclidean 2 ![3, 4] :=
    hF0.trans (vec2_int_eq 3 4)
  have hR : fig4Triangle.circumradius = 5 := by
    rw [← sq_eq_sq₀ (Affine.Simplex.circumradius_nonneg _) (by norm_num), hFR.2]
    norm_num
  have hG : fig4Triangle.centroid = !₂[(14 : ℝ) / 3, 4 / 3] := by
    rw [fig4Triangle, origin_centroid_eq]
    ext j; fin_cases j <;> norm_num
  have hH : fig4Triangle.orthocenter = intToEuclidean 2 ![8, -4] := by
    rw [fig4Triangle, origin_orthocenter_eq _ hF0, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  have hvol : fig4Triangle.volume = 12 := by
    rw [fig4Triangle, volume_originLatticeTriangle]
    norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 6 0 8 4 (by decide),
    hG, not_isLatticePoint_vec2_0 14 3 (by decide) (by decide) hG,
    hF, hF ▸ isLatticePoint_intToEuclidean ![3, 4],
    hH, hH ▸ isLatticePoint_intToEuclidean ![8, -4],
    hR, hvol, ⟨3, by ring⟩, ⟨6, by ring⟩, ⟨3, by ring⟩⟩

/-- The circumcenter, centroid, and orthocenter of `fig4Triangle` lie on the Euler line
`8 * x + 5 * y = 44`. -/
theorem fig4Triangle_euler_line {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ ({fig4Triangle.circumcenter, fig4Triangle.centroid,
      fig4Triangle.orthocenter} : Set (EuclideanSpace ℝ (Fin 2)))) :
    8 * p 0 + 5 * p 1 = 44 := by
  obtain ⟨_, hG, _, hF, _, hH, _⟩ := fig4Triangle_properties
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [hF]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [hG]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [hH]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ### Examples 5–7: Counterexamples to Converses -/

/-- Example 5 lattice triangle with vertices `O = (0, 0)`, `v₁ = (2, 0)`, `v₂ = (1, 3)`. -/
noncomputable def example5Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 2 0 1 3 (by decide)

/-- `example5Triangle` has lattice centroid `(1, 1)`, even side sums, and integer area `3`, yet
its circumcenter `(1, 4/3)` is not a lattice point. -/
theorem example5Triangle_properties :
    IsLatticeTriangle example5Triangle ∧
      example5Triangle.centroid = intToEuclidean 2 ![1, 1] ∧
      IsLatticePoint example5Triangle.centroid ∧
      Even ((2 : ℤ) + 0) ∧ Even ((1 : ℤ) + 3) ∧ Even (((1 : ℤ) - 2) + (3 - 0)) ∧
      example5Triangle.volume = 3 ∧
      example5Triangle.circumcenter = !₂[1, (4 : ℝ) / 3] ∧
      ¬ IsLatticePoint example5Triangle.circumcenter := by
  have hF : example5Triangle.circumcenter = !₂[1, (4 : ℝ) / 3] :=
    (origin_circumcenter_and_radius_sq
      (hdet := (by decide : (2 : ℤ) * 3 - 1 * 0 ≠ 0))
      1 ((4 : ℝ) / 3) ((25 : ℝ) / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hG : example5Triangle.centroid = intToEuclidean 2 ![1, 1] := by
    rw [example5Triangle, origin_centroid_eq, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  have hvol : example5Triangle.volume = 3 := by
    rw [example5Triangle, volume_originLatticeTriangle]
    norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 2 0 1 3 (by decide),
    hG, hG ▸ isLatticePoint_intToEuclidean ![1, 1],
    ⟨1, by ring⟩, ⟨2, by ring⟩, ⟨1, by ring⟩, hvol, hF,
    not_isLatticePoint_vec2_1 4 3 (by decide) (by decide) hF⟩

/-- The converse of Theorem 2 is false: even side-vector coordinate sums (and integer area and a
lattice centroid) do not imply that the circumcenter of a lattice triangle is a lattice point. -/
theorem not_forall_circumcenter_isLatticePoint_of_even_side_coord_sum :
    ¬ (∀ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T →
      (∀ i j : Fin 3, ∃ m : ℤ, (T.points j 0 - T.points i 0) + (T.points j 1 - T.points i 1) =
        (2 * m : ℝ)) →
      IsLatticePoint T.circumcenter) := by
  intro hconv
  have hprop := example5Triangle_properties
  have hF_lat : IsLatticePoint example5Triangle.circumcenter := by
    refine hconv example5Triangle hprop.1 fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, example5Triangle, originLatticeTriangle_points]
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  exact hprop.2.2.2.2.2.2.2.2 hF_lat

/-- Example 6 lattice triangle with vertices `O = (0, 0)`, `v₁ = (3, 3)`, `v₂ = (3, 18)`. -/
noncomputable def example6Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 3 3 3 18 (by decide)

/-- `example6Triangle` has lattice centroid `(2, 7)` and lattice orthocenter `(21, 0)`, yet its
circumcenter `(-15/2, 21/2)` is not a lattice point. -/
theorem example6Triangle_properties :
    IsLatticeTriangle example6Triangle ∧
      example6Triangle.circumcenter = !₂[-(15 : ℝ) / 2, 21 / 2] ∧
      ¬ IsLatticePoint example6Triangle.circumcenter ∧
      example6Triangle.centroid = intToEuclidean 2 ![2, 7] ∧
      IsLatticePoint example6Triangle.centroid ∧
      example6Triangle.orthocenter = intToEuclidean 2 ![21, 0] ∧
      IsLatticePoint example6Triangle.orthocenter := by
  have hF : example6Triangle.circumcenter = !₂[-(15 : ℝ) / 2, 21 / 2] :=
    (origin_circumcenter_and_radius_sq
      (hdet := (by decide : (3 : ℤ) * 18 - 3 * 3 ≠ 0))
      (-(15 : ℝ) / 2) ((21 : ℝ) / 2) ((666 : ℝ) / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hG : example6Triangle.centroid = intToEuclidean 2 ![2, 7] := by
    rw [example6Triangle, origin_centroid_eq, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  have hH : example6Triangle.orthocenter = intToEuclidean 2 ![21, 0] := by
    rw [example6Triangle, origin_orthocenter_eq _ hF, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 3 3 3 18 (by decide),
    hF, not_isLatticePoint_vec2_0 (-15) 2 (by decide) (by decide) (by simpa using hF),
    hG, hG ▸ isLatticePoint_intToEuclidean ![2, 7],
    hH, hH ▸ isLatticePoint_intToEuclidean ![21, 0]⟩

/-- Example 7 lattice triangle with vertices `O = (0, 0)`, `v₁ = (12, 6)`, `v₂ = (12, 18)`. -/
noncomputable def example7Triangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  originLatticeTriangle 12 6 12 18 (by decide)

/-- `example7Triangle` has lattice centroid `(8, 8)`, lattice orthocenter `(21, 0)`, even side
sums, and integer area `72`, yet its circumcenter `(3/2, 12)` is not a lattice point. -/
theorem example7Triangle_properties :
    IsLatticeTriangle example7Triangle ∧
      example7Triangle.circumcenter = !₂[(3 : ℝ) / 2, 12] ∧
      ¬ IsLatticePoint example7Triangle.circumcenter ∧
      example7Triangle.centroid = intToEuclidean 2 ![8, 8] ∧
      IsLatticePoint example7Triangle.centroid ∧
      example7Triangle.orthocenter = intToEuclidean 2 ![21, 0] ∧
      IsLatticePoint example7Triangle.orthocenter ∧
      Even ((12 : ℤ) + 6) ∧ Even ((12 : ℤ) + 18) ∧ Even (((12 : ℤ) - 12) + (18 - 6)) ∧
      example7Triangle.volume = 72 := by
  have hF : example7Triangle.circumcenter = !₂[(3 : ℝ) / 2, 12] :=
    (origin_circumcenter_and_radius_sq
      (hdet := (by decide : (12 : ℤ) * 18 - 12 * 6 ≠ 0))
      ((3 : ℝ) / 2) 12 ((585 : ℝ) / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hG : example7Triangle.centroid = intToEuclidean 2 ![8, 8] := by
    rw [example7Triangle, origin_centroid_eq, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  have hH : example7Triangle.orthocenter = intToEuclidean 2 ![21, 0] := by
    rw [example7Triangle, origin_orthocenter_eq _ hF, ← vec2_int_eq]
    ext j; fin_cases j <;> norm_num
  have hvol : example7Triangle.volume = 72 := by
    rw [example7Triangle, volume_originLatticeTriangle]
    norm_num
  exact ⟨isLatticeTriangle_originLatticeTriangle 12 6 12 18 (by decide),
    hF, not_isLatticePoint_vec2_0 3 2 (by decide) (by decide) hF,
    hG, hG ▸ isLatticePoint_intToEuclidean ![8, 8],
    hH, hH ▸ isLatticePoint_intToEuclidean ![21, 0],
    ⟨9, by ring⟩, ⟨15, by ring⟩, ⟨6, by ring⟩, hvol⟩

end Papers.arxiv_2602_23392
