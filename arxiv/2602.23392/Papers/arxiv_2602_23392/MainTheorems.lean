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

public import Papers.arxiv_2602_23392.CircumcenterFormula

/-!
# Main Theorems on Lattice Triangle Centers

Formalization of the main theorems and corollaries of Aebi and Cairns, *"The sad life of lattice
triangles"* (`arXiv:2602.23392`):

1. **Modulo-3 GCD theorem**: If a lattice triangle with vertices $O, (x_1, y_1), (x_2, y_2)$ has
   both a lattice circumcenter $F$ and a lattice centroid $G$, then
   $3 \mid \gcd(x_1, y_1, x_2, y_2)$ (`dvd_three_gcd_of_circumcenter_and_centroid_isLatticePoint`).
2. **Gaussian-integer parity theorem**: If a lattice triangle with vertices
   $O, (x_1, y_1), (x_2, y_2)$ has a lattice circumcenter $F$, then $x_1 + y_1$ and $x_2 + y_2$
   are both even (`even_coord_sum_of_circumcenter_isLatticePoint`), proved via the
   cleared-denominator Gaussian-integer circumcenter identity and divisibility by
   $1 + i \in \mathbb{Z}[i]$.
3. **Integer-area corollary**: If the circumcenter $F$ of a lattice triangle $T$ is a lattice point,
   then the area of $T$ is an integer (`volume_int_of_circumcenter_isLatticePoint`).
4. **Integer-circumradius theorem**: If the orthocenter $H$ of a lattice triangle $T$ is a lattice
   point and its circumradius is an integer, then its circumcenter $F$ is a lattice point
   (`circumcenter_isLatticePoint_of_orthocenter_and_int_circumradius`).

## Main declarations

- `Papers.«arxiv-2602.23392».dist_sq_plane_eq`
- `Papers.«arxiv-2602.23392».dvd_three_coords_of_circumcenter_and_centroid_isLatticePoint`
- `Papers.«arxiv-2602.23392».dvd_three_gcd_of_circumcenter_and_centroid_isLatticePoint`
- `Papers.«arxiv-2602.23392».gcd_ne_one_of_circumcenter_and_centroid_isLatticePoint`
- `Papers.«arxiv-2602.23392».exists_dilate_three_of_circumcenter_and_centroid_isLatticePoint`
- `Papers.«arxiv-2602.23392».theorem2_proof_step_counterexample`
- `Papers.«arxiv-2602.23392».even_coord_sum_of_circumcenter_isLatticePoint`
- `Papers.«arxiv-2602.23392».even_side_coord_sum_of_circumcenter_isLatticePoint`
- `Papers.«arxiv-2602.23392».exists_int_two_mul_volume_of_isLatticeTriangle`
- `Papers.«arxiv-2602.23392».volume_int_of_circumcenter_isLatticePoint`
- `Papers.«arxiv-2602.23392».circumcenter_isLatticePoint_of_orthocenter_and_int_circumradius`
- `Papers.«arxiv-2602.23392».theorem1_nonvacuous_witness`
- `Papers.«arxiv-2602.23392».theorem2_and_corollary1_and_theorem3_nonvacuous_witness`
- `Papers.«arxiv-2602.23392».theorem2_nonvacuous_witness`
- `Papers.«arxiv-2602.23392».corollary1_nonvacuous_witness`
- `Papers.«arxiv-2602.23392».theorem3_nonvacuous_witness`
-/

@[expose] public section

open AlgebraicGeometry EuclideanGeometry
open scoped ComplexConjugate EuclideanGeometry

namespace Papers.arxiv_2602_23392

/-! ### Coordinate Distance, Rational Non-Integrality, and Origin-Anchored Reductions -/

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)` in Cartesian coordinates. -/
theorem dist_sq_plane_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]

/-- If a real number equals `a / b` for integers `a, b` with `b ≠ 0` and `¬ b ∣ a`, then it is not
an integer. -/
theorem not_int_of_eq_div {x : ℝ} {a b : ℤ} (hb : b ≠ 0) (hndvd : ¬ b ∣ a)
    (hx : x = (a : ℝ) / (b : ℝ)) : ∀ z : ℤ, x ≠ (z : ℝ) := by
  intro z hz
  apply hndvd
  refine ⟨z, ?_⟩
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hmul : (a : ℝ) = (b : ℝ) * (z : ℝ) := by
    calc (a : ℝ) = ((a : ℝ) / (b : ℝ)) * (b : ℝ) := (div_mul_cancel₀ _ hbR).symm
      _ = (z : ℝ) * (b : ℝ) := by rw [← hx, hz]
      _ = (b : ℝ) * (z : ℝ) := mul_comm _ _
  exact_mod_cast hmul

/-- Non-degeneracy of a triangle with vertices `0`, `(x₁, y₁)`, and `(x₂, y₂)` implies
`x₁ * y₂ - x₂ * y₁ ≠ 0`. -/
theorem det_ne_zero_of_origin_triangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂]) :
    x₁ * y₂ - x₂ * y₁ ≠ 0 := by
  have hind := (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent
    (T.points 0) (T.points 1) (T.points 2)).mpr
    (by convert T.independent; ext i; fin_cases i <;> rfl)
  rw [h0, h1, h2] at hind
  simp only [vsub_eq_sub, stdPlaneOrientation_areaForm_apply] at hind
  change ((intToEuclidean 2 ![x₁, y₁] 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) *
      (intToEuclidean 2 ![x₂, y₂] 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) -
    (intToEuclidean 2 ![x₁, y₁] 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1) *
      (intToEuclidean 2 ![x₂, y₂] 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0)) ≠ 0 at hind
  simp only [PiLp.zero_apply, sub_zero, intToEuclidean_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hind
  rw [mul_comm (y₁ : ℝ) x₂] at hind
  exact_mod_cast hind

/-- Two triangles with the same vertices `(0, 0)`, `(x₁, y₁)`, and `(x₂, y₂)` have identical
circumcenters. -/
theorem circumcenter_eq_originLatticeTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂])
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    T.circumcenter = (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter := by
  let T₀ := originLatticeTriangle x₁ y₁ x₂ y₂ hdet
  have hspan : affineSpan ℝ (Set.range T.points) = ⊤ :=
    (T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
  symm
  refine T.eq_circumcenter_of_dist_eq (r := T₀.circumradius)
    (hspan ▸ AffineSubspace.mem_top ℝ _ _) fun i ↦ ?_
  have hi : T.points i = T₀.points i := by
    fin_cases i
    · exact h0.trans (originLatticeTriangle_point_zero x₁ y₁ x₂ y₂ hdet).symm
    · exact h1.trans (originLatticeTriangle_point_one x₁ y₁ x₂ y₂ hdet).symm
    · exact h2.trans (originLatticeTriangle_point_two x₁ y₁ x₂ y₂ hdet).symm
  rw [hi]
  exact T₀.dist_circumcenter_eq_circumradius i

/-! ### Theorem 1: Modulo-3 Divisibility When Circumcenter and Centroid Are Lattice Points -/

private lemma mod_three_sq_sum_zero (a b : ZMod 3) (h : a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  revert a b h
  decide

private lemma dvd_three_of_two_mul_sq_sum_mul (x y : ℤ)
    (hx : (3 : ℤ) ∣ 2 * (x ^ 2 + y ^ 2) * x)
    (hy : (3 : ℤ) ∣ 2 * (x ^ 2 + y ^ 2) * y) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have hx' : ((2 * (x ^ 2 + y ^ 2) * x : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by simpa using hx)
  have hy' : ((2 * (x ^ 2 + y ^ 2) * y : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by simpa using hy)
  push_cast at hx' hy'
  set a : ZMod 3 := (x : ZMod 3)
  set b : ZMod 3 := (y : ZMod 3)
  have hzero : ∀ u v : ZMod 3, u * v = 0 → u = 0 ∨ v = 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hab : a = 0 ∧ b = 0 := by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact ⟨ha, hb⟩
      · have hsq : (0 : ZMod 3) ^ 2 + b ^ 2 = 0 := by
          have hmul : (2 * ((0 : ZMod 3) ^ 2 + b ^ 2)) * b = 0 := by
            simpa [a, b, ha] using hy'
          exact (hzero _ _ ((hzero _ _ hmul).resolve_right hb)).resolve_left h2
        exact ⟨ha, (mod_three_sq_sum_zero 0 b hsq).2⟩
    · have hsq : a ^ 2 + b ^ 2 = 0 := by
        have hmul : (2 * (a ^ 2 + b ^ 2)) * a = 0 := by simpa [a, b] using hx'
        exact (hzero _ _ ((hzero _ _ hmul).resolve_right ha)).resolve_left h2
      exact mod_three_sq_sum_zero a b hsq
  exact ⟨by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hab.1,
    by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hab.2⟩

/-- **Theorem 1 (coordinate divisibility)**: If for a lattice triangle with vertices `O`,
`(x₁, y₁)`, and `(x₂, y₂)`, both the circumcenter and the centroid are lattice points, then `3`
divides `x₁`, `y₁`, `x₂`, and `y₂`. -/
theorem dvd_three_coords_of_circumcenter_and_centroid_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂])
    (hF : IsLatticePoint T.circumcenter)
    (hG : IsLatticePoint T.centroid) :
    (3 : ℤ) ∣ x₁ ∧ (3 : ℤ) ∣ y₁ ∧ (3 : ℤ) ∣ x₂ ∧ (3 : ℤ) ∣ y₂ := by
  have h0' : T.points 0 = intToEuclidean 2 ![0, 0] := by
    rw [h0]; ext i; fin_cases i <;> simp
  have hcent := (centroid_isLatticePoint_iff T ![0, 0] ![x₁, y₁] ![x₂, y₂] h0' h1 h2).mp hG
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at hcent
  obtain ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩ := hcent
  obtain ⟨fx, fy, hfx, hfy⟩ := (isLatticePoint_iff_exists_int T.circumcenter).mp hF
  obtain ⟨hc0, hc1⟩ := two_mul_det_mul_circumcenter_coords h0
  rw [h1, h2, hfx] at hc0
  rw [h1, h2, hfy] at hc1
  simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  have hz0 : 2 * (x₁ * y₂ - x₂ * y₁) * fx =
      (x₁ ^ 2 + y₁ ^ 2) * y₂ - (x₂ ^ 2 + y₂ ^ 2) * y₁ := by exact_mod_cast hc0
  have hz1 : 2 * (x₁ * y₂ - x₂ * y₁) * fy =
      (x₂ ^ 2 + y₂ ^ 2) * x₁ - (x₁ ^ 2 + y₁ ^ 2) * x₂ := by exact_mod_cast hc1
  have hx₂ : x₂ = 3 * qx - x₁ := by linarith
  have hy₂ : y₂ = 3 * qy - y₁ := by linarith
  have hdiv_x : (3 : ℤ) ∣ 2 * (x₁ ^ 2 + y₁ ^ 2) * x₁ := by
    have hid : 2 * (x₁ ^ 2 + y₁ ^ 2) * x₁ =
        2 * (x₁ * y₂ - x₂ * y₁) * fy -
          3 * (3 * qx ^ 2 * x₁ - 3 * qx * x₁ ^ 2 + 3 * qy ^ 2 * x₁ -
            2 * qy * x₁ * y₁ - qx * y₁ ^ 2) := by
      rw [hz1, hx₂, hy₂]
      ring
    rw [hid]
    have hdet3 : (3 : ℤ) ∣ x₁ * y₂ - x₂ * y₁ := by
      refine ⟨x₁ * qy - qx * y₁, ?_⟩
      rw [hx₂, hy₂]
      ring
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdet3 2) fy)
      (dvd_mul_right 3 _)
  have hdiv_y : (3 : ℤ) ∣ 2 * (x₁ ^ 2 + y₁ ^ 2) * y₁ := by
    have hid : 2 * (x₁ ^ 2 + y₁ ^ 2) * y₁ =
        -(2 * (x₁ * y₂ - x₂ * y₁) * fx) -
          3 * (3 * qy ^ 2 * y₁ - 3 * qy * y₁ ^ 2 + 3 * qx ^ 2 * y₁ -
            2 * qx * x₁ * y₁ - qy * x₁ ^ 2) := by
      rw [hz0, hx₂, hy₂]
      ring
    rw [hid]
    have hdet3 : (3 : ℤ) ∣ x₁ * y₂ - x₂ * y₁ := by
      refine ⟨x₁ * qy - qx * y₁, ?_⟩
      rw [hx₂, hy₂]
      ring
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdet3 2) fx))
      (dvd_mul_right 3 _)
  obtain ⟨hx₁3, hy₁3⟩ := dvd_three_of_two_mul_sq_sum_mul x₁ y₁ hdiv_x hdiv_y
  have hx₂3 : (3 : ℤ) ∣ x₂ := by
    rw [hx₂]
    exact dvd_sub (dvd_mul_right 3 qx) hx₁3
  have hy₂3 : (3 : ℤ) ∣ y₂ := by
    rw [hy₂]
    exact dvd_sub (dvd_mul_right 3 qy) hy₁3
  exact ⟨hx₁3, hy₁3, hx₂3, hy₂3⟩

/-- **Theorem 1**: If for the lattice triangle with vertices `O`, `(x₁, y₁)`, and `(x₂, y₂)`,
the circumcenter and the centroid are both lattice points, then `gcd(x₁, y₁, x₂, y₂)` is a
multiple of `3`. -/
theorem dvd_three_gcd_of_circumcenter_and_centroid_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂])
    (hF : IsLatticePoint T.circumcenter)
    (hG : IsLatticePoint T.centroid) :
    3 ∣ Nat.gcd (Nat.gcd x₁.natAbs y₁.natAbs) (Nat.gcd x₂.natAbs y₂.natAbs) := by
  obtain ⟨hx₁, hy₁, hx₂, hy₂⟩ :=
    dvd_three_coords_of_circumcenter_and_centroid_isLatticePoint h0 h1 h2 hF hG
  have hx₁' : 3 ∣ x₁.natAbs := Int.ofNat_dvd_left.mp (by simpa using hx₁)
  have hy₁' : 3 ∣ y₁.natAbs := Int.ofNat_dvd_left.mp (by simpa using hy₁)
  have hx₂' : 3 ∣ x₂.natAbs := Int.ofNat_dvd_left.mp (by simpa using hx₂)
  have hy₂' : 3 ∣ y₂.natAbs := Int.ofNat_dvd_left.mp (by simpa using hy₂)
  exact Nat.dvd_gcd (Nat.dvd_gcd hx₁' hy₁') (Nat.dvd_gcd hx₂' hy₂')

/-- Specialization of Theorem 1 to `originLatticeTriangle x₁ y₁ x₂ y₂ hdet`. -/
theorem dvd_three_gcd_originLatticeTriangle {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hF : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter)
    (hG : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).centroid) :
    3 ∣ Nat.gcd (Nat.gcd x₁.natAbs y₁.natAbs) (Nat.gcd x₂.natAbs y₂.natAbs) :=
  dvd_three_gcd_of_circumcenter_and_centroid_isLatticePoint
    (originLatticeTriangle_point_zero x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_one x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_two x₁ y₁ x₂ y₂ hdet) hF hG

/-- Negative answer to the motivating coprimality question preceding Theorem 1: if the
circumcenter and centroid of `originLatticeTriangle x₁ y₁ x₂ y₂ hdet` are both lattice points, then
`gcd(x₁, y₁, x₂, y₂) ≠ 1`. -/
theorem gcd_ne_one_of_circumcenter_and_centroid_isLatticePoint
    {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hF : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter)
    (hG : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).centroid) :
    Nat.gcd (Nat.gcd x₁.natAbs y₁.natAbs) (Nat.gcd x₂.natAbs y₂.natAbs) ≠ 1 := by
  have hdvd := dvd_three_gcd_originLatticeTriangle hdet hF hG
  intro h1
  rw [h1] at hdvd
  exact absurd hdvd (by decide)

/-- Every lattice triangle with vertices `O`, `(x₁, y₁)`, and `(x₂, y₂)` whose circumcenter and
centroid are both lattice points is a dilation by `3` of a lattice triangle `T₀`. -/
theorem exists_dilate_three_of_circumcenter_and_centroid_isLatticePoint
    {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hF : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter)
    (hG : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).centroid) :
    ∃ T₀ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T₀ ∧
      (∀ i : Fin 3, (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points i =
        (dilateTriangle T₀ (by norm_num : (3 : ℝ) ≠ 0)).points i) ∧
      (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter =
        (dilateTriangle T₀ (by norm_num : (3 : ℝ) ≠ 0)).circumcenter := by
  obtain ⟨⟨a₁, hx₁⟩, ⟨b₁, hy₁⟩, ⟨a₂, hx₂⟩, ⟨b₂, hy₂⟩⟩ :=
    dvd_three_coords_of_circumcenter_and_centroid_isLatticePoint
      (originLatticeTriangle_point_zero x₁ y₁ x₂ y₂ hdet)
      (originLatticeTriangle_point_one x₁ y₁ x₂ y₂ hdet)
      (originLatticeTriangle_point_two x₁ y₁ x₂ y₂ hdet) hF hG
  have hdet₀ : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro h0
    apply hdet
    have hid : x₁ * y₂ - x₂ * y₁ = 9 * (a₁ * b₂ - a₂ * b₁) := by
      rw [hx₁, hy₁, hx₂, hy₂]
      ring
    rw [hid, h0, mul_zero]
  let T₀ := originLatticeTriangle a₁ b₁ a₂ b₂ hdet₀
  have hpts : ∀ i : Fin 3,
      (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).points i =
        (dilateTriangle T₀ (by norm_num : (3 : ℝ) ≠ 0)).points i := by
    intro i
    fin_cases i
    · ext j; fin_cases j <;> simp [T₀]
    · ext j; fin_cases j
      · change (x₁ : ℝ) = 3 * (a₁ : ℝ); exact_mod_cast hx₁
      · change (y₁ : ℝ) = 3 * (b₁ : ℝ); exact_mod_cast hy₁
    · ext j; fin_cases j
      · change (x₂ : ℝ) = 3 * (a₂ : ℝ); exact_mod_cast hx₂
      · change (y₂ : ℝ) = 3 * (b₂ : ℝ); exact_mod_cast hy₂
  refine ⟨T₀, isLatticeTriangle_originLatticeTriangle a₁ b₁ a₂ b₂ hdet₀, hpts, ?_⟩
  exact congrArg Affine.Simplex.circumcenter (Affine.Simplex.ext hpts)

/-! ### Gaussian-Integer Parity and Theorem 2 -/

/-- Parity homomorphism `σ(w) = (w.re + w.im) mod 2` on Gaussian integers `ℤ[i]`. -/
def gaussianParity (w : GaussianInt) : ZMod 2 :=
  ((w.re + w.im : ℤ) : ZMod 2)

/-- Definitional unfolding of `gaussianParity`. -/
theorem gaussianParity_def (w : GaussianInt) :
    gaussianParity w = ((w.re + w.im : ℤ) : ZMod 2) := rfl

/-- `gaussianParity w = 0` if and only if `Even (w.re + w.im)`. -/
theorem gaussianParity_eq_zero_iff (w : GaussianInt) :
    gaussianParity w = 0 ↔ Even (w.re + w.im) := by
  rw [gaussianParity_def, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_num

/-- `gaussianParity` is additive. -/
theorem gaussianParity_add (u v : GaussianInt) :
    gaussianParity (u + v) = gaussianParity u + gaussianParity v := by
  simp only [gaussianParity_def, Zsqrtd.re_add, Zsqrtd.im_add]
  push_cast
  ring

/-- `gaussianParity` respects negation. -/
theorem gaussianParity_neg (u : GaussianInt) :
    gaussianParity (-u) = -gaussianParity u := by
  simp only [gaussianParity_def, Zsqrtd.re_neg, Zsqrtd.im_neg]
  push_cast
  ring

/-- `gaussianParity` respects subtraction. -/
theorem gaussianParity_sub (u v : GaussianInt) :
    gaussianParity (u - v) = gaussianParity u - gaussianParity v := by
  simp only [gaussianParity_def, Zsqrtd.re_sub, Zsqrtd.im_sub]
  push_cast
  ring

/-- `gaussianParity` is invariant under complex conjugation `star`. -/
@[simp] theorem gaussianParity_star (u : GaussianInt) :
    gaussianParity (star u) = gaussianParity u := by
  have hsub_add : ∀ a b : ZMod 2, a - b = a + b := by decide
  change (((u.re : ℤ) + (-u.im : ℤ) : ℤ) : ZMod 2) = (((u.re : ℤ) + u.im : ℤ) : ZMod 2)
  push_cast
  rw [← sub_eq_add_neg, hsub_add]

/-- The Gaussian prime `1 + i : GaussianInt`. -/
def onePlusI : GaussianInt := ⟨1, 1⟩

/-- The conjugate Gaussian prime `1 - i : GaussianInt`. -/
def oneMinusI : GaussianInt := ⟨1, -1⟩

/-- `onePlusI` is nonzero in `GaussianInt`. -/
theorem onePlusI_ne_zero : onePlusI ≠ 0 := by decide

/-- `(1 + i) * (1 - i) = 2` in `GaussianInt`. -/
theorem onePlusI_mul_oneMinusI : onePlusI * oneMinusI = (2 : GaussianInt) := by
  ext <;> simp [onePlusI, oneMinusI]

/-- `2 = -i * (1 + i)^2` in `GaussianInt`. -/
theorem two_eq_neg_I_mul_onePlusI_sq :
    (2 : GaussianInt) = -⟨0, 1⟩ * onePlusI ^ 2 := by
  ext <;> simp [onePlusI, sq]

/-- `1 + i` divides `w : GaussianInt` if and only if `Even (w.re + w.im)`. -/
theorem onePlusI_dvd_iff (w : GaussianInt) :
    onePlusI ∣ w ↔ Even (w.re + w.im) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.re, ?_⟩
    simp only [onePlusI, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, w.im - k⟩, ?_⟩
    ext
    · simp only [onePlusI, Zsqrtd.re_mul]
      linarith
    · simp only [onePlusI, Zsqrtd.im_mul]
      linarith

/-- `1 - i` divides `w : GaussianInt` if and only if `Even (w.re + w.im)`. -/
theorem oneMinusI_dvd_iff (w : GaussianInt) :
    oneMinusI ∣ w ↔ Even (w.re + w.im) := by
  rw [← onePlusI_dvd_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨0, -1⟩ * z, ?_⟩
    rw [← mul_assoc]
    ext <;> simp [onePlusI, oneMinusI]
  · rintro ⟨z, rfl⟩
    refine ⟨⟨0, 1⟩ * z, ?_⟩
    rw [← mul_assoc]
    ext <;> simp [onePlusI, oneMinusI]

/-- Euclid's lemma for `1 + i` in `GaussianInt`: if `(1 + i) ∣ u * v`, then `(1 + i) ∣ u` or
`(1 + i) ∣ v`. -/
theorem onePlusI_dvd_mul {u v : GaussianInt} (h : onePlusI ∣ u * v) :
    onePlusI ∣ u ∨ onePlusI ∣ v := by
  rw [onePlusI_dvd_iff] at h
  have hid : (u * v).re + (u * v).im =
      (u.re + u.im) * (v.re + v.im) - 2 * u.im * v.im := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hid] at h
  have hev2 : Even (2 * u.im * v.im) := ⟨u.im * v.im, by ring⟩
  have hmul : Even ((u.re + u.im) * (v.re + v.im)) := by
    have hadd : (u.re + u.im) * (v.re + v.im) =
        ((u.re + u.im) * (v.re + v.im) - 2 * u.im * v.im) + 2 * u.im * v.im := by ring
    rw [hadd]
    exact h.add hev2
  rw [onePlusI_dvd_iff, onePlusI_dvd_iff]
  exact Int.even_mul.mp hmul

/-- If `2 ∣ u * v` in `GaussianInt` and `(1 + i) ∤ v`, then `2 ∣ u` in `GaussianInt`. -/
theorem two_dvd_left_of_not_onePlusI_dvd {u v : GaussianInt}
    (h2 : (2 : GaussianInt) ∣ u * v) (hnv : ¬ onePlusI ∣ v) :
    (2 : GaussianInt) ∣ u := by
  have h1 : onePlusI ∣ u * v :=
    dvd_trans ⟨oneMinusI, onePlusI_mul_oneMinusI.symm⟩ h2
  obtain ⟨u', rfl⟩ := (onePlusI_dvd_mul h1).resolve_right hnv
  obtain ⟨q, hq⟩ := h2
  have hq' : onePlusI * (-⟨0, 1⟩ * onePlusI * q) = onePlusI * (u' * v) := by
    calc onePlusI * (-⟨0, 1⟩ * onePlusI * q)
        = (-⟨0, 1⟩ * onePlusI ^ 2) * q := by ring
      _ = (2 : GaussianInt) * q := by rw [← two_eq_neg_I_mul_onePlusI_sq]
      _ = (onePlusI * u') * v := hq.symm
      _ = onePlusI * (u' * v) := by ring
  have hcancel : -⟨0, 1⟩ * onePlusI * q = u' * v :=
    mul_left_cancel₀ onePlusI_ne_zero hq'
  have h1' : onePlusI ∣ u' * v := ⟨-⟨0, 1⟩ * q, by rw [← hcancel]; ring⟩
  obtain ⟨u'', rfl⟩ := (onePlusI_dvd_mul h1').resolve_right hnv
  refine ⟨⟨0, 1⟩ * u'', ?_⟩
  calc onePlusI * (onePlusI * u'')
      = (-⟨0, 1⟩ * onePlusI ^ 2) * (⟨0, 1⟩ * u'') := by
        have hi2 : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
        calc onePlusI * (onePlusI * u'')
            = -(-1) * (onePlusI ^ 2 * u'') := by ring
          _ = -(⟨0, 1⟩ * ⟨0, 1⟩) * (onePlusI ^ 2 * u'') := by rw [hi2]
          _ = (-⟨0, 1⟩ * onePlusI ^ 2) * (⟨0, 1⟩ * u'') := by ring
    _ = (2 : GaussianInt) * (⟨0, 1⟩ * u'') := by rw [← two_eq_neg_I_mul_onePlusI_sq]

/-- Counterexample in `GaussianInt` to the intermediate divisibility deduction in the proof of
Theorem 2: for `v'₁ = 1 + i`, the integer coordinates `(1, 1)` are not both even, and both
`1 + i` and `1 - i` divide `v'₁` (since `1 - i = -i * (1 + i)` are associates), yet `2` does not
divide `v'₁` in `GaussianInt`. -/
theorem theorem2_proof_step_counterexample :
    ∃ v'₁ : GaussianInt,
      ¬ ((2 : ℤ) ∣ v'₁.re ∧ (2 : ℤ) ∣ v'₁.im) ∧
      onePlusI ∣ v'₁ ∧
      oneMinusI ∣ v'₁ ∧
      ¬ ((2 : GaussianInt) ∣ v'₁) := by
  refine ⟨onePlusI, ?_, dvd_rfl, ⟨⟨0, 1⟩, ?_⟩, ?_⟩
  · decide
  · ext <;> simp [onePlusI, oneMinusI]
  · rintro ⟨q, hq⟩
    have hre := congrArg Zsqrtd.re hq
    simp only [onePlusI, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat] at hre
    omega

/-- Factor out the largest power of `2` from a nonzero pair of integers `(x, y)`. -/
private lemma exists_pow_two_mul_not_both_even (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ (k : ℕ) (x' y' : ℤ), x = 2 ^ k * x' ∧ y = 2 ^ k * y' ∧ ¬ ((2 : ℤ) ∣ x' ∧ (2 : ℤ) ∣ y') := by
  induction hn : x.natAbs + y.natAbs using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hev : (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y
    · obtain ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩ := hev
      have hx₁y₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
        rcases hxy with hx | hy
        · exact Or.inl (fun h ↦ hx (by simp [h]))
        · exact Or.inr (fun h ↦ hy (by simp [h]))
      have hlt : x₁.natAbs + y₁.natAbs < n := by
        rw [← hn]
        have hpos : 0 < x₁.natAbs + y₁.natAbs := by
          rcases hx₁y₁ with h | h <;> omega
        simp only [Int.natAbs_mul]
        norm_num
        omega
      obtain ⟨k, x', y', hx', hy', hnot⟩ := ih _ hlt x₁ y₁ hx₁y₁ rfl
      refine ⟨k + 1, x', y', ?_, ?_, hnot⟩
      · rw [hx']; ring
      · rw [hy']; ring
    · exact ⟨0, x, y, by simp, by simp, hev⟩

/-- Cleared-denominator circumcenter identity in `GaussianInt` when `T.points 0 = 0` and
`T.circumcenter` is a lattice point. -/
theorem two_mul_I_mul_det_mul_circumcenter_gaussianInt
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂])
    {Fg : GaussianInt} (hF : planeToComplexL2 T.circumcenter = (Fg : ℂ)) :
    (2 : GaussianInt) * ⟨0, 1⟩ * ⟨x₂ * y₁ - x₁ * y₂, 0⟩ * Fg =
      (⟨x₁, y₁⟩ : GaussianInt) * ⟨x₂, y₂⟩ *
        (star (⟨x₂, y₂⟩ : GaussianInt) - star (⟨x₁, y₁⟩ : GaussianInt)) := by
  apply GaussianInt.toComplex_injective
  have heq := two_mul_I_mul_det_mul_circumcenter_eq h0
  have hv₁ : planeToComplexL2 (T.points 1) = ((⟨x₁, y₁⟩ : GaussianInt) : ℂ) := by
    rw [h1, planeToComplexL2_apply]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      GaussianInt.toComplex_def₂]
  have hv₂ : planeToComplexL2 (T.points 2) = ((⟨x₂, y₂⟩ : GaussianInt) : ℂ) := by
    rw [h2, planeToComplexL2_apply]
    simp only [intToEuclidean_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      GaussianInt.toComplex_def₂]
  have hp10 : (T.points 1 0 : ℂ) = (x₁ : ℂ) := by
    rw [h1]; simp [intToEuclidean_apply]
  have hp11 : (T.points 1 1 : ℂ) = (y₁ : ℂ) := by
    rw [h1]; simp [intToEuclidean_apply]
  have hp20 : (T.points 2 0 : ℂ) = (x₂ : ℂ) := by
    rw [h2]; simp [intToEuclidean_apply]
  have hp21 : (T.points 2 1 : ℂ) = (y₂ : ℂ) := by
    rw [h2]; simp [intToEuclidean_apply]
  rw [hv₁, hv₂, hF, hp10, hp11, hp20, hp21] at heq
  simp only [map_mul, map_sub, GaussianInt.toComplex_def] at heq ⊢
  apply Complex.ext
  · have hre := congrArg Complex.re heq
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
      Complex.intCast_im, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_star,
      Zsqrtd.im_star] at hre ⊢
    push_cast at hre ⊢
    ring_nf at hre ⊢
    exact hre
  · have him := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re,
      Complex.intCast_im, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_star,
      Zsqrtd.im_star] at him ⊢
    push_cast at him ⊢
    ring_nf at him ⊢
    exact him

private lemma pow_two_gaussianInt (k : ℕ) : (2 : GaussianInt) ^ k = ⟨(2 : ℤ) ^ k, 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp [Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; ring
    · simp [Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]

private lemma theorem2_odd_case_absurd (x₁ y₁ x₂ y₂ : ℤ) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hF : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter)
    (heven : Even (x₁ + y₁)) (hodd : ¬ Even (x₂ + y₂)) : False := by
  let T := originLatticeTriangle x₁ y₁ x₂ y₂ hdet
  obtain ⟨Fg, hFg⟩ := (isLatticePoint_iff_exists_gaussianInt T.circumcenter).mp hF
  have hgi := two_mul_I_mul_det_mul_circumcenter_gaussianInt
    (originLatticeTriangle_point_zero x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_one x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_two x₁ y₁ x₂ y₂ hdet) hFg
  have hxy₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hdet (by simp [h.1, h.2])
  obtain ⟨k, x'₁, y'₁, hx₁, hy₁, hnot⟩ := exists_pow_two_mul_not_both_even x₁ y₁ hxy₁
  set v'₁ : GaussianInt := ⟨x'₁, y'₁⟩
  set v₂ : GaussianInt := ⟨x₂, y₂⟩
  set v₁ : GaussianInt := ⟨x₁, y₁⟩
  have h2k : (2 : GaussianInt) ^ k = ⟨(2 : ℤ) ^ k, 0⟩ := pow_two_gaussianInt k
  have hv₁_eq : v₁ = (2 : GaussianInt) ^ k * v'₁ := by
    rw [h2k]
    ext <;> simp [v₁, v'₁, hx₁, hy₁]
  have hdet_eq : (⟨x₂ * y₁ - x₁ * y₂, 0⟩ : GaussianInt) =
      (2 : GaussianInt) ^ k * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩ := by
    rw [h2k]
    ext
    · simp only [Zsqrtd.re_mul, mul_zero, add_zero]
      rw [hx₁, hy₁]
      ring
    · simp
  have h2k_ne : (2 : GaussianInt) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hgi' : (2 : GaussianInt) ^ k *
      ((2 : GaussianInt) * ⟨0, 1⟩ * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩ * Fg) =
      (2 : GaussianInt) ^ k * (v'₁ * (v₂ * (star v₂ - star v₁))) := by
    calc (2 : GaussianInt) ^ k *
          ((2 : GaussianInt) * ⟨0, 1⟩ * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩ * Fg)
        = (2 : GaussianInt) * ⟨0, 1⟩ *
            ((2 : GaussianInt) ^ k * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩) * Fg := by ring
      _ = (2 : GaussianInt) * ⟨0, 1⟩ * ⟨x₂ * y₁ - x₁ * y₂, 0⟩ * Fg := by rw [← hdet_eq]
      _ = v₁ * v₂ * (star v₂ - star v₁) := hgi
      _ = ((2 : GaussianInt) ^ k * v'₁) * v₂ * (star v₂ - star v₁) := by rw [hv₁_eq]
      _ = (2 : GaussianInt) ^ k * (v'₁ * (v₂ * (star v₂ - star v₁))) := by ring
  have hred : (2 : GaussianInt) * ⟨0, 1⟩ * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩ * Fg =
      v'₁ * (v₂ * (star v₂ - star v₁)) := mul_left_cancel₀ h2k_ne hgi'
  have h2dvd : (2 : GaussianInt) ∣ v'₁ * (v₂ * (star v₂ - star v₁)) :=
    ⟨⟨0, 1⟩ * ⟨x₂ * y'₁ - x'₁ * y₂, 0⟩ * Fg, by rw [← hred]; ring⟩
  have hnv₂ : ¬ onePlusI ∣ v₂ := by
    rw [onePlusI_dvd_iff]
    exact hodd
  have hndiff : ¬ onePlusI ∣ (star v₂ - star v₁) := by
    rw [onePlusI_dvd_iff]
    have hre : (star v₂ - star v₁).re = x₂ - x₁ := rfl
    have him : (star v₂ - star v₁).im = -y₂ - -y₁ := rfl
    rw [hre, him]
    have hid : (x₂ - x₁) + (-y₂ - -y₁) = (x₂ + y₂) - (x₁ + y₁) + 2 * (y₁ - y₂) := by ring
    rw [hid]
    intro hsub
    apply hodd
    have hadd : x₂ + y₂ =
        ((x₂ + y₂) - (x₁ + y₁) + 2 * (y₁ - y₂)) + (x₁ + y₁) - 2 * (y₁ - y₂) := by ring
    rw [hadd]
    exact (hsub.add heven).sub ⟨y₁ - y₂, by ring⟩
  have hnprod : ¬ onePlusI ∣ v₂ * (star v₂ - star v₁) :=
    fun h ↦ (onePlusI_dvd_mul h).elim hnv₂ hndiff
  obtain ⟨q, hq⟩ := two_dvd_left_of_not_onePlusI_dvd h2dvd hnprod
  apply hnot
  refine ⟨⟨q.re, ?_⟩, ⟨q.im, ?_⟩⟩
  · have := congrArg Zsqrtd.re hq
    simpa [v'₁] using this
  · have := congrArg Zsqrtd.im hq
    simpa [v'₁] using this

/-- **Theorem 2**: For a lattice triangle `T` with vertices `O`, `(x₁, y₁)`, and `(x₂, y₂)`, if the
circumcenter `F` of `T` is a lattice point, then `x₁ + y₁` and `x₂ + y₂` are both even. -/
theorem even_coord_sum_of_circumcenter_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {x₁ y₁ x₂ y₂ : ℤ}
    (h0 : T.points 0 = 0)
    (h1 : T.points 1 = intToEuclidean 2 ![x₁, y₁])
    (h2 : T.points 2 = intToEuclidean 2 ![x₂, y₂])
    (hF : IsLatticePoint T.circumcenter) :
    Even (x₁ + y₁) ∧ Even (x₂ + y₂) := by
  have hdet : x₁ * y₂ - x₂ * y₁ ≠ 0 := det_ne_zero_of_origin_triangle h0 h1 h2
  have hF0 : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter := by
    rwa [← circumcenter_eq_originLatticeTriangle h0 h1 h2 hdet]
  by_cases h1ev : Even (x₁ + y₁) <;> by_cases h2ev : Even (x₂ + y₂)
  · exact ⟨h1ev, h2ev⟩
  · exact False.elim (theorem2_odd_case_absurd x₁ y₁ x₂ y₂ hdet hF0 h1ev h2ev)
  · have hdet' : x₂ * y₁ - x₁ * y₂ ≠ 0 := by omega
    let T' := originLatticeTriangle x₂ y₂ x₁ y₁ hdet'
    have hF' : IsLatticePoint T'.circumcenter := by
      have hspan : affineSpan ℝ (Set.range T'.points) = ⊤ :=
        (T'.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
      have heq : (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter = T'.circumcenter := by
        refine T'.eq_circumcenter_of_dist_eq
          (r := (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumradius)
          (hspan ▸ AffineSubspace.mem_top ℝ _ _) fun i ↦ ?_
        fin_cases i
        · simpa [T'] using
            (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).dist_circumcenter_eq_circumradius 0
        · simpa [T'] using
            (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).dist_circumcenter_eq_circumradius 2
        · simpa [T'] using
            (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).dist_circumcenter_eq_circumradius 1
      rwa [← heq]
    exact False.elim (theorem2_odd_case_absurd x₂ y₂ x₁ y₁ hdet' hF' h2ev h1ev)
  · have hdet'' : (x₁ - x₂) * (-y₂) - (-x₂) * (y₁ - y₂) ≠ 0 := by
      have hid : (x₁ - x₂) * (-y₂) - (-x₂) * (y₁ - y₂) = -(x₁ * y₂ - x₂ * y₁) := by ring
      omega
    let T0 := originLatticeTriangle x₁ y₁ x₂ y₂ hdet
    let T'' := originLatticeTriangle (x₁ - x₂) (y₁ - y₂) (-x₂) (-y₂) hdet''
    have hF'' : IsLatticePoint T''.circumcenter := by
      have hspan : affineSpan ℝ (Set.range T''.points) = ⊤ :=
        (T''.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
      have heq : T0.circumcenter - T0.points 2 = T''.circumcenter := by
        refine T''.eq_circumcenter_of_dist_eq (r := T0.circumradius)
          (hspan ▸ AffineSubspace.mem_top ℝ _ _) fun i ↦ ?_
        fin_cases i
        · have hpt : T''.points 0 = T0.points 2 - T0.points 2 := by
            simp [T'', T0]
          change dist (T''.points 0) (T0.circumcenter - T0.points 2) = T0.circumradius
          rw [hpt, dist_sub_right]
          exact T0.dist_circumcenter_eq_circumradius 2
        · have hpt : T''.points 1 = T0.points 1 - T0.points 2 := by
            ext j; fin_cases j <;> simp [T'', T0]
          change dist (T''.points 1) (T0.circumcenter - T0.points 2) = T0.circumradius
          rw [hpt, dist_sub_right]
          exact T0.dist_circumcenter_eq_circumradius 1
        · have hpt : T''.points 2 = T0.points 0 - T0.points 2 := by
            ext j; fin_cases j <;> simp [T'', T0]
          change dist (T''.points 2) (T0.circumcenter - T0.points 2) = T0.circumradius
          rw [hpt, dist_sub_right]
          exact T0.dist_circumcenter_eq_circumradius 0
      rw [← heq]
      exact hF0.sub (isLatticeTriangle_originLatticeTriangle x₁ y₁ x₂ y₂ hdet 2)
    have h1ev'' : Even ((x₁ - x₂) + (y₁ - y₂)) := by
      have hid : (x₁ - x₂) + (y₁ - y₂) = (x₁ + y₁) - (x₂ + y₂) := by ring
      rw [hid]
      exact Int.even_sub.mpr ⟨fun h ↦ absurd h h1ev, fun h ↦ absurd h h2ev⟩
    have h2ev'' : ¬ Even ((-x₂) + (-y₂)) := by
      have hid : (-x₂) + (-y₂) = -(x₂ + y₂) := by ring
      rw [hid, even_neg]
      exact h2ev
    exact False.elim (theorem2_odd_case_absurd _ _ _ _ hdet'' hF'' h1ev'' h2ev'')

/-- Specialization of Theorem 2 to `originLatticeTriangle x₁ y₁ x₂ y₂ hdet`. -/
theorem even_coord_sum_originLatticeTriangle {x₁ y₁ x₂ y₂ : ℤ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hF : IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter) :
    Even (x₁ + y₁) ∧ Even (x₂ + y₂) :=
  even_coord_sum_of_circumcenter_isLatticePoint
    (originLatticeTriangle_point_zero x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_one x₁ y₁ x₂ y₂ hdet)
    (originLatticeTriangle_point_two x₁ y₁ x₂ y₂ hdet) hF

/-- **Theorem 2 (general non-origin form)**: For any lattice triangle `T` whose circumcenter is a
lattice point, the coordinate sum of every side vector `T.points j - T.points i` is an even
integer. -/
theorem even_side_coord_sum_of_circumcenter_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hF : IsLatticePoint T.circumcenter) (i j : Fin 3) :
    ∃ m : ℤ, (T.points j 0 - T.points i 0) + (T.points j 1 - T.points i 1) = (2 * m : ℝ) := by
  by_cases hij : j = i
  · subst hij
    exact ⟨0, by simp⟩
  · let v₀ := T.points 0
    let T₀ := translateTriangle T (-v₀)
    have hT₀ : IsLatticeTriangle T₀ := isLatticeTriangle_translateTriangle hT (hT 0).neg
    have hF₀ : IsLatticePoint T₀.circumcenter := by
      rw [translateTriangle_circumcenter]
      exact (hT 0).neg.add hF
    have h0 : T₀.points 0 = 0 := by simp [T₀, v₀]
    obtain ⟨x₁, y₁, hx₁, hy₁⟩ := (isLatticePoint_iff_exists_int (T₀.points 1)).mp (hT₀ 1)
    obtain ⟨x₂, y₂, hx₂, hy₂⟩ := (isLatticePoint_iff_exists_int (T₀.points 2)).mp (hT₀ 2)
    have h1 : T₀.points 1 = intToEuclidean 2 ![x₁, y₁] := by
      ext c; fin_cases c <;> simp [hx₁, hy₁]
    have h2 : T₀.points 2 = intToEuclidean 2 ![x₂, y₂] := by
      ext c; fin_cases c <;> simp [hx₂, hy₂]
    obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := even_coord_sum_of_circumcenter_isLatticePoint h0 h1 h2 hF₀
    have hp00 : T₀.points 0 0 = 0 := by simp [h0]
    have hp01 : T₀.points 0 1 = 0 := by simp [h0]
    have hshift :
        (T.points j 0 - T.points i 0) + (T.points j 1 - T.points i 1) =
          (T₀.points j 0 - T₀.points i 0) + (T₀.points j 1 - T₀.points i 1) := by
      simp only [T₀, translateTriangle_points, PiLp.add_apply, PiLp.neg_apply]
      ring
    rw [hshift]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨m₁, ?_⟩
      change (T₀.points 1 0 - T₀.points 0 0) + (T₀.points 1 1 - T₀.points 0 1) = (2 * m₁ : ℝ)
      rw [hp00, hp01, hx₁, hy₁]
      exact_mod_cast (by omega : (x₁ - 0) + (y₁ - 0) = 2 * m₁)
    · refine ⟨m₂, ?_⟩
      change (T₀.points 2 0 - T₀.points 0 0) + (T₀.points 2 1 - T₀.points 0 1) = (2 * m₂ : ℝ)
      rw [hp00, hp01, hx₂, hy₂]
      exact_mod_cast (by omega : (x₂ - 0) + (y₂ - 0) = 2 * m₂)
    · refine ⟨-m₁, ?_⟩
      change (T₀.points 0 0 - T₀.points 1 0) + (T₀.points 0 1 - T₀.points 1 1) =
        2 * ((-m₁ : ℤ) : ℝ)
      rw [hp00, hp01, hx₁, hy₁]
      exact_mod_cast (by omega : (0 - x₁) + (0 - y₁) = 2 * -m₁)
    · exact absurd rfl hij
    · refine ⟨m₂ - m₁, ?_⟩
      change (T₀.points 2 0 - T₀.points 1 0) + (T₀.points 2 1 - T₀.points 1 1) =
        2 * ((m₂ - m₁ : ℤ) : ℝ)
      rw [hx₁, hy₁, hx₂, hy₂]
      exact_mod_cast (by omega : (x₂ - x₁) + (y₂ - y₁) = 2 * (m₂ - m₁))
    · refine ⟨-m₂, ?_⟩
      change (T₀.points 0 0 - T₀.points 2 0) + (T₀.points 0 1 - T₀.points 2 1) =
        2 * ((-m₂ : ℤ) : ℝ)
      rw [hp00, hp01, hx₂, hy₂]
      exact_mod_cast (by omega : (0 - x₂) + (0 - y₂) = 2 * -m₂)
    · refine ⟨m₁ - m₂, ?_⟩
      change (T₀.points 1 0 - T₀.points 2 0) + (T₀.points 1 1 - T₀.points 2 1) =
        2 * ((m₁ - m₂ : ℤ) : ℝ)
      rw [hx₁, hy₁, hx₂, hy₂]
      exact_mod_cast (by omega : (x₁ - x₂) + (y₁ - y₂) = 2 * (m₁ - m₂))
    · exact absurd rfl hij

/-! ### Corollary 1: Integer Area When Circumcenter Is a Lattice Point -/

/-- Every planar lattice triangle has area equal to an integer multiple of `1 / 2`. -/
theorem exists_int_two_mul_volume_of_isLatticeTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : IsLatticeTriangle T) :
    ∃ n : ℤ, T.volume = (n : ℝ) / 2 := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := (isLatticePoint_iff_exists_int (T.points 0)).mp (hT 0)
  obtain ⟨x₁, y₁, hx₁, hy₁⟩ := (isLatticePoint_iff_exists_int (T.points 1)).mp (hT 1)
  obtain ⟨x₂, y₂, hx₂, hy₂⟩ := (isLatticePoint_iff_exists_int (T.points 2)).mp (hT 2)
  refine ⟨|(x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀)|, ?_⟩
  rw [volume_eq_half_abs_det, hx₀, hy₀, hx₁, hy₁, hx₂, hy₂]
  norm_cast

/-- **Corollary 1**: If the circumcenter `F` of a lattice triangle `T` is a lattice point, then the
area `T.volume` of `T` is an integer. -/
theorem volume_int_of_circumcenter_isLatticePoint
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hF : IsLatticePoint T.circumcenter) :
    ∃ n : ℤ, T.volume = (n : ℝ) := by
  let v₀ := T.points 0
  let T₀ := translateTriangle T (-v₀)
  have hT₀ : IsLatticeTriangle T₀ := isLatticeTriangle_translateTriangle hT (hT 0).neg
  have hF₀ : IsLatticePoint T₀.circumcenter := by
    rw [translateTriangle_circumcenter]
    exact (hT 0).neg.add hF
  have h0 : T₀.points 0 = 0 := by
    simp [T₀, v₀]
  obtain ⟨x₁, y₁, hx₁, hy₁⟩ := (isLatticePoint_iff_exists_int (T₀.points 1)).mp (hT₀ 1)
  obtain ⟨x₂, y₂, hx₂, hy₂⟩ := (isLatticePoint_iff_exists_int (T₀.points 2)).mp (hT₀ 2)
  have h1 : T₀.points 1 = intToEuclidean 2 ![x₁, y₁] := by
    ext j; fin_cases j <;> simp [hx₁, hy₁]
  have h2 : T₀.points 2 = intToEuclidean 2 ![x₂, y₂] := by
    ext j; fin_cases j <;> simp [hx₂, hy₂]
  obtain ⟨he1, he2⟩ := even_coord_sum_of_circumcenter_isLatticePoint h0 h1 h2 hF₀
  have hdet_even : Even (x₁ * y₂ - x₂ * y₁) := by
    have hid : x₁ * y₂ - x₂ * y₁ = (x₁ + y₁) * y₂ - (x₂ + y₂) * y₁ := by ring
    rw [hid]
    exact (he1.mul_right y₂).sub (he2.mul_right y₁)
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (even_abs.mpr hdet_even)
  refine ⟨k, ?_⟩
  have hvol : T.volume = T₀.volume := (translateTriangle_volume T (-v₀)).symm
  rw [hvol, volume_eq_half_abs_det, h0, h1, h2]
  simp only [PiLp.zero_apply, sub_zero, intToEuclidean_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_comm (y₁ : ℝ) x₂]
  have habs : |(x₁ : ℝ) * y₂ - x₂ * y₁| = ((2 * k : ℤ) : ℝ) := by
    have hk' : |x₁ * y₂ - x₂ * y₁| = 2 * k := hk
    exact_mod_cast hk'
  rw [habs]
  push_cast
  ring

/-! ### Theorem 3: Lattice Orthocenter and Integer Circumradius Imply Lattice Circumcenter -/

private lemma even_of_sq_add_sq_eq_four_mul (a b c : ℤ) (h : a ^ 2 + b ^ 2 = 4 * c) :
    Even a ∧ Even b := by
  have ha : (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 = 0 := by
    have h4 : ((4 : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨c, by simpa using h⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 4).mpr h4
    push_cast at hz
    exact hz
  have hmod : ∀ u v : ZMod 4, u ^ 2 + v ^ 2 = 0 →
      (u = 0 ∨ u = 2) ∧ (v = 0 ∨ v = 2) := by decide
  obtain ⟨hu, hv⟩ := hmod (a : ZMod 4) (b : ZMod 4) ha
  have h2a : (2 : ℤ) ∣ a := by
    rcases hu with hu0 | hu2
    · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp hu0
      norm_num at hq
      exact ⟨2 * q, by linarith⟩
    · have hsub : ((a - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hu2]; decide
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 2) 4).mp hsub
      norm_num at hq
      exact ⟨2 * q + 1, by linarith⟩
  have h2b : (2 : ℤ) ∣ b := by
    rcases hv with hv0 | hv2
    · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 4).mp hv0
      norm_num at hq
      exact ⟨2 * q, by linarith⟩
    · have hsub : ((b - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hv2]; decide
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 2) 4).mp hsub
      norm_num at hq
      exact ⟨2 * q + 1, by linarith⟩
  exact ⟨even_iff_two_dvd.mpr h2a, even_iff_two_dvd.mpr h2b⟩

/-- **Theorem 3**: If for a lattice triangle `T`, the orthocenter `H` is a lattice point and the
circumradius is an integer, then the circumcenter `F` is a lattice point. -/
theorem circumcenter_isLatticePoint_of_orthocenter_and_int_circumradius
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T)
    (hH : IsLatticePoint T.orthocenter)
    (hR : ∃ R : ℤ, T.circumradius = (R : ℝ)) :
    IsLatticePoint T.circumcenter := by
  let v₀ := T.points 0
  let T₀ := translateTriangle T (-v₀)
  have hT₀ : IsLatticeTriangle T₀ := isLatticeTriangle_translateTriangle hT (hT 0).neg
  have hH₀ : IsLatticePoint T₀.orthocenter := by
    rw [translateTriangle_orthocenter]
    exact (hT 0).neg.add hH
  have h0 : T₀.points 0 = 0 := by simp [T₀, v₀]
  have h2F_eq : (2 : ℝ) • T₀.circumcenter = (3 : ℝ) • T₀.centroid - T₀.orthocenter := by
    rw [orthocenter_eq_three_smul_centroid_sub_two_smul_circumcenter]
    module
  have h2F_lat : IsLatticePoint ((2 : ℝ) • T₀.circumcenter) := by
    rw [h2F_eq]
    exact (three_smul_centroid_isLatticePoint hT₀).sub hH₀
  obtain ⟨a, b, ha, hb⟩ := (isLatticePoint_iff_exists_int ((2 : ℝ) • T₀.circumcenter)).mp h2F_lat
  simp only [PiLp.smul_apply, smul_eq_mul] at ha hb
  obtain ⟨R, hR_eq⟩ := hR
  have hR₀ : T₀.circumradius = (R : ℝ) := by
    rw [translateTriangle_circumradius, hR_eq]
  have hdist0 : dist (T₀.points 0) T₀.circumcenter = T₀.circumradius :=
    T₀.dist_circumcenter_eq_circumradius 0
  rw [h0, hR₀] at hdist0
  have hsq : (R : ℝ) ^ 2 = (T₀.circumcenter 0) ^ 2 + (T₀.circumcenter 1) ^ 2 := by
    rw [← hdist0, dist_sq_plane_eq]
    simp
  have hz_sq : a ^ 2 + b ^ 2 = 4 * R ^ 2 := by
    have hR_real : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 4 * (R : ℝ) ^ 2 := by
      have hc0 : T₀.circumcenter 0 = (a : ℝ) / 2 := by linarith
      have hc1 : T₀.circumcenter 1 = (b : ℝ) / 2 := by linarith
      rw [hc0, hc1] at hsq
      linarith
    exact_mod_cast hR_real
  obtain ⟨ha_ev, hb_ev⟩ := even_of_sq_add_sq_eq_four_mul a b (R ^ 2) hz_sq
  obtain ⟨a', ha'⟩ := even_iff_two_dvd.mp ha_ev
  obtain ⟨b', hb'⟩ := even_iff_two_dvd.mp hb_ev
  have hF₀ : IsLatticePoint T₀.circumcenter := by
    rw [isLatticePoint_iff_exists_int]
    refine ⟨a', b', ?_, ?_⟩
    · have haR : (a : ℝ) = 2 * (a' : ℝ) := by exact_mod_cast (by omega : a = 2 * a')
      linarith
    · have hbR : (b : ℝ) = 2 * (b' : ℝ) := by exact_mod_cast (by omega : b = 2 * b')
      linarith
  have hF_eq : T.circumcenter = v₀ + T₀.circumcenter := by
    rw [translateTriangle_circumcenter]
    module
  rw [hF_eq]
  exact (hT 0).add hF₀

/-! ### Unconditional Joint Non-Vacuity Witnesses -/

/-- Unconditional non-vacuity witness for **Theorem 1**: the non-degenerate lattice triangle with
vertices `O = (0, 0)`, `v₁ = (12, 0)`, and `v₂ = (12, 18)` satisfies `12 * 18 - 12 * 0 ≠ 0` and
simultaneously has a lattice circumcenter `(6, 9)`, a lattice centroid `(8, 6)`, and a lattice
orthocenter `(12, 0)`. -/
theorem theorem1_nonvacuous_witness :
    ∃ (x₁ y₁ x₂ y₂ : ℤ) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0),
      IsLatticeTriangle (originLatticeTriangle x₁ y₁ x₂ y₂ hdet) ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).centroid ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).orthocenter := by
  let hdet : (12 : ℤ) * 18 - 12 * 0 ≠ 0 := by decide
  let T := originLatticeTriangle 12 0 12 18 hdet
  have hT : IsLatticeTriangle T := isLatticeTriangle_originLatticeTriangle 12 0 12 18 hdet
  have hF_eq : T.circumcenter = intToEuclidean 2 ![6, 9] := by
    refine (circumcenter_eq_of_dist_sq_eq T (intToEuclidean 2 ![6, 9]) 117
      (by norm_num) fun i ↦ ?_).1
    rw [dist_sq_plane_eq]
    fin_cases i <;> simp [T] <;> norm_num
  have hF : IsLatticePoint T.circumcenter := hF_eq ▸ isLatticePoint_intToEuclidean ![6, 9]
  have hG_eq : T.centroid = intToEuclidean 2 ![8, 6] := by
    ext j
    rw [centroid_coord]
    fin_cases j <;> simp [T] <;> norm_num
  have hG : IsLatticePoint T.centroid := hG_eq ▸ isLatticePoint_intToEuclidean ![8, 6]
  have hH : IsLatticePoint T.orthocenter := orthocenter_isLatticePoint_of_circumcenter hT hF
  exact ⟨12, 0, 12, 18, hdet, hT, hF, hG, hH⟩

/-- Joint unconditional non-vacuity witness for **Theorem 2**, **Corollary 1**, and **Theorem 3**:
the non-degenerate lattice triangle with vertices `O = (0, 0)`, `v₁ = (6, 0)`, and `v₂ = (8, 4)`
satisfies `6 * 4 - 8 * 0 ≠ 0`, has lattice circumcenter `(3, 4)`, lattice orthocenter `(8, -4)`,
and integer circumradius `5`. -/
theorem theorem2_and_corollary1_and_theorem3_nonvacuous_witness :
    ∃ (x₁ y₁ x₂ y₂ : ℤ) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0),
      IsLatticeTriangle (originLatticeTriangle x₁ y₁ x₂ y₂ hdet) ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).orthocenter ∧
      (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumradius = 5 ∧
      ∃ R : ℤ, (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumradius = (R : ℝ) := by
  let hdet : (6 : ℤ) * 4 - 8 * 0 ≠ 0 := by decide
  let T := originLatticeTriangle 6 0 8 4 hdet
  have hT : IsLatticeTriangle T := isLatticeTriangle_originLatticeTriangle 6 0 8 4 hdet
  have hFr : T.circumcenter = intToEuclidean 2 ![3, 4] ∧ T.circumradius ^ 2 = 25 := by
    refine circumcenter_eq_of_dist_sq_eq T (intToEuclidean 2 ![3, 4]) 25
      (by norm_num) fun i ↦ ?_
    rw [dist_sq_plane_eq]
    fin_cases i <;> simp [T] <;> norm_num
  have hF : IsLatticePoint T.circumcenter := hFr.1 ▸ isLatticePoint_intToEuclidean ![3, 4]
  have hH : IsLatticePoint T.orthocenter := orthocenter_isLatticePoint_of_circumcenter hT hF
  have hR5 : T.circumradius = 5 := by
    have hr_nonneg : 0 ≤ T.circumradius := Affine.Simplex.circumradius_nonneg _
    rw [← sq_eq_sq₀ hr_nonneg (by norm_num : (0 : ℝ) ≤ 5), hFr.2]
    norm_num
  exact ⟨6, 0, 8, 4, hdet, hT, hF, hH, hR5, ⟨5, by simpa using hR5⟩⟩

/-- Unconditional non-vacuity witness for **Theorem 2**
(`even_coord_sum_of_circumcenter_isLatticePoint` and
`even_side_coord_sum_of_circumcenter_isLatticePoint`): a non-degenerate lattice triangle whose
circumcenter is a lattice point. -/
theorem theorem2_nonvacuous_witness :
    ∃ (x₁ y₁ x₂ y₂ : ℤ) (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0),
      IsLatticeTriangle (originLatticeTriangle x₁ y₁ x₂ y₂ hdet) ∧
      IsLatticePoint (originLatticeTriangle x₁ y₁ x₂ y₂ hdet).circumcenter := by
  obtain ⟨x₁, y₁, x₂, y₂, hdet, hT, hF, _, _, _⟩ :=
    theorem2_and_corollary1_and_theorem3_nonvacuous_witness
  exact ⟨x₁, y₁, x₂, y₂, hdet, hT, hF⟩

/-- Unconditional non-vacuity witness for **Corollary 1**
(`volume_int_of_circumcenter_isLatticePoint`): a non-degenerate lattice triangle whose
circumcenter is a lattice point. -/
theorem corollary1_nonvacuous_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧ IsLatticePoint T.circumcenter := by
  obtain ⟨x₁, y₁, x₂, y₂, hdet, hT, hF, _, _, _⟩ :=
    theorem2_and_corollary1_and_theorem3_nonvacuous_witness
  exact ⟨originLatticeTriangle x₁ y₁ x₂ y₂ hdet, hT, hF⟩

/-- Unconditional non-vacuity witness for **Theorem 3**
(`circumcenter_isLatticePoint_of_orthocenter_and_int_circumradius`): a non-degenerate lattice
triangle whose orthocenter is a lattice point and whose circumradius is an integer. -/
theorem theorem3_nonvacuous_witness :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧
      IsLatticePoint T.orthocenter ∧
      ∃ R : ℤ, T.circumradius = (R : ℝ) := by
  obtain ⟨x₁, y₁, x₂, y₂, hdet, hT, _, hH, _, hR⟩ :=
    theorem2_and_corollary1_and_theorem3_nonvacuous_witness
  exact ⟨originLatticeTriangle x₁ y₁ x₂ y₂ hdet, hT, hH, hR⟩

end Papers.arxiv_2602_23392
