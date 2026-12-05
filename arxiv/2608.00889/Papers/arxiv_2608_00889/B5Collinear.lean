module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sakunkoo, Annabella Sakunkoo, Dana
   Paquin, "Collinear Interior Lattice Points in Triangles Satisfying $B(T)\in\{4,5\}$",
   arXiv:2608.00889, https://arxiv.org/abs/2608.00889. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00889.Basic

/-!
# Non-Existence of $B5$-Collinear Integers ($B(T) = 5$)

Complete classification of $B5$-collinear integers: there are no $B5$-collinear integers.

1. **Canonical reduction and boundary distribution**: every lattice triangle with $B(T) = 5$
   reduces to `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb` preserving $B$, $I$, and
   interior collinearity (`exists_canonical_of_boundaryLatticeCount_eq_five`),
   and has two primitive edges and one edge with two non-vertex lattice points
   (`Papers.arxiv_2608_00889.canonical_b5_edge_gcd_distribution`,
   `Papers.arxiv_2608_00889.latticeTriangle_b5_two_primitive_edges`).
   Consequently `b = 2k + 3`, `Papers.arxiv_2608_00889.IsValidB5` characterizes `B = 5`, and
   `3 ∣ I(T)` for every lattice triangle with $B(T) = 5$
   (`Papers.arxiv_2608_00889.three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five`),
   ruling out all non-multiples of $3$
   (`Papers.arxiv_2608_00889.not_isBnCollinear_five_of_not_three_dvd`).
2. **Non-collinear witnesses for multiples of $3$**: for every positive multiple `k` of $3$,
   the canonical triangle `Papers.arxiv_2608_00889.b5WitnessTriangle k` with vertices `(0, 0)`,
   `(1, 0)`, `(4, 2k + 3)` satisfies `B = 5` and `I = k`, has `(k + 1) / 2 = ⌊(k + 1) / 2⌋`
   interior lattice points on `x = 1`
   (`Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one`,
   `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one_eq_floor`), satisfies
   `2 ≤ (k + 1) / 2 ≤ k - 1` (`Papers.arxiv_2608_00889.two_le_and_le_sub_one_of_three_le`), and
   therefore has non-collinear interior lattice points
   (`Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_b5WitnessTriangle`),
   yielding `Papers.arxiv_2608_00889.exists_noncollinear_or_none_b5` and
   `Papers.arxiv_2608_00889.not_isBnCollinear_five`.

## Main declarations

* `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_five`,
  `Papers.arxiv_2608_00889.latticeTriangle_b5_two_primitive_edges`,
  `Papers.arxiv_2608_00889.canonical_b5_edge_gcd_distribution`,
  `Papers.arxiv_2608_00889.IsValidB5`, `Papers.arxiv_2608_00889.isValidB5_def`,
  `Papers.arxiv_2608_00889.isValidB5_iff`, `Papers.arxiv_2608_00889.canonical_b5_height_eq`,
  `Papers.arxiv_2608_00889.isValidB5_iff_boundaryLatticeCount_eq_five`,
  `Papers.arxiv_2608_00889.three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_five_of_not_three_dvd`.
* `Papers.arxiv_2608_00889.b5WitnessTriangle`, `Papers.arxiv_2608_00889.b5WitnessTriangle_def`,
  `Papers.arxiv_2608_00889.isLatticeTriangle_b5WitnessTriangle`,
  `Papers.arxiv_2608_00889.boundaryLatticeCount_b5WitnessTriangle`,
  `Papers.arxiv_2608_00889.interiorLatticeCount_b5WitnessTriangle`,
  `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one`,
  `Papers.arxiv_2608_00889.add_one_div_two_eq_toNat_floor`,
  `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one_eq_floor`,
  `Papers.arxiv_2608_00889.two_le_and_le_sub_one_of_three_le`,
  `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_b5WitnessTriangle`,
  `Papers.arxiv_2608_00889.exists_noncollinear_or_none_b5`,
  `Papers.arxiv_2608_00889.not_isBnCollinear_five`.

## Source correspondence

* `main.tex` (Section 5 and Theorem 2):
  - Section 5 (canonical reduction for `B(T) = 5`):
    `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_five`.
  - Section 5, Theorem 14 (edge `gcd` distribution):
    `Papers.arxiv_2608_00889.canonical_b5_edge_gcd_distribution`,
    `Papers.arxiv_2608_00889.latticeTriangle_b5_two_primitive_edges`.
  - Section 5 (valid parameter `a` and height formula `b = 2k + 3`):
    `Papers.arxiv_2608_00889.IsValidB5`, `Papers.arxiv_2608_00889.canonical_b5_height_eq`,
    `Papers.arxiv_2608_00889.isValidB5_iff_boundaryLatticeCount_eq_five`.
  - Theorem 15 and Corollary 16 (divisibility of `I(T)` by `3` and non-multiples of `3`):
    `Papers.arxiv_2608_00889.three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_five_of_not_three_dvd`.
  - Section 5.1, Lemma 17 (witness triangle `T_k`, interior count on `x = 1`, and bounds):
    `Papers.arxiv_2608_00889.b5WitnessTriangle`,
    `Papers.arxiv_2608_00889.boundaryLatticeCount_b5WitnessTriangle`,
    `Papers.arxiv_2608_00889.interiorLatticeCount_b5WitnessTriangle`,
    `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one`,
    `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one_eq_floor`,
    `Papers.arxiv_2608_00889.two_le_and_le_sub_one_of_three_le`.
  - Theorem 18: `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_b5WitnessTriangle`.
  - Theorem 19 (dichotomy for `k > 0`) and Theorem 2:
    `Papers.arxiv_2608_00889.exists_noncollinear_or_none_b5`,
    `Papers.arxiv_2608_00889.not_isBnCollinear_five`.
-/

@[expose] public section

open Set AlgebraicGeometry Polygon

namespace Papers.arxiv_2608_00889

/-! ### Section 1: Canonical Reduction, Boundary Distribution, and Divisibility by 3 -/

section CanonicalB5

private lemma one_le_edge_gcd_of_ne {x y : Fin 2 → ℤ} (h : x ≠ y) :
    1 ≤ Int.gcd (y 0 - x 0) (y 1 - x 1) := by
  refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hg0 ↦ h (funext fun i ↦ ?_))
  have h0 := Int.gcd_eq_zero_iff.mp hg0
  fin_cases i
  · change x 0 = y 0; omega
  · change x 1 = y 1; omega

private lemma two_dvd_gcd_of_two_edges_gcd_two (x y z : Fin 2 → ℤ)
    (h1 : Int.gcd (y 0 - x 0) (y 1 - x 1) = 2)
    (h2 : Int.gcd (z 0 - y 0) (z 1 - y 1) = 2) :
    2 ∣ Int.gcd (x 0 - z 0) (x 1 - z 1) := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff]
  have hd10 : (2 : ℤ) ∣ y 0 - x 0 := by simpa [h1] using Int.gcd_dvd_left (y 0 - x 0) (y 1 - x 1)
  have hd11 : (2 : ℤ) ∣ y 1 - x 1 := by simpa [h1] using Int.gcd_dvd_right (y 0 - x 0) (y 1 - x 1)
  have hd20 : (2 : ℤ) ∣ z 0 - y 0 := by simpa [h2] using Int.gcd_dvd_left (z 0 - y 0) (z 1 - y 1)
  have hd21 : (2 : ℤ) ∣ z 1 - y 1 := by simpa [h2] using Int.gcd_dvd_right (z 0 - y 0) (z 1 - y 1)
  refine ⟨?_, ?_⟩
  · have hsum : x 0 - z 0 = -((y 0 - x 0) + (z 0 - y 0)) := by ring
    rw [hsum]
    exact dvd_neg.mpr (dvd_add hd10 hd20)
  · have hsum : x 1 - z 1 = -((y 1 - x 1) + (z 1 - y 1)) := by ring
    rw [hsum]
    exact dvd_neg.mpr (dvd_add hd11 hd21)

/-- Any lattice triangle `T` with `5` boundary lattice points is unimodularly equivalent to a
canonical triangle `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb` (`0 < b`) with `5`
boundary lattice points, the same interior lattice-point count, and equivalent interior
collinearity. -/
theorem exists_canonical_of_boundaryLatticeCount_eq_five
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hB : boundaryLatticeCount T = 5) :
    ∃ a b : ℤ, ∃ hb : 0 < b,
      boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 5 ∧
      interiorLatticeCount (canonicalLatticeTriangle a b hb) = interiorLatticeCount T ∧
      (AreInteriorLatticePointsCollinear T ↔
        AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a b hb)) := by
  obtain ⟨a, b, hb, hBc, hIc, hcol⟩ :=
    exists_canonical_of_boundaryLatticeCount_le_five hT (by omega)
  exact ⟨a, b, hb, hBc.trans hB, hIc, hcol⟩

/-- Any nondegenerate lattice triangle `Polygon.mkLatticeTriangle u v w hdet` with `5` boundary
lattice points has two primitive edges (`gcd = 1`) and one edge with `gcd = 3` (carrying two
non-vertex lattice points). -/
theorem latticeTriangle_b5_two_primitive_edges {u v w : Fin 2 → ℤ}
    (hdet : intDet2 (v - u) (w - u) ≠ 0)
    (hB : boundaryLatticeCount (mkLatticeTriangle u v w hdet) = 5) :
    (Int.gcd (v 0 - u 0) (v 1 - u 1) = 1 ∧
      Int.gcd (w 0 - v 0) (w 1 - v 1) = 1 ∧
      Int.gcd (u 0 - w 0) (u 1 - w 1) = 3) ∨
    (Int.gcd (v 0 - u 0) (v 1 - u 1) = 1 ∧
      Int.gcd (w 0 - v 0) (w 1 - v 1) = 3 ∧
      Int.gcd (u 0 - w 0) (u 1 - w 1) = 1) ∨
    (Int.gcd (v 0 - u 0) (v 1 - u 1) = 3 ∧
      Int.gcd (w 0 - v 0) (w 1 - v 1) = 1 ∧
      Int.gcd (u 0 - w 0) (u 1 - w 1) = 1) := by
  have huv : u ≠ v := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have hvw : v ≠ w := fun h ↦ hdet (by subst h; simp)
  have hwu : w ≠ u := fun h ↦ hdet (by subst h; simp [intDet2_def])
  have hg1 : 1 ≤ Int.gcd (v 0 - u 0) (v 1 - u 1) := one_le_edge_gcd_of_ne huv
  have hg2 : 1 ≤ Int.gcd (w 0 - v 0) (w 1 - v 1) := one_le_edge_gcd_of_ne hvw
  have hg3 : 1 ≤ Int.gcd (u 0 - w 0) (u 1 - w 1) := one_le_edge_gcd_of_ne hwu
  rw [boundaryLatticeCount_mkLatticeTriangle,
    ncard_latticePoints_frontier_latticeTriangle_eq_gcd hdet] at hB
  by_cases h12 : Int.gcd (v 0 - u 0) (v 1 - u 1) = 1 ∧
      Int.gcd (w 0 - v 0) (w 1 - v 1) = 2 ∧ Int.gcd (u 0 - w 0) (u 1 - w 1) = 2
  · have hd := two_dvd_gcd_of_two_edges_gcd_two v w u h12.2.1 h12.2.2
    rw [h12.1] at hd
    omega
  · by_cases h21 : Int.gcd (w 0 - v 0) (w 1 - v 1) = 1 ∧
        Int.gcd (u 0 - w 0) (u 1 - w 1) = 2 ∧ Int.gcd (v 0 - u 0) (v 1 - u 1) = 2
    · have hd := two_dvd_gcd_of_two_edges_gcd_two w u v h21.2.1 h21.2.2
      rw [h21.1] at hd
      omega
    · by_cases h22 : Int.gcd (u 0 - w 0) (u 1 - w 1) = 1 ∧
          Int.gcd (v 0 - u 0) (v 1 - u 1) = 2 ∧ Int.gcd (w 0 - v 0) (w 1 - v 1) = 2
      · have hd := two_dvd_gcd_of_two_edges_gcd_two u v w h22.2.1 h22.2.2
        rw [h22.1] at hd
        omega
      · omega

/-- Every canonical lattice triangle `Papers.arxiv_2608_00889.canonicalLatticeTriangle a b hb`
(`0 < b`) with `5` boundary lattice points has two primitive edges and one edge with two
non-vertex lattice points: either `Int.gcd a b = 1` and `Int.gcd (a - 1) b = 3`, or
`Int.gcd a b = 3` and `Int.gcd (a - 1) b = 1`. -/
theorem canonical_b5_edge_gcd_distribution {a b : ℤ} {hb : 0 < b}
    (hB : boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 5) :
    (Int.gcd a b = 1 ∧ Int.gcd (a - 1) b = 3) ∨
      (Int.gcd a b = 3 ∧ Int.gcd (a - 1) b = 1) := by
  rw [boundaryLatticeCount_canonicalLatticeTriangle] at hB
  have hg1 : 1 ≤ Int.gcd a b :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hb.ne' (Int.gcd_eq_zero_iff.mp h).2)
  have hg2 : 1 ≤ Int.gcd (a - 1) b :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hb.ne' (Int.gcd_eq_zero_iff.mp h).2)
  by_cases h22 : Int.gcd a b = 2 ∧ Int.gcd (a - 1) b = 2
  · have hd1 : (2 : ℤ) ∣ a := by simpa [h22.1] using Int.gcd_dvd_left a b
    have hd2 : (2 : ℤ) ∣ a - 1 := by simpa [h22.2] using Int.gcd_dvd_left (a - 1) b
    omega
  · omega

/-- A horizontal offset `a : ℤ` is **valid for `B(T) = 5`** with `k` interior lattice points
when `{Int.gcd a (2 * k + 3), Int.gcd (a - 1) (2 * k + 3)} = {1, 3}`. -/
def IsValidB5 (a : ℤ) (k : ℕ) : Prop :=
  (Int.gcd a (2 * (k : ℤ) + 3) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 3) ∨
    (Int.gcd a (2 * (k : ℤ) + 3) = 3 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 1)

/-- Definitional unfolding of `Papers.arxiv_2608_00889.IsValidB5`. -/
theorem isValidB5_def (a : ℤ) (k : ℕ) :
    IsValidB5 a k =
      ((Int.gcd a (2 * (k : ℤ) + 3) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 3) ∨
        (Int.gcd a (2 * (k : ℤ) + 3) = 3 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 1)) := rfl

/-- Characterization of `Papers.arxiv_2608_00889.IsValidB5`. -/
@[grind =]
theorem isValidB5_iff {a : ℤ} {k : ℕ} :
    IsValidB5 a k ↔
      (Int.gcd a (2 * (k : ℤ) + 3) = 1 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 3) ∨
        (Int.gcd a (2 * (k : ℤ) + 3) = 3 ∧ Int.gcd (a - 1) (2 * (k : ℤ) + 3) = 1) := Iff.rfl

/-- For a canonical lattice triangle with `5` boundary and `k` interior lattice points, the
height `b` satisfies `b = 2 * k + 3`. -/
theorem canonical_b5_height_eq {a b : ℤ} {hb : 0 < b} {k : ℕ}
    (hB : boundaryLatticeCount (canonicalLatticeTriangle a b hb) = 5)
    (hI : interiorLatticeCount (canonicalLatticeTriangle a b hb) = k) :
    b = 2 * (k : ℤ) + 3 := by
  have hpick := pick_canonicalLatticeTriangle a b hb
  rw [hB, hI] at hpick
  omega

/-- `Papers.arxiv_2608_00889.IsValidB5 a k` holds if and only if the canonical lattice triangle
with vertices `(0, 0)`, `(1, 0)`, and `(a, 2 * k + 3)` has exactly `5` boundary lattice points. -/
theorem isValidB5_iff_boundaryLatticeCount_eq_five (a : ℤ) (k : ℕ) :
    IsValidB5 a k ↔
      boundaryLatticeCount (canonicalLatticeTriangle a (2 * (k : ℤ) + 3) (by omega)) = 5 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isValidB5_iff.mpr (canonical_b5_edge_gcd_distribution h)⟩
  rw [boundaryLatticeCount_canonicalLatticeTriangle]
  rcases isValidB5_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Every lattice triangle `T` with `5` boundary lattice points has `3 ∣ interiorLatticeCount T`. -/
theorem three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hT : IsLatticeTriangle T) (hB : boundaryLatticeCount T = 5) :
    3 ∣ interiorLatticeCount T := by
  obtain ⟨a, b, hb, hBc, hIc, _⟩ := exists_canonical_of_boundaryLatticeCount_eq_five hT hB
  have h3b : (3 : ℤ) ∣ b := by
    rcases canonical_b5_edge_gcd_distribution hBc with ⟨_, h2⟩ | ⟨h1, _⟩
    · simpa [h2] using Int.gcd_dvd_right (a - 1) b
    · simpa [h1] using Int.gcd_dvd_right a b
  have hb_eq : b = 2 * (interiorLatticeCount (canonicalLatticeTriangle a b hb) : ℤ) + 3 :=
    canonical_b5_height_eq hBc rfl
  rw [hb_eq] at h3b
  obtain ⟨m, hm⟩ := h3b
  have hdiv : (3 : ℤ) ∣ (interiorLatticeCount (canonicalLatticeTriangle a b hb) : ℤ) :=
    ⟨(interiorLatticeCount (canonicalLatticeTriangle a b hb) : ℤ) - m + 1, by linarith⟩
  rw [← hIc]
  exact Int.ofNat_dvd.mp hdiv

/-- No integer `k` that is not a multiple of `3` is `B5`-collinear. -/
theorem not_isBnCollinear_five_of_not_three_dvd {k : ℕ} (hk : ¬ 3 ∣ k) :
    ¬ IsBnCollinear 5 k := by
  intro h
  obtain ⟨_, ⟨T, hT, hB, hI⟩, _⟩ := isBnCollinear_iff.mp h
  exact hk (hI ▸ three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five hT hB)

end CanonicalB5

/-! ### Section 2: Witness Family $T_k$ and Non-Existence of $B5$-Collinear Integers -/

section NonCollinearB5

/-- The canonical witness lattice triangle `T_k` with vertices `(0, 0)`, `(1, 0)`, and
`(4, 2 * k + 3)`. -/
noncomputable def b5WitnessTriangle (k : ℕ) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  canonicalLatticeTriangle 4 (2 * (k : ℤ) + 3) (by omega)

/-- Definitional unfolding of `Papers.arxiv_2608_00889.b5WitnessTriangle`. -/
theorem b5WitnessTriangle_def (k : ℕ) :
    b5WitnessTriangle k = canonicalLatticeTriangle 4 (2 * (k : ℤ) + 3) (by omega) := rfl

/-- Every `Papers.arxiv_2608_00889.b5WitnessTriangle k` is a lattice triangle. -/
theorem isLatticeTriangle_b5WitnessTriangle (k : ℕ) :
    IsLatticeTriangle (b5WitnessTriangle k) :=
  isLatticeTriangle_canonicalLatticeTriangle 4 (2 * (k : ℤ) + 3) (by omega)

/-- Whenever `3 ∣ k`, `Papers.arxiv_2608_00889.b5WitnessTriangle k` has exactly `5` boundary
lattice points. -/
theorem boundaryLatticeCount_b5WitnessTriangle {k : ℕ} (hk : 3 ∣ k) :
    boundaryLatticeCount (b5WitnessTriangle k) = 5 := by
  rw [b5WitnessTriangle_def, ← isValidB5_iff_boundaryLatticeCount_eq_five 4 k, isValidB5_iff]
  left
  have hgcd4 : Int.gcd 4 (2 * (k : ℤ) + 3) = 1 := by
    have hdvd4 : Int.gcd 4 (2 * (k : ℤ) + 3) ∣ 4 := by
      simpa using Int.ofNat_dvd.mp (Int.gcd_dvd_left 4 (2 * (k : ℤ) + 3))
    have hnot2 : ¬ 2 ∣ Int.gcd 4 (2 * (k : ℤ) + 3) := by
      intro h2
      have h2z : (2 : ℤ) ∣ 2 * (k : ℤ) + 3 :=
        (Int.ofNat_dvd.mpr h2).trans (Int.gcd_dvd_right 4 (2 * (k : ℤ) + 3))
      omega
    have hpos : 0 < Int.gcd 4 (2 * (k : ℤ) + 3) :=
      Nat.pos_of_ne_zero fun h ↦ by have := (Int.gcd_eq_zero_iff.mp h).1; omega
    have hle : Int.gcd 4 (2 * (k : ℤ) + 3) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases g : Int.gcd 4 (2 * (k : ℤ) + 3) <;> simp_all
  have hgcd3 : Int.gcd (4 - 1 : ℤ) (2 * (k : ℤ) + 3) = 3 := by
    obtain ⟨m, rfl⟩ := hk
    have h3dvd : (3 : ℤ) ∣ 2 * ((3 * m : ℕ) : ℤ) + 3 := ⟨2 * (m : ℤ) + 1, by push_cast; ring⟩
    have h1 : 3 ∣ Int.gcd (4 - 1 : ℤ) (2 * ((3 * m : ℕ) : ℤ) + 3) :=
      Int.dvd_gcd (by decide) h3dvd
    have h2 : Int.gcd (4 - 1 : ℤ) (2 * ((3 * m : ℕ) : ℤ) + 3) ∣ 3 := by
      have hd := Int.gcd_dvd_left (4 - 1 : ℤ) (2 * ((3 * m : ℕ) : ℤ) + 3)
      rw [show (4 - 1 : ℤ) = ((3 : ℕ) : ℤ) by decide] at hd
      exact Int.ofNat_dvd.mp hd
    exact Nat.dvd_antisymm h2 h1
  exact ⟨hgcd4, hgcd3⟩

/-- Whenever `3 ∣ k`, `Papers.arxiv_2608_00889.b5WitnessTriangle k` has exactly `k` interior
lattice points. -/
theorem interiorLatticeCount_b5WitnessTriangle {k : ℕ} (hk : 3 ∣ k) :
    interiorLatticeCount (b5WitnessTriangle k) = k := by
  have hpick := pick_canonicalLatticeTriangle 4 (2 * (k : ℤ) + 3) (by omega)
  rw [← b5WitnessTriangle_def, boundaryLatticeCount_b5WitnessTriangle hk] at hpick
  omega

/-- The number of interior lattice points of `Papers.arxiv_2608_00889.b5WitnessTriangle k` on the
vertical line `x = 1` equals `(k + 1) / 2`. -/
theorem ncard_interior_b5WitnessTriangle_on_x_eq_one (k : ℕ) :
    (latticePoints (interior (b5WitnessTriangle k).closedInterior) ∩
      {z : Fin 2 → ℤ | z 0 = 1}).ncard = (k + 1) / 2 := by
  let f : Fin ((k + 1) / 2) → Fin 2 → ℤ := fun y ↦ ![1, (y.val : ℤ) + 1]
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ heq
    have h1 := congrFun heq 1
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact Fin.ext (by omega)
  have hset : latticePoints (interior (b5WitnessTriangle k).closedInterior) ∩
      {z : Fin 2 → ℤ | z 0 = 1} = Set.range f := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_range, b5WitnessTriangle_def,
      mem_interior_canonicalLatticeTriangle_vec_iff]
    refine ⟨fun ⟨⟨hz1, hlt1, hlt2⟩, hz0⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [hz0] at hlt1 hlt2
      have hm_lt : (z 1 - 1).toNat < (k + 1) / 2 := by omega
      refine ⟨⟨(z 1 - 1).toNat, hm_lt⟩, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [f, hz0]
      · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · rw [← hy]
      have hy_lt : y.val < (k + 1) / 2 := y.isLt
      refine ⟨⟨by simp [f], ?_, by simp [f]⟩, by simp [f]⟩
      simp [f]; omega
  rw [hset, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Arithmetic floor identity: `(k + 1) / 2 = (Int.floor (((k : ℝ) + 1) / 2)).toNat` for all
`k : ℕ`. -/
theorem add_one_div_two_eq_toNat_floor (k : ℕ) :
    (k + 1) / 2 = (Int.floor (((k : ℝ) + 1) / 2)).toNat := by
  have hfl : Int.floor (((k : ℝ) + 1) / 2) = (((k + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
      have hle_r : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hle
      simp only [Int.cast_natCast]
      linarith
    · have hlt : k + 1 < 2 * ((k + 1) / 2) + 2 := by omega
      have hlt_r : (k : ℝ) + 1 < (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hlt
      simp only [Int.cast_natCast]
      linarith
  rw [hfl, Int.toNat_natCast]

/-- Floor-function identity for the interior lattice-point count on `x = 1` of
`Papers.arxiv_2608_00889.b5WitnessTriangle k`. -/
theorem ncard_interior_b5WitnessTriangle_on_x_eq_one_eq_floor (k : ℕ) :
    (latticePoints (interior (b5WitnessTriangle k).closedInterior) ∩
      {z : Fin 2 → ℤ | z 0 = 1}).ncard = (Int.floor (((k : ℝ) + 1) / 2)).toNat := by
  rw [ncard_interior_b5WitnessTriangle_on_x_eq_one, add_one_div_two_eq_toNat_floor]

/-- Whenever `3 ≤ k`, the count `(k + 1) / 2` satisfies `2 ≤ (k + 1) / 2 ≤ k - 1`. -/
theorem two_le_and_le_sub_one_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ (k + 1) / 2 ∧ (k + 1) / 2 ≤ k - 1 := by
  omega

/-- For any positive multiple `k` of `3`, the interior lattice points of
`Papers.arxiv_2608_00889.b5WitnessTriangle k` are not collinear. -/
theorem not_areInteriorLatticePointsCollinear_b5WitnessTriangle {k : ℕ}
    (hk_pos : 0 < k) (hk_dvd : 3 ∣ k) :
    ¬ AreInteriorLatticePointsCollinear (b5WitnessTriangle k) := by
  have hk3 : 3 ≤ k := Nat.le_of_dvd hk_pos hk_dvd
  have hp : ![1, 1] ∈ latticePoints (interior (b5WitnessTriangle k).closedInterior) := by
    rw [b5WitnessTriangle_def, mem_interior_canonicalLatticeTriangle_iff]
    omega
  have hq : ![1, 2] ∈ latticePoints (interior (b5WitnessTriangle k).closedInterior) := by
    rw [b5WitnessTriangle_def, mem_interior_canonicalLatticeTriangle_iff]
    omega
  have hoff : ∃ r : Fin 2 → ℤ,
      r ∈ latticePoints (interior (b5WitnessTriangle k).closedInterior) ∧ r 0 ≠ 1 := by
    by_contra! hall
    have hsub : latticePoints (interior (b5WitnessTriangle k).closedInterior) ⊆
        latticePoints (interior (b5WitnessTriangle k).closedInterior) ∩
          {z : Fin 2 → ℤ | z 0 = 1} := fun z hz ↦ ⟨hz, hall z hz⟩
    have hfin_on : (latticePoints (interior (b5WitnessTriangle k).closedInterior) ∩
        {z : Fin 2 → ℤ | z 0 = 1}).Finite := by
      have hbdd : Bornology.IsBounded (interior (b5WitnessTriangle k).closedInterior) := by
        rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior]
        exact (b5WitnessTriangle k).toPolygon.isBounded_hull.subset interior_subset
      exact (finite_latticePoints_of_isBounded hbdd).inter_of_left _
    have hle := Set.ncard_le_ncard hsub hfin_on
    rw [ncard_interior_b5WitnessTriangle_on_x_eq_one, ← interiorLatticeCount_def,
      interiorLatticeCount_b5WitnessTriangle hk_dvd] at hle
    have hbounds := two_le_and_le_sub_one_of_three_le hk3
    omega
  obtain ⟨r, hr, hr0⟩ := hoff
  refine not_areInteriorLatticePointsCollinear_of_intDet2_ne_zero hp hq hr ?_
  simp only [intDet2_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  omega

/-- For every positive integer `k`, either there exists a lattice triangle with `5` boundary
lattice points and `k` non-collinear interior lattice points, or no lattice triangle with `5`
boundary lattice points and `k` interior lattice points exists. -/
theorem exists_noncollinear_or_none_b5 {k : ℕ} (hk : 0 < k) :
    (∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsLatticeTriangle T ∧ boundaryLatticeCount T = 5 ∧ interiorLatticeCount T = k ∧
        ¬ AreInteriorLatticePointsCollinear T) ∨
      ¬ ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
        IsLatticeTriangle T ∧ boundaryLatticeCount T = 5 ∧ interiorLatticeCount T = k := by
  by_cases hk3 : 3 ∣ k
  · exact Or.inl ⟨b5WitnessTriangle k, isLatticeTriangle_b5WitnessTriangle k,
      boundaryLatticeCount_b5WitnessTriangle hk3, interiorLatticeCount_b5WitnessTriangle hk3,
      not_areInteriorLatticePointsCollinear_b5WitnessTriangle hk hk3⟩
  · refine Or.inr ?_
    rintro ⟨T, hT, hB, hI⟩
    exact hk3 (hI ▸ three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five hT hB)

/-- There are no `B5`-collinear integers. -/
theorem not_isBnCollinear_five (k : ℕ) : ¬ IsBnCollinear 5 k := by
  intro h
  obtain ⟨hk_pos, hex, hall⟩ := isBnCollinear_iff.mp h
  rcases exists_noncollinear_or_none_b5 hk_pos with ⟨T, hT, hB, hI, hncol⟩ | hnone
  · exact hncol (hall T hT hB hI)
  · exact hnone hex

end NonCollinearB5

end Papers.arxiv_2608_00889
