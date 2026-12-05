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
# The $k = 5$ Case and Small-$k$ Classification for $B(T) = 4$

This module formalizes the $k = 5$ case of $B4$-collinearity and the classification of
$B4$-collinear integers $1 \le k \le 5$:

1. **Valid parameters at $k = 5$**: `Papers.arxiv_2608_00889.isValidB4_five_iff` shows that a
   canonical parameter `a : ℤ` is valid for $k = 5$ ($b = 12$) if and only if
   $a \equiv 2 \pmod{12}$ or $a \equiv 11 \pmod{12}$.
2. **Median collinearity**: when $a = 2 + 12m$
   (`Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_two`) or
   $a = 11 + 12m$
   (`Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_eleven`),
   the five interior lattice points of `Papers.arxiv_2608_00889.canonicalLatticeTriangle a 12 _`
   all lie on the open median from $(1, 0)$ to $(1 + 6m, 6)$ or from $(0, 0)$ to $(6 + 6m, 6)$,
   yielding `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five`.
3. **Classification for $1 \le k \le 5$**: `Papers.arxiv_2608_00889.isBnCollinear_four_five`
   establishes that $5$ is $B4$-collinear, and
   `Papers.arxiv_2608_00889.isBnCollinear_four_iff_of_le_five` concludes that the $B4$-collinear
   integers in $[1, 5]$ are precisely $1$, $2$, and $5$.

## Main declarations

* `Papers.arxiv_2608_00889.isValidB4_five_iff`
* `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_two`
* `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_eleven`
* `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five`
* `Papers.arxiv_2608_00889.isBnCollinear_four_five`
* `Papers.arxiv_2608_00889.isBnCollinear_four_iff_of_le_five`

## Source correspondence

* `main.tex` (Section 2.1 "The $k=5$ case"):
  - Theorem 7: `Papers.arxiv_2608_00889.isValidB4_five_iff`,
    `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_two`,
    `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five_case_eleven`,
    `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five`,
    `Papers.arxiv_2608_00889.isBnCollinear_four_five`.
  - Theorem 8: `Papers.arxiv_2608_00889.isBnCollinear_four_iff_of_le_five`.
-/

@[expose] public section

open Set AlgebraicGeometry Polygon

namespace Papers.arxiv_2608_00889

/-- A horizontal offset `a : ℤ` is valid for `B(T) = 4` and `I(T) = 5` (so `b = 12`) if and
only if `a % 12 = 2` or `a % 12 = 11`. -/
theorem isValidB4_five_iff (a : ℤ) : IsValidB4 a 5 ↔ a % 12 = 2 ∨ a % 12 = 11 := by
  rw [isValidB4_iff]
  have hb : (2 * ((5 : ℕ) : ℤ) + 2) = 12 := by norm_num
  rw [hb]
  set r : ℤ := a % 12
  have hg1 : Int.gcd a 12 = Int.gcd r 12 := (Int.gcd_emod a 12).symm
  have hdiv : r + 12 * (a / 12) = a := Int.emod_add_mul_ediv a 12
  have ha_sub : a - 1 = r - 1 + 12 * (a / 12) := by omega
  have hg2 : Int.gcd (a - 1) 12 = Int.gcd (r - 1) 12 := by
    rw [ha_sub, Int.gcd_add_mul_left_left]
  rw [hg1, hg2]
  have h0 : 0 ≤ r := Int.emod_nonneg a (by decide)
  have h12 : r < 12 := Int.emod_lt_of_pos a (by decide)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
      r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
    · rw [h]; decide

private lemma areInteriorLatticePointsCollinear_of_five_collinear_points
    {a : ℤ} (hvalid : IsValidB4 a 5) (p₀ v : Fin 2 → ℤ) (hv1 : v 1 = 1)
    (hmem : ∀ j : Fin 5,
      p₀ + ((j : ℤ) + 1) • v ∈
        latticePoints (interior (canonicalLatticeTriangle a 12 (by omega)).closedInterior)) :
    AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a 12 (by omega)) := by
  let T := canonicalLatticeTriangle a 12 (by omega)
  let S := latticePoints (interior T.closedInterior)
  have hbdd : Bornology.IsBounded (interior T.closedInterior) := by
    rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior]
    exact T.toPolygon.isBounded_hull.subset interior_subset
  have hfin : S.Finite := finite_latticePoints_of_isBounded hbdd
  have hS_card : S.ncard = 5 := by
    have hI := interiorLatticeCount_canonical_b4_of_isValidB4 hvalid
    rw [interiorLatticeCount_def] at hI
    exact hI
  let f : Fin 5 → Fin 2 → ℤ := fun j ↦ p₀ + ((j : ℤ) + 1) • v
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 := congr_fun hij 1
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1, mul_one] at h1
    exact Fin.ext (by omega)
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact hmem j
  have hrange_card : (Set.range f).ncard = 5 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  have hS_eq : Set.range f = S :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hS_card, hrange_card]) hfin
  rw [areInteriorLatticePointsCollinear_iff]
  change Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' S)
  rw [← hS_eq, collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨AlgebraicGeometry.intToEuclidean 2 p₀, AlgebraicGeometry.intToEuclidean 2 v, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨((j : ℝ) + 1), ?_⟩
  ext i
  simp only [f, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    intToEuclidean_apply, Pi.add_apply, Pi.smul_apply, Int.cast_add, Int.cast_mul,
    Int.cast_one, Int.cast_natCast]
  ring

/-- For `a = 2 + 12 * m`, the five interior lattice points of
`Papers.arxiv_2608_00889.canonicalLatticeTriangle a 12 _` lie on the open median from `(1, 0)` to
`(1 + 6 * m, 6)` and are therefore collinear. -/
theorem areInteriorLatticePointsCollinear_canonical_b4_five_case_two (m : ℤ) :
    AreInteriorLatticePointsCollinear
      (canonicalLatticeTriangle (2 + 12 * m) 12 (by omega)) := by
  refine areInteriorLatticePointsCollinear_of_five_collinear_points
    ((isValidB4_five_iff (2 + 12 * m)).mpr (Or.inl (by omega))) ![1, 0] ![m, 1] rfl fun j ↦ ?_
  rw [mem_interior_canonicalLatticeTriangle_vec_iff]
  have hj5 : (j : ℤ) + 1 ≤ 5 := by omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, mul_one]
  refine ⟨by omega, ?_, ?_⟩
  · have hlhs : (2 + 12 * m) * ((j : ℤ) + 1) =
        2 * ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    have hrhs : 12 * (1 + ((j : ℤ) + 1) * m) = 12 + 12 * (m * ((j : ℤ) + 1)) := by ring
    omega
  · have hlhs : 12 * (1 + ((j : ℤ) + 1) * m) = 12 + 12 * (m * ((j : ℤ) + 1)) := by ring
    have hrhs : 12 + (2 + 12 * m - 1) * ((j : ℤ) + 1) =
        12 + ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    omega

/-- For `a = 11 + 12 * m`, the five interior lattice points of
`Papers.arxiv_2608_00889.canonicalLatticeTriangle a 12 _` lie on the open median from `(0, 0)` to
`(6 + 6 * m, 6)` and are therefore collinear. -/
theorem areInteriorLatticePointsCollinear_canonical_b4_five_case_eleven (m : ℤ) :
    AreInteriorLatticePointsCollinear
      (canonicalLatticeTriangle (11 + 12 * m) 12 (by omega)) := by
  refine areInteriorLatticePointsCollinear_of_five_collinear_points
    ((isValidB4_five_iff (11 + 12 * m)).mpr (Or.inr (by omega))) ![0, 0] ![1 + m, 1] rfl
    fun j ↦ ?_
  rw [mem_interior_canonicalLatticeTriangle_vec_iff]
  have hj5 : (j : ℤ) + 1 ≤ 5 := by omega
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, mul_one]
  refine ⟨by omega, ?_, ?_⟩
  · have hlhs : (11 + 12 * m) * ((j : ℤ) + 1) =
        11 * ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    have hrhs : 12 * (((j : ℤ) + 1) * (1 + m)) =
        12 * ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    omega
  · have hlhs : 12 * (((j : ℤ) + 1) * (1 + m)) =
        12 * ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    have hrhs : 12 + (11 + 12 * m - 1) * ((j : ℤ) + 1) =
        12 + 10 * ((j : ℤ) + 1) + 12 * (m * ((j : ℤ) + 1)) := by ring
    omega

/-- Every canonical lattice triangle with `4` boundary lattice points and `5` interior lattice
points has collinear interior lattice points. -/
theorem areInteriorLatticePointsCollinear_canonical_b4_five {a : ℤ} (h : IsValidB4 a 5) :
    AreInteriorLatticePointsCollinear (canonicalLatticeTriangle a 12 (by omega)) := by
  have hmod := (isValidB4_five_iff a).mp h
  set m : ℤ := a / 12
  have hdiv : a % 12 + 12 * m = a := Int.emod_add_mul_ediv a 12
  rcases hmod with h2 | h11
  · have ha : a = 2 + 12 * m := by omega
    rw [ha]
    exact areInteriorLatticePointsCollinear_canonical_b4_five_case_two m
  · have ha : a = 11 + 12 * m := by omega
    rw [ha]
    exact areInteriorLatticePointsCollinear_canonical_b4_five_case_eleven m

/-- `5` is `B4`-collinear. -/
theorem isBnCollinear_four_five : IsBnCollinear 4 5 := by
  rw [isBnCollinear_four_iff_forall_isValidB4 (by omega)]
  intro a ha
  exact areInteriorLatticePointsCollinear_canonical_b4_five ha

/-- For `1 ≤ k ≤ 5`, `k` is `B4`-collinear if and only if `k = 1`, `k = 2`, or `k = 5`. -/
theorem isBnCollinear_four_iff_of_le_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    IsBnCollinear 4 k ↔ k = 1 ∨ k = 2 ∨ k = 5 := by
  constructor
  · intro hk
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (not_isBnCollinear_four_three hk)
    · exact False.elim (not_isBnCollinear_four_four hk)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact isBnCollinear_four_one
    · exact isBnCollinear_four_two
    · exact isBnCollinear_four_five

end Papers.arxiv_2608_00889
