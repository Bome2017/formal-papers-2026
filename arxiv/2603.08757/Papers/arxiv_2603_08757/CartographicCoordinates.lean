module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.ChordalCoordinates
public import Papers.arxiv_2603_08757.DihedralDecompositions

import Mathlib.Tactic.Ring

/-!
# Cartographic Polygon Coordinates and Dihedral Orbit Averaging

Formalization of cartographic coordinate systems, barycentric convexity of cartographic
coordinates, dihedral orbit invariance, CDS invariance on quadrilaterals and hexagons, and the
two-element orbit formula for `quadDecompDiag02` and `hexDecompCentral` from Section 5 of
Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_08757.cartographicCoord`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_apply`,
  `Papers.arxiv_2603_08757.ketReal_cartographicCoord`.
* `Papers.arxiv_2603_08757.cartographicCoord_isCoordSystem`,
  `Papers.arxiv_2603_08757.cartographicCoord_partition_of_unity`,
  `Papers.arxiv_2603_08757.sum_ketReal_cartographicCoord`,
  `Papers.arxiv_2603_08757.cartographicCoord_linear_precision`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_vertex`.
* `Papers.arxiv_2603_08757.cartographicCoord_act_eq`,
  `Papers.arxiv_2603_08757.cartographicCoord_eq_of_mem_dihedralOrbit`,
  `Papers.arxiv_2603_08757.cartographicCoord_eq_of_four`,
  `Papers.arxiv_2603_08757.cartographicCoord_eq_of_cds_eq_six`.
* `Papers.arxiv_2603_08757.cartographicCoord_of_two_orbit`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_quadDecompDiag02`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_hexDecompCentral`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Section 5):
  - `\label{D:CartoCDS}`, `\label{E:CartoCDS}`: `cartographicCoord`, `cartographicCoord_def`,
    `coe_cartographicCoord_apply`, `ketReal_cartographicCoord`.
  - `\label{T:CartoCDS}`: `cartographicCoord_isCoordSystem`,
    `cartographicCoord_partition_of_unity`, `sum_ketReal_cartographicCoord`,
    `cartographicCoord_linear_precision`, `coe_cartographicCoord_vertex`.
  - `\label{SSS:CartoCDS}`, `\label{E:averaged}`:
    `cartographicCoord_act_eq`, `cartographicCoord_eq_of_mem_dihedralOrbit`,
    `cartographicCoord_eq_of_four`, `cartographicCoord_eq_of_cds_eq_six`,
    `cartographicCoord_of_two_orbit`, `coe_cartographicCoord_quadDecompDiag02`,
    `coe_cartographicCoord_hexDecompCentral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08757

open EuclideanGeometry Finset
open scoped EuclideanGeometry

/-! ### Cartographic Coordinate Systems and Convexity Theorem -/

/-- Cartographic coordinate system $|\mathbf{v}\rangle_\kappa$ obtained as the uniform barycentric
average over `DihedralGroup n` of the chordal coordinate systems `chordalCoord poly hpoly (δ.act g)`
in `Fin n → poly.hull ℝ → unitInterval`. -/
noncomputable def cartographicCoord {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    Fin n → poly.hull ℝ → unitInterval :=
  Barycentric.uniformComb (DihedralGroup n) fun g ↦ chordalCoord poly hpoly (δ.act g)

/-- Definitional unfolding of `cartographicCoord`. -/
theorem cartographicCoord_def {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    cartographicCoord poly hpoly δ =
      Barycentric.uniformComb (DihedralGroup n) fun g ↦ chordalCoord poly hpoly (δ.act g) := by
  rfl

/-- Pointwise real-valued formula `(1 / (2 * n)) * ∑ g : DihedralGroup n, ...` for
`cartographicCoord`. -/
@[simp, grind =] theorem coe_cartographicCoord_apply {n : ℕ} [NeZero n]
    (poly : Polygon Plane n) (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (δ : ChordalDecomposition n) (v : Fin n) (a : poly.hull ℝ) :
    (cartographicCoord poly hpoly δ v a : ℝ) =
      (1 / (2 * (n : ℝ))) * ∑ g : DihedralGroup n, (chordalCoord poly hpoly (δ.act g) v a : ℝ) := by
  rw [cartographicCoord_def, Barycentric.uniformComb_pi_apply, Barycentric.uniformComb_pi_apply,
    Barycentric.uniformComb_unitInterval_coe, card_dihedralGroup_eq_two_mul]
  push_cast; rw [one_div]

/-- Ket-space averaging identity $|\mathbf{v}\rangle_\kappa = \frac{1}{2n} \sum_{g \in D_n}
|\mathbf{v}\rangle_{\delta g}$ in `poly.hull ℝ → ℝ`. -/
theorem ketReal_cartographicCoord {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) :
    ketReal (cartographicCoord poly hpoly δ) v =
      (1 / (2 * (n : ℝ))) •
        ∑ g : DihedralGroup n, ketReal (chordalCoord poly hpoly (δ.act g)) v := by
  funext a
  simp only [ketReal_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    coe_cartographicCoord_apply]

/-- Every chordal decomposition `δ` produces a genuine coordinate system
`cartographicCoord poly hpoly δ` on the barycentric algebra `poly.hull ℝ`. -/
theorem cartographicCoord_isCoordSystem {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    @IsCoordSystem (poly.hull ℝ) (Fin n) _
      (Convex.toBarycentricAlgebra (poly.convex_hull ℝ))
      (fun v ↦ ⟨poly v, poly.apply_mem_hull ℝ v⟩) (cartographicCoord poly hpoly δ) := by
  rw [cartographicCoord_def,
    ← @mem_coordSystemSubalgebra_iff (poly.hull ℝ) (Fin n) _
      (Convex.toBarycentricAlgebra (poly.convex_hull ℝ))]
  exact @uniformComb_mem_coordSystemSubalgebra (poly.hull ℝ) (Fin n) _
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) (DihedralGroup n) _ _
    (fun v ↦ ⟨poly v, poly.apply_mem_hull ℝ v⟩)
    (fun g ↦ chordalCoord poly hpoly (δ.act g))
    (fun g ↦ (@mem_coordSystemSubalgebra_iff (poly.hull ℝ) (Fin n) _
      (Convex.toBarycentricAlgebra (poly.convex_hull ℝ))
      (fun v ↦ ⟨poly v, poly.apply_mem_hull ℝ v⟩) _).mpr
      (chordalCoord_isCoordSystem poly hpoly (δ.act g)))

/-- Pointwise partition-of-unity identity $\sum_{v \in V} \langle \mathbf{a} | \mathbf{v}
\rangle_\kappa = 1$ for `cartographicCoord`. -/
theorem cartographicCoord_partition_of_unity {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (a : poly.hull ℝ) :
    ∑ v : Fin n, (cartographicCoord poly hpoly δ v a : ℝ) = 1 :=
  @IsCoordSystem.sum_eq_one (poly.hull ℝ) (Fin n) _
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) _
    (cartographicCoord poly hpoly δ) (cartographicCoord_isCoordSystem poly hpoly δ) a

/-- Functional ket partition-of-unity identity $\sum_{\mathbf{v} \in V} |\mathbf{v}\rangle_\kappa =
\mathds{1}_\Pi$ for `cartographicCoord`. -/
theorem sum_ketReal_cartographicCoord {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    (∑ v : Fin n, ketReal (cartographicCoord poly hpoly δ) v) =
      fun a ↦ (charUnit (Set.univ : Set (poly.hull ℝ)) a : ℝ) :=
  @IsCoordSystem.sum_ketReal_eq_charUnit_univ (poly.hull ℝ) (Fin n) _
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) _
    (cartographicCoord poly hpoly δ) (cartographicCoord_isCoordSystem poly hpoly δ)

/-- Vector linear precision $\sum_{v \in V} \langle \mathbf{a} | \mathbf{v} \rangle_\kappa
\mathbf{v} = \mathbf{a}$ for `cartographicCoord`. -/
theorem cartographicCoord_linear_precision {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (a : poly.hull ℝ) :
    ∑ v : Fin n, (cartographicCoord poly hpoly δ v a : ℝ) • poly v = a.1 :=
  ((isCoordSystem_convex_iff (poly.convex_hull ℝ) _ _).mp
    (cartographicCoord_isCoordSystem poly hpoly δ) a).2

/-- Kronecker-delta evaluation of `cartographicCoord` at polygon vertices `poly i`. -/
theorem coe_cartographicCoord_vertex {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v i : Fin n) :
    (cartographicCoord poly hpoly δ v ⟨poly i, poly.apply_mem_hull ℝ i⟩ : ℝ) =
      if i = v then 1 else 0 := by
  rw [coe_cartographicCoord_apply]
  simp_rw [coe_chordalCoord_vertex]
  rw [Finset.sum_const, Finset.card_univ, card_dihedralGroup_eq_two_mul, nsmul_eq_mul]
  have hn0 : (2 * (n : ℝ)) ≠ 0 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); linarith
  push_cast; split_ifs with hiv
  · rw [mul_one, one_div_mul_cancel hn0]
  · simp

/-! ### Dihedral Orbit Invariance, CDS Uniqueness, and Two-Element Orbit Formula -/

/-- Right `DihedralGroup n` orbit invariance of `cartographicCoord`. -/
@[simp] theorem cartographicCoord_act_eq {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (h : DihedralGroup n) :
    cartographicCoord poly hpoly (δ.act h) = cartographicCoord poly hpoly δ := by
  rw [cartographicCoord_def, cartographicCoord_def]
  have hfun : (fun g : DihedralGroup n ↦ chordalCoord poly hpoly ((δ.act h).act g)) =
      (fun g : DihedralGroup n ↦ chordalCoord poly hpoly (δ.act g)) ∘ ⇑(Equiv.mulLeft h) := by
    funext g; simp [ChordalDecomposition.act_mul]
  rw [hfun, Barycentric.uniformComb_reindex]

/-- Any two chordal decompositions in the same `DihedralGroup n` orbit induce the same
`cartographicCoord`. -/
theorem cartographicCoord_eq_of_mem_dihedralOrbit {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {δ δ' : ChordalDecomposition n}
    (h : δ' ∈ δ.dihedralOrbit) :
    cartographicCoord poly hpoly δ' = cartographicCoord poly hpoly δ := by
  obtain ⟨g, rfl⟩ := ChordalDecomposition.mem_dihedralOrbit_iff.mp h
  exact cartographicCoord_act_eq poly hpoly δ g

/-- All chordal decompositions of a quadrilateral (`n = 4`) yield the same cartographic coordinate
system. -/
theorem cartographicCoord_eq_of_four (poly : Polygon Plane 4)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ₁ δ₂ : ChordalDecomposition 4) :
    cartographicCoord poly hpoly δ₁ = cartographicCoord poly hpoly δ₂ := by
  have horb : ∀ δ : ChordalDecomposition 4, δ ∈ quadDecompDiag02.dihedralOrbit := fun δ ↦ by
    rw [dihedralOrbit_quadDecompDiag02]
    rcases quadDecomp_cases δ with rfl | rfl <;> simp
  exact (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly (horb δ₁)).trans
    (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly (horb δ₂)).symm

/-- On a hexagon (`n = 6`), two chordal decompositions with the same chordal degree sequence induce
the same cartographic coordinate system. -/
theorem cartographicCoord_eq_of_cds_eq_six (poly : Polygon Plane 6)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {δ₁ δ₂ : ChordalDecomposition 6}
    (hcds : δ₁.chordalDegreeSeq = δ₂.chordalDegreeSeq) :
    cartographicCoord poly hpoly δ₁ = cartographicCoord poly hpoly δ₂ := by
  rcases mem_hexOrbits δ₁ with h1 | h1 | h1
  · have h2 : δ₂ ∈ hexDecompFan.dihedralOrbit :=
      (mem_dihedralOrbit_hexDecompFan_iff_cds δ₂).mpr
        (hcds.symm.trans ((mem_dihedralOrbit_hexDecompFan_iff_cds δ₁).mp h1))
    exact (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h1).trans
      (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h2).symm
  · have h2 : δ₂ ∈ hexDecompZigzag.dihedralOrbit :=
      (mem_dihedralOrbit_hexDecompZigzag_iff_cds δ₂).mpr
        (hcds.symm.trans ((mem_dihedralOrbit_hexDecompZigzag_iff_cds δ₁).mp h1))
    exact (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h1).trans
      (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h2).symm
  · have h2 : δ₂ ∈ hexDecompCentral.dihedralOrbit :=
      (mem_dihedralOrbit_hexDecompCentral_iff_cds δ₂).mpr
        (hcds.symm.trans ((mem_dihedralOrbit_hexDecompCentral_iff_cds δ₁).mp h1))
    exact (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h1).trans
      (cartographicCoord_eq_of_mem_dihedralOrbit poly hpoly h2).symm

/-- Reduction of `cartographicCoord` to the midpoint average `2⁻¹ * (c₁ + c₂)` whenever the
`DihedralGroup n` orbit of `δ` consists of two distinct decompositions `δ₁ ≠ δ₂`, each occurring
`n` times. -/
theorem cartographicCoord_of_two_orbit {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ δ₁ δ₂ : ChordalDecomposition n)
    (hne : δ₁ ≠ δ₂) (hcases : ∀ g : DihedralGroup n, δ.act g = δ₁ ∨ δ.act g = δ₂)
    (hc1 : (Finset.univ.filter fun g : DihedralGroup n ↦ δ.act g = δ₁).card = n)
    (hc2 : (Finset.univ.filter fun g : DihedralGroup n ↦ δ.act g = δ₂).card = n)
    (v : Fin n) (a : poly.hull ℝ) :
    (cartographicCoord poly hpoly δ v a : ℝ) =
      2⁻¹ * ((chordalCoord poly hpoly δ₁ v a : ℝ) + (chordalCoord poly hpoly δ₂ v a : ℝ)) := by
  let S₁ := Finset.univ.filter fun g : DihedralGroup n ↦ δ.act g = δ₁
  let S₂ := Finset.univ.filter fun g : DihedralGroup n ↦ δ.act g = δ₂
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun g hg₁ hg₂ ↦
    hne ((mem_filter.mp hg₁).2.symm.trans (mem_filter.mp hg₂).2)
  have huniv : (Finset.univ : Finset (DihedralGroup n)) = S₁ ∪ S₂ := by
    ext g; simp only [S₁, S₂, mem_univ, mem_union, mem_filter, true_and, true_iff]; exact hcases g
  rw [coe_cartographicCoord_apply, huniv, Finset.sum_union hdisj]
  have hs1 : ∑ g ∈ S₁, (chordalCoord poly hpoly (δ.act g) v a : ℝ) =
      (n : ℝ) * (chordalCoord poly hpoly δ₁ v a : ℝ) := by
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(mem_filter.mp hg).2], Finset.sum_const, hc1,
      nsmul_eq_mul]
  have hs2 : ∑ g ∈ S₂, (chordalCoord poly hpoly (δ.act g) v a : ℝ) =
      (n : ℝ) * (chordalCoord poly hpoly δ₂ v a : ℝ) := by
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(mem_filter.mp hg).2], Finset.sum_const, hc2,
      nsmul_eq_mul]
  rw [hs1, hs2]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn0]

/-- Two-element orbit average for the quadrilateral decomposition `quadDecompDiag02`. -/
theorem coe_cartographicCoord_quadDecompDiag02 (poly : Polygon Plane 4)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (v : Fin 4) (a : poly.hull ℝ) :
    (cartographicCoord poly hpoly quadDecompDiag02 v a : ℝ) =
      2⁻¹ * ((chordalCoord poly hpoly quadDecompDiag02 v a : ℝ) +
        (chordalCoord poly hpoly quadDecompDiag13 v a : ℝ)) :=
  cartographicCoord_of_two_orbit poly hpoly quadDecompDiag02 quadDecompDiag02 quadDecompDiag13
    (fun h ↦ by
      have hm : s((0 : Fin 4), 2) ∈ quadDecompDiag13.chords := h ▸ by simp
      simp at hm)
    quadDecompDiag02_act_cases card_stabilizer_quadDecompDiag02 card_transporter_quadDecompDiag02
    v a

/-- Two-element orbit average `(chordalCoord δ₁ + chordalCoord δ₂) / 2` for the central-triangle
hexagon decomposition `hexDecompCentral`. -/
theorem coe_cartographicCoord_hexDecompCentral (poly : Polygon Plane 6)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (v : Fin 6) (a : poly.hull ℝ) :
    (cartographicCoord poly hpoly hexDecompCentral v a : ℝ) =
      2⁻¹ * ((chordalCoord poly hpoly hexDecompCentral v a : ℝ) +
        (chordalCoord poly hpoly hexDecompCentralAlt v a : ℝ)) :=
  cartographicCoord_of_two_orbit poly hpoly hexDecompCentral hexDecompCentral hexDecompCentralAlt
    (fun h ↦ by
      have hm : s((0 : Fin 6), 2) ∈ hexDecompCentralAlt.chords := h ▸ by simp
      simp at hm)
    hexDecompCentral_act_cases card_stabilizer_hexDecompCentral card_transporter_hexDecompCentral
    v a

end Papers.arxiv_2603_08757

end
