module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Triloki Nath and Manohar Choudhary, "Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem", arXiv:2601.11552, https://arxiv.org/abs/2601.11552. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11552/README.md. -/

public import Papers.arxiv_2601_11552.CaseA
public import Papers.arxiv_2601_11552.CaseB
public import TauCeti.Geometry.Polygon.Simple

/-!
# Unified Generalized Fagnano Theorem and Polygon Simplicity (`arXiv:2601.11552`)

Unified main theorem, unique-minimizer and `IsLeast` formulations, angular existence equivalence,
and simple-polygon / Jordan-curve realizations in general real inner-product affine spaces and `ℂ`
for Triloki Nath and Manohar Choudhary, *Minimal Perimeter Triangle in Nonconvex Quadrangle:
Generalized Fagnano Problem* (`FNC_Final_Draft.tex`).

## Main declarations

* `Papers.arxiv_2601_11552.generalizedFagnano_caseA_iff_angles`: angular existence equivalence
  `\eqref{existence}` characterizing when the perpendicular through `C` to `AC` meets both sides
  `AB` and `AD`.
* `Papers.arxiv_2601_11552.generalizedFagnano_theorem`: unified three-way trichotomy of Theorem
  `\label{maintheorem}` and its `2|MN|` / `2|BW|` upper-bound Remark over general real
  inner-product affine spaces.
* `Papers.arxiv_2601_11552.generalizedFagnano_existsUnique_minimizer`: existence and uniqueness
  of the minimal-perimeter admissible triangle `T : P × P × P`.
* `Papers.arxiv_2601_11552.generalizedFagnano_isLeast`, `Papers.arxiv_2601_11552.caseA_isLeast`,
  `Papers.arxiv_2601_11552.caseB_isLeast`, `Papers.arxiv_2601_11552.caseB_symm_isLeast`:
  `IsLeast` attainment for the set of admissible triangle perimeters.
* `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle.polygon_isSimple`,
  `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle.simplePolygon`,
  `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle.isJordanCurve_boundary`,
  `Papers.arxiv_2601_11552.IsNonconvexAcuteQuadrangle.map_complex_polygon_isSimple`: simplicity,
  `TauCeti.SimplePolygon ℝ P` realization, and Jordan-curve property of nonconvex acute quadrangles
  as `4`-gons in arbitrary real inner-product affine spaces and `ℂ`.

## Source correspondence

Formalizes the main theorem, angular existence criterion, and concluding remark of
`FNC_Final_Draft.tex` (Section 4):
* Theorem `\label{maintheorem}` (lines 177–184) and Remark (lines 552–555):
  `generalizedFagnano_theorem`, `generalizedFagnano_existsUnique_minimizer`,
  `generalizedFagnano_isLeast`.
* Equation `\eqref{existence}` (lines 194–199): `generalizedFagnano_caseA_iff_angles`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_11552

open EuclideanGeometry
open scoped Real EuclideanGeometry RealInnerProductSpace

/-! ### Unified Generalized Fagnano Theorem and Remark -/

section MainTheorem

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma existsUnique_minimizer_of_minSpec {A B C D X₀ Y₀ Z₀ : P}
    (hadm₀ : IsAdmissibleGenFagnano A B C D X₀ Y₀ Z₀)
    (hmin₀ : ∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
      trianglePerimeter X₀ Y₀ Z₀ ≤ trianglePerimeter X Y Z ∧
      (trianglePerimeter X₀ Y₀ Z₀ = trianglePerimeter X Y Z ↔
        X = X₀ ∧ Y = Y₀ ∧ Z = Z₀)) :
    ∃! T : P × P × P, IsAdmissibleGenFagnano A B C D T.1 T.2.1 T.2.2 ∧
      ∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter T.1 T.2.1 T.2.2 ≤ trianglePerimeter X Y Z := by
  refine ⟨(X₀, Y₀, Z₀), ⟨hadm₀, fun X Y Z hadm ↦ (hmin₀ X Y Z hadm).1⟩, ?_⟩
  rintro ⟨X, Y, Z⟩ ⟨hadm, hmin⟩
  have hle₁ : trianglePerimeter X₀ Y₀ Z₀ ≤ trianglePerimeter X Y Z := (hmin₀ X Y Z hadm).1
  have hle₂ : trianglePerimeter X Y Z ≤ trianglePerimeter X₀ Y₀ Z₀ := hmin X₀ Y₀ Z₀ hadm₀
  obtain ⟨rfl, rfl, rfl⟩ := (hmin₀ X Y Z hadm).2.mp (le_antisymm hle₁ hle₂)
  rfl

private lemma isLeast_of_minSpec {A B C D X₀ Y₀ Z₀ : P}
    (hadm₀ : IsAdmissibleGenFagnano A B C D X₀ Y₀ Z₀)
    (hmin₀ : ∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
      trianglePerimeter X₀ Y₀ Z₀ ≤ trianglePerimeter X Y Z) :
    IsLeast
      { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧ p = trianglePerimeter X Y Z }
      (trianglePerimeter X₀ Y₀ Z₀) := by
  refine ⟨⟨X₀, Y₀, Z₀, hadm₀, rfl⟩, ?_⟩
  rintro p ⟨X, Y, Z, hadm, rfl⟩
  exact hmin₀ X Y Z hadm

/-- Angular existence criterion for Case (A) of the generalized Fagnano problem on a nonconvex
acute quadrangle `ABCD`: the perpendicular through `C` to `AC` meets both segments `AB` and `AD`
if and only if `∠ A B C ≤ π / 2 - ∠ B A C` and `∠ A D C ≤ π / 2 - ∠ D A C`. -/
theorem generalizedFagnano_caseA_iff_angles {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    (Wbtw ℝ A (perpOnRayAB A B C) B ∧ Wbtw ℝ A (perpOnRayAD A D C) D) ↔
      (∠ A B C ≤ π / 2 - ∠ B A C ∧ ∠ A D C ≤ π / 2 - ∠ D A C) :=
  and_congr (perpOnRayAB_wbtw_iff h) (perpOnRayAD_wbtw_iff h)

/-- **Generalized Fagnano Theorem** (unified three-way trichotomy and upper-bound remark):
for any nonconvex acute quadrangle `ABCD` with reflex angle at `C`, letting `M := perpOnRayAB A B C`
and `N := perpOnRayAD A D C` be the intersections of the line through `C` perpendicular to `AC`
with lines `AB` and `AD`, one of three exhaustive cases holds:
* Case (A): `M` lies on `AB` and `N` lies on `AD`, and `(orthicFoot N A M, orthicFoot M A N, C)`
  is admissible, uniquely minimizes `trianglePerimeter` over all admissible triangles, and has
  perimeter `< 2 * dist M N`;
* Case (B1): `M` misses `AB` and `N` lies on `AD`, and the orthic triangle of
  `△(A, B, extBCtoAD h)` is admissible, uniquely minimizes `trianglePerimeter`, and has
  perimeter `< 2 * dist B (extBCtoAD h)`;
* Case (B2): `M` lies on `AB` and `N` misses `AD`, and the orthic triangle of
  `△(A, D, extBCtoAD h.symm)` is admissible, uniquely minimizes `trianglePerimeter`, and has
  perimeter `< 2 * dist D (extBCtoAD h.symm)`. -/
theorem generalizedFagnano_theorem {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    let M := perpOnRayAB A B C
    let N := perpOnRayAD A D C
    (Wbtw ℝ A M B ∧ Wbtw ℝ A N D ∧
      IsAdmissibleGenFagnano A B C D (orthicFoot N A M) (orthicFoot M A N) C ∧
      (∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter (orthicFoot N A M) (orthicFoot M A N) C ≤ trianglePerimeter X Y Z ∧
        (trianglePerimeter (orthicFoot N A M) (orthicFoot M A N) C = trianglePerimeter X Y Z ↔
          X = orthicFoot N A M ∧ Y = orthicFoot M A N ∧ Z = C)) ∧
      trianglePerimeter (orthicFoot N A M) (orthicFoot M A N) C < 2 * dist M N) ∨
    (¬ Wbtw ℝ A M B ∧ Wbtw ℝ A N D ∧
      IsAdmissibleGenFagnano A B C D
        (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h)) ∧
      (∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
            (orthicFoot A B (extBCtoAD h)) ≤ trianglePerimeter X Y Z ∧
        (trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
            (orthicFoot A B (extBCtoAD h)) = trianglePerimeter X Y Z ↔
          X = orthicFoot (extBCtoAD h) A B ∧ Y = orthicFoot B (extBCtoAD h) A ∧
            Z = orthicFoot A B (extBCtoAD h))) ∧
      trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
          (orthicFoot A B (extBCtoAD h)) < 2 * dist B (extBCtoAD h)) ∨
    (Wbtw ℝ A M B ∧ ¬ Wbtw ℝ A N D ∧
      IsAdmissibleGenFagnano A B C D
        (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
        (orthicFoot A D (extBCtoAD h.symm)) ∧
      (∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
            (orthicFoot A D (extBCtoAD h.symm)) ≤ trianglePerimeter X Y Z ∧
        (trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
            (orthicFoot A D (extBCtoAD h.symm)) = trianglePerimeter X Y Z ↔
          X = orthicFoot D (extBCtoAD h.symm) A ∧ Y = orthicFoot (extBCtoAD h.symm) A D ∧
            Z = orthicFoot A D (extBCtoAD h.symm))) ∧
      trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
          (orthicFoot A D (extBCtoAD h.symm)) < 2 * dist D (extBCtoAD h.symm)) := by
  by_cases hM : Wbtw ℝ A (perpOnRayAB A B C) B
  · by_cases hN : Wbtw ℝ A (perpOnRayAD A D C) D
    · exact Or.inl ⟨hM, hN, caseA_orthic_isAdmissible h hM hN,
        fun X Y Z hadm ↦ caseA_minPerimeter h hM hN hadm, caseA_minPerimeter_lt_two_mul_dist h⟩
    · have hN' : ¬ Wbtw ℝ A (perpOnRayAB A D C) D := by
        simpa only [perpOnRayAD_def, perpOnRayAB_def] using hN
      have hadm₀ : IsAdmissibleGenFagnano A B C D (orthicFoot D (extBCtoAD h.symm) A)
          (orthicFoot (extBCtoAD h.symm) A D) (orthicFoot A D (extBCtoAD h.symm)) := by
        have hsym := (caseB_orthic_isAdmissible h.symm hN').symm
        rwa [orthicFoot_comm D A (extBCtoAD h.symm)] at hsym
      exact Or.inr (Or.inr ⟨hM, hN, hadm₀,
        fun X Y Z hadm ↦ caseB_symm_minPerimeter h hN hadm,
        caseB_symm_minPerimeter_lt_two_mul_dist h hN⟩)
  · have hN : Wbtw ℝ A (perpOnRayAD A D C) D := (exists_perpOnRay_wbtw h).resolve_left hM
    have hadm₀ : IsAdmissibleGenFagnano A B C D (orthicFoot (extBCtoAD h) A B)
        (orthicFoot B (extBCtoAD h) A) (orthicFoot A B (extBCtoAD h)) := by
      have h' := caseB_orthic_isAdmissible h hM
      rwa [orthicFoot_comm B A (extBCtoAD h)] at h'
    exact Or.inr (Or.inl ⟨hM, hN, hadm₀,
      fun X Y Z hadm ↦ caseB_minPerimeter h hM hadm,
      caseB_minPerimeter_lt_two_mul_dist h hM⟩)

/-- For any nonconvex acute quadrangle `ABCD`, there exists a unique admissible triangle
`T : P × P × P` minimizing `trianglePerimeter`. -/
theorem generalizedFagnano_existsUnique_minimizer {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    ∃! T : P × P × P, IsAdmissibleGenFagnano A B C D T.1 T.2.1 T.2.2 ∧
      ∀ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z →
        trianglePerimeter T.1 T.2.1 T.2.2 ≤ trianglePerimeter X Y Z := by
  rcases generalizedFagnano_theorem h with
    ⟨_, _, hadm, hmin, _⟩ | ⟨_, _, hadm, hmin, _⟩ | ⟨_, _, hadm, hmin, _⟩
  · exact existsUnique_minimizer_of_minSpec hadm hmin
  · exact existsUnique_minimizer_of_minSpec hadm hmin
  · exact existsUnique_minimizer_of_minSpec hadm hmin

/-- The set of perimeters of all admissible triangles for a nonconvex acute quadrangle `ABCD`
attains its infimum (`IsLeast`). -/
theorem generalizedFagnano_isLeast {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D) :
    IsLeast
      { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧ p = trianglePerimeter X Y Z }
      (sInf { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧
        p = trianglePerimeter X Y Z }) := by
  obtain ⟨T, ⟨hadm, hmin⟩, _⟩ := generalizedFagnano_existsUnique_minimizer h
  have hleast := isLeast_of_minSpec hadm hmin
  rwa [hleast.csInf_eq]

/-- In Case (A), the set of admissible perimeters attains its `IsLeast` minimum at the orthic
perimeter of `△(A, perpOnRayAB A B C, perpOnRayAD A D C)`. -/
theorem caseA_isLeast {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : Wbtw ℝ A (perpOnRayAB A B C) B) (hN : Wbtw ℝ A (perpOnRayAD A D C) D) :
    IsLeast
      { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧ p = trianglePerimeter X Y Z }
      (trianglePerimeter (orthicFoot (perpOnRayAD A D C) A (perpOnRayAB A B C))
        (orthicFoot (perpOnRayAB A B C) A (perpOnRayAD A D C)) C) :=
  isLeast_of_minSpec (caseA_orthic_isAdmissible h hM hN)
    (fun _ _ _ hadm ↦ (caseA_minPerimeter h hM hN hadm).1)

/-- In Case (B1) (missing `AB`), the set of admissible perimeters attains its `IsLeast` minimum at
the orthic perimeter of `△(A, B, extBCtoAD h)`. -/
theorem caseB_isLeast {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hM : ¬ Wbtw ℝ A (perpOnRayAB A B C) B) :
    IsLeast
      { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧ p = trianglePerimeter X Y Z }
      (trianglePerimeter (orthicFoot (extBCtoAD h) A B) (orthicFoot B (extBCtoAD h) A)
        (orthicFoot A B (extBCtoAD h))) := by
  have hadm₀ : IsAdmissibleGenFagnano A B C D (orthicFoot (extBCtoAD h) A B)
      (orthicFoot B (extBCtoAD h) A) (orthicFoot A B (extBCtoAD h)) := by
    have h' := caseB_orthic_isAdmissible h hM
    rwa [orthicFoot_comm B A (extBCtoAD h)] at h'
  exact isLeast_of_minSpec hadm₀ (fun _ _ _ hadm ↦ (caseB_minPerimeter h hM hadm).1)

/-- In Case (B2) (missing `AD`), the set of admissible perimeters attains its `IsLeast` minimum at
the orthic perimeter of `△(A, D, extBCtoAD h.symm)`. -/
theorem caseB_symm_isLeast {A B C D : P} (h : IsNonconvexAcuteQuadrangle A B C D)
    (hN : ¬ Wbtw ℝ A (perpOnRayAD A D C) D) :
    IsLeast
      { p : ℝ | ∃ X Y Z, IsAdmissibleGenFagnano A B C D X Y Z ∧ p = trianglePerimeter X Y Z }
      (trianglePerimeter (orthicFoot D (extBCtoAD h.symm) A) (orthicFoot (extBCtoAD h.symm) A D)
        (orthicFoot A D (extBCtoAD h.symm))) := by
  have hN' : ¬ Wbtw ℝ A (perpOnRayAB A D C) D := by
    simpa only [perpOnRayAD_def, perpOnRayAB_def] using hN
  have hadm₀ : IsAdmissibleGenFagnano A B C D (orthicFoot D (extBCtoAD h.symm) A)
      (orthicFoot (extBCtoAD h.symm) A D) (orthicFoot A D (extBCtoAD h.symm)) := by
    have hsym := (caseB_orthic_isAdmissible h.symm hN').symm
    rwa [orthicFoot_comm D A (extBCtoAD h.symm)] at hsym
  exact isLeast_of_minSpec hadm₀ (fun _ _ _ hadm ↦ (caseB_symm_minPerimeter h hN hadm).1)

end MainTheorem

/-! ### Polygon Simplicity of Nonconvex Acute Quadrangles -/

section PolygonSimplicity

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma eq_of_vsub_comb_abd {A B D : P} (h : AffineIndependent ℝ ![A, B, D])
    {a₁ b₁ a₂ b₂ : ℝ}
    (heq : a₁ • (B -ᵥ A) + b₁ • (D -ᵥ A) = a₂ • (B -ᵥ A) + b₂ • (D -ᵥ A)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let w : Fin 3 → ℝ := ![-(a₁ - a₂ + (b₁ - b₂)), a₁ - a₂, b₁ - b₂]
  have hwsum : ∑ i : Fin 3, w i = 0 := by simp [w, Fin.sum_univ_three]; ring
  have hcomb : Finset.univ.weightedVSub ![A, B, D] w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum A,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    have hsub : (a₁ - a₂) • (B -ᵥ A) + (b₁ - b₂) • (D -ᵥ A) = 0 := by
      calc (a₁ - a₂) • (B -ᵥ A) + (b₁ - b₂) • (D -ᵥ A)
          = (a₁ • (B -ᵥ A) + b₁ • (D -ᵥ A)) - (a₂ • (B -ᵥ A) + b₂ • (D -ᵥ A)) := by module
        _ = 0 := sub_eq_zero.mpr heq
    simpa [w] using hsub
  have h0 := h Finset.univ w hwsum hcomb
  exact ⟨sub_eq_zero.mp (h0 1 (Finset.mem_univ _)), sub_eq_zero.mp (h0 2 (Finset.mem_univ _))⟩

private lemma edgePath_quad_vsub {A B C D : P} {tB tD : ℝ}
    (hC : C -ᵥ A = tB • (B -ᵥ A) + tD • (D -ᵥ A)) (k : Fin 4) (r : ℝ) :
    (⟨![A, B, C, D]⟩ : Polygon P 4).edgePath ℝ k r -ᵥ A =
      match k with
      | 0 => r • (B -ᵥ A) + (0 : ℝ) • (D -ᵥ A)
      | 1 => (1 - r + r * tB) • (B -ᵥ A) + (r * tD) • (D -ᵥ A)
      | 2 => ((1 - r) * tB) • (B -ᵥ A) + ((1 - r) * tD + r) • (D -ᵥ A)
      | 3 => (0 : ℝ) • (B -ᵥ A) + (1 - r) • (D -ᵥ A) := by
  fin_cases k
  · change AffineMap.lineMap A B r -ᵥ A = _
    rw [AffineMap.lineMap_apply, vadd_vsub, zero_smul, add_zero]
  · change AffineMap.lineMap B C r -ᵥ A = _
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A, hC]
    module
  · change AffineMap.lineMap C D r -ᵥ A = _
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right D C A, hC]
    module
  · change AffineMap.lineMap D A r -ᵥ A = _
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev D A]
    simp only [zero_smul, zero_add]
    module

/-- Every nonconvex acute quadrangle `ABCD` in a real inner-product affine space forms a simple
`4`-gon `⟨![A, B, C, D]⟩ : Polygon P 4` over `ℝ` (in particular, when `P = ℂ` or
`P = EuclideanSpace ℝ (Fin 2)`). -/
theorem IsNonconvexAcuteQuadrangle.polygon_isSimple {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    (⟨![A, B, C, D]⟩ : Polygon P 4).IsSimple ℝ := by
  refine ⟨fun i ↦ ?_, fun i j x hij hxi hxj ↦ ?_⟩
  · fin_cases i
    · exact h.ne_ab
    · exact h.ne_bc
    · exact h.ne_cd
    · exact h.ne_ad.symm
  · wlog hij_lt : i < j generalizing i j
    · have hji_lt : j < i := lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm
      exact (this j i hij.symm hxj hxi hji_lt).symm
    obtain ⟨tA, tB, tD, htA, htB, htD, hsum, hC⟩ := h.exists_barycentric
    rw [Polygon.edgeSet_eq_image_edgePath] at hxi hxj
    obtain ⟨s, hs, rfl⟩ := hxi
    obtain ⟨t, ht, hst⟩ := hxj
    have hvsub := congrArg (· -ᵥ A) hst.symm
    rw [edgePath_quad_vsub hC i s, edgePath_quad_vsub hC j t] at hvsub
    fin_cases i <;> fin_cases j
    all_goals try exact absurd hij_lt (by decide)
    · obtain ⟨ha, hb⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      have ht0 : t = 0 := (mul_eq_zero.mp hb.symm).resolve_right htD.ne'
      have hs1 : s = 1 := by nlinarith
      exact Or.inl ⟨by decide, by simp [Polygon.edgePath, hs1]⟩
    · obtain ⟨_, hb⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      exfalso
      nlinarith [ht.1, ht.2]
    · obtain ⟨ha, hb⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      have hs0 : s = 0 := ha
      exact Or.inr ⟨by decide, by simp [Polygon.edgePath, hs0]⟩
    · obtain ⟨ha, hb⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      have htA_eq : s * tA = (1 - t) * tA := by
        linear_combination (s - (1 - t)) * hsum - ha - hb
      have hst_sum : s = 1 - t := mul_right_cancel₀ htA.ne' htA_eq
      have ht0 : t = 0 := by linarith [show s * tD = (1 - t) * tD by rw [hst_sum]]
      have hs1 : s = 1 := by linarith
      exact Or.inl ⟨by decide, by simp [Polygon.edgePath, hs1]⟩
    · obtain ⟨ha, _⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      exfalso
      nlinarith [hs.1, hs.2]
    · obtain ⟨ha, _⟩ := eq_of_vsub_comb_abd h.affineIndependent hvsub
      have hs1 : s = 1 := by linarith [(mul_eq_zero.mp ha).resolve_right htB.ne']
      exact Or.inl ⟨by decide, by simp [Polygon.edgePath, hs1]⟩

/-- A nonconvex acute quadrangle `ABCD` packaged as a `TauCeti.SimplePolygon ℝ P`. -/
@[expose] def IsNonconvexAcuteQuadrangle.simplePolygon {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : TauCeti.SimplePolygon ℝ P where
  numVertices := 4
  toPolygon := ⟨![A, B, C, D]⟩
  isSimple := h.polygon_isSimple

/-- The number of vertices of `h.simplePolygon` is `4`. -/
@[simp] theorem IsNonconvexAcuteQuadrangle.simplePolygon_numVertices {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : h.simplePolygon.numVertices = 4 :=
  rfl

/-- The underlying `Polygon` of `h.simplePolygon` is `⟨![A, B, C, D]⟩`. -/
@[simp] theorem IsNonconvexAcuteQuadrangle.simplePolygon_toPolygon {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) : h.simplePolygon.toPolygon = ⟨![A, B, C, D]⟩ :=
  rfl

/-- The polygonal boundary of any nonconvex acute quadrangle `ABCD` is a Jordan curve. -/
theorem IsNonconvexAcuteQuadrangle.isJordanCurve_boundary {A B C D : P}
    (h : IsNonconvexAcuteQuadrangle A B C D) :
    TauCeti.IsJordanCurve ((⟨![A, B, C, D]⟩ : Polygon P 4).boundary ℝ) :=
  h.polygon_isSimple.isJordanCurve_boundary

/-- Mapping any nonconvex acute quadrangle `ABCD` in `EuclideanSpace ℝ (Fin 2)` into `ℂ` via
`Complex.orthonormalBasisOneI.repr.symm` produces a simple `4`-gon in `Polygon ℂ 4`. -/
theorem IsNonconvexAcuteQuadrangle.map_complex_polygon_isSimple
    {A B C D : EuclideanSpace ℝ (Fin 2)} (h : IsNonconvexAcuteQuadrangle A B C D) :
    ((⟨![A, B, C, D]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 4).map
      Complex.orthonormalBasisOneI.repr.symm).IsSimple ℝ :=
  h.polygon_isSimple.map (f := Complex.orthonormalBasisOneI.repr.symm.toLinearMap.toAffineMap)
    Complex.orthonormalBasisOneI.repr.symm.injective

end PolygonSimplicity

end Papers.arxiv_2601_11552
