module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.PluckerReduction
public import Papers.arxiv_2602_16104.DiscreteDiagram
public import Papers.arxiv_2602_16104.EsterovGusev

/-!
# Interior Points of $\mathrm{Pl}_{4,2}(\mathbb{Z})$: Realizable and Non-Realizable Families

This module formalizes Sections 7–8 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`):

- Interior positivity and strict Plücker inequalities (`IsInteriorPl42Int.pos_edgeCoeff4`,
  `IsInteriorPl42Int.strict_plucker`).
- Realizability of every element of $\mathrm{Pl}_{4,2}(\mathbb{Z})$ having two adjacent edges
  equal to `1` (`mem_SFV42Int_of_mem_Pl42Int_of_one_one`), and Theorem 7.1 (`thm_7_1_two_ones`).
- Non-realizability of the family `(1, a, b, a*c, b*c, r)` (`nonRealizableFamily`,
  `nonRealizableFamily_isInteriorPl42Int`, `thm_8_1_non_realizable`)
  together with the general Remark 8.2 criterion (`remark_8_2_non_realizable`), proving the strict
  inclusion $\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z}) \subsetneq \mathrm{Pl}_{4,2}(\mathbb{Z})$
  (`Pl42Int_not_subset_SFV42Int`) under standard Lean axioms.

## Main declarations

- `IsInteriorPl42Int.pos_edgeCoeff4`, `IsInteriorPl42Int.strict_plucker`: strict positivity and
  strict Plücker inequalities for interior points of `Pl42Int`.
- `mem_SFV42Int_of_mem_Pl42Int_of_one_one`, `thm_7_1_two_ones`: Section 7 realizability when two
  adjacent coordinates equal `1`.
- `nonRealizableFamily`, `nonRealizableFamily_def`, `nonRealizableFamily_isInteriorPl42Int`,
  `remark_8_2_non_realizable`, `thm_8_1_non_realizable`: Section 8 non-realizable interior points.
- `nonvacuity_interior_non_realizable`, `nonvacuity_interior_realizable`,
  `Pl42Int_not_subset_SFV42Int`: non-vacuity witnesses and proper containment.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 7:
  `mem_SFV42Int_of_mem_Pl42Int_of_one_one`, `thm_7_1_two_ones`.
- Section 8 (`\label{S:interior-out}`, Remark 8.2):
  `nonRealizableFamily`, `nonRealizableFamily_isInteriorPl42Int`, `remark_8_2_non_realizable`,
  `thm_8_1_non_realizable`, `Pl42Int_not_subset_SFV42Int`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Private lattice-polygon, permutation, and Plücker helpers -/

private lemma isPrimitiveVec_e1 : LatticePolytope.IsPrimitiveVec (![1, 0] : Fin 2 → ℤ) :=
  LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 0) rfl

private lemma isPrimitiveVec_e2 : LatticePolytope.IsPrimitiveVec (![0, 1] : Fin 2 → ℤ) :=
  LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 1) rfl

private lemma isPrimitiveVec_of_int_gcd_one (u : Fin 2 → ℤ) (h : Int.gcd (u 0) (u 1) = 1) :
    LatticePolytope.IsPrimitiveVec u := by
  rw [LatticePolytope.isPrimitiveVec_iff,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.gcd_insert, Finset.gcd_singleton]
  simp only [normalize_apply, normUnit_eq_one, Units.val_one, mul_one]
  exact h

private lemma isLatticePolygon_add {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) :
    IsLatticePolygon (P + Q) := by
  classical
  rw [isLatticePolygon_iff] at hP hQ ⊢
  obtain ⟨⟨S, rfl⟩, hPne⟩ := hP
  obtain ⟨⟨T, rfl⟩, hQne⟩ := hQ
  refine ⟨⟨S + T, ?_⟩, hPne.add hQne⟩
  rw [AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def,
    AlgebraicGeometry.latticePolytope_def, ← convexHull_add]
  congr 1
  ext x
  simp only [Set.mem_add, Set.mem_image, Finset.mem_coe, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add _ a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_add _ a b).symm⟩

private lemma normMixedArea_nat_smul_add_right {P Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ₁ : IsLatticePolygon Q₁) (hQ₂ : IsLatticePolygon Q₂) (k : ℕ) :
    normMixedArea P ((k : ℝ) • Q₁ + Q₂) =
      (k : ℝ) * normMixedArea P Q₁ + normMixedArea P Q₂ := by
  have h := normMixedArea_add_smul_right (Nat.cast_nonneg k) zero_le_one
    hP.toConvexBody hQ₁.toConvexBody hQ₂.toConvexBody
  simpa [hP.coe_toConvexBody, hQ₁.coe_toConvexBody, hQ₂.coe_toConvexBody] using h

private lemma dirLatticeWidth_latticePolytope_quad (a b c d u : Fin 2 → ℤ) :
    dirLatticeWidth u (AlgebraicGeometry.latticePolytope ({a, b, c, d} : Finset (Fin 2 → ℤ))) =
      ((max (a 0 * u 0 + a 1 * u 1)
          (max (b 0 * u 0 + b 1 * u 1)
            (max (c 0 * u 0 + c 1 * u 1) (d 0 * u 0 + d 1 * u 1))) +
        max (a 0 * (-u 0) + a 1 * (-u 1))
          (max (b 0 * (-u 0) + b 1 * (-u 1))
            (max (c 0 * (-u 0) + c 1 * (-u 1)) (d 0 * (-u 0) + d 1 * (-u 1)))) : ℤ) : ℝ) := by
  rw [dirLatticeWidth_latticePolytope ⟨a, by simp⟩ u,
    Finset.sup'_insert ⟨b, by simp⟩, Finset.sup'_insert ⟨c, by simp⟩,
    Finset.sup'_insert ⟨d, by simp⟩, Finset.sup'_singleton,
    Finset.sup'_insert ⟨b, by simp⟩, Finset.sup'_insert ⟨c, by simp⟩,
    Finset.sup'_insert ⟨d, by simp⟩, Finset.sup'_singleton]

private lemma edgeCoeff4_nonneg_of_mem_Pl42Int {p : MvPolynomial (Fin 4) ℤ} (hp : p ∈ Pl42Int)
    {i j : Fin 4} (hij : i ≠ j) : 0 ≤ edgeCoeff4 p i j := by
  rw [mem_Pl42Int_iff] at hp
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hp.2.1 i j hlt
  · rw [edgeCoeff4_comm]
    exact hp.2.1 j i hgt

private lemma exists_pair_univ_of_ne {i j : Fin 4} (hij : i ≠ j) :
    ∃ k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, 3, by decide⟩
  · exact ⟨1, 3, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨2, 3, by decide⟩
  · exact absurd rfl hij
  · exact ⟨0, 3, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨1, 3, by decide⟩
  · exact ⟨0, 3, by decide⟩
  · exact absurd rfl hij
  · exact ⟨0, 1, by decide⟩
  · exact ⟨1, 2, by decide⟩
  · exact ⟨0, 2, by decide⟩
  · exact ⟨0, 1, by decide⟩
  · exact absurd rfl hij

private lemma exists_perm_of_triple_ne {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ τ : Equiv.Perm (Fin 4), τ i = 0 ∧ τ j = 1 ∧ τ k = 2 := by
  classical
  let s : Finset (Fin 4) := ((Finset.univ.erase i).erase j).erase k
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hk_mem : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  have hs_card : s.card = 1 := by
    dsimp only [s]
    rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem hj_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hs_card
  have h_eq_l : ∀ x : Fin 4, x ≠ i → x ≠ j → x ≠ k → x = l := by
    intro x hxi hxj hxk
    have hx_mem : x ∈ s := by
      simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hxk, hxj, hxi⟩
    rw [hl, Finset.mem_singleton] at hx_mem
    exact hx_mem
  let f : Fin 4 → Fin 4 := fun x ↦
    if x = i then 0 else if x = j then 1 else if x = k then 2 else 3
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases hai : a = i <;> by_cases hbi : b = i
    · rw [hai, hbi]
    · simp only [hai, hbi, ↓reduceIte] at hab
      split_ifs at hab <;> exact absurd hab (by decide)
    · simp only [hai, hbi, ↓reduceIte] at hab
      split_ifs at hab <;> exact absurd hab (by decide)
    · simp only [hai, hbi, ↓reduceIte] at hab
      by_cases haj : a = j <;> by_cases hbj : b = j
      · rw [haj, hbj]
      · simp only [haj, hbj, ↓reduceIte] at hab
        split_ifs at hab <;> exact absurd hab (by decide)
      · simp only [haj, hbj, ↓reduceIte] at hab
        split_ifs at hab <;> exact absurd hab (by decide)
      · simp only [haj, hbj, ↓reduceIte] at hab
        by_cases hak : a = k <;> by_cases hbk : b = k
        · rw [hak, hbk]
        · simp only [hak, hbk, ↓reduceIte] at hab
          exact absurd hab (by decide)
        · simp only [hak, hbk, ↓reduceIte] at hab
          exact absurd hab (by decide)
        · exact (h_eq_l a hai haj hak).trans (h_eq_l b hbi hbj hbk).symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_, ?_, ?_⟩
  · change f i = 0; simp [f]
  · change f j = 1; simp [f, hij.symm]
  · change f k = 2; simp [f, hik.symm, hjk.symm]

private lemma strict_plucker_of_zero_first {p : MvPolynomial (Fin 4) ℤ}
    (h1 : edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 <
      edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3 + edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2)
    (h2 : edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3 <
      edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 + edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2)
    (h3 : edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2 <
      edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 + edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3)
    {j k l : Fin 4} (huniv : ({0, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    edgeCoeff4 p 0 l * edgeCoeff4 p j k <
      edgeCoeff4 p 0 j * edgeCoeff4 p k l + edgeCoeff4 p 0 k * edgeCoeff4 p j l := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at huniv ⊢
  all_goals
    try exact absurd huniv (by decide)
  · exact h3
  · rw [edgeCoeff4_comm p 2 3]; exact h2
  · rw [edgeCoeff4_comm p 1 2]; linarith [h3]
  · rw [edgeCoeff4_comm p 1 3, edgeCoeff4_comm p 1 2]; exact h1
  · rw [edgeCoeff4_comm p 1 3, edgeCoeff4_comm p 2 3]; linarith [h2]
  · rw [edgeCoeff4_comm p 2 3, edgeCoeff4_comm p 1 2, edgeCoeff4_comm p 1 3]; linarith [h1]

private lemma isInteriorPl42Int_of_three_strict {p : MvPolynomial (Fin 4) ℤ}
    (hp_sf : IsSFQuadForm4 p) (hp_nn : ∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j)
    (h1 : edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 <
      edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3 + edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2)
    (h2 : edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3 <
      edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 + edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2)
    (h3 : edgeCoeff4 p 0 3 * edgeCoeff4 p 1 2 <
      edgeCoeff4 p 0 1 * edgeCoeff4 p 2 3 + edgeCoeff4 p 0 2 * edgeCoeff4 p 1 3) :
    IsInteriorPl42Int p := by
  have hstrict : ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
      edgeCoeff4 p i l * edgeCoeff4 p j k <
        edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l := by
    intro i j k l huniv
    have h0 : (0 : Fin 4) ∈ ({i, j, k, l} : Finset (Fin 4)) := by
      rw [huniv]; exact Finset.mem_univ 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with hi | hj | hk | hl
    · have hi' : i = 0 := hi.symm
      subst hi'
      exact strict_plucker_of_zero_first h1 h2 h3 huniv
    · have hj' : j = 0 := hj.symm
      subst hj'
      have huniv' : ({0, i, l, k} : Finset (Fin 4)) = Finset.univ := by
        rw [← huniv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hs := strict_plucker_of_zero_first h1 h2 h3 huniv'
      rw [edgeCoeff4_comm p 0 i, edgeCoeff4_comm p l k]
      linarith [hs]
    · have hk' : k = 0 := hk.symm
      subst hk'
      have huniv' : ({0, l, i, j} : Finset (Fin 4)) = Finset.univ := by
        rw [← huniv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hs := strict_plucker_of_zero_first h1 h2 h3 huniv'
      rw [edgeCoeff4_comm p 0 j, edgeCoeff4_comm p 0 i, edgeCoeff4_comm p l j,
        edgeCoeff4_comm p l i]
      linarith [hs]
    · have hl' : l = 0 := hl.symm
      subst hl'
      have huniv' : ({0, k, j, i} : Finset (Fin 4)) = Finset.univ := by
        rw [← huniv]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hs := strict_plucker_of_zero_first h1 h2 h3 huniv'
      rw [edgeCoeff4_comm p 0 i, edgeCoeff4_comm p k j, edgeCoeff4_comm p 0 k,
        edgeCoeff4_comm p j i, edgeCoeff4_comm p 0 j, edgeCoeff4_comm p k i]
      linarith [hs]
  have hmem : p ∈ Pl42Int :=
    mem_Pl42Int_iff.mpr ⟨hp_sf, hp_nn, fun i j k l huniv ↦ (hstrict i j k l huniv).le⟩
  refine isInteriorPl42Int_iff.mpr ⟨hmem, fun hbd ↦ ?_⟩
  rcases isBoundaryPl42Int_iff.mp hbd with ⟨_, i, j, k, l, huniv, heq⟩
  exact (hstrict i j k l huniv).ne heq

/-! ### Interior positivity, strict Plücker inequalities, and Section 7 (`Thm 7.1`) -/

/-- Every edge coefficient `edgeCoeff4 p i j` (`i ≠ j`) of an interior point of `Pl42Int` is
strictly positive. -/
theorem IsInteriorPl42Int.pos_edgeCoeff4 {p : MvPolynomial (Fin 4) ℤ}
    (hp : IsInteriorPl42Int p) {i j : Fin 4} (hij : i ≠ j) :
    0 < edgeCoeff4 p i j := by
  rw [isInteriorPl42Int_iff, mem_Pl42Int_iff] at hp
  have hmem : p ∈ Pl42Int := mem_Pl42Int_iff.mpr hp.1
  have hnn : 0 ≤ edgeCoeff4 p i j := edgeCoeff4_nonneg_of_mem_Pl42Int hmem hij
  by_contra hnot
  have h0 : edgeCoeff4 p i j = 0 := by omega
  obtain ⟨k, l, huniv⟩ := exists_pair_univ_of_ne hij
  have huniv' : ({i, l, j, k} : Finset (Fin 4)) = Finset.univ := by
    rw [← huniv]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hle1 := hp.1.2.2 i j k l huniv
  have hle2 := hp.1.2.2 i l j k huniv'
  rw [h0, zero_mul, zero_add] at hle1
  rw [h0, zero_mul, add_zero, edgeCoeff4_comm p j l] at hle2
  have heq : edgeCoeff4 p i l * edgeCoeff4 p j k =
      edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l := by
    rw [h0, zero_mul, zero_add]
    exact le_antisymm hle1 hle2
  exact hp.2 (isBoundaryPl42Int_iff.mpr ⟨hmem, i, j, k, l, huniv, heq⟩)

/-- All Plücker inequalities hold strictly at an interior point of `Pl42Int`. -/
theorem IsInteriorPl42Int.strict_plucker {p : MvPolynomial (Fin 4) ℤ}
    (hp : IsInteriorPl42Int p) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    edgeCoeff4 p i l * edgeCoeff4 p j k <
      edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l := by
  rw [isInteriorPl42Int_iff, mem_Pl42Int_iff] at hp
  exact lt_of_le_of_ne (hp.1.2.2 i j k l huniv) fun heq ↦
    hp.2 (isBoundaryPl42Int_iff.mpr ⟨mem_Pl42Int_iff.mpr hp.1, i, j, k, l, huniv, heq⟩)

/-- Every element `v ∈ Pl42Int` with `edgeCoeff4 v 0 1 = 1` and `edgeCoeff4 v 0 2 = 1` lies in
`SFV42Int`. Lattice points on `L_k` are realized using a Minkowski-sum parallelogram `P₃`, while
lattice points on `M_k` are realized using a trapezoid/quadrilateral `P₃`. -/
theorem mem_SFV42Int_of_mem_Pl42Int_of_one_one {v : MvPolynomial (Fin 4) ℤ} (hv : v ∈ Pl42Int)
    (h01 : edgeCoeff4 v 0 1 = 1) (h02 : edgeCoeff4 v 0 2 = 1) :
    v ∈ SFV42Int := by
  rw [mem_Pl42Int_iff] at hv
  let v03 : ℤ := edgeCoeff4 v 0 3
  let v12 : ℤ := edgeCoeff4 v 1 2
  let x : ℤ := edgeCoeff4 v 1 3
  let y : ℤ := edgeCoeff4 v 2 3
  have hv03_nn : 0 ≤ v03 := hv.2.1 0 3 (by decide)
  have hv12_nn : 0 ≤ v12 := hv.2.1 1 2 (by decide)
  have hx_nn : 0 ≤ x := hv.2.1 1 3 (by decide)
  have hy_nn : 0 ≤ y := hv.2.1 2 3 (by decide)
  have hpl1 : v03 * v12 ≤ x + y := by
    have h := hv.2.2 0 1 2 3 (by decide)
    dsimp only [v03, v12, x, y]
    rw [h01, h02, one_mul, one_mul] at h
    linarith
  have hpl2 : y ≤ x + v03 * v12 := by
    have h := hv.2.2 0 2 3 1 (by decide)
    dsimp only [v03, v12, x, y]
    rw [h01, h02, one_mul, one_mul, edgeCoeff4_comm v 1 3, edgeCoeff4_comm v 1 2] at h
    exact h
  have hpl3 : x ≤ v03 * v12 + y := by
    have h := hv.2.2 0 3 1 2 (by decide)
    dsimp only [v03, v12, x, y]
    rw [h01, h02, one_mul, one_mul, edgeCoeff4_comm v 1 3, edgeCoeff4_comm v 2 3] at h
    exact h
  let P₀ : Set (EuclideanSpace ℝ (Fin 2)) := latticeSeg 0 ![1, 0]
  let P₁ : Set (EuclideanSpace ℝ (Fin 2)) := latticeSeg 0 ![0, 1]
  let P₂ : Set (EuclideanSpace ℝ (Fin 2)) := latticeSeg 0 ![v12, 1]
  have hP₀ : IsLatticePolygon P₀ := isLatticePolygon_latticeSeg _ _
  have hP₁ : IsLatticePolygon P₁ := isLatticePolygon_latticeSeg _ _
  have hP₂ : IsLatticePolygon P₂ := isLatticePolygon_latticeSeg _ _
  have hm01 : ((edgeCoeff4 v 0 1 : ℤ) : ℝ) = normMixedArea P₀ P₁ := by
    rw [h01, Int.cast_one]
    dsimp only [P₀, P₁]
    rw [normMixedArea_latticeSeg_zero]
    norm_num
  have hm02 : ((edgeCoeff4 v 0 2 : ℤ) : ℝ) = normMixedArea P₀ P₂ := by
    rw [h02, Int.cast_one]
    dsimp only [P₀, P₂]
    rw [normMixedArea_latticeSeg_zero]
    norm_num
  have hm12 : ((edgeCoeff4 v 1 2 : ℤ) : ℝ) = normMixedArea P₁ P₂ := by
    change (v12 : ℝ) = normMixedArea P₁ P₂
    dsimp only [P₁, P₂]
    rw [normMixedArea_latticeSeg_zero]
    norm_num [abs_neg, abs_of_nonneg (by exact_mod_cast hv12_nn : (0 : ℝ) ≤ (v12 : ℝ))]
  let s : ℤ := x + v03 * v12 - y
  have hs_nn : 0 ≤ s := by dsimp only [s]; omega
  by_cases hs_even : (2 : ℤ) ∣ s
  · obtain ⟨k, hk⟩ := hs_even
    have hk_nn : 0 ≤ k := by omega
    have hk_le_x : k ≤ x := by dsimp only [s] at hk; omega
    have hk_le_prod : k ≤ v03 * v12 := by dsimp only [s] at hk; omega
    let xm : ℕ := (x - k).toNat
    have hxm_cast : (xm : ℤ) = x - k := Int.toNat_of_nonneg (by omega)
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := latticeSeg 0 ![k, v03]
    have hQ : IsLatticePolygon Q := isLatticePolygon_latticeSeg _ _
    let P₃ : Set (EuclideanSpace ℝ (Fin 2)) := (xm : ℝ) • P₀ + Q
    have hP₃ : IsLatticePolygon P₃ := isLatticePolygon_add (hP₀.nat_smul xm) hQ
    have hm03 : ((edgeCoeff4 v 0 3 : ℤ) : ℝ) = normMixedArea P₀ P₃ := by
      change (v03 : ℝ) = normMixedArea P₀ ((xm : ℝ) • P₀ + Q)
      rw [normMixedArea_nat_smul_add_right hP₀ hP₀ hQ xm]
      have h00 : normMixedArea P₀ P₀ = 0 := by
        dsimp only [P₀]; rw [normMixedArea_latticeSeg_zero]; norm_num
      have h0Q : normMixedArea P₀ Q = (v03 : ℝ) := by
        dsimp only [P₀, Q]; rw [normMixedArea_latticeSeg_zero]
        norm_num [abs_of_nonneg (by exact_mod_cast hv03_nn : (0 : ℝ) ≤ (v03 : ℝ))]
      rw [h00, mul_zero, zero_add, h0Q]
    have hm13 : ((edgeCoeff4 v 1 3 : ℤ) : ℝ) = normMixedArea P₁ P₃ := by
      change (x : ℝ) = normMixedArea P₁ ((xm : ℝ) • P₀ + Q)
      rw [normMixedArea_nat_smul_add_right hP₁ hP₀ hQ xm, normMixedArea_comm P₁ P₀, ← hm01,
        h01, Int.cast_one, mul_one]
      have h1Q : normMixedArea P₁ Q = (k : ℝ) := by
        dsimp only [P₁, Q]; rw [normMixedArea_latticeSeg_zero]
        norm_num [abs_neg, abs_of_nonneg (by exact_mod_cast hk_nn : (0 : ℝ) ≤ (k : ℝ))]
      rw [h1Q]
      have hcast : ((xm : ℤ) : ℝ) = (x : ℝ) - (k : ℝ) := by rw [hxm_cast]; push_cast; rfl
      rw [← Int.cast_natCast, hcast]
      ring
    have hm23 : ((edgeCoeff4 v 2 3 : ℤ) : ℝ) = normMixedArea P₂ P₃ := by
      change (y : ℝ) = normMixedArea P₂ ((xm : ℝ) • P₀ + Q)
      rw [normMixedArea_nat_smul_add_right hP₂ hP₀ hQ xm, normMixedArea_comm P₂ P₀, ← hm02,
        h02, Int.cast_one, mul_one]
      have h2Q : normMixedArea P₂ Q = ((v12 * v03 - 1 * k : ℤ) : ℝ) := by
        dsimp only [P₂, Q]; rw [normMixedArea_latticeSeg_zero]
        have hsub_nn : (0 : ℝ) ≤ (v12 : ℝ) * (v03 : ℝ) - 1 * (k : ℝ) := by
          have : (0 : ℤ) ≤ v12 * v03 - 1 * k := by nlinarith [hk_le_prod]
          exact_mod_cast this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul,
          Int.cast_one]
        exact abs_of_nonneg hsub_nn
      rw [h2Q]
      have hcast : ((xm : ℤ) : ℝ) = (x : ℝ) - (k : ℝ) := by rw [hxm_cast]; push_cast; rfl
      rw [← Int.cast_natCast, hcast]
      have hy_eq : (y : ℝ) = (x : ℝ) - (k : ℝ) + ((v12 * v03 - 1 * k : ℤ) : ℝ) := by
        have hyZ : y = x - k + (v12 * v03 - 1 * k) := by dsimp only [s] at hk; linarith
        exact_mod_cast hyZ
      exact hy_eq
    refine mem_SFV42Int_iff.mpr
      ⟨![P₀, P₁, P₂, P₃], fun i ↦ by fin_cases i <;> assumption, hv.1, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      first | exact hm01 | exact hm02 | exact hm03 | exact hm12 | exact hm13 | exact hm23
  · have hs_mod : s % 2 = 1 := by omega
    let k : ℤ := (s + 1) / 2
    have hk_eq : s = 2 * k - 1 := by omega
    have hk_pos : 1 ≤ k := by omega
    have hk_le_x : k ≤ x := by dsimp only [s] at hk_eq; omega
    have hk_le_prod : k ≤ v03 * v12 := by dsimp only [s] at hk_eq; omega
    let S : Finset (Fin 2 → ℤ) := {![0, 0], ![k - 1, v03], ![x, v03], ![x - k, 0]}
    let P₃ : Set (EuclideanSpace ℝ (Fin 2)) := AlgebraicGeometry.latticePolytope S
    have hP₃ : IsLatticePolygon P₃ := isLatticePolygon_latticePolytope ⟨![0, 0], by simp [S]⟩
    have hm03 : ((edgeCoeff4 v 0 3 : ℤ) : ℝ) = normMixedArea P₀ P₃ := by
      change (v03 : ℝ) = normMixedArea P₀ P₃
      rw [normMixedArea_comm]
      dsimp only [P₀]
      rw [normMixedArea_latticePolygon_latticeSeg hP₃ isPrimitiveVec_e2 (by norm_num)]
      rw [latticeSegLength_latticeSeg]
      simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        show Int.gcd 1 0 = 1 by decide, Nat.cast_one, mul_one]
      dsimp only [P₃, S]
      rw [dirLatticeWidth_latticePolytope_quad]
      have hwZ :
          max ((![0, 0] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 0 + ![0, 0] 1 * ![0, 1] 1)
            (max (![k - 1, v03] 0 * ![0, 1] 0 + ![k - 1, v03] 1 * ![0, 1] 1)
              (max (![x, v03] 0 * ![0, 1] 0 + ![x, v03] 1 * ![0, 1] 1)
                (![x - k, 0] 0 * ![0, 1] 0 + ![x - k, 0] 1 * ![0, 1] 1))) +
          max ((![0, 0] : Fin 2 → ℤ) 0 * (-![0, 1] 0) + ![0, 0] 1 * (-![0, 1] 1))
            (max (![k - 1, v03] 0 * (-![0, 1] 0) + ![k - 1, v03] 1 * (-![0, 1] 1))
              (max (![x, v03] 0 * (-![0, 1] 0) + ![x, v03] 1 * (-![0, 1] 1))
                (![x - k, 0] 0 * (-![0, 1] 0) + ![x - k, 0] 1 * (-![0, 1] 1)))) = v03 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      exact_mod_cast hwZ.symm
    have hm13 : ((edgeCoeff4 v 1 3 : ℤ) : ℝ) = normMixedArea P₁ P₃ := by
      change (x : ℝ) = normMixedArea P₁ P₃
      rw [normMixedArea_comm]
      dsimp only [P₁]
      rw [normMixedArea_latticePolygon_latticeSeg hP₃ isPrimitiveVec_e1 (by norm_num)]
      rw [latticeSegLength_latticeSeg]
      simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        show Int.gcd 0 1 = 1 by decide, Nat.cast_one, mul_one]
      dsimp only [P₃, S]
      rw [dirLatticeWidth_latticePolytope_quad]
      have hwZ :
          max ((![0, 0] : Fin 2 → ℤ) 0 * (![1, 0] : Fin 2 → ℤ) 0 + ![0, 0] 1 * ![1, 0] 1)
            (max (![k - 1, v03] 0 * ![1, 0] 0 + ![k - 1, v03] 1 * ![1, 0] 1)
              (max (![x, v03] 0 * ![1, 0] 0 + ![x, v03] 1 * ![1, 0] 1)
                (![x - k, 0] 0 * ![1, 0] 0 + ![x - k, 0] 1 * ![1, 0] 1))) +
          max ((![0, 0] : Fin 2 → ℤ) 0 * (-![1, 0] 0) + ![0, 0] 1 * (-![1, 0] 1))
            (max (![k - 1, v03] 0 * (-![1, 0] 0) + ![k - 1, v03] 1 * (-![1, 0] 1))
              (max (![x, v03] 0 * (-![1, 0] 0) + ![x, v03] 1 * (-![1, 0] 1))
                (![x - k, 0] 0 * (-![1, 0] 0) + ![x - k, 0] 1 * (-![1, 0] 1)))) = x := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      exact_mod_cast hwZ.symm
    have hm23 : ((edgeCoeff4 v 2 3 : ℤ) : ℝ) = normMixedArea P₂ P₃ := by
      change (y : ℝ) = normMixedArea P₂ P₃
      rw [normMixedArea_comm]
      dsimp only [P₂]
      let u₂ : Fin 2 → ℤ := ![-1, v12]
      have hu₂ : LatticePolytope.IsPrimitiveVec u₂ :=
        isPrimitiveVec_of_int_gcd_one u₂ (by simp [u₂])
      have horth₂ : (v12 - 0) * u₂ 0 + (1 - 0) * u₂ 1 = 0 := by simp [u₂]
      rw [normMixedArea_latticePolygon_latticeSeg hP₃ hu₂ horth₂, latticeSegLength_latticeSeg]
      simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Int.gcd_one,
        Nat.cast_one, mul_one]
      dsimp only [P₃, S]
      rw [dirLatticeWidth_latticePolytope_quad]
      set p : ℤ := v03 * v12
      have hwZ :
          max ((![0, 0] : Fin 2 → ℤ) 0 * u₂ 0 + ![0, 0] 1 * u₂ 1)
            (max (![k - 1, v03] 0 * u₂ 0 + ![k - 1, v03] 1 * u₂ 1)
              (max (![x, v03] 0 * u₂ 0 + ![x, v03] 1 * u₂ 1)
                (![x - k, 0] 0 * u₂ 0 + ![x - k, 0] 1 * u₂ 1))) +
          max ((![0, 0] : Fin 2 → ℤ) 0 * (-u₂ 0) + ![0, 0] 1 * (-u₂ 1))
            (max (![k - 1, v03] 0 * (-u₂ 0) + ![k - 1, v03] 1 * (-u₂ 1))
              (max (![x, v03] 0 * (-u₂ 0) + ![x, v03] 1 * (-u₂ 1))
                (![x - k, 0] 0 * (-u₂ 0) + ![x - k, 0] 1 * (-u₂ 1)))) = y := by
        simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, mul_neg,
          mul_one, neg_neg, neg_zero]
        have h1 : v03 * v12 = p := rfl
        rw [h1]
        dsimp only [s] at hk_eq
        omega
      exact_mod_cast hwZ.symm
    refine mem_SFV42Int_iff.mpr
      ⟨![P₀, P₁, P₂, P₃], fun i ↦ by fin_cases i <;> assumption, hv.1, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      first | exact hm01 | exact hm02 | exact hm03 | exact hm12 | exact hm13 | exact hm23

/-- Theorem 7.1: every interior point of `Pl42Int` with two adjacent
coordinates equal to `1` belongs to `SFV42Int`. -/
theorem thm_7_1_two_ones {v : MvPolynomial (Fin 4) ℤ} (hv : IsInteriorPl42Int v)
    (hadj : ∃ i j k : Fin 4,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ edgeCoeff4 v i j = 1 ∧ edgeCoeff4 v i k = 1) :
    v ∈ SFV42Int := by
  obtain ⟨i, j, k, hij, hik, hjk, heij, heik⟩ := hadj
  obtain ⟨τ, hτi, hτj, hτk⟩ := exists_perm_of_triple_ne hij hik hjk
  have hmem : permForm4 τ v ∈ Pl42Int :=
    (permForm4_mem_Pl42Int_iff τ v).mpr (isInteriorPl42Int_iff.mp hv).1
  have h01 : edgeCoeff4 (permForm4 τ v) 0 1 = 1 := by
    rw [edgeCoeff4_permForm4, τ.symm_apply_eq.mpr hτi.symm, τ.symm_apply_eq.mpr hτj.symm, heij]
  have h02 : edgeCoeff4 (permForm4 τ v) 0 2 = 1 := by
    rw [edgeCoeff4_permForm4, τ.symm_apply_eq.mpr hτi.symm, τ.symm_apply_eq.mpr hτk.symm, heik]
  exact (permForm4_mem_SFV42Int_iff τ v).mp
    (mem_SFV42Int_of_mem_Pl42Int_of_one_one hmem h01 h02)

/-! ### Section 8: Non-realizable interior family (`Thm 8.1` and `Rem 8.2`) -/

/-- The 4-parameter family of 4-variable square-free quadratic forms
`quadForm4 1 a b (a * c) (b * c) r` from Section 8 of `arXiv:2602.16104`. -/
noncomputable def nonRealizableFamily (a b c r : ℕ) : MvPolynomial (Fin 4) ℤ :=
  quadForm4 (1 : ℤ) a b (a * c) (b * c) r

/-- Definitional unfolding of `nonRealizableFamily`. -/
theorem nonRealizableFamily_def (a b c r : ℕ) :
    nonRealizableFamily a b c r = quadForm4 (1 : ℤ) a b (a * c) (b * c) r :=
  (rfl)

/-- Every member of `nonRealizableFamily a b c r` satisfying the arithmetic hypotheses of Theorem
8.1 is an interior point of `Pl42Int`. -/
theorem nonRealizableFamily_isInteriorPl42Int {a b c r : ℕ} (hd : 1 < Nat.gcd a b)
    (hc : 1 < c) (hr_pos : 0 < r)
    (hr_lt : r < min (a / Nat.gcd a b) (min (b / Nat.gcd a b) (Nat.gcd a b))) :
    IsInteriorPl42Int (nonRealizableFamily a b c r) := by
  have hr_ad : r < a / Nat.gcd a b := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_bd : r < b / Nat.gcd a b :=
    lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_left _ _))
  have ha_pos : 0 < a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, Nat.zero_div] at hr_ad
    omega
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, Nat.zero_div] at hr_bd
    omega
  have hra : r < a := lt_of_lt_of_le hr_ad (Nat.div_le_self a _)
  have hb_gt : 1 < b := lt_of_lt_of_le hd (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b))
  have hp_sf : IsSFQuadForm4 (nonRealizableFamily a b c r) := by
    rw [nonRealizableFamily_def]
    exact isSFQuadForm4_quadForm4 _ _ _ _ _ _
  have hp_nn : ∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 (nonRealizableFamily a b c r) i j := by
    intro i j hij
    rw [nonRealizableFamily_def]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    all_goals
      first
      | exact absurd hij (by decide)
      | (rw [edgeCoeff4_quadForm4_01]; positivity)
      | (rw [edgeCoeff4_quadForm4_02]; positivity)
      | (rw [edgeCoeff4_quadForm4_03]; positivity)
      | (rw [edgeCoeff4_quadForm4_12]; positivity)
      | (rw [edgeCoeff4_quadForm4_13]; positivity)
      | (rw [edgeCoeff4_quadForm4_23]; positivity)
  have h1 : edgeCoeff4 (nonRealizableFamily a b c r) 0 1 *
        edgeCoeff4 (nonRealizableFamily a b c r) 2 3 <
      edgeCoeff4 (nonRealizableFamily a b c r) 0 2 *
          edgeCoeff4 (nonRealizableFamily a b c r) 1 3 +
        edgeCoeff4 (nonRealizableFamily a b c r) 0 3 *
          edgeCoeff4 (nonRealizableFamily a b c r) 1 2 := by
    rw [nonRealizableFamily_def]
    simp only [edgeCoeff4_quadForm4_01, edgeCoeff4_quadForm4_23, edgeCoeff4_quadForm4_02,
      edgeCoeff4_quadForm4_13, edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_12, one_mul]
    have hbc_ge : 1 ≤ b * c := by nlinarith [hb_gt, hc]
    have hnat : r < a * (b * c) + b * (a * c) := by
      have ha_le : a ≤ a * (b * c) := Nat.le_mul_of_pos_right a (by omega)
      have hb_le : 0 ≤ b * (a * c) := Nat.zero_le _
      omega
    exact_mod_cast hnat
  have h2 : edgeCoeff4 (nonRealizableFamily a b c r) 0 2 *
        edgeCoeff4 (nonRealizableFamily a b c r) 1 3 <
      edgeCoeff4 (nonRealizableFamily a b c r) 0 1 *
          edgeCoeff4 (nonRealizableFamily a b c r) 2 3 +
        edgeCoeff4 (nonRealizableFamily a b c r) 0 3 *
          edgeCoeff4 (nonRealizableFamily a b c r) 1 2 := by
    rw [nonRealizableFamily_def]
    simp only [edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_13, edgeCoeff4_quadForm4_01,
      edgeCoeff4_quadForm4_23, edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_12, one_mul]
    have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
    linarith
  have h3 : edgeCoeff4 (nonRealizableFamily a b c r) 0 3 *
        edgeCoeff4 (nonRealizableFamily a b c r) 1 2 <
      edgeCoeff4 (nonRealizableFamily a b c r) 0 1 *
          edgeCoeff4 (nonRealizableFamily a b c r) 2 3 +
        edgeCoeff4 (nonRealizableFamily a b c r) 0 2 *
          edgeCoeff4 (nonRealizableFamily a b c r) 1 3 := by
    rw [nonRealizableFamily_def]
    simp only [edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_12, edgeCoeff4_quadForm4_01,
      edgeCoeff4_quadForm4_23, edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_13, one_mul]
    have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
    linarith
  exact isInteriorPl42Int_of_three_strict hp_sf hp_nn h1 h2 h3

private lemma absurd_of_isLatticeSeg_one {Q P₂ P₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (hQs : IsLatticeSeg Q) (hQlen : latticeSegLength Q = 1)
    (hP₂ : IsLatticePolygon P₂) (hP₃ : IsLatticePolygon P₃)
    {w₁ w₂ r : ℕ}
    (hw₁ : (w₁ : ℝ) = normMixedArea Q P₂)
    (hw₂ : (w₂ : ℝ) = normMixedArea Q P₃)
    (hr : (r : ℝ) = normMixedArea P₂ P₃)
    (hr_pos : 0 < r)
    (hr_lt : r < min (Nat.gcd w₁ w₂) (min (w₁ / Nat.gcd w₁ w₂) (w₂ / Nat.gcd w₁ w₂))) :
    False := by
  rw [isLatticeSeg_iff] at hQs
  rcases hQs with ⟨a, b, rfl⟩
  let u : Fin 2 → ℤ := ![-(b 1 - a 1), b 0 - a 0]
  have hgcd : Int.gcd (b 0 - a 0) (b 1 - a 1) = 1 := by
    simpa [latticeSegLength_latticeSeg] using hQlen
  have hu : LatticePolytope.IsPrimitiveVec u := by
    refine isPrimitiveVec_of_int_gcd_one u ?_
    change Int.gcd (-(b 1 - a 1)) (b 0 - a 0) = 1
    simp only [Int.gcd_def, Int.natAbs_neg]
    rw [Nat.gcd_comm]
    exact hgcd
  have horth : (b 0 - a 0) * u 0 + (b 1 - a 1) * u 1 = 0 := by
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hw₁' : (w₁ : ℝ) = dirLatticeWidth u P₂ := by
    have hm := normMixedArea_latticePolygon_latticeSeg hP₂ hu horth
    rw [normMixedArea_comm, ← hw₁, hQlen, Nat.cast_one, mul_one] at hm
    exact hm
  have hw₂' : (w₂ : ℝ) = dirLatticeWidth u P₃ := by
    have hm := normMixedArea_latticePolygon_latticeSeg hP₃ hu horth
    rw [normMixedArea_comm, ← hw₂, hQlen, Nat.cast_one, mul_one] at hm
    exact hm
  have hgap := prop_4_2_diagram_gap hP₂ hP₃ hu hw₁' hw₂' hr
  omega

/-- Remark 8.2 criterion: if `edgeCoeff4 v 0 1 = 1`,
`(edgeCoeff4 v 0 2, edgeCoeff4 v 0 3) ≠ (edgeCoeff4 v 1 2, edgeCoeff4 v 1 3)`, and
`r = (edgeCoeff4 v 2 3).natAbs` lies strictly between `0` and both gap bounds
`min(gcd aᵢ bᵢ, aᵢ / gcd aᵢ bᵢ, bᵢ / gcd aᵢ bᵢ)` for `(a₁, b₁) = (v₀₂, v₀₃)` and
`(a₂, b₂) = (v₁₂, v₁₃)`, then `v ∉ SFV42Int`. -/
theorem remark_8_2_non_realizable {v : MvPolynomial (Fin 4) ℤ}
    (h01 : edgeCoeff4 v 0 1 = 1)
    (hne : (edgeCoeff4 v 0 2, edgeCoeff4 v 0 3) ≠ (edgeCoeff4 v 1 2, edgeCoeff4 v 1 3))
    (hr_pos : 0 < (edgeCoeff4 v 2 3).natAbs)
    (hr_lt1 : (edgeCoeff4 v 2 3).natAbs <
      min (Nat.gcd (edgeCoeff4 v 0 2).natAbs (edgeCoeff4 v 0 3).natAbs)
        (min ((edgeCoeff4 v 0 2).natAbs /
          Nat.gcd (edgeCoeff4 v 0 2).natAbs (edgeCoeff4 v 0 3).natAbs)
          ((edgeCoeff4 v 0 3).natAbs /
            Nat.gcd (edgeCoeff4 v 0 2).natAbs (edgeCoeff4 v 0 3).natAbs)))
    (hr_lt2 : (edgeCoeff4 v 2 3).natAbs <
      min (Nat.gcd (edgeCoeff4 v 1 2).natAbs (edgeCoeff4 v 1 3).natAbs)
        (min ((edgeCoeff4 v 1 2).natAbs /
          Nat.gcd (edgeCoeff4 v 1 2).natAbs (edgeCoeff4 v 1 3).natAbs)
          ((edgeCoeff4 v 1 3).natAbs /
            Nat.gcd (edgeCoeff4 v 1 2).natAbs (edgeCoeff4 v 1 3).natAbs))) :
    v ∉ SFV42Int := by
  intro hv_sfv
  rw [mem_SFV42Int_iff] at hv_sfv
  rcases hv_sfv with ⟨P, hP, _, hV⟩
  have hm01 : normMixedArea (P 0) (P 1) = 1 := by
    rw [← hV 0 1 (by decide), h01, Int.cast_one]
  have hnat_eq : ∀ {i j : Fin 4}, i < j →
      ((edgeCoeff4 v i j).natAbs : ℝ) = normMixedArea (P i) (P j) := by
    intro i j hij
    have hnn : 0 ≤ edgeCoeff4 v i j := by
      have hr_nn : (0 : ℝ) ≤ ((edgeCoeff4 v i j : ℤ) : ℝ) := by
        rw [hV i j hij]
        exact (hP i).normMixedArea_nonneg (hP j)
      exact_mod_cast hr_nn
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
    exact hV i j hij
  rcases prop_2_3_esterov_gusev (hP 0) (hP 1) hm01 with
    ⟨h0s, h0len⟩ | ⟨h1s, h1len⟩ | ⟨T, _, hT0, hT1⟩
  · exact absurd_of_isLatticeSeg_one h0s h0len (hP 2) (hP 3)
      (hnat_eq (by decide)) (hnat_eq (by decide)) (hnat_eq (by decide)) hr_pos hr_lt1
  · exact absurd_of_isLatticeSeg_one h1s h1len (hP 2) (hP 3)
      (hnat_eq (by decide)) (hnat_eq (by decide)) (hnat_eq (by decide)) hr_pos hr_lt2
  · have htr : ∀ k : Fin 4, IsLatticeTranslate (P k) (P k) :=
      fun k ↦ isLatticeTranslate_iff.mpr ⟨0, by simp⟩
    have h02_eq : edgeCoeff4 v 0 2 = edgeCoeff4 v 1 2 := by
      apply Int.cast_injective (α := ℝ)
      rw [hV 0 2 (by decide), hV 1 2 (by decide),
        normMixedArea_latticeTranslate hT0 (htr 2),
        normMixedArea_latticeTranslate hT1 (htr 2)]
    have h03_eq : edgeCoeff4 v 0 3 = edgeCoeff4 v 1 3 := by
      apply Int.cast_injective (α := ℝ)
      rw [hV 0 3 (by decide), hV 1 3 (by decide),
        normMixedArea_latticeTranslate hT0 (htr 3),
        normMixedArea_latticeTranslate hT1 (htr 3)]
    exact hne (Prod.ext h02_eq h03_eq)

/-- Theorem 8.1: for any `a, b, c, r : ℕ` with `1 < gcd a b`,
`1 < c`, and `0 < r < min (a / gcd a b) (b / gcd a b) (gcd a b)`, `nonRealizableFamily a b c r`
is an interior point of `Pl42Int` that does not belong to `SFV42Int`. -/
theorem thm_8_1_non_realizable {a b c r : ℕ} (hd : 1 < Nat.gcd a b) (hc : 1 < c)
    (hr_pos : 0 < r)
    (hr_lt : r < min (a / Nat.gcd a b) (min (b / Nat.gcd a b) (Nat.gcd a b))) :
    IsInteriorPl42Int (nonRealizableFamily a b c r) ∧
      nonRealizableFamily a b c r ∉ SFV42Int := by
  refine ⟨nonRealizableFamily_isInteriorPl42Int hd hc hr_pos hr_lt, ?_⟩
  have hr_ad : r < a / Nat.gcd a b := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_bd : r < b / Nat.gcd a b :=
    lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hr_d : r < Nat.gcd a b :=
    lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_right _ _))
  have ha_pos : 0 < a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, Nat.zero_div] at hr_ad
    omega
  have hc_pos : 0 < c := lt_trans zero_lt_one hc
  have h01 : edgeCoeff4 (nonRealizableFamily a b c r) 0 1 = 1 := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_01]
  have hne : (edgeCoeff4 (nonRealizableFamily a b c r) 0 2,
        edgeCoeff4 (nonRealizableFamily a b c r) 0 3) ≠
      (edgeCoeff4 (nonRealizableFamily a b c r) 1 2,
        edgeCoeff4 (nonRealizableFamily a b c r) 1 3) := by
    rw [nonRealizableFamily_def]
    simp only [edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_12,
      edgeCoeff4_quadForm4_13, ne_eq, Prod.mk.injEq, not_and]
    intro ha_eq _
    have ha_lt : a < a * c := lt_mul_of_one_lt_right ha_pos hc
    have ha_eq_nat : a = a * c := by exact_mod_cast ha_eq
    omega
  have h02_abs : (edgeCoeff4 (nonRealizableFamily a b c r) 0 2).natAbs = a := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_02, Int.natAbs_natCast]
  have h03_abs : (edgeCoeff4 (nonRealizableFamily a b c r) 0 3).natAbs = b := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_03, Int.natAbs_natCast]
  have h12_abs : (edgeCoeff4 (nonRealizableFamily a b c r) 1 2).natAbs = a * c := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_12, ← Nat.cast_mul, Int.natAbs_natCast]
  have h13_abs : (edgeCoeff4 (nonRealizableFamily a b c r) 1 3).natAbs = b * c := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_13, ← Nat.cast_mul, Int.natAbs_natCast]
  have h23_abs : (edgeCoeff4 (nonRealizableFamily a b c r) 2 3).natAbs = r := by
    rw [nonRealizableFamily_def, edgeCoeff4_quadForm4_23, Int.natAbs_natCast]
  have hr_lt1 : (edgeCoeff4 (nonRealizableFamily a b c r) 2 3).natAbs <
      min (Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 0 2).natAbs
          (edgeCoeff4 (nonRealizableFamily a b c r) 0 3).natAbs)
        (min ((edgeCoeff4 (nonRealizableFamily a b c r) 0 2).natAbs /
          Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 0 2).natAbs
            (edgeCoeff4 (nonRealizableFamily a b c r) 0 3).natAbs)
          ((edgeCoeff4 (nonRealizableFamily a b c r) 0 3).natAbs /
            Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 0 2).natAbs
              (edgeCoeff4 (nonRealizableFamily a b c r) 0 3).natAbs)) := by
    rw [h02_abs, h03_abs, h23_abs]
    exact lt_min hr_d (lt_min hr_ad hr_bd)
  have hr_lt2 : (edgeCoeff4 (nonRealizableFamily a b c r) 2 3).natAbs <
      min (Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 1 2).natAbs
          (edgeCoeff4 (nonRealizableFamily a b c r) 1 3).natAbs)
        (min ((edgeCoeff4 (nonRealizableFamily a b c r) 1 2).natAbs /
          Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 1 2).natAbs
            (edgeCoeff4 (nonRealizableFamily a b c r) 1 3).natAbs)
          ((edgeCoeff4 (nonRealizableFamily a b c r) 1 3).natAbs /
            Nat.gcd (edgeCoeff4 (nonRealizableFamily a b c r) 1 2).natAbs
              (edgeCoeff4 (nonRealizableFamily a b c r) 1 3).natAbs)) := by
    rw [h12_abs, h13_abs, h23_abs, Nat.gcd_mul_right,
      Nat.mul_div_mul_right a (Nat.gcd a b) hc_pos,
      Nat.mul_div_mul_right b (Nat.gcd a b) hc_pos]
    have hd_le : Nat.gcd a b ≤ Nat.gcd a b * c := Nat.le_mul_of_pos_right _ hc_pos
    exact lt_min (lt_of_lt_of_le hr_d hd_le) (lt_min hr_ad hr_bd)
  exact remark_8_2_non_realizable h01 hne (by rw [h23_abs]; exact hr_pos) hr_lt1 hr_lt2

/-! ### Non-vacuity witnesses and proper inclusion -/

/-- Non-vacuity witness for Theorem 8.1: `(1, 4, 6, 8, 12, 1)` is an interior point of
`Pl42Int` outside `SFV42Int`. -/
theorem nonvacuity_interior_non_realizable :
    IsInteriorPl42Int (nonRealizableFamily 4 6 2 1) ∧
      nonRealizableFamily 4 6 2 1 ∉ SFV42Int :=
  thm_8_1_non_realizable (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for Theorem 7.1: `(1, 1, 2, 1, 2, 2)` is an interior point of `Pl42Int`
inside `SFV42Int`. -/
theorem nonvacuity_interior_realizable :
    IsInteriorPl42Int (quadForm4 (1 : ℤ) 1 2 1 2 2) ∧
      quadForm4 (1 : ℤ) 1 2 1 2 2 ∈ SFV42Int := by
  have hint : IsInteriorPl42Int (quadForm4 (1 : ℤ) 1 2 1 2 2) := by
    refine isInteriorPl42Int_of_three_strict (isSFQuadForm4_quadForm4 _ _ _ _ _ _)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp)
      (by simp) (by simp) (by simp)
  exact ⟨hint, thm_7_1_two_ones hint ⟨0, 1, 2, by decide, by decide, by decide, by simp, by simp⟩⟩

/-- Proper containment of `SFV42Int` inside `Pl42Int`. -/
theorem Pl42Int_not_subset_SFV42Int : ¬ Pl42Int ⊆ SFV42Int := by
  intro hsub
  exact nonvacuity_interior_non_realizable.2
    (hsub (isInteriorPl42Int_iff.mp nonvacuity_interior_non_realizable.1).1)

end Papers.arxiv_2602_16104
