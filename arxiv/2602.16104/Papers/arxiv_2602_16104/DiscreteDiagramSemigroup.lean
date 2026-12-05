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

public import Papers.arxiv_2602_16104.DiscreteDiagramGap

/-!
# Semigroup Realizability, Modular Saturation, and Theorem 4.5

This module formalizes Propositions 4.3 and 4.4 and Theorem 4.5 from Section 4 of
`arXiv:2602.16104` (`HS-problem-four-polygons-2-9-26.tex`), including the boundary counterexamples
for Proposition 4.3 (`w₁ = 0, w₂ > 1` and `w₁ > 1, w₂ = 0`) and its sharp hypothesis
`(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)`.

## Main declarations

- `erratum_prop_4_3_counterexample`, `erratum_prop_4_3_not_mem_of_zero_gt_one`,
  `erratum_prop_4_3_not_mem_of_gt_one_zero`, `prop_4_3_semigroup`: counterexamples showing
  Proposition 4.3 fails at `(0, w₂)` (`1 < w₂`) and `(w₁, 0)` (`1 < w₁`), and sharp semigroup
  realizability under `(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)`.
- `prop_4_4_mod_saturation`: modular saturation for `0 < w₁` and `0 < w₂`.
- `thm_4_5_diagram`: combined gap, semigroup, and modular-saturation theorem for `Φ_{w₁, w₂}`
  (`0 < w₁` and `0 < w₂`).

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 4: `erratum_prop_4_3_counterexample`,
  `erratum_prop_4_3_not_mem_of_zero_gt_one`, `erratum_prop_4_3_not_mem_of_gt_one_zero`,
  `prop_4_3_semigroup`.
- Section 4: `prop_4_4_mod_saturation`.
- Section 4: `thm_4_5_diagram`.

## Formalization Notes

- Proposition 4.3 and Theorem 4.5(2) are stated in the
  source paper for all `w₁, w₂ ∈ ℤ_{≥ 0}` not both zero, which fails whenever `w₁ = 0, w₂ > 1`
  or `w₁ > 1, w₂ = 0` (e.g., `(w₁, w₂) = (0, 2)` yields `1 ∈ S_{0,2}` while `1 ∉ Φ_{0,2}`, proved
  in `erratum_prop_4_3_counterexample`). Both `(w₁, w₂) = (0, 1)` and `(1, 0)` remain realizable,
  and `prop_4_3_semigroup` establishes the sharp hypothesis
  `(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)`.
- Proposition 4.4 and Theorem 4.5(3) use both remainders `w₁ mod w₂`
  and `w₂ mod w₁` (and `0 ≤ r₂ < w₁` in the proof), tacitly requiring `0 < w₁` and `0 < w₂` so
  both remainders are defined without division by zero.
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Private Minkowski-operation and triangle-evaluation helpers -/

private lemma isPrimitiveVec_e2 : LatticePolytope.IsPrimitiveVec (![0, 1] : Fin 2 → ℤ) :=
  LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 1) rfl

private lemma sup'_triple (a b c : Fin 2 → ℤ) (f : (Fin 2 → ℤ) → ℤ) :
    ({a, b, c} : Finset (Fin 2 → ℤ)).sup' ⟨a, by simp⟩ f = max (f a) (max (f b) (f c)) := by
  rw [Finset.sup'_insert ⟨b, by simp⟩, Finset.sup'_insert ⟨c, by simp⟩, Finset.sup'_singleton]

private lemma supportVal_latticePolytope_triple (a b c u : Fin 2 → ℤ) :
    supportVal (AlgebraicGeometry.latticePolytope ({a, b, c} : Finset (Fin 2 → ℤ)))
        (AlgebraicGeometry.intToEuclidean 2 u) =
      ((max (a 0 * u 0 + a 1 * u 1)
        (max (b 0 * u 0 + b 1 * u 1) (c 0 * u 0 + c 1 * u 1)) : ℤ) : ℝ) := by
  rw [supportVal_latticePolytope ⟨a, by simp⟩ u, sup'_triple]

private lemma dirLatticeWidth_latticePolytope_triple (a b c u : Fin 2 → ℤ) :
    dirLatticeWidth u (AlgebraicGeometry.latticePolytope ({a, b, c} : Finset (Fin 2 → ℤ))) =
      ((max (a 0 * u 0 + a 1 * u 1)
          (max (b 0 * u 0 + b 1 * u 1) (c 0 * u 0 + c 1 * u 1)) +
        max (a 0 * (-u 0) + a 1 * (-u 1))
          (max (b 0 * (-u 0) + b 1 * (-u 1)) (c 0 * (-u 0) + c 1 * (-u 1))) : ℤ) : ℝ) := by
  rw [dirLatticeWidth_latticePolytope ⟨a, by simp⟩ u, sup'_triple, sup'_triple]

private lemma dirLatticeWidth_e2_triple (a b c : Fin 2 → ℤ) :
    dirLatticeWidth ![0, 1] (AlgebraicGeometry.latticePolytope ({a, b, c} : Finset (Fin 2 → ℤ))) =
      ((max (a 1) (max (b 1) (c 1)) + max (-a 1) (max (-b 1) (-c 1)) : ℤ) : ℝ) := by
  rw [dirLatticeWidth_latticePolytope_triple]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma IsLatticePolygon.add {P Q : Set (EuclideanSpace ℝ (Fin 2))}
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

private lemma IsLatticePolygon.nat_smul {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (k : ℕ) :
    IsLatticePolygon ((k : ℝ) • P) := by
  classical
  rw [isLatticePolygon_iff] at hP ⊢
  obtain ⟨⟨S, rfl⟩, hPne⟩ := hP
  refine ⟨⟨S.image (fun z ↦ (k : ℤ) • z), ?_⟩, hPne.smul_set⟩
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (k : ℝ) • LinearMap.id
  have hLP : L '' AlgebraicGeometry.latticePolytope S =
      (k : ℝ) • AlgebraicGeometry.latticePolytope S := by
    ext x; simp [L]
  rw [← hLP, AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def,
    L.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(k : ℤ) • z, ⟨z, hz, rfl⟩, ?_⟩
    ext i
    simp [L, AlgebraicGeometry.intToEuclidean_apply]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨AlgebraicGeometry.intToEuclidean 2 z, ⟨z, hz, rfl⟩, ?_⟩
    ext i
    simp [L, AlgebraicGeometry.intToEuclidean_apply]

private lemma dirLatticeWidth_add_nat_smul (u : Fin 2 → ℤ)
    {P Q : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q)
    (k : ℕ) :
    dirLatticeWidth u (P + (k : ℝ) • Q) =
      dirLatticeWidth u P + (k : ℝ) * dirLatticeWidth u Q := by
  have hcoe : (((1 : ℝ) • hP.toConvexBody + (k : ℝ) • hQ.toConvexBody :
      ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      P + (k : ℝ) • Q := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul,
      hP.coe_toConvexBody, hQ.coe_toConvexBody, one_smul]
  rw [dirLatticeWidth_def, dirLatticeWidth_def, dirLatticeWidth_def, ← hcoe,
    dirWidth_add_smul _ zero_le_one (Nat.cast_nonneg k) hP.toConvexBody hQ.toConvexBody,
    hP.coe_toConvexBody, hQ.coe_toConvexBody, one_mul]

private lemma normMixedArea_add_nat_smul_left {P₁ P₂ Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP₁ : IsLatticePolygon P₁) (hP₂ : IsLatticePolygon P₂) (hQ : IsLatticePolygon Q) (k : ℕ) :
    normMixedArea (P₁ + (k : ℝ) • P₂) Q =
      normMixedArea P₁ Q + (k : ℝ) * normMixedArea P₂ Q := by
  have h := normMixedArea_add_smul_left zero_le_one (Nat.cast_nonneg k)
    hP₁.toConvexBody hP₂.toConvexBody hQ.toConvexBody
  simpa [hP₁.coe_toConvexBody, hP₂.coe_toConvexBody, hQ.coe_toConvexBody] using h

private lemma normMixedArea_add_nat_smul_right {P Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ₁ : IsLatticePolygon Q₁) (hQ₂ : IsLatticePolygon Q₂) (k : ℕ) :
    normMixedArea P (Q₁ + (k : ℝ) • Q₂) =
      normMixedArea P Q₁ + (k : ℝ) * normMixedArea P Q₂ := by
  rw [normMixedArea_comm P _, normMixedArea_add_nat_smul_left hQ₁ hQ₂ hP k,
    normMixedArea_comm Q₁ P, normMixedArea_comm Q₂ P]

/-! ### Semigroup realizability and counterexample -/

private lemma not_mem_diagramSection_zero_gt_one {w₂ : ℕ} (hw₂ : 1 < w₂) :
    1 ∉ diagramSection ![0, 1] 0 w₂ := by
  rw [mem_diagramSection_iff, mem_discreteDiagram_iff]
  rintro ⟨P, Q, hP, hQ, hw1, hv, hw2⟩
  have hvol0 : normVol2 P = 0 := by
    rw [← hP.normMixedArea_self]
    exact dirLatticeWidth_zero_imp_normMixedArea_zero hP hP (u := ![0, 1]) (by decide)
      (by simpa using hw1.symm) (by simpa using hw1.symm)
  obtain ⟨a, b, rfl⟩ := isLatticeSeg_iff.mp (hP.eq_latticeSeg_of_normVol2_eq_zero hvol0)
  have hab1 : b 1 = a 1 := by
    rw [dirLatticeWidth_latticeSeg] at hw1
    have h0 : |(((b 0 - a 0) * (![0, 1] : Fin 2 → ℤ) 0 +
        (b 1 - a 1) * ![0, 1] 1 : ℤ) : ℝ)| = 0 := by simpa using hw1.symm
    have habs : ((b 1 - a 1 : ℤ) : ℝ) = 0 := abs_eq_zero.mp (by simpa using h0)
    have hZ : b 1 - a 1 = 0 := by exact_mod_cast habs
    omega
  have horth : (b 0 - a 0) * (![0, 1] : Fin 2 → ℤ) 0 +
      (b 1 - a 1) * (![0, 1] : Fin 2 → ℤ) 1 = 0 := by
    simp [hab1]
  have hmv := normMixedArea_latticePolygon_latticeSeg hQ isPrimitiveVec_e2 horth
  rw [normMixedArea_comm, ← hv, ← hw2] at hmv
  have hnat : 1 = w₂ * latticeSegLength (latticeSeg a b) := by exact_mod_cast hmv
  have hw₂_eq_1 : w₂ = 1 := Nat.eq_one_of_mul_eq_one_right hnat.symm
  omega

/-- For every `w₂ > 1`, semigroup realizability fails at `(w₁, w₂) = (0, w₂)`. -/
theorem erratum_prop_4_3_not_mem_of_zero_gt_one {w₂ : ℕ} (hw₂ : 1 < w₂) :
    1 = 0 * (0 / Nat.gcd 0 w₂) + 1 * (w₂ / Nat.gcd 0 w₂) ∧
      1 ∉ diagramSection ![0, 1] 0 w₂ := by
  refine ⟨?_, not_mem_diagramSection_zero_gt_one hw₂⟩
  rw [Nat.gcd_zero_left, Nat.zero_div, Nat.div_self (by omega)]

/-- For every `w₁ > 1`, semigroup realizability fails at `(w₁, w₂) = (w₁, 0)`. -/
theorem erratum_prop_4_3_not_mem_of_gt_one_zero {w₁ : ℕ} (hw₁ : 1 < w₁) :
    1 = 1 * (w₁ / Nat.gcd w₁ 0) + 0 * (0 / Nat.gcd w₁ 0) ∧
      1 ∉ diagramSection ![0, 1] w₁ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.gcd_zero_right, Nat.div_self (by omega), Nat.zero_div]
  · rw [diagramSection_comm]
    exact not_mem_diagramSection_zero_gt_one hw₁

/-- Counterexample showing that semigroup realizability can fail when one directional width is
zero (`w₁ = 0`, `w₂ = 2`). -/
theorem erratum_prop_4_3_counterexample :
    1 = 0 * (0 / Nat.gcd 0 2) + 1 * (2 / Nat.gcd 0 2) ∧
      1 ∉ diagramSection ![0, 1] 0 2 :=
  erratum_prop_4_3_not_mem_of_zero_gt_one (by decide)

private lemma prop_4_3_semigroup_e2_zero_one (m₁ m₂ : ℕ) :
    m₁ * (0 / Nat.gcd 0 1) + m₂ * (1 / Nat.gcd 0 1) ∈ diagramSection ![0, 1] 0 1 := by
  rw [Nat.gcd_zero_left, Nat.zero_div, Nat.div_one, mul_zero, zero_add, mul_one,
    mem_diagramSection_iff, mem_discreteDiagram_iff]
  refine ⟨latticeSeg 0 ![(m₂ : ℤ), 0], latticeSeg 0 ![0, 1],
    isLatticePolygon_latticeSeg _ _, isLatticePolygon_latticeSeg _ _, ?_, ?_, ?_⟩
  · rw [dirLatticeWidth_latticeSeg]; simp
  · rw [normMixedArea_latticeSeg_zero]; simp
  · rw [dirLatticeWidth_latticeSeg]; simp

/-- Semigroup realizability in the discrete diagram under the sharp hypothesis
`(0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0)`: with `d = gcd(w₁, w₂)`, every
non-negative integer combination `m₁ (w₁ / d) + m₂ (w₂ / d)` belongs to
`diagramSection u w₁ w₂`. -/
theorem prop_4_3_semigroup {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    {w₁ w₂ : ℕ} (hw : (0 < w₁ ∧ 0 < w₂) ∨ (w₁ = 0 ∧ w₂ = 1) ∨ (w₁ = 1 ∧ w₂ = 0))
    (m₁ m₂ : ℕ) :
    m₁ * (w₁ / Nat.gcd w₁ w₂) + m₂ * (w₂ / Nat.gcd w₁ w₂) ∈ diagramSection u w₁ w₂ := by
  rw [diagramSection_eq_of_isPrimitiveVec hu isPrimitiveVec_e2]
  rcases hw with ⟨hw₁, hw₂⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [mem_diagramSection_iff, mem_discreteDiagram_iff]
    set d := Nat.gcd w₁ w₂
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left w₂ hw₁
    have hd1 : d ∣ w₁ := Nat.gcd_dvd_left w₁ w₂
    have hd2 : d ∣ w₂ := Nat.gcd_dvd_right w₁ w₂
    let q₁ := m₁ / d; let r₁ := m₁ % d; let q₂ := m₂ / d; let r₂ := m₂ % d
    have hm₁ : q₁ * d + r₁ = m₁ := Nat.div_add_mod' m₁ d
    have hm₂ : q₂ * d + r₂ = m₂ := Nat.div_add_mod' m₂ d
    have hr₁_lt : r₁ < d := Nat.mod_lt m₁ hd_pos
    have hr₂_lt : r₂ < d := Nat.mod_lt m₂ hd_pos
    have hd_le_w₁ : d ≤ w₁ := Nat.le_of_dvd hw₁ hd1
    have hd_le_w₂ : d ≤ w₂ := Nat.le_of_dvd hw₂ hd2
    let w₁' : ℤ := (w₁ / d : ℕ); let w₂' : ℤ := (w₂ / d : ℕ)
    have hw₁_div_pos : 0 < w₁ / d := Nat.div_pos hd_le_w₁ hd_pos
    have hw₂_div_pos : 0 < w₂ / d := Nat.div_pos hd_le_w₂ hd_pos
    have hw₁_prod : w₁' * (d : ℤ) = (w₁ : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd1]
    have hw₂_prod : w₂' * (d : ℤ) = (w₂ : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd2]
    have hcross : w₁' * (w₂ : ℤ) = (w₁ : ℤ) * w₂' := by
      calc w₁' * (w₂ : ℤ) = w₁' * (w₂' * (d : ℤ)) := by rw [← hw₂_prod]
        _ = (w₁' * (d : ℤ)) * w₂' := by ring
        _ = (w₁ : ℤ) * w₂' := by rw [hw₁_prod]
    let p₀ : Fin 2 → ℤ := ![0, 0]
    let p₁ : Fin 2 → ℤ := ![w₁', (w₁ : ℤ) - (r₂ : ℤ)]
    let p₂ : Fin 2 → ℤ := ![w₁', (w₁ : ℤ)]
    let P₀ := AlgebraicGeometry.latticePolytope ({p₀, p₁, p₂} : Finset (Fin 2 → ℤ))
    have hP₀ : IsLatticePolygon P₀ := isLatticePolygon_latticePolytope ⟨p₀, by simp⟩
    let q₀' : Fin 2 → ℤ := ![0, 0]
    let q₁' : Fin 2 → ℤ := ![w₂', (w₂ : ℤ)]
    let q₂' : Fin 2 → ℤ := ![0, (r₁ : ℤ)]
    let Q₀ := AlgebraicGeometry.latticePolytope ({q₀', q₁', q₂'} : Finset (Fin 2 → ℤ))
    have hQ₀ : IsLatticePolygon Q₀ := isLatticePolygon_latticePolytope ⟨q₀', by simp⟩
    have hP₀_w : dirLatticeWidth ![0, 1] P₀ = (w₁ : ℝ) := by
      rw [dirLatticeWidth_e2_triple]
      have hZ : max (p₀ 1) (max (p₁ 1) (p₂ 1)) +
          max (-p₀ 1) (max (-p₁ 1) (-p₂ 1)) = (w₁ : ℤ) := by
        simp only [p₀, p₁, p₂, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
      exact_mod_cast hZ
    have hQ₀_w : dirLatticeWidth ![0, 1] Q₀ = (w₂ : ℝ) := by
      rw [dirLatticeWidth_e2_triple]
      have hZ : max (q₀' 1) (max (q₁' 1) (q₂' 1)) +
          max (-q₀' 1) (max (-q₁' 1) (-q₂' 1)) = (w₂ : ℤ) := by
        simp only [q₀', q₁', q₂', Matrix.cons_val_one, Matrix.cons_val_zero]
        omega
      exact_mod_cast hZ
    have hP₀Q₀ : normMixedArea P₀ Q₀ = ((r₁ * (w₁ / d) + r₂ * (w₂ / d) : ℕ) : ℝ) := by
      rcases eq_or_ne r₁ 0 with hr₁0 | hr₁_ne
      · have hQ₀_seg : Q₀ = latticeSeg q₀' q₁' := by
          dsimp only [Q₀]
          rw [latticeSeg_eq_latticePolytope]
          congr 1
          ext z
          have hq20 : q₂' = q₀' := by simp [q₂', q₀', hr₁0]
          rw [hq20]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        let uQ : Fin 2 → ℤ := ![-(d : ℤ), 1]
        have huQ : LatticePolytope.IsPrimitiveVec uQ :=
          LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 1) rfl
        have horth : (q₁' 0 - q₀' 0) * uQ 0 + (q₁' 1 - q₀' 1) * uQ 1 = 0 := by
          simp only [q₀', q₁', uQ, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero]
          linarith
        have hlen : latticeSegLength (latticeSeg q₀' q₁') = w₂ / d := by
          rw [latticeSegLength_latticeSeg]
          simp only [q₀', q₁', w₂', Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, Int.gcd_natCast_natCast]
          exact Nat.gcd_eq_left (Nat.div_dvd_of_dvd hd2)
        have hP₀_uQ : dirLatticeWidth uQ P₀ = (r₂ : ℝ) := by
          rw [dirLatticeWidth_latticePolytope_triple]
          have hZ : max (p₀ 0 * uQ 0 + p₀ 1 * uQ 1)
                (max (p₁ 0 * uQ 0 + p₁ 1 * uQ 1) (p₂ 0 * uQ 0 + p₂ 1 * uQ 1)) +
              max (p₀ 0 * -uQ 0 + p₀ 1 * -uQ 1)
                (max (p₁ 0 * -uQ 0 + p₁ 1 * -uQ 1) (p₂ 0 * -uQ 0 + p₂ 1 * -uQ 1)) =
                (r₂ : ℤ) := by
            simp only [p₀, p₁, p₂, uQ, Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : w₁' * -(d : ℤ) = -(w₁ : ℤ) := by linarith
            have h2 : w₁' * -(-(d : ℤ)) = (w₁ : ℤ) := by linarith
            rw [h1, h2]; omega
          exact_mod_cast hZ
        rw [hQ₀_seg, normMixedArea_latticePolygon_latticeSeg hP₀ huQ horth, hP₀_uQ, hlen, hr₁0]
        push_cast; ring
      · have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero hr₁_ne
        have hdet : 0 < Polygon.intDet2 (q₁' - q₀') (q₂' - q₀') := by
          rw [Polygon.intDet2_def]
          simp only [q₀', q₁', q₂', Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            sub_zero, mul_zero]
          positivity
        rw [normMixedArea_latticeTriangle hP₀ hdet]
        have hs1 : supportVal P₀ (AlgebraicGeometry.intToEuclidean 2
            ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0]) = ((r₂ * (w₂ / d) : ℕ) : ℝ) := by
          rw [supportVal_latticePolytope_triple]
          have hZ : max (p₀ 0 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 0 +
                p₀ 1 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 1)
              (max (p₁ 0 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 0 +
                  p₁ 1 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 1)
                (p₂ 0 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 0 +
                  p₂ 1 * ![q₁' 1 - q₀' 1, q₀' 0 - q₁' 0] 1)) = (r₂ : ℤ) * w₂' := by
            simp only [p₀, p₁, p₂, q₀', q₁', Matrix.cons_val_zero, Matrix.cons_val_one,
              sub_zero, zero_sub, zero_mul, add_zero]
            have hr2_nn : 0 ≤ (r₂ : ℤ) * w₂' := by positivity
            have h1_eq : w₁' * (w₂ : ℤ) + ((w₁ : ℤ) - (r₂ : ℤ)) * -w₂' = (r₂ : ℤ) * w₂' := by
              linear_combination hcross
            have h2_eq : w₁' * (w₂ : ℤ) + (w₁ : ℤ) * -w₂' = 0 := by linear_combination hcross
            rw [h1_eq, h2_eq, max_eq_left hr2_nn, max_eq_right hr2_nn]
          rw [hZ]; push_cast; rfl
        have hs2 : supportVal P₀ (AlgebraicGeometry.intToEuclidean 2
            ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0]) = ((r₁ * (w₁ / d) : ℕ) : ℝ) := by
          rw [supportVal_latticePolytope_triple]
          have hZ : max (p₀ 0 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 0 +
                p₀ 1 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 1)
              (max (p₁ 0 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 0 +
                  p₁ 1 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 1)
                (p₂ 0 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 0 +
                  p₂ 1 * ![q₂' 1 - q₁' 1, q₁' 0 - q₂' 0] 1)) = (r₁ : ℤ) * w₁' := by
            simp only [p₀, p₁, p₂, q₁', q₂', Matrix.cons_val_zero, Matrix.cons_val_one,
              sub_zero]
            have hr1_nn : 0 ≤ (r₁ : ℤ) * w₁' := by positivity
            have hr2_nn : 0 ≤ (r₂ : ℤ) * w₂' := by positivity
            have h1_eq : w₁' * ((r₁ : ℤ) - (w₂ : ℤ)) + ((w₁ : ℤ) - (r₂ : ℤ)) * w₂' =
                (r₁ : ℤ) * w₁' - (r₂ : ℤ) * w₂' := by linear_combination -hcross
            have h2_eq : w₁' * ((r₁ : ℤ) - (w₂ : ℤ)) + (w₁ : ℤ) * w₂' = (r₁ : ℤ) * w₁' := by
              linear_combination -hcross
            rw [h1_eq, h2_eq]; omega
          rw [hZ]; push_cast; rfl
        have hs3 : supportVal P₀ (AlgebraicGeometry.intToEuclidean 2
            ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0]) = 0 := by
          rw [supportVal_latticePolytope_triple]
          have hZ : max (p₀ 0 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 0 +
                p₀ 1 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 1)
              (max (p₁ 0 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 0 +
                  p₁ 1 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 1)
                (p₂ 0 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 0 +
                  p₂ 1 * ![q₀' 1 - q₂' 1, q₂' 0 - q₀' 0] 1)) = 0 := by
            simp only [p₀, p₁, p₂, q₀', q₂', Matrix.cons_val_zero, Matrix.cons_val_one,
              sub_zero, zero_sub, mul_zero, add_zero, zero_mul]
            have hr1_nn : 0 ≤ w₁' * (r₁ : ℤ) := by positivity
            have hneg : w₁' * -(r₁ : ℤ) ≤ 0 := by linarith
            omega
          rw [hZ]; simp
        rw [hs1, hs2, hs3]; push_cast; ring
    let I := latticeSeg ![0, 0] ![1, 0]
    have hI : IsLatticePolygon I := isLatticePolygon_latticeSeg _ _
    have hI_w : dirLatticeWidth ![0, 1] I = 0 := by rw [dirLatticeWidth_latticeSeg]; simp
    have hPI : normMixedArea P₀ I = (w₁ : ℝ) := by
      rw [normMixedArea_latticePolygon_latticeSeg hP₀ isPrimitiveVec_e2 (by simp), hP₀_w,
        latticeSegLength_latticeSeg]; simp
    have hIQ : normMixedArea I Q₀ = (w₂ : ℝ) := by
      rw [normMixedArea_comm, normMixedArea_latticePolygon_latticeSeg hQ₀ isPrimitiveVec_e2
        (by simp), hQ₀_w, latticeSegLength_latticeSeg]; simp
    have hII : normMixedArea I I = 0 := by
      have h0eq : (![0, 0] : Fin 2 → ℤ) = 0 := funext fun i ↦ by fin_cases i <;> rfl
      have hI0 : I = latticeSeg 0 ![1, 0] := by dsimp only [I]; rw [h0eq]
      rw [hI0, normMixedArea_latticeSeg_zero]; simp
    let P := P₀ + (q₂ : ℝ) • I; let Q := Q₀ + (q₁ : ℝ) • I
    refine ⟨P, Q, hP₀.add (hI.nat_smul q₂), hQ₀.add (hI.nat_smul q₁), ?_, ?_, ?_⟩
    · rw [dirLatticeWidth_add_nat_smul ![0, 1] hP₀ hI q₂, hP₀_w, hI_w]; ring
    · rw [normMixedArea_add_nat_smul_right (hP₀.add (hI.nat_smul q₂)) hQ₀ hI q₁,
        normMixedArea_add_nat_smul_left hP₀ hI hQ₀ q₂,
        normMixedArea_add_nat_smul_left hP₀ hI hI q₂, hP₀Q₀, hPI, hIQ, hII]
      have hm1_cast : (m₁ : ℝ) = (q₁ : ℝ) * (d : ℝ) + (r₁ : ℝ) := by exact_mod_cast hm₁.symm
      have hm2_cast : (m₂ : ℝ) = (q₂ : ℝ) * (d : ℝ) + (r₂ : ℝ) := by exact_mod_cast hm₂.symm
      have hw1_cast : (w₁ : ℝ) = ((w₁ / d : ℕ) : ℝ) * (d : ℝ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd1]
      have hw2_cast : (w₂ : ℝ) = ((w₂ / d : ℕ) : ℝ) * (d : ℝ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd2]
      push_cast; rw [hm1_cast, hm2_cast, hw1_cast, hw2_cast]; ring
    · rw [dirLatticeWidth_add_nat_smul ![0, 1] hQ₀ hI q₁, hQ₀_w, hI_w]; ring
  · exact prop_4_3_semigroup_e2_zero_one m₁ m₂
  · have h := prop_4_3_semigroup_e2_zero_one m₂ m₁
    rw [Nat.gcd_zero_left, Nat.zero_div, Nat.div_one, mul_zero, zero_add, mul_one] at h
    rw [Nat.gcd_zero_right, Nat.div_one, Nat.zero_div, mul_one, mul_zero, add_zero,
      diagramSection_comm]
    exact h

/-! ### Modular saturation -/

private lemma prop_4_4_mod_saturation_e2_of_le {w₁ w₂ v : ℕ}
    (hw₁ : 0 < w₁) (hw₁₂ : w₁ ≤ w₂) (hv : w₂ % w₁ ≤ v) :
    v ∈ diagramSection ![0, 1] w₁ w₂ := by
  rw [mem_diagramSection_iff, mem_discreteDiagram_iff]
  let q₂ := w₂ / w₁; let r₂ := w₂ % w₁
  have hw₂_eq : q₂ * w₁ + r₂ = w₂ := Nat.div_add_mod' w₂ w₁
  have hr₂_lt : r₂ < w₁ := Nat.mod_lt w₂ hw₁
  have hq2_cast : (q₂ : ℤ) * (w₁ : ℤ) + (r₂ : ℤ) = (w₂ : ℤ) := by exact_mod_cast hw₂_eq
  let P := latticeSeg ![0, 0] ![1, (w₁ : ℤ)]
  have hP : IsLatticePolygon P := isLatticePolygon_latticeSeg _ _
  have hP_w : dirLatticeWidth ![0, 1] P = (w₁ : ℝ) := by rw [dirLatticeWidth_latticeSeg]; simp
  let uP : Fin 2 → ℤ := ![-(w₁ : ℤ), 1]
  have huP : LatticePolytope.IsPrimitiveVec uP :=
    LatticePolytope.IsPrimitiveVec.of_apply_eq_one (i := 1) rfl
  have horth_P : ((1 : ℤ) - 0) * uP 0 + ((w₁ : ℤ) - 0) * uP 1 = 0 := by simp [uP]
  have hlen_P : latticeSegLength P = 1 := by rw [latticeSegLength_latticeSeg]; simp
  by_cases hvw : v < w₁
  · let Q := AlgebraicGeometry.latticePolytope
      ({![0, 0], ![(q₂ : ℤ), (w₂ : ℤ)], ![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)]} : Finset (Fin 2 → ℤ))
    have hQ : IsLatticePolygon Q := isLatticePolygon_latticePolytope ⟨![0, 0], by simp⟩
    have hQ_w : dirLatticeWidth ![0, 1] Q = (w₂ : ℝ) := by
      rw [dirLatticeWidth_e2_triple]
      have hZ : max ((![0, 0] : Fin 2 → ℤ) 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 1)
              ((![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] : Fin 2 → ℤ) 1)) +
          max (-((![0, 0] : Fin 2 → ℤ) 1))
            (max (-((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 1))
              (-((![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] : Fin 2 → ℤ) 1))) = (w₂ : ℤ) := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega
      exact_mod_cast hZ
    have hQ_uP : dirLatticeWidth uP Q = (v : ℝ) := by
      rw [dirLatticeWidth_latticePolytope_triple]
      have hZ : max ((![0, 0] : Fin 2 → ℤ) 0 * uP 0 + ![0, 0] 1 * uP 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 0 * uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ)] 1 * uP 1)
              ((![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] : Fin 2 → ℤ) 0 * uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] 1 * uP 1)) +
          max ((![0, 0] : Fin 2 → ℤ) 0 * -uP 0 + ![0, 0] 1 * -uP 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 0 * -uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ)] 1 * -uP 1)
              ((![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] : Fin 2 → ℤ) 0 * -uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ) - (v : ℤ)] 1 * -uP 1)) = (v : ℤ) := by
        simp only [uP, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (q₂ : ℤ) * -(w₁ : ℤ) = (r₂ : ℤ) - (w₂ : ℤ) := by linarith
        have h2 : (q₂ : ℤ) * -(-(w₁ : ℤ)) = (w₂ : ℤ) - (r₂ : ℤ) := by linarith
        rw [h1, h2]; omega
      exact_mod_cast hZ
    refine ⟨P, Q, hP, hQ, hP_w.symm, ?_, hQ_w.symm⟩
    rw [normMixedArea_comm P Q, normMixedArea_latticePolygon_latticeSeg hQ huP horth_P,
      hQ_uP, hlen_P]
    simp
  · have hw₁_le_v : w₁ ≤ v := not_lt.mp hvw
    let q := v / w₁; let r := v % w₁
    have hv_eq : q * w₁ + r = v := Nat.div_add_mod' v w₁
    have hr_lt : r < w₁ := Nat.mod_lt v hw₁
    have hq_pos : 1 ≤ q := Nat.div_pos hw₁_le_v hw₁
    let Q₀ := AlgebraicGeometry.latticePolytope
      ({![0, 0], ![(q₂ : ℤ), (w₂ : ℤ)], ![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)]} :
        Finset (Fin 2 → ℤ))
    have hQ₀ : IsLatticePolygon Q₀ := isLatticePolygon_latticePolytope ⟨![0, 0], by simp⟩
    have hQ₀_w : dirLatticeWidth ![0, 1] Q₀ = (w₂ : ℝ) := by
      rw [dirLatticeWidth_e2_triple]
      have hZ : max ((![0, 0] : Fin 2 → ℤ) 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 1)
              ((![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] : Fin 2 → ℤ) 1)) +
          max (-((![0, 0] : Fin 2 → ℤ) 1))
            (max (-((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 1))
              (-((![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] : Fin 2 → ℤ) 1))) = (w₂ : ℤ) := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega
      exact_mod_cast hZ
    have hQ₀_uP : dirLatticeWidth uP Q₀ = ((w₁ + r : ℕ) : ℝ) := by
      rw [dirLatticeWidth_latticePolytope_triple]
      have hZ : max ((![0, 0] : Fin 2 → ℤ) 0 * uP 0 + ![0, 0] 1 * uP 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 0 * uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ)] 1 * uP 1)
              ((![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] : Fin 2 → ℤ) 0 * uP 0 +
                ![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] 1 * uP 1)) +
          max ((![0, 0] : Fin 2 → ℤ) 0 * -uP 0 + ![0, 0] 1 * -uP 1)
            (max ((![(q₂ : ℤ), (w₂ : ℤ)] : Fin 2 → ℤ) 0 * -uP 0 +
                ![(q₂ : ℤ), (w₂ : ℤ)] 1 * -uP 1)
              ((![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] : Fin 2 → ℤ) 0 * -uP 0 +
                ![(q₂ : ℤ) + 1, (w₂ : ℤ) - (r : ℤ)] 1 * -uP 1)) = (w₁ : ℤ) + (r : ℤ) := by
        simp only [uP, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (q₂ : ℤ) * -(w₁ : ℤ) = (r₂ : ℤ) - (w₂ : ℤ) := by linarith
        have h2 : (q₂ : ℤ) * -(-(w₁ : ℤ)) = (w₂ : ℤ) - (r₂ : ℤ) := by linarith
        have h3 : ((q₂ : ℤ) + 1) * -(w₁ : ℤ) = (r₂ : ℤ) - (w₂ : ℤ) - (w₁ : ℤ) := by linarith
        have h4 : ((q₂ : ℤ) + 1) * -(-(w₁ : ℤ)) = (w₂ : ℤ) - (r₂ : ℤ) + (w₁ : ℤ) := by linarith
        rw [h1, h2, h3, h4]; omega
      rw [hZ]; push_cast; rfl
    let I := latticeSeg ![0, 0] ![1, 0]
    have hI : IsLatticePolygon I := isLatticePolygon_latticeSeg _ _
    have hI_w : dirLatticeWidth ![0, 1] I = 0 := by rw [dirLatticeWidth_latticeSeg]; simp
    have hI_uP : dirLatticeWidth uP I = (w₁ : ℝ) := by rw [dirLatticeWidth_latticeSeg]; simp [uP]
    let Q := Q₀ + ((q - 1 : ℕ) : ℝ) • I
    refine ⟨P, Q, hP, hQ₀.add (hI.nat_smul (q - 1)), hP_w.symm, ?_, ?_⟩
    · rw [normMixedArea_comm P Q, normMixedArea_latticePolygon_latticeSeg
        (hQ₀.add (hI.nat_smul (q - 1))) huP horth_P,
        dirLatticeWidth_add_nat_smul uP hQ₀ hI (q - 1), hQ₀_uP, hI_uP, hlen_P]
      have hv_nat : (w₁ + r) + (q - 1) * w₁ = v := by
        have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
        calc (w₁ + r) + (q - 1) * w₁ = ((q - 1) + 1) * w₁ + r := by ring
          _ = q * w₁ + r := by rw [hq1]
          _ = v := hv_eq
      have hv_cast : ((w₁ + r : ℕ) : ℝ) + ((q - 1 : ℕ) : ℝ) * (w₁ : ℝ) = (v : ℝ) := by
        exact_mod_cast hv_nat
      dsimp only
      rw [Nat.cast_one, mul_one, hv_cast]
    · rw [dirLatticeWidth_add_nat_smul ![0, 1] hQ₀ hI (q - 1), hQ₀_w, hI_w]; ring

/-- Modular saturation in the discrete diagram: for `w₁, w₂ > 0`, every integer
`v ≥ min (w₁ % w₂) (w₂ % w₁)` belongs to `diagramSection u w₁ w₂`. -/
theorem prop_4_4_mod_saturation {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    {w₁ w₂ v : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hv : min (w₁ % w₂) (w₂ % w₁) ≤ v) :
    v ∈ diagramSection u w₁ w₂ := by
  rw [diagramSection_eq_of_isPrimitiveVec hu isPrimitiveVec_e2]
  rcases le_total w₁ w₂ with hle | hge
  · have hmod : w₂ % w₁ ≤ v := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · rwa [Nat.mod_eq_of_lt hlt, min_eq_right (Nat.mod_lt w₂ hw₁).le] at hv
    exact prop_4_4_mod_saturation_e2_of_le hw₁ hle hmod
  · have hmod : w₁ % w₂ ≤ v := by
      rcases eq_or_lt_of_le hge with rfl | hlt
      · simp
      · rwa [Nat.mod_eq_of_lt hlt, min_eq_left (Nat.mod_lt w₁ hw₂).le] at hv
    rw [diagramSection_comm]
    exact prop_4_4_mod_saturation_e2_of_le hw₂ hge hmod

/-! ### Combined discrete diagram theorem -/

/-- Summary characterization of the discrete diagram section `diagramSection u w₁ w₂` for
`w₁, w₂ > 0`: gap below `min {d, w₁ / d, w₂ / d}`, containment of the semigroup generated by
`w₁ / d` and `w₂ / d`, and saturation above `min (w₁ % w₂) (w₂ % w₁)`. -/
theorem thm_4_5_diagram {u : Fin 2 → ℤ} (hu : LatticePolytope.IsPrimitiveVec u)
    {w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    let d := Nat.gcd w₁ w₂
    let α := min d (min (w₁ / d) (w₂ / d))
    let β := min (w₁ % w₂) (w₂ % w₁)
    (∀ v : ℕ, 0 < v → v < α → v ∉ diagramSection u w₁ w₂) ∧
      (∀ m₁ m₂ : ℕ, m₁ * (w₁ / d) + m₂ * (w₂ / d) ∈ diagramSection u w₁ w₂) ∧
      (∀ v : ℕ, β ≤ v → v ∈ diagramSection u w₁ w₂) := by
  refine ⟨fun v hv_pos hv_lt hmem ↦ ?_, prop_4_3_semigroup hu (Or.inl ⟨hw₁, hw₂⟩),
    fun _ hv ↦ prop_4_4_mod_saturation hu hw₁ hw₂ hv⟩
  rw [mem_diagramSection_iff, mem_discreteDiagram_iff] at hmem
  rcases hmem with ⟨P, Q, hP, hQ, hw1, hv_eq, hw2⟩
  rcases prop_4_2_diagram_gap hP hQ hu hw1 hw2 hv_eq with rfl | hle
  · exact lt_irrefl 0 hv_pos
  · exact not_lt_of_ge hle hv_lt

end Papers.arxiv_2602_16104
