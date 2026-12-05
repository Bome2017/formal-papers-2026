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

public import Papers.arxiv_2602_16104.MixedArea
public import Papers.arxiv_2602_16104.QuadForms

/-!
# Symmetric and Scaling Actions on $\mathrm{Pl}_{4,2}(\mathbb{Z})$ and $\mathbf{K}_4$-Reduction

This module develops the scaling API on lattice polygons and segments, the $S_4$ permutation and
$\mathbb{N}^4$ variable-scaling actions on 4-variable square-free quadratic forms, invariance of
$\mathcal{V}^{\mathrm{sf}}_{4,2}$, $\mathrm{Pl}_{4,2}$,
$\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$, $\mathrm{Pl}_{4,2}(\mathbb{Z})$,
boundary/interior predicates, and $\mathbf{K}_4$-primitivity, and proves Proposition 5.2 from
Section 5 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `IsLatticePolygon.nat_smul`, `IsLatticeSeg.nat_smul`, `normMixedArea_nat_smul_left`,
  `normMixedArea_nat_smul_right`, `normMixedArea_nat_smul_nat_smul`: scaling of lattice polygons
  and mixed areas.
- `edgeCoeff4_permForm4`, `permForm4_isSFQuadForm4`, `edgeCoeff4_scaleForm4`,
  `scaleForm4_isSFQuadForm4`, `permForm4_one`, `permForm4_mul`, `permForm4_symm_apply`:
  algebraic API for $S_4$ and scaling actions.
- `permForm4_mem_SFV42_iff`, `permForm4_mem_Pl42_iff`, `permForm4_mem_SFV42Int_iff`,
  `permForm4_mem_Pl42Int_iff`, `permForm4_isBoundaryPl42Int_iff`,
  `permForm4_isInteriorPl42Int_iff`, `permForm4_isK4Primitive_iff`: $S_4$-invariance.
- `scaleForm4_mem_SFV42Int`, `scaleForm4_mem_Pl42Int`, `isBoundaryPl42Int_of_scaleForm4_pos`:
  $\mathbb{N}^4$-scaling invariance and boundary reflection.
- `prop_5_2_reduction`: Proposition 5.2.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 5: `permForm4_*`, `scaleForm4_*`, `prop_5_2_reduction`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4 and 6).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Lattice-polygon and lattice-segment scaling -/

/-- Nonnegative integer dilation of a nonempty lattice polygon is a nonempty lattice polygon. -/
theorem IsLatticePolygon.nat_smul {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (k : ℕ) : IsLatticePolygon ((k : ℝ) • P) := by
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

/-- Nonnegative integer dilation of a lattice segment is a lattice segment. -/
theorem IsLatticeSeg.nat_smul {I : Set (EuclideanSpace ℝ (Fin 2))}
    (hI : IsLatticeSeg I) (k : ℕ) : IsLatticeSeg ((k : ℝ) • I) := by
  rw [isLatticeSeg_iff] at hI ⊢
  obtain ⟨a, b, rfl⟩ := hI
  refine ⟨(k : ℤ) • a, (k : ℤ) • b, ?_⟩
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (k : ℝ) • LinearMap.id
  have hLI : L '' latticeSeg a b = (k : ℝ) • latticeSeg a b := by
    ext x; simp [L]
  rw [← hLI, latticeSeg_def, latticeSeg_def, ← L.coe_toAffineMap, image_segment,
    LinearMap.coe_toAffineMap]
  have hmap : ∀ z : Fin 2 → ℤ,
      L (AlgebraicGeometry.intToEuclidean 2 z) =
        AlgebraicGeometry.intToEuclidean 2 ((k : ℤ) • z) := fun z ↦ by
    ext i
    simp [L, AlgebraicGeometry.intToEuclidean_apply]
  rw [hmap a, hmap b]

/-- Left natural scaling of normalized mixed area. -/
theorem normMixedArea_nat_smul_left {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) (k : ℕ) :
    normMixedArea ((k : ℝ) • P) Q = (k : ℝ) * normMixedArea P Q := by
  simpa [hP.coe_toConvexBody, hQ.coe_toConvexBody] using
    normMixedArea_smul_left (Nat.cast_nonneg k) hP.toConvexBody hQ.toConvexBody

/-- Right natural scaling of normalized mixed area. -/
theorem normMixedArea_nat_smul_right {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) (k : ℕ) :
    normMixedArea P ((k : ℝ) • Q) = (k : ℝ) * normMixedArea P Q := by
  rw [normMixedArea_comm P ((k : ℝ) • Q), normMixedArea_nat_smul_left hQ hP k,
    normMixedArea_comm Q P]

/-- Joint natural scaling of normalized mixed area. -/
theorem normMixedArea_nat_smul_nat_smul {P Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsLatticePolygon P) (hQ : IsLatticePolygon Q) (k l : ℕ) :
    normMixedArea ((k : ℝ) • P) ((l : ℝ) • Q) = (k : ℝ) * (l : ℝ) * normMixedArea P Q := by
  rw [normMixedArea_nat_smul_left hP (hQ.nat_smul l) k, normMixedArea_nat_smul_right hP hQ l,
    mul_assoc]

/-! ### Algebraic API for `IsSFQuadForm4`, `permForm4`, and `scaleForm4` -/

/-- Addition preserves `IsSFQuadForm4`. -/
theorem IsSFQuadForm4.add {R : Type*} [CommSemiring R] {p q : MvPolynomial (Fin 4) R}
    (hp : IsSFQuadForm4 p) (hq : IsSFQuadForm4 q) : IsSFQuadForm4 (p + q) := by
  rw [isSFQuadForm4_def] at hp hq ⊢
  rcases hp with ⟨a₁, b₁, c₁, d₁, e₁, f₁, rfl⟩
  rcases hq with ⟨a₂, b₂, c₂, d₂, e₂, f₂, rfl⟩
  refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, e₁ + e₂, f₁ + f₂, ?_⟩
  simp only [quadForm4_def, map_add]
  ring

/-- Scalar multiplication preserves `IsSFQuadForm4`. -/
theorem IsSFQuadForm4.smul {R : Type*} [CommSemiring R] (c : R) {p : MvPolynomial (Fin 4) R}
    (hp : IsSFQuadForm4 p) : IsSFQuadForm4 (MvPolynomial.C c * p) := by
  rw [isSFQuadForm4_def] at hp ⊢
  rcases hp with ⟨a, b, c', d, e, f, rfl⟩
  refine ⟨c * a, c * b, c * c', c * d, c * e, c * f, ?_⟩
  simp only [quadForm4_def, map_mul]
  ring

private lemma isSFQuadForm4_C_mul_X_mul_X {R : Type*} [CommSemiring R] (v : R) {i j : Fin 4}
    (hij : i ≠ j) :
    IsSFQuadForm4 (MvPolynomial.C v * MvPolynomial.X i * MvPolynomial.X j) := by
  rw [isSFQuadForm4_def]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨v, 0, 0, 0, 0, 0, by simp [quadForm4_def]⟩
  · exact ⟨0, v, 0, 0, 0, 0, by simp [quadForm4_def]⟩
  · exact ⟨0, 0, v, 0, 0, 0, by simp [quadForm4_def]⟩
  · exact ⟨v, 0, 0, 0, 0, 0, by simp [quadForm4_def]; ring⟩
  · exact absurd rfl hij
  · exact ⟨0, 0, 0, v, 0, 0, by simp [quadForm4_def]⟩
  · exact ⟨0, 0, 0, 0, v, 0, by simp [quadForm4_def]⟩
  · exact ⟨0, v, 0, 0, 0, 0, by simp [quadForm4_def]; ring⟩
  · exact ⟨0, 0, 0, v, 0, 0, by simp [quadForm4_def]; ring⟩
  · exact absurd rfl hij
  · exact ⟨0, 0, 0, 0, 0, v, by simp [quadForm4_def]⟩
  · exact ⟨0, 0, v, 0, 0, 0, by simp [quadForm4_def]; ring⟩
  · exact ⟨0, 0, 0, 0, v, 0, by simp [quadForm4_def]; ring⟩
  · exact ⟨0, 0, 0, 0, 0, v, by simp [quadForm4_def]; ring⟩
  · exact absurd rfl hij

private lemma mapDomain_perm_eq_iff {α : Type*} (σ : Equiv.Perm α) (d m : α →₀ ℕ) :
    d.mapDomain σ = m ↔ d = m.mapDomain σ.symm := by
  constructor
  · intro h
    calc d = d.mapDomain (σ.symm ∘ σ) := by
          have hcomp : (σ.symm ∘ σ) = id := funext σ.symm_apply_apply
          rw [hcomp, Finsupp.mapDomain_id]
      _ = (d.mapDomain σ).mapDomain σ.symm := Finsupp.mapDomain_comp
      _ = m.mapDomain σ.symm := by rw [h]
  · intro h
    calc d.mapDomain σ = (m.mapDomain σ.symm).mapDomain σ := by rw [h]
      _ = m.mapDomain (σ ∘ σ.symm) := (Finsupp.mapDomain_comp).symm
      _ = m := by
          have hcomp : (σ ∘ σ.symm) = id := funext σ.apply_symm_apply
          rw [hcomp, Finsupp.mapDomain_id]

private lemma coeff_add_apply {R : Type*} [CommSemiring R]
    (p q : MvPolynomial (Fin 4) R) (m : Fin 4 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m

/-- Edge coefficients of `permForm4 σ p` equal the preimage edge coefficients of `p`. -/
theorem edgeCoeff4_permForm4 {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4))
    (p : MvPolynomial (Fin 4) R) (i j : Fin 4) :
    edgeCoeff4 (permForm4 σ p) i j = edgeCoeff4 p (σ.symm i) (σ.symm j) := by
  rw [edgeCoeff4_def, edgeCoeff4_def, permForm4_def]
  have hcoeff : ∀ (q : MvPolynomial (Fin 4) R) (m : Fin 4 →₀ ℕ),
      (MvPolynomial.rename σ q).coeff m = q.coeff (m.mapDomain σ.symm) := by
    intro q
    induction q using MvPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro m
      rw [map_add, coeff_add_apply, coeff_add_apply]
      exact congrArg₂ (· + ·) (hp₁ m) (hp₂ m)
    | monomial d r =>
      intro m
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp only [mapDomain_perm_eq_iff]
  rw [hcoeff p (Finsupp.single i 1 + Finsupp.single j 1), Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]

/-- `permForm4 σ` preserves `IsSFQuadForm4`. -/
theorem permForm4_isSFQuadForm4 {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4))
    {p : MvPolynomial (Fin 4) R} (hp : IsSFQuadForm4 p) :
    IsSFQuadForm4 (permForm4 σ p) := by
  rw [isSFQuadForm4_def] at hp
  rcases hp with ⟨a, b, c, d, e, f, rfl⟩
  simp only [quadForm4_def, map_add, map_mul, permForm4_C, permForm4_X]
  refine IsSFQuadForm4.add (IsSFQuadForm4.add (IsSFQuadForm4.add
    (IsSFQuadForm4.add (IsSFQuadForm4.add ?_ ?_) ?_) ?_) ?_) ?_
  · exact isSFQuadForm4_C_mul_X_mul_X a (σ.injective.ne (by decide))
  · exact isSFQuadForm4_C_mul_X_mul_X b (σ.injective.ne (by decide))
  · exact isSFQuadForm4_C_mul_X_mul_X c (σ.injective.ne (by decide))
  · exact isSFQuadForm4_C_mul_X_mul_X d (σ.injective.ne (by decide))
  · exact isSFQuadForm4_C_mul_X_mul_X e (σ.injective.ne (by decide))
  · exact isSFQuadForm4_C_mul_X_mul_X f (σ.injective.ne (by decide))

private lemma scaleForm4_monomial {R : Type*} [CommSemiring R] (lam : Fin 4 → R)
    (d : Fin 4 →₀ ℕ) (r : R) :
    scaleForm4 lam (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (r * ∏ k : Fin 4, lam k ^ d k) := by
  rw [scaleForm4_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : (d.prod fun k n ↦ (MvPolynomial.C (lam k) * MvPolynomial.X k) ^ n) =
      MvPolynomial.C (∏ k : Fin 4, lam k ^ d k) * MvPolynomial.monomial d 1 := by
    rw [Finsupp.prod]
    have hsplit : ∀ k : Fin 4, (MvPolynomial.C (lam k) * MvPolynomial.X k) ^ d k =
        MvPolynomial.C (lam k ^ d k) * MvPolynomial.monomial (Finsupp.single k (d k)) 1 := by
      intro k
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial]
    simp_rw [hsplit]
    have hmul_dist :
        (∏ k ∈ d.support,
          MvPolynomial.C (lam k ^ d k) * MvPolynomial.monomial (Finsupp.single k (d k)) 1) =
        (∏ k ∈ d.support, MvPolynomial.C (lam k ^ d k)) *
          (∏ k ∈ d.support, MvPolynomial.monomial (Finsupp.single k (d k)) (1 : R)) :=
      Finset.prod_mul_distrib
    rw [hmul_dist, ← map_prod MvPolynomial.C]
    have hCprod : (∏ k ∈ d.support, lam k ^ d k) = ∏ k : Fin 4, lam k ^ d k := by
      refine Finset.prod_subset (Finset.subset_univ d.support) ?_
      intro k _ hkn
      rw [Finsupp.notMem_support_iff.mp hkn, pow_zero]
    have hmon : (∏ k ∈ d.support, MvPolynomial.monomial (Finsupp.single k (d k)) (1 : R)) =
        MvPolynomial.monomial d 1 := by
      have hsub : ∀ s : Finset (Fin 4),
          (∏ k ∈ s, MvPolynomial.monomial (Finsupp.single k (d k)) (1 : R)) =
            MvPolynomial.monomial (∑ k ∈ s, Finsupp.single k (d k)) 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hsub d.support]
      exact congrArg (fun m ↦ MvPolynomial.monomial m (1 : R)) (Finsupp.sum_single d)
    rw [hCprod, hmon]
  rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

/-- Edge coefficients scale as `lam i * lam j * edgeCoeff4 p i j`. -/
theorem edgeCoeff4_scaleForm4 {R : Type*} [CommSemiring R] (lam : Fin 4 → R)
    (p : MvPolynomial (Fin 4) R) (i j : Fin 4) :
    edgeCoeff4 (scaleForm4 lam p) i j = lam i * lam j * edgeCoeff4 p i j := by
  rw [edgeCoeff4_def, edgeCoeff4_def]
  have hcoeff : ∀ (q : MvPolynomial (Fin 4) R) (m : Fin 4 →₀ ℕ),
      (scaleForm4 lam q).coeff m = q.coeff m * ∏ k : Fin 4, lam k ^ m k := by
    intro q
    induction q using MvPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro m
      rw [map_add, coeff_add_apply, coeff_add_apply]
      exact (congrArg₂ (· + ·) (hp₁ m) (hp₂ m)).trans (add_mul _ _ _).symm
    | monomial d r =>
      intro m
      rw [scaleForm4_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · simp
  rw [hcoeff p (Finsupp.single i 1 + Finsupp.single j 1)]
  have hm : (∏ k : Fin 4,
      lam k ^ (((Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ)) k)) =
      lam i * lam j := by
    have hmul : ∀ k : Fin 4,
        lam k ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin 4 →₀ ℕ) k) =
          lam k ^ ((Finsupp.single i 1 : Fin 4 →₀ ℕ) k) *
            lam k ^ ((Finsupp.single j 1 : Fin 4 →₀ ℕ) k) := fun k ↦ by
      rw [Finsupp.add_apply, pow_add]
    simp_rw [hmul, Finset.prod_mul_distrib]
    have hsing : ∀ a : Fin 4,
        (∏ k : Fin 4, lam k ^ ((Finsupp.single a 1 : Fin 4 →₀ ℕ) k)) = lam a := fun a ↦ by
      rw [Finset.prod_eq_single a
        (fun k _ hka ↦ by rw [Finsupp.single_eq_of_ne hka, pow_zero])
        (fun ha ↦ absurd (Finset.mem_univ a) ha), Finsupp.single_eq_same, pow_one]
    rw [hsing i, hsing j]
  rw [hm]
  ring

/-- `scaleForm4 lam` preserves `IsSFQuadForm4`. -/
theorem scaleForm4_isSFQuadForm4 {R : Type*} [CommSemiring R] (lam : Fin 4 → R)
    {p : MvPolynomial (Fin 4) R} (hp : IsSFQuadForm4 p) :
    IsSFQuadForm4 (scaleForm4 lam p) := by
  rw [isSFQuadForm4_def] at hp
  rcases hp with ⟨a, b, c, d, e, f, rfl⟩
  refine isSFQuadForm4_quadForm4 (lam 0 * lam 1 * a) (lam 0 * lam 2 * b) (lam 0 * lam 3 * c)
    (lam 1 * lam 2 * d) (lam 1 * lam 3 * e) (lam 2 * lam 3 * f) |> fun h ↦ ?_
  have heq : scaleForm4 lam (quadForm4 a b c d e f) =
      quadForm4 (lam 0 * lam 1 * a) (lam 0 * lam 2 * b) (lam 0 * lam 3 * c)
        (lam 1 * lam 2 * d) (lam 1 * lam 3 * e) (lam 2 * lam 3 * f) := by
    simp only [quadForm4_def, map_add, map_mul, scaleForm4_C, scaleForm4_X]
    ring
  rwa [heq]

/-- Identity permutation acts trivially under `permForm4`. -/
@[simp]
theorem permForm4_one {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R) :
    permForm4 (1 : Equiv.Perm (Fin 4)) p = p := by
  simp [permForm4_def]

/-- Composition of permutations under `permForm4`. -/
theorem permForm4_mul {R : Type*} [CommSemiring R] (σ τ : Equiv.Perm (Fin 4))
    (p : MvPolynomial (Fin 4) R) :
    permForm4 (σ * τ) p = permForm4 σ (permForm4 τ p) := by
  rw [permForm4_def, permForm4_def, permForm4_def, MvPolynomial.rename_rename]
  rfl

/-- Inversion identity for `permForm4`. -/
@[simp]
theorem permForm4_symm_apply {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4))
    (p : MvPolynomial (Fin 4) R) :
    permForm4 σ.symm (permForm4 σ p) = p := by
  rw [← permForm4_mul]
  change permForm4 (σ⁻¹ * σ) p = p
  rw [inv_mul_cancel, permForm4_one]

/-- Inversion identity for `permForm4` in the reverse order. -/
@[simp]
theorem permForm4_apply_symm {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4))
    (p : MvPolynomial (Fin 4) R) :
    permForm4 σ (permForm4 σ.symm p) = p := by
  rw [← permForm4_mul]
  change permForm4 (σ * σ⁻¹) p = p
  rw [mul_inv_cancel, permForm4_one]

/-! ### Membership characterization and $S_4$-invariance -/

/-- Edgewise membership characterization of `SFV42`. -/
theorem mem_SFV42_iff {p : MvPolynomial (Fin 4) ℝ} :
    p ∈ SFV42 ↔
      IsSFQuadForm4 p ∧
        ∃ K : Fin 4 → ConvexBody (EuclideanSpace ℝ (Fin 2)),
          ∀ i j : Fin 4, i < j → edgeCoeff4 p i j = normMixedArea (K i : Set _) (K j : Set _) := by
  rw [SFV42_def]
  constructor
  · rintro ⟨K, rfl⟩
    refine ⟨isSFQuadForm4_quadForm4 _ _ _ _ _ _, K, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
  · rintro ⟨hp, K, hK⟩
    refine ⟨K, hp.ext (isSFQuadForm4_quadForm4 _ _ _ _ _ _) fun i j hij ↦ ?_⟩
    rw [hK i j hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

private lemma insert_univ_eq_univ_iff_perm {σ : Equiv.Perm (Fin 4)} {i j k l : Fin 4} :
    ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ↔
      ({σ i, σ j, σ k, σ l} : Finset (Fin 4)) = Finset.univ := by
  have him : ({σ i, σ j, σ k, σ l} : Finset (Fin 4)) =
      ({i, j, k, l} : Finset (Fin 4)).image σ := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [him]
  constructor <;> intro h
  · rw [h]
    ext x
    simp
  · ext x
    simp only [Finset.mem_univ, iff_true]
    have hmem : σ x ∈ ({i, j, k, l} : Finset (Fin 4)).image σ := by rw [h]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    rwa [← σ.injective hyx]

private lemma permForm4_mem_SFV42_mp {σ : Equiv.Perm (Fin 4)} {p : MvPolynomial (Fin 4) ℝ}
    (hp : p ∈ SFV42) : permForm4 σ p ∈ SFV42 := by
  rw [mem_SFV42_iff] at hp ⊢
  rcases hp with ⟨hp_sf, K, hK⟩
  refine ⟨permForm4_isSFQuadForm4 σ hp_sf, fun i ↦ K (σ.symm i), fun i j hij ↦ ?_⟩
  rw [edgeCoeff4_permForm4]
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
  · exact hK _ _ hlt
  · exact absurd (σ.symm.injective heq) hij.ne
  · rw [edgeCoeff4_comm, hK _ _ hgt, normMixedArea_comm]

/-- $S_4$-invariance of `SFV42`. -/
theorem permForm4_mem_SFV42_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℝ) :
    permForm4 σ p ∈ SFV42 ↔ p ∈ SFV42 :=
  ⟨fun h ↦ by simpa using permForm4_mem_SFV42_mp (σ := σ.symm) h, permForm4_mem_SFV42_mp⟩

private lemma permForm4_mem_Pl42_mp {σ : Equiv.Perm (Fin 4)} {p : MvPolynomial (Fin 4) ℝ}
    (hp : p ∈ Pl42) : permForm4 σ p ∈ Pl42 := by
  rw [Pl42_def] at hp ⊢
  rcases hp with ⟨hp_sf, hp_nonneg, hp_pl⟩
  refine ⟨permForm4_isSFQuadForm4 σ hp_sf, fun i j hij ↦ ?_, fun i j k l huniv ↦ ?_⟩
  · rw [edgeCoeff4_permForm4]
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
    · exact hp_nonneg _ _ hlt
    · exact absurd (σ.symm.injective heq) hij.ne
    · rw [edgeCoeff4_comm]; exact hp_nonneg _ _ hgt
  · simp only [edgeCoeff4_permForm4]
    exact hp_pl _ _ _ _ (insert_univ_eq_univ_iff_perm.mp huniv)

/-- $S_4$-invariance of `Pl42`. -/
theorem permForm4_mem_Pl42_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℝ) :
    permForm4 σ p ∈ Pl42 ↔ p ∈ Pl42 :=
  ⟨fun h ↦ by simpa using permForm4_mem_Pl42_mp (σ := σ.symm) h, permForm4_mem_Pl42_mp⟩

private lemma permForm4_mem_SFV42Int_mp {σ : Equiv.Perm (Fin 4)} {p : MvPolynomial (Fin 4) ℤ}
    (hp : p ∈ SFV42Int) : permForm4 σ p ∈ SFV42Int := by
  rw [mem_SFV42Int_iff] at hp ⊢
  rcases hp with ⟨P, hP, hp_sf, hV⟩
  refine ⟨fun i ↦ P (σ.symm i), fun i ↦ hP (σ.symm i), permForm4_isSFQuadForm4 σ hp_sf,
    fun i j hij ↦ ?_⟩
  rw [edgeCoeff4_permForm4]
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
  · exact hV _ _ hlt
  · exact absurd (σ.symm.injective heq) hij.ne
  · rw [edgeCoeff4_comm, hV _ _ hgt, normMixedArea_comm]

/-- $S_4$-invariance of `SFV42Int`. -/
theorem permForm4_mem_SFV42Int_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℤ) :
    permForm4 σ p ∈ SFV42Int ↔ p ∈ SFV42Int :=
  ⟨fun h ↦ by simpa using permForm4_mem_SFV42Int_mp (σ := σ.symm) h, permForm4_mem_SFV42Int_mp⟩

private lemma permForm4_mem_Pl42Int_mp {σ : Equiv.Perm (Fin 4)} {p : MvPolynomial (Fin 4) ℤ}
    (hp : p ∈ Pl42Int) : permForm4 σ p ∈ Pl42Int := by
  rw [mem_Pl42Int_iff] at hp ⊢
  rcases hp with ⟨hp_sf, hp_nonneg, hp_pl⟩
  refine ⟨permForm4_isSFQuadForm4 σ hp_sf, fun i j hij ↦ ?_, fun i j k l huniv ↦ ?_⟩
  · rw [edgeCoeff4_permForm4]
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
    · exact hp_nonneg _ _ hlt
    · exact absurd (σ.symm.injective heq) hij.ne
    · rw [edgeCoeff4_comm]; exact hp_nonneg _ _ hgt
  · simp only [edgeCoeff4_permForm4]
    exact hp_pl _ _ _ _ (insert_univ_eq_univ_iff_perm.mp huniv)

/-- $S_4$-invariance of `Pl42Int`. -/
theorem permForm4_mem_Pl42Int_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℤ) :
    permForm4 σ p ∈ Pl42Int ↔ p ∈ Pl42Int :=
  ⟨fun h ↦ by simpa using permForm4_mem_Pl42Int_mp (σ := σ.symm) h, permForm4_mem_Pl42Int_mp⟩

private lemma permForm4_isBoundaryPl42Int_mp {σ : Equiv.Perm (Fin 4)}
    {p : MvPolynomial (Fin 4) ℤ} (hp : IsBoundaryPl42Int p) :
    IsBoundaryPl42Int (permForm4 σ p) := by
  rw [isBoundaryPl42Int_iff] at hp ⊢
  rcases hp with ⟨hp_mem, i, j, k, l, huniv, heq⟩
  refine ⟨(permForm4_mem_Pl42Int_iff σ p).mpr hp_mem, σ i, σ j, σ k, σ l,
    insert_univ_eq_univ_iff_perm.mp huniv, ?_⟩
  simp only [edgeCoeff4_permForm4, Equiv.symm_apply_apply]
  exact heq

/-- $S_4$-invariance of `IsBoundaryPl42Int`. -/
theorem permForm4_isBoundaryPl42Int_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℤ) :
    IsBoundaryPl42Int (permForm4 σ p) ↔ IsBoundaryPl42Int p :=
  ⟨fun h ↦ by simpa using permForm4_isBoundaryPl42Int_mp (σ := σ.symm) h,
    permForm4_isBoundaryPl42Int_mp⟩

/-- $S_4$-invariance of `IsInteriorPl42Int`. -/
theorem permForm4_isInteriorPl42Int_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℤ) :
    IsInteriorPl42Int (permForm4 σ p) ↔ IsInteriorPl42Int p := by
  simp only [isInteriorPl42Int_iff, permForm4_mem_Pl42Int_iff, permForm4_isBoundaryPl42Int_iff]

private lemma finset_gcd_image_equiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (s : Finset α) (f : β → ℕ) :
    (s.image e).gcd f = s.gcd (fun x ↦ f (e x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.image_insert, Finset.gcd_insert, Finset.gcd_insert, ih]

private lemma permForm4_isK4Primitive_mp {σ : Equiv.Perm (Fin 4)} {p : MvPolynomial (Fin 4) ℤ}
    (hp : IsK4Primitive p) : IsK4Primitive (permForm4 σ p) := by
  rw [isK4Primitive_iff] at hp ⊢
  rcases hp with ⟨hp_mem, hp_gcd⟩
  refine ⟨(permForm4_mem_Pl42Int_iff σ p).mpr hp_mem, fun i ↦ ?_⟩
  have herase : Finset.univ.erase i = (Finset.univ.erase (σ.symm i)).image σ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨σ.symm x, fun h ↦ hx (σ.symm.injective h), σ.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩ heq
      exact hy ((σ.symm_apply_apply y).symm.trans (congrArg σ.symm heq))
  rw [herase, finset_gcd_image_equiv]
  simpa only [edgeCoeff4_permForm4, Equiv.symm_apply_apply] using hp_gcd (σ.symm i)

/-- $S_4$-invariance of `IsK4Primitive`. -/
theorem permForm4_isK4Primitive_iff (σ : Equiv.Perm (Fin 4)) (p : MvPolynomial (Fin 4) ℤ) :
    IsK4Primitive (permForm4 σ p) ↔ IsK4Primitive p :=
  ⟨fun h ↦ by simpa using permForm4_isK4Primitive_mp (σ := σ.symm) h, permForm4_isK4Primitive_mp⟩

/-! ### $\mathbb{N}^4$-scaling invariance and $\mathbf{K}_4$-reduction (`Prop 5.2`) -/

/-- $\mathbb{N}^4$-scaling invariance of `SFV42Int`. -/
theorem scaleForm4_mem_SFV42Int (lam : Fin 4 → ℕ) {p : MvPolynomial (Fin 4) ℤ}
    (hp : p ∈ SFV42Int) :
    scaleForm4 (fun i ↦ (lam i : ℤ)) p ∈ SFV42Int := by
  rw [mem_SFV42Int_iff] at hp ⊢
  rcases hp with ⟨P, hP, hp_sf, hV⟩
  refine ⟨fun i ↦ (lam i : ℝ) • P i, fun i ↦ (hP i).nat_smul (lam i),
    scaleForm4_isSFQuadForm4 _ hp_sf, fun i j hij ↦ ?_⟩
  rw [edgeCoeff4_scaleForm4 _ p i j, normMixedArea_nat_smul_nat_smul (hP i) (hP j), ← hV i j hij]
  push_cast
  ring

private lemma pairwise_ne_of_insert4_eq_univ {i j k l : Fin 4}
    (h : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  have hcard : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by rw [h]; decide
  have h1 : ({i, j, k, l} : Finset (Fin 4)).card ≤ ({j, k, l} : Finset (Fin 4)).card + 1 :=
    Finset.card_insert_le i {j, k, l}
  have h2 : ({j, k, l} : Finset (Fin 4)).card ≤ ({k, l} : Finset (Fin 4)).card + 1 :=
    Finset.card_insert_le j {k, l}
  have h3 : ({k, l} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
  have hc3 : ({j, k, l} : Finset (Fin 4)).card = 3 := by omega
  have hc2 : ({k, l} : Finset (Fin 4)).card = 2 := by omega
  have hni : i ∉ ({j, k, l} : Finset (Fin 4)) := by
    intro hm
    rw [Finset.insert_eq_of_mem hm] at hcard
    omega
  have hnj : j ∉ ({k, l} : Finset (Fin 4)) := by
    intro hm
    rw [Finset.insert_eq_of_mem hm] at hc3
    omega
  have hkl : k ≠ l := by
    intro heq
    subst heq
    simp at hc2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni hnj
  exact ⟨hni.1, hni.2.1, hni.2.2, hnj.1, hnj.2, hkl⟩

private lemma prod4_eq_of_insert_eq_univ {R : Type*} [CommMonoid R] (f : Fin 4 → R)
    {i j k l : Fin 4} (h : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    f i * f j * f k * f l = ∏ t : Fin 4, f t := by
  obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := pairwise_ne_of_insert4_eq_univ h
  have hni : i ∉ ({j, k, l} : Finset (Fin 4)) := by simp [hij, hik, hil]
  have hnj : j ∉ ({k, l} : Finset (Fin 4)) := by simp [hjk, hjl]
  have hnk : k ∉ ({l} : Finset (Fin 4)) := by simp [hkl]
  rw [← h, Finset.prod_insert hni, Finset.prod_insert hnj, Finset.prod_insert hnk,
    Finset.prod_singleton]
  simp only [mul_assoc]

private lemma scaleForm4_plucker_eq (lam : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℤ)
    {i j k l : Fin 4} (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    let s := scaleForm4 (fun t ↦ (lam t : ℤ)) p
    let P : ℤ := ∏ t : Fin 4, (lam t : ℤ)
    edgeCoeff4 s i l * edgeCoeff4 s j k = P * (edgeCoeff4 p i l * edgeCoeff4 p j k) ∧
      edgeCoeff4 s i j * edgeCoeff4 s k l + edgeCoeff4 s i k * edgeCoeff4 s j l =
        P * (edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l) := by
  intro s P
  have hprod : (lam i : ℤ) * lam l * (lam j * lam k) = P := by
    calc (lam i : ℤ) * lam l * (lam j * lam k)
        = (lam i : ℤ) * lam j * lam k * lam l := by ring
      _ = P := prod4_eq_of_insert_eq_univ (fun t ↦ (lam t : ℤ)) huniv
  have hprod1 : (lam i : ℤ) * lam j * (lam k * lam l) = P := by
    calc (lam i : ℤ) * lam j * (lam k * lam l)
        = (lam i : ℤ) * lam j * lam k * lam l := by ring
      _ = P := prod4_eq_of_insert_eq_univ (fun t ↦ (lam t : ℤ)) huniv
  have hprod2 : (lam i : ℤ) * lam k * (lam j * lam l) = P := by
    calc (lam i : ℤ) * lam k * (lam j * lam l)
        = (lam i : ℤ) * lam j * lam k * lam l := by ring
      _ = P := prod4_eq_of_insert_eq_univ (fun t ↦ (lam t : ℤ)) huniv
  dsimp only [s]
  rw [edgeCoeff4_scaleForm4 _ p i l, edgeCoeff4_scaleForm4 _ p j k,
    edgeCoeff4_scaleForm4 _ p i j, edgeCoeff4_scaleForm4 _ p k l,
    edgeCoeff4_scaleForm4 _ p i k, edgeCoeff4_scaleForm4 _ p j l]
  constructor
  · calc ((lam i : ℤ) * lam l * edgeCoeff4 p i l) *
          ((lam j : ℤ) * lam k * edgeCoeff4 p j k)
        = ((lam i : ℤ) * lam l * (lam j * lam k)) * (edgeCoeff4 p i l * edgeCoeff4 p j k) := by
          ring
      _ = P * (edgeCoeff4 p i l * edgeCoeff4 p j k) := by rw [hprod]
  · calc ((lam i : ℤ) * lam j * edgeCoeff4 p i j) *
          ((lam k : ℤ) * lam l * edgeCoeff4 p k l) +
          ((lam i : ℤ) * lam k * edgeCoeff4 p i k) *
            ((lam j : ℤ) * lam l * edgeCoeff4 p j l)
        = ((lam i : ℤ) * lam j * (lam k * lam l)) * (edgeCoeff4 p i j * edgeCoeff4 p k l) +
            ((lam i : ℤ) * lam k * (lam j * lam l)) *
              (edgeCoeff4 p i k * edgeCoeff4 p j l) := by ring
      _ = P * (edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l) := by
          rw [hprod1, hprod2]; ring

/-- $\mathbb{N}^4$-scaling invariance of `Pl42Int`. -/
theorem scaleForm4_mem_Pl42Int (lam : Fin 4 → ℕ) {p : MvPolynomial (Fin 4) ℤ}
    (hp : p ∈ Pl42Int) :
    scaleForm4 (fun i ↦ (lam i : ℤ)) p ∈ Pl42Int := by
  rw [mem_Pl42Int_iff] at hp ⊢
  rcases hp with ⟨hp_sf, hp_nonneg, hp_pl⟩
  refine ⟨scaleForm4_isSFQuadForm4 _ hp_sf, fun i j hij ↦ ?_, fun i j k l huniv ↦ ?_⟩
  · rw [edgeCoeff4_scaleForm4 _ p i j]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hp_nonneg i j hij)
  · obtain ⟨hL, hR⟩ := scaleForm4_plucker_eq lam p huniv
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (hp_pl i j k l huniv)
      (Finset.prod_nonneg fun t _ ↦ Nat.cast_nonneg _)

/-- If all scale factors are positive and `scaleForm4 lam v` is a boundary point, then so is `v`.
-/
theorem isBoundaryPl42Int_of_scaleForm4_pos {lam : Fin 4 → ℕ} (hlam : ∀ i, 0 < lam i)
    {v : MvPolynomial (Fin 4) ℤ} (hv : v ∈ Pl42Int)
    (hbd : IsBoundaryPl42Int (scaleForm4 (fun i ↦ (lam i : ℤ)) v)) :
    IsBoundaryPl42Int v := by
  rw [isBoundaryPl42Int_iff] at hbd ⊢
  rcases hbd with ⟨_, i, j, k, l, huniv, heq⟩
  refine ⟨hv, i, j, k, l, huniv, ?_⟩
  obtain ⟨hL, hR⟩ := scaleForm4_plucker_eq lam v huniv
  have hP_pos : (0 : ℤ) < ∏ t : Fin 4, (lam t : ℤ) :=
    Finset.prod_pos fun t _ ↦ by exact_mod_cast hlam t
  rw [hL, hR] at heq
  exact mul_left_cancel₀ hP_pos.ne' heq

private lemma nat_gcd3_pos {a b c : ℕ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    0 < Nat.gcd a (Nat.gcd b c) := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at h0
  rcases h with ha | hb | hc
  · exact ha h0.1
  · exact hb h0.2.1
  · exact hc h0.2.2

private lemma nat_gcd3_dvd_triple {a b c : ℕ} :
    Nat.gcd a (Nat.gcd b c) ∣ a ∧
      Nat.gcd a (Nat.gcd b c) ∣ b ∧
      Nat.gcd a (Nat.gcd b c) ∣ c :=
  ⟨Nat.gcd_dvd_left a _,
   (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_left b c),
   (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_right b c)⟩

private lemma nat_gcd3_div_eq_one {a b c : ℕ} (hpos : 0 < Nat.gcd a (Nat.gcd b c)) :
    let g := Nat.gcd a (Nat.gcd b c)
    Nat.gcd (a / g) (Nat.gcd (b / g) (c / g)) = 1 := by
  intro g
  have h1 : g ∣ a := Nat.gcd_dvd_left a _
  have h2 : g ∣ b := (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_left b c)
  have h3 : g ∣ c := (Nat.gcd_dvd_right a _).trans (Nat.gcd_dvd_right b c)
  apply Nat.eq_one_of_dvd_one
  have hg_dvd : g * Nat.gcd (a / g) (Nat.gcd (b / g) (c / g)) ∣ g * 1 := by
    rw [mul_one]
    refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_)
    · exact (mul_dvd_mul_left g (Nat.gcd_dvd_left (a / g) _)).trans
        (by rw [Nat.mul_div_cancel' h1])
    · exact (mul_dvd_mul_left g
        ((Nat.gcd_dvd_right (a / g) _).trans (Nat.gcd_dvd_left (b / g) (c / g)))).trans
        (by rw [Nat.mul_div_cancel' h2])
    · exact (mul_dvd_mul_left g
        ((Nat.gcd_dvd_right (a / g) _).trans (Nat.gcd_dvd_right (b / g) (c / g)))).trans
        (by rw [Nat.mul_div_cancel' h3])
  exact (Nat.mul_dvd_mul_iff_left hpos).mp hg_dvd

private lemma nat_gcd3_dvd_triple_finset {x y z : ℕ} (h : Nat.gcd x (Nat.gcd y z) = 1)
    {x' y' z' : ℕ} (hx : x' ∣ x) (hy : y' ∣ y) (hz : z' ∣ z) :
    Nat.gcd x' (Nat.gcd y' z') = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_)
  · exact (Nat.gcd_dvd_left x' _).trans hx
  · exact ((Nat.gcd_dvd_right x' _).trans (Nat.gcd_dvd_left y' z')).trans hy
  · exact ((Nat.gcd_dvd_right x' _).trans (Nat.gcd_dvd_right y' z')).trans hz

private lemma edgeCoeff4_natAbs_of_nonneg {w : MvPolynomial (Fin 4) ℤ} (hw : w ∈ Pl42Int)
    {i j : Fin 4} (hij : i ≠ j) :
    ((edgeCoeff4 w i j).natAbs : ℤ) = edgeCoeff4 w i j := by
  rw [mem_Pl42Int_iff] at hw
  have hnn : 0 ≤ edgeCoeff4 w i j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hw.2.1 i j hlt
    · rw [edgeCoeff4_comm]; exact hw.2.1 j i hgt
  exact Int.natAbs_of_nonneg hnn

private lemma gcd_erase3_eq {f : Fin 4 → ℕ} :
    (Finset.gcd (Finset.univ.erase (0 : Fin 4)) f = Nat.gcd (f 1) (Nat.gcd (f 2) (f 3))) ∧
    (Finset.gcd (Finset.univ.erase (1 : Fin 4)) f = Nat.gcd (f 0) (Nat.gcd (f 2) (f 3))) ∧
    (Finset.gcd (Finset.univ.erase (2 : Fin 4)) f = Nat.gcd (f 0) (Nat.gcd (f 1) (f 3))) ∧
    (Finset.gcd (Finset.univ.erase (3 : Fin 4)) f = Nat.gcd (f 0) (Nat.gcd (f 1) (f 2))) := by
  have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  simp only [h0, h1, h2, h3, Finset.gcd_insert, Finset.gcd_singleton, normalize_apply,
    normUnit_eq_one, Units.val_one, mul_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Proposition 5.2: every `w ∈ Pl42Int` with no vertex having all three
adjacent coordinates zero decomposes as `w = scaleForm4 lam v` with `∀ i, 0 < lam i` and
`IsK4Primitive v`, and realizability of `v` implies realizability of `w`. -/
theorem prop_5_2_reduction {w : MvPolynomial (Fin 4) ℤ} (hw : w ∈ Pl42Int)
    (hnozero : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ edgeCoeff4 w i j ≠ 0) :
    ∃ (lam : Fin 4 → ℕ) (v : MvPolynomial (Fin 4) ℤ),
      (∀ i, 0 < lam i) ∧ IsK4Primitive v ∧
        w = scaleForm4 (fun i ↦ (lam i : ℤ)) v ∧
        (v ∈ SFV42Int → w ∈ SFV42Int) := by
  let a01 : ℕ := (edgeCoeff4 w 0 1).natAbs
  let a02 : ℕ := (edgeCoeff4 w 0 2).natAbs
  let a03 : ℕ := (edgeCoeff4 w 0 3).natAbs
  let a12 : ℕ := (edgeCoeff4 w 1 2).natAbs
  let a13 : ℕ := (edgeCoeff4 w 1 3).natAbs
  let a23 : ℕ := (edgeCoeff4 w 2 3).natAbs
  have ha0 : a01 ≠ 0 ∨ a02 ≠ 0 ∨ a03 ≠ 0 := by
    obtain ⟨j, hij, hne⟩ := hnozero 0
    have habs : (edgeCoeff4 w 0 j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    fin_cases j <;> dsimp only [Fin.reduceFinMk] at habs
    · exact absurd rfl hij
    · exact Or.inl habs
    · exact Or.inr (Or.inl habs)
    · exact Or.inr (Or.inr habs)
  have ha1 : a01 ≠ 0 ∨ a12 ≠ 0 ∨ a13 ≠ 0 := by
    obtain ⟨j, hij, hne⟩ := hnozero 1
    have habs : (edgeCoeff4 w 1 j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    fin_cases j <;> dsimp only [Fin.reduceFinMk] at habs
    · exact Or.inl (by simpa only [edgeCoeff4_comm] using habs)
    · exact absurd rfl hij
    · exact Or.inr (Or.inl habs)
    · exact Or.inr (Or.inr habs)
  have ha2 : a02 ≠ 0 ∨ a12 ≠ 0 ∨ a23 ≠ 0 := by
    obtain ⟨j, hij, hne⟩ := hnozero 2
    have habs : (edgeCoeff4 w 2 j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    fin_cases j <;> dsimp only [Fin.reduceFinMk] at habs
    · exact Or.inl (by simpa only [edgeCoeff4_comm] using habs)
    · exact Or.inr (Or.inl (by simpa only [edgeCoeff4_comm] using habs))
    · exact absurd rfl hij
    · exact Or.inr (Or.inr habs)
  have ha3 : a03 ≠ 0 ∨ a13 ≠ 0 ∨ a23 ≠ 0 := by
    obtain ⟨j, hij, hne⟩ := hnozero 3
    have habs : (edgeCoeff4 w 3 j).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    fin_cases j <;> dsimp only [Fin.reduceFinMk] at habs
    · exact Or.inl (by simpa only [edgeCoeff4_comm] using habs)
    · exact Or.inr (Or.inl (by simpa only [edgeCoeff4_comm] using habs))
    · exact Or.inr (Or.inr (by simpa only [edgeCoeff4_comm] using habs))
    · exact absurd rfl hij
  let l0 : ℕ := Nat.gcd a01 (Nat.gcd a02 a03)
  have hl0_pos : 0 < l0 := nat_gcd3_pos ha0
  obtain ⟨hl0_01, hl0_02, hl0_03⟩ := nat_gcd3_dvd_triple (a := a01) (b := a02) (c := a03)
  let l1 : ℕ := Nat.gcd (a01 / l0) (Nat.gcd a12 a13)
  have hl1_pos : 0 < l1 := nat_gcd3_pos (by
    rcases ha1 with h | h | h
    · left
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl0_01
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  obtain ⟨hl1_01, hl1_12, hl1_13⟩ :=
    nat_gcd3_dvd_triple (a := a01 / l0) (b := a12) (c := a13)
  let l2 : ℕ := Nat.gcd (a02 / l0) (Nat.gcd (a12 / l1) a23)
  have hl2_pos : 0 < l2 := nat_gcd3_pos (by
    rcases ha2 with h | h | h
    · left
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl0_02
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm
    · right; left
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl1_12
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm
    · exact Or.inr (Or.inr h))
  obtain ⟨hl2_02, hl2_12, hl2_23⟩ :=
    nat_gcd3_dvd_triple (a := a02 / l0) (b := a12 / l1) (c := a23)
  let l3 : ℕ := Nat.gcd (a03 / l0) (Nat.gcd (a13 / l1) (a23 / l2))
  have hl3_pos : 0 < l3 := nat_gcd3_pos (by
    rcases ha3 with h | h | h
    · left
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl0_03
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm
    · right; left
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl1_13
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm
    · right; right
      intro hdiv
      have hmul := Nat.mul_div_cancel' hl2_23
      rw [hdiv, mul_zero] at hmul
      exact h hmul.symm)
  obtain ⟨hl3_03, hl3_13, hl3_23⟩ :=
    nat_gcd3_dvd_triple (a := a03 / l0) (b := a13 / l1) (c := a23 / l2)
  let lam : Fin 4 → ℕ := ![l0, l1, l2, l3]
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
    fin_cases i <;> [exact hl0_pos; exact hl1_pos; exact hl2_pos; exact hl3_pos]
  let b01 := (a01 / l0) / l1
  let b02 := (a02 / l0) / l2
  let b03 := (a03 / l0) / l3
  let b12 := (a12 / l1) / l2
  let b13 := (a13 / l1) / l3
  let b23 := (a23 / l2) / l3
  have hb01 : l0 * l1 * b01 = a01 := by
    dsimp only [b01]
    rw [mul_assoc, Nat.mul_div_cancel' hl1_01, Nat.mul_div_cancel' hl0_01]
  have hb02 : l0 * l2 * b02 = a02 := by
    dsimp only [b02]
    rw [mul_assoc, Nat.mul_div_cancel' hl2_02, Nat.mul_div_cancel' hl0_02]
  have hb03 : l0 * l3 * b03 = a03 := by
    dsimp only [b03]
    rw [mul_assoc, Nat.mul_div_cancel' hl3_03, Nat.mul_div_cancel' hl0_03]
  have hb12 : l1 * l2 * b12 = a12 := by
    dsimp only [b12]
    rw [mul_assoc, Nat.mul_div_cancel' hl2_12, Nat.mul_div_cancel' hl1_12]
  have hb13 : l1 * l3 * b13 = a13 := by
    dsimp only [b13]
    rw [mul_assoc, Nat.mul_div_cancel' hl3_13, Nat.mul_div_cancel' hl1_13]
  have hb23 : l2 * l3 * b23 = a23 := by
    dsimp only [b23]
    rw [mul_assoc, Nat.mul_div_cancel' hl3_23, Nat.mul_div_cancel' hl2_23]
  let v : MvPolynomial (Fin 4) ℤ :=
    quadForm4 (b01 : ℤ) (b02 : ℤ) (b03 : ℤ) (b12 : ℤ) (b13 : ℤ) (b23 : ℤ)
  have hv_sf : IsSFQuadForm4 v := isSFQuadForm4_quadForm4 _ _ _ _ _ _
  have hw_pl := (mem_Pl42Int_iff.mp hw)
  have hw_eq : w = scaleForm4 (fun i ↦ (lam i : ℤ)) v := by
    refine hw_pl.1.ext (scaleForm4_isSFQuadForm4 _ hv_sf) fun i j hij ↦ ?_
    rw [edgeCoeff4_scaleForm4 _ v i j, ← edgeCoeff4_natAbs_of_nonneg hw hij.ne]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      (dsimp only [v, lam, Fin.reduceFinMk]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three,
        edgeCoeff4_quadForm4_01, edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_03,
        edgeCoeff4_quadForm4_12, edgeCoeff4_quadForm4_13, edgeCoeff4_quadForm4_23];
       first | exact_mod_cast hb01.symm | exact_mod_cast hb02.symm | exact_mod_cast hb03.symm |
         exact_mod_cast hb12.symm | exact_mod_cast hb13.symm | exact_mod_cast hb23.symm)
  have hv_pl : v ∈ Pl42Int := by
    rw [mem_Pl42Int_iff]
    refine ⟨hv_sf, fun i j hij ↦ ?_, fun i j k l huniv ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        (dsimp only [v, Fin.reduceFinMk]; simp only [edgeCoeff4_quadForm4_01,
          edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_12,
          edgeCoeff4_quadForm4_13, edgeCoeff4_quadForm4_23];
         exact Nat.cast_nonneg _)
    · obtain ⟨hL, hR⟩ := scaleForm4_plucker_eq lam v huniv
      have hpl := hw_pl.2.2 i j k l huniv
      have hP_pos : (0 : ℤ) < ∏ t : Fin 4, (lam t : ℤ) :=
        Finset.prod_pos fun t _ ↦ by exact_mod_cast hlam_pos t
      rw [hw_eq, hL, hR] at hpl
      exact le_of_mul_le_mul_left hpl hP_pos
  have hv_prim : IsK4Primitive v := by
    rw [isK4Primitive_iff]
    refine ⟨hv_pl, fun i ↦ ?_⟩
    fin_cases i
    · change Finset.gcd (Finset.univ.erase (0 : Fin 4)) (fun j ↦ (edgeCoeff4 v 0 j).natAbs) = 1
      rw [(gcd_erase3_eq (f := fun j ↦ (edgeCoeff4 v 0 j).natAbs)).1]
      simp only [v, edgeCoeff4_quadForm4_01, edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_03,
        Int.natAbs_natCast]
      exact nat_gcd3_dvd_triple_finset (nat_gcd3_div_eq_one hl0_pos)
        (Nat.div_dvd_of_dvd hl1_01) (Nat.div_dvd_of_dvd hl2_02) (Nat.div_dvd_of_dvd hl3_03)
    · change Finset.gcd (Finset.univ.erase (1 : Fin 4)) (fun j ↦ (edgeCoeff4 v 1 j).natAbs) = 1
      rw [(gcd_erase3_eq (f := fun j ↦ (edgeCoeff4 v 1 j).natAbs)).2.1, edgeCoeff4_comm v 0 1]
      simp only [v, edgeCoeff4_quadForm4_01, edgeCoeff4_quadForm4_12, edgeCoeff4_quadForm4_13,
        Int.natAbs_natCast]
      exact nat_gcd3_dvd_triple_finset (nat_gcd3_div_eq_one hl1_pos)
        (dvd_refl b01) (Nat.div_dvd_of_dvd hl2_12) (Nat.div_dvd_of_dvd hl3_13)
    · change Finset.gcd (Finset.univ.erase (2 : Fin 4)) (fun j ↦ (edgeCoeff4 v 2 j).natAbs) = 1
      rw [(gcd_erase3_eq (f := fun j ↦ (edgeCoeff4 v 2 j).natAbs)).2.2.1,
        edgeCoeff4_comm v 0 2, edgeCoeff4_comm v 1 2]
      simp only [v, edgeCoeff4_quadForm4_02, edgeCoeff4_quadForm4_12, edgeCoeff4_quadForm4_23,
        Int.natAbs_natCast]
      exact nat_gcd3_dvd_triple_finset (nat_gcd3_div_eq_one hl2_pos)
        (dvd_refl b02) (dvd_refl b12) (Nat.div_dvd_of_dvd hl3_23)
    · change Finset.gcd (Finset.univ.erase (3 : Fin 4)) (fun j ↦ (edgeCoeff4 v 3 j).natAbs) = 1
      rw [(gcd_erase3_eq (f := fun j ↦ (edgeCoeff4 v 3 j).natAbs)).2.2.2,
        edgeCoeff4_comm v 0 3, edgeCoeff4_comm v 1 3, edgeCoeff4_comm v 2 3]
      simp only [v, edgeCoeff4_quadForm4_03, edgeCoeff4_quadForm4_13, edgeCoeff4_quadForm4_23,
        Int.natAbs_natCast]
      exact nat_gcd3_div_eq_one hl3_pos
  exact ⟨lam, v, hlam_pos, hv_prim, hw_eq, fun hv_sfv ↦ hw_eq ▸ scaleForm4_mem_SFV42Int lam hv_sfv⟩

end Papers.arxiv_2602_16104
