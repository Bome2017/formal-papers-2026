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

public import Papers.arxiv_2602_16104.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Square-Free Quadratic Forms and Discrete Plücker Sets

Core definitions and definitional API lemmas for square-free parts of planar volume polynomials
in `MvPolynomial (Fin 3) ℤ`, `MvPolynomial (Fin 4) ℝ`, and `MvPolynomial (Fin 4) ℤ`, discrete
Plücker sets, $\mathbf{K}_4$-primitivity, boundary and interior predicates, and $S_4$ / scaling
actions formalizing Sections 3, 5, and 6 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`).

## Main declarations

- `sfForm3`, `SFV32Int`: trivariate square-free quadratic forms and
  $\mathcal{V}^{\mathrm{sf}}_{3,2}(\mathbb{Z})$.
- `quadForm4`, `edgeCoeff4`, `IsSFQuadForm4`: 4-variable square-free quadratic forms and edge
  coefficient extraction.
- `SFV42`, `Pl42`, `SFV42Int`, `Pl42Int`: continuous and discrete square-free volume and Plücker
  sets.
- `IsK4Primitive`, `IsBoundaryPl42Int`, `IsInteriorPl42Int`, `permForm4`, `scaleForm4`:
  $\mathbf{K}_4$-primitivity, boundary/interior predicates, and $S_4$ / variable-scaling actions.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 3: `sfForm3`, `SFV32Int`.
- Section 5 & Section 6: `quadForm4`, `edgeCoeff4`, `IsSFQuadForm4`,
  `SFV42`, `Pl42`, `SFV42Int`, `Pl42Int`, `IsK4Primitive`, `IsBoundaryPl42Int`,
  `IsInteriorPl42Int`, `permForm4`, `scaleForm4`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_16104

/-! ### Trivariate square-free quadratic forms ($n = 3$) -/

/-- A trivariate square-free quadratic form $v_{12} x_1 x_2 + v_{13} x_1 x_3 + v_{23} x_2 x_3$. -/
noncomputable def sfForm3 {R : Type*} [CommSemiring R] (v₁₂ v₁₃ v₂₃ : R) :
    MvPolynomial (Fin 3) R :=
  MvPolynomial.C v₁₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C v₁₃ * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C v₂₃ * MvPolynomial.X 1 * MvPolynomial.X 2

/-- Definitional unfolding of `sfForm3`. -/
theorem sfForm3_def {R : Type*} [CommSemiring R] (v₁₂ v₁₃ v₂₃ : R) :
    sfForm3 v₁₂ v₁₃ v₂₃ =
      MvPolynomial.C v₁₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C v₁₃ * MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C v₂₃ * MvPolynomial.X 1 * MvPolynomial.X 2 :=
  (rfl)

/-- The set $\mathcal{V}^{\mathrm{sf}}_{3,2}(\mathbb{Z})$ of square-free parts of volume
polynomials of three planar lattice polygons. -/
def SFV32Int : Set (MvPolynomial (Fin 3) ℤ) :=
  {f | ∃ (P : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) (v₁₂ v₁₃ v₂₃ : ℕ),
    (∀ i, IsLatticePolygon (P i)) ∧
      (v₁₂ : ℝ) = normMixedArea (P 0) (P 1) ∧
      (v₁₃ : ℝ) = normMixedArea (P 0) (P 2) ∧
      (v₂₃ : ℝ) = normMixedArea (P 1) (P 2) ∧
      f = sfForm3 (v₁₂ : ℤ) (v₁₃ : ℤ) (v₂₃ : ℤ)}

/-- Definitional unfolding of `SFV32Int`. -/
theorem SFV32Int_def :
    SFV32Int =
      {f | ∃ (P : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) (v₁₂ v₁₃ v₂₃ : ℕ),
        (∀ i, IsLatticePolygon (P i)) ∧
          (v₁₂ : ℝ) = normMixedArea (P 0) (P 1) ∧
          (v₁₃ : ℝ) = normMixedArea (P 0) (P 2) ∧
          (v₂₃ : ℝ) = normMixedArea (P 1) (P 2) ∧
          f = sfForm3 (v₁₂ : ℤ) (v₁₃ : ℤ) (v₂₃ : ℤ)} :=
  (rfl)

@[simp]
theorem mem_SFV32Int_iff {f : MvPolynomial (Fin 3) ℤ} :
    f ∈ SFV32Int ↔
      ∃ (P : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) (v₁₂ v₁₃ v₂₃ : ℕ),
        (∀ i, IsLatticePolygon (P i)) ∧
          (v₁₂ : ℝ) = normMixedArea (P 0) (P 1) ∧
          (v₁₃ : ℝ) = normMixedArea (P 0) (P 2) ∧
          (v₂₃ : ℝ) = normMixedArea (P 1) (P 2) ∧
          f = sfForm3 (v₁₂ : ℤ) (v₁₃ : ℤ) (v₂₃ : ℤ) :=
  Iff.rfl

/-! ### Four-variable square-free quadratic forms and Plücker sets ($n = 4$) -/

/-- A 4-variable square-free quadratic form $\sum_{1 \le i < j \le 4} v_{ij} x_i x_j$. -/
noncomputable def quadForm4 {R : Type*} [CommSemiring R] (v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ : R) :
    MvPolynomial (Fin 4) R :=
  MvPolynomial.C v₁₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C v₁₃ * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C v₁₄ * MvPolynomial.X 0 * MvPolynomial.X 3 +
    MvPolynomial.C v₂₃ * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C v₂₄ * MvPolynomial.X 1 * MvPolynomial.X 3 +
    MvPolynomial.C v₃₄ * MvPolynomial.X 2 * MvPolynomial.X 3

/-- Definitional unfolding of `quadForm4`. -/
theorem quadForm4_def {R : Type*} [CommSemiring R] (v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ : R) :
    quadForm4 v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ =
      MvPolynomial.C v₁₂ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C v₁₃ * MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C v₁₄ * MvPolynomial.X 0 * MvPolynomial.X 3 +
        MvPolynomial.C v₂₃ * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C v₂₄ * MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.C v₃₄ * MvPolynomial.X 2 * MvPolynomial.X 3 :=
  (rfl)

/-- Coefficient of $x_i x_j$ in a 4-variable polynomial `p`. -/
noncomputable def edgeCoeff4 {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R)
    (i j : Fin 4) : R :=
  p.coeff (Finsupp.single i 1 + Finsupp.single j 1)

/-- Definitional unfolding of `edgeCoeff4`. -/
theorem edgeCoeff4_def {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R)
    (i j : Fin 4) :
    edgeCoeff4 p i j = p.coeff (Finsupp.single i 1 + Finsupp.single j 1) := (rfl)

/-- Symmetry of edge coefficients: `edgeCoeff4 p j i = edgeCoeff4 p i j`. -/
theorem edgeCoeff4_comm {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R)
    (i j : Fin 4) :
    edgeCoeff4 p j i = edgeCoeff4 p i j := by
  rw [edgeCoeff4_def, edgeCoeff4_def, add_comm]

private lemma single_add_single_eq_iff {a b c d : Fin 4} (hab : a ≠ b) :
    Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
      Finsupp.single c 1 + Finsupp.single d 1 ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha := congrFun (congrArg DFunLike.coe h) a
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ↓reduceIte,
      hab.symm, add_zero] at ha
    have hacd : c = a ∨ d = a := by
      by_contra hne
      rw [not_or] at hne
      simp [hne.1, hne.2] at ha
    rcases hacd with rfl | rfl
    · have hbd := add_left_cancel h
      have hb := congrFun (congrArg DFunLike.coe hbd) b
      simp only [Finsupp.single_apply, ↓reduceIte] at hb
      left
      refine ⟨rfl, ?_⟩
      by_contra hne
      simp [Ne.symm hne] at hb
    · have h' : Finsupp.single d (1 : ℕ) + Finsupp.single b 1 =
          Finsupp.single d 1 + Finsupp.single c 1 := by
        simpa [add_comm] using h
      have hbc := add_left_cancel h'
      have hb := congrFun (congrArg DFunLike.coe hbc) b
      simp only [Finsupp.single_apply, ↓reduceIte] at hb
      right
      refine ⟨rfl, ?_⟩
      by_contra hne
      simp [Ne.symm hne] at hb
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma coeff_C_X_mul_X_of_ne {R : Type*} [CommSemiring R] (r : R) {a b c d : Fin 4}
    (hab : a ≠ b) (_hcd : c ≠ d) :
    (MvPolynomial.C r * MvPolynomial.X a * MvPolynomial.X b).coeff
        (Finsupp.single c 1 + Finsupp.single d 1) =
      if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then r else 0 := by
  rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp only [single_add_single_eq_iff hab, mul_one]

@[simp] theorem edgeCoeff4_quadForm4_01 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 0 1 = a := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

@[simp] theorem edgeCoeff4_quadForm4_02 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 0 2 = b := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

@[simp] theorem edgeCoeff4_quadForm4_03 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 0 3 = c := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

@[simp] theorem edgeCoeff4_quadForm4_12 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 1 2 = d := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

@[simp] theorem edgeCoeff4_quadForm4_13 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 1 3 = e := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

@[simp] theorem edgeCoeff4_quadForm4_23 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    edgeCoeff4 (quadForm4 a b c d e f) 2 3 = f := by
  rw [edgeCoeff4_def, quadForm4_def]
  simp [coeff_C_X_mul_X_of_ne]

/-- Predicate stating that `p` is a homogeneous square-free quadratic form in 4 variables. -/
def IsSFQuadForm4 {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R) : Prop :=
  ∃ v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ : R, p = quadForm4 v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄

/-- Definitional unfolding of `IsSFQuadForm4`. -/
theorem isSFQuadForm4_def {R : Type*} [CommSemiring R] (p : MvPolynomial (Fin 4) R) :
    IsSFQuadForm4 p =
      ∃ v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ : R, p = quadForm4 v₁₂ v₁₃ v₁₄ v₂₃ v₂₄ v₃₄ :=
  (rfl)

/-- Characterization of `IsSFQuadForm4` by reconstruction from its six edge coefficients. -/
theorem isSFQuadForm4_iff_eq_quadForm4 {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 4) R} :
    IsSFQuadForm4 p ↔
      p = quadForm4 (edgeCoeff4 p 0 1) (edgeCoeff4 p 0 2) (edgeCoeff4 p 0 3)
        (edgeCoeff4 p 1 2) (edgeCoeff4 p 1 3) (edgeCoeff4 p 2 3) := by
  refine ⟨?_, fun h ↦ ⟨_, _, _, _, _, _, h⟩⟩
  rintro ⟨a, b, c, d, e, f, rfl⟩
  simp

/-- Every `quadForm4` satisfies `IsSFQuadForm4`. -/
theorem isSFQuadForm4_quadForm4 {R : Type*} [CommSemiring R] (a b c d e f : R) :
    IsSFQuadForm4 (quadForm4 a b c d e f) := ⟨a, b, c, d, e, f, rfl⟩

/-- Two square-free 4-variable quadratic forms with matching edge coefficients are equal. -/
theorem IsSFQuadForm4.ext {R : Type*} [CommSemiring R] {p q : MvPolynomial (Fin 4) R}
    (hp : IsSFQuadForm4 p) (hq : IsSFQuadForm4 q)
    (h : ∀ i j : Fin 4, i < j → edgeCoeff4 p i j = edgeCoeff4 q i j) : p = q := by
  rw [isSFQuadForm4_iff_eq_quadForm4.mp hp, isSFQuadForm4_iff_eq_quadForm4.mp hq,
    h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]

/-- The space $\mathcal{V}^{\mathrm{sf}}_{4,2}$ of square-free parts of volume polynomials of
four planar convex bodies. -/
def SFV42 : Set (MvPolynomial (Fin 4) ℝ) :=
  {p | ∃ K : Fin 4 → ConvexBody (EuclideanSpace ℝ (Fin 2)),
    p = quadForm4
      (normMixedArea (K 0 : Set _) (K 1 : Set _))
      (normMixedArea (K 0 : Set _) (K 2 : Set _))
      (normMixedArea (K 0 : Set _) (K 3 : Set _))
      (normMixedArea (K 1 : Set _) (K 2 : Set _))
      (normMixedArea (K 1 : Set _) (K 3 : Set _))
      (normMixedArea (K 2 : Set _) (K 3 : Set _))}

/-- Definitional unfolding of `SFV42`. -/
theorem SFV42_def :
    SFV42 =
      {p | ∃ K : Fin 4 → ConvexBody (EuclideanSpace ℝ (Fin 2)),
        p = quadForm4
          (normMixedArea (K 0 : Set _) (K 1 : Set _))
          (normMixedArea (K 0 : Set _) (K 2 : Set _))
          (normMixedArea (K 0 : Set _) (K 3 : Set _))
          (normMixedArea (K 1 : Set _) (K 2 : Set _))
          (normMixedArea (K 1 : Set _) (K 3 : Set _))
          (normMixedArea (K 2 : Set _) (K 3 : Set _))} :=
  (rfl)

/-- The Plücker space $\scr{Pl}_{4,2} \subset \mathbb{R}[x_1, x_2, x_3, x_4]$. -/
def Pl42 : Set (MvPolynomial (Fin 4) ℝ) :=
  {p | IsSFQuadForm4 p ∧
    (∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j) ∧
    ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
      edgeCoeff4 p i l * edgeCoeff4 p j k ≤
        edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l}

/-- Definitional unfolding of `Pl42`. -/
theorem Pl42_def :
    Pl42 =
      {p | IsSFQuadForm4 p ∧
        (∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j) ∧
        ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
          edgeCoeff4 p i l * edgeCoeff4 p j k ≤
            edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l} :=
  (rfl)

/-- The discrete set $\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$ of square-free parts of
volume polynomials of four planar lattice polygons. -/
def SFV42Int : Set (MvPolynomial (Fin 4) ℤ) :=
  {p | ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
    (∀ i, IsLatticePolygon (P i)) ∧ IsSFQuadForm4 p ∧
      ∀ i j : Fin 4, i < j → ((edgeCoeff4 p i j : ℤ) : ℝ) = normMixedArea (P i) (P j)}

/-- Definitional unfolding of `SFV42Int`. -/
theorem SFV42Int_def :
    SFV42Int =
      {p | ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsLatticePolygon (P i)) ∧ IsSFQuadForm4 p ∧
          ∀ i j : Fin 4, i < j → ((edgeCoeff4 p i j : ℤ) : ℝ) = normMixedArea (P i) (P j)} :=
  (rfl)

@[simp]
theorem mem_SFV42Int_iff {p : MvPolynomial (Fin 4) ℤ} :
    p ∈ SFV42Int ↔
      ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsLatticePolygon (P i)) ∧ IsSFQuadForm4 p ∧
          ∀ i j : Fin 4, i < j → ((edgeCoeff4 p i j : ℤ) : ℝ) = normMixedArea (P i) (P j) :=
  Iff.rfl

/-- The discrete Plücker set $\scr{Pl}_{4,2}(\mathbb{Z}) \subset \mathbb{Z}[x_1, x_2, x_3, x_4]$. -/
def Pl42Int : Set (MvPolynomial (Fin 4) ℤ) :=
  {p | IsSFQuadForm4 p ∧
    (∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j) ∧
    ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
      edgeCoeff4 p i l * edgeCoeff4 p j k ≤
        edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l}

/-- Definitional unfolding of `Pl42Int`. -/
theorem Pl42Int_def :
    Pl42Int =
      {p | IsSFQuadForm4 p ∧
        (∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j) ∧
        ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
          edgeCoeff4 p i l * edgeCoeff4 p j k ≤
            edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l} :=
  (rfl)

@[simp]
theorem mem_Pl42Int_iff {p : MvPolynomial (Fin 4) ℤ} :
    p ∈ Pl42Int ↔
      IsSFQuadForm4 p ∧
        (∀ i j : Fin 4, i < j → 0 ≤ edgeCoeff4 p i j) ∧
        ∀ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ →
          edgeCoeff4 p i l * edgeCoeff4 p j k ≤
            edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l :=
  Iff.rfl

/-- A point $v \in \scr{Pl}_{4,2}(\mathbb{Z})$ is $\mathbf{K}_4$-primitive if at each vertex
$i \in [4]$, the three adjacent edge weights satisfy $\gcd(v_{ij} : j \neq i) = 1$. -/
def IsK4Primitive (p : MvPolynomial (Fin 4) ℤ) : Prop :=
  p ∈ Pl42Int ∧
    ∀ i : Fin 4, Finset.gcd (Finset.univ.erase i) (fun j ↦ (edgeCoeff4 p i j).natAbs) = 1

/-- Definitional unfolding of `IsK4Primitive`. -/
theorem isK4Primitive_def (p : MvPolynomial (Fin 4) ℤ) :
    IsK4Primitive p =
      (p ∈ Pl42Int ∧
        ∀ i : Fin 4, Finset.gcd (Finset.univ.erase i) (fun j ↦ (edgeCoeff4 p i j).natAbs) = 1) :=
  (rfl)

@[simp]
theorem isK4Primitive_iff {p : MvPolynomial (Fin 4) ℤ} :
    IsK4Primitive p ↔
      p ∈ Pl42Int ∧
        ∀ i : Fin 4, Finset.gcd (Finset.univ.erase i) (fun j ↦ (edgeCoeff4 p i j).natAbs) = 1 :=
  Iff.rfl

/-- A point $v \in \scr{Pl}_{4,2}(\mathbb{Z})$ is a boundary point if at least one of the
Plücker-type inequalities holds with equality. -/
def IsBoundaryPl42Int (p : MvPolynomial (Fin 4) ℤ) : Prop :=
  p ∈ Pl42Int ∧
    ∃ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ∧
      edgeCoeff4 p i l * edgeCoeff4 p j k =
        edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l

/-- Definitional unfolding of `IsBoundaryPl42Int`. -/
theorem isBoundaryPl42Int_def (p : MvPolynomial (Fin 4) ℤ) :
    IsBoundaryPl42Int p =
      (p ∈ Pl42Int ∧
        ∃ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ∧
          edgeCoeff4 p i l * edgeCoeff4 p j k =
            edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l) :=
  (rfl)

@[simp]
theorem isBoundaryPl42Int_iff {p : MvPolynomial (Fin 4) ℤ} :
    IsBoundaryPl42Int p ↔
      p ∈ Pl42Int ∧
        ∃ i j k l : Fin 4, ({i, j, k, l} : Finset (Fin 4)) = Finset.univ ∧
          edgeCoeff4 p i l * edgeCoeff4 p j k =
            edgeCoeff4 p i j * edgeCoeff4 p k l + edgeCoeff4 p i k * edgeCoeff4 p j l :=
  Iff.rfl

/-- A point $v \in \scr{Pl}_{4,2}(\mathbb{Z})$ is an interior point if it is not a boundary
point. -/
def IsInteriorPl42Int (p : MvPolynomial (Fin 4) ℤ) : Prop :=
  p ∈ Pl42Int ∧ ¬ IsBoundaryPl42Int p

/-- Definitional unfolding of `IsInteriorPl42Int`. -/
theorem isInteriorPl42Int_def (p : MvPolynomial (Fin 4) ℤ) :
    IsInteriorPl42Int p = (p ∈ Pl42Int ∧ ¬ IsBoundaryPl42Int p) := (rfl)

@[simp]
theorem isInteriorPl42Int_iff {p : MvPolynomial (Fin 4) ℤ} :
    IsInteriorPl42Int p ↔ p ∈ Pl42Int ∧ ¬ IsBoundaryPl42Int p := Iff.rfl

/-- Action of $S_4$ on 4-variable square-free quadratic forms by permuting variables. -/
noncomputable def permForm4 {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4)) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.rename σ

/-- Definitional unfolding of `permForm4`. -/
theorem permForm4_def {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4)) :
    permForm4 (R := R) σ = MvPolynomial.rename σ := (rfl)

@[simp]
theorem permForm4_X {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    permForm4 (R := R) σ (MvPolynomial.X i) = MvPolynomial.X (σ i) := by
  simp [permForm4_def]

theorem permForm4_C {R : Type*} [CommSemiring R] (σ : Equiv.Perm (Fin 4)) (r : R) :
    permForm4 (R := R) σ (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [permForm4_def]

/-- Variable-scaling action $\lambda \cdot v = (\lambda_i \lambda_j v_{ij})$ via
$x_i \mapsto \lambda_i x_i$. -/
noncomputable def scaleForm4 {R : Type*} [CommSemiring R] (lam : Fin 4 → R) :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (lam i) * MvPolynomial.X i)

/-- Definitional unfolding of `scaleForm4`. -/
theorem scaleForm4_def {R : Type*} [CommSemiring R] (lam : Fin 4 → R) :
    scaleForm4 lam =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C (lam i) * MvPolynomial.X i) :=
  (rfl)

@[simp]
theorem scaleForm4_X {R : Type*} [CommSemiring R] (lam : Fin 4 → R) (i : Fin 4) :
    scaleForm4 lam (MvPolynomial.X i) = MvPolynomial.C (lam i) * MvPolynomial.X i := by
  simp [scaleForm4_def]

theorem scaleForm4_C {R : Type*} [CommSemiring R] (lam : Fin 4 → R) (r : R) :
    scaleForm4 lam (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [scaleForm4_def]

end Papers.arxiv_2602_16104
