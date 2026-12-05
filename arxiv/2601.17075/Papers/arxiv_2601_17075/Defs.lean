module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Quaternion

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions for Rank-Two Systems of Imprimitivity

Foundational right-vector-space definitions for rank-two systems of imprimitivity over a division
ring $K$ (in particular $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{H}$), standard sesquilinear inner
product $\langle v, w \rangle = \sum_j \overline{v_j} w_j$, direct-sum decompositions, systems of
imprimitivity, orthogonality, irreducibility, unitary subgroups, conjugacy $\cong_K$, finite-order
reflections, and Observations 1–2 of Section 1.

## Main declarations

* `mat2`, `mat2_ext`, `vec2_ext`, `unitOfUnitary`: explicit $2 \times 2$ matrix constructors and
  unitarity helpers.
* `mulVecRightLinear`, `mulVecRightEquiv`, `quatInner`: right-$K$-linear matrix action and standard
  sesquilinear inner product on $K^2$.
* `IsDecomposition`, `isDecomposition_iff_exists_internal`: rank-$2$ direct-sum decompositions of
  $K^2$ and equivalence with `DirectSum.IsInternal`.
* `IsImprimitivitySystem`, `IsImprimitivitySystem.anti`, `scalarMatUnit`,
  `centralScalarSubgroup`, `isImprimitivitySystem_sup_centralScalarSubgroup_iff`,
  `isImprimitivitySystem_eq_of_sup_centralScalarSubgroup_eq`,
  `isImprimitivitySystem_smul_generators_iff`, `isImprimitivitySystem_closure_iff`:
  systems of imprimitivity and Observations 1–2 (antitonicity, central-scalar/collineation
  invariance, and generator dependence).
* `IsOrthogonalSystem`, `IsIrreducible`, `IsUnitarySubgroup`, `AreConjugate`,
  `imprimitivitySystemsEquivOfAreConjugate`, `IsFiniteOrderReflection`: core group-action and
  conjugacy predicates.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`, Section 1):
  - Reflections, conjugacy $\cong_{\mathbb{F}}$, direct-sum decompositions, systems of
    imprimitivity, Observations 1–2.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix DirectSum

namespace Papers.arxiv_2601_17075

/-! ### 1. Explicit $2 \times 2$ Matrices and Unitary Units -/

section Mat2

variable {α : Type*}

/-- Construct a $2 \times 2$ matrix over `α` from its four entries `a, b, c, d`. -/
def mat2 (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

theorem mat2_def (a b c d : α) :
    mat2 a b c d = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by rfl

@[simp] theorem mat2_00 (a b c d : α) : mat2 a b c d 0 0 = a := by rfl
@[simp] theorem mat2_01 (a b c d : α) : mat2 a b c d 0 1 = b := by rfl
@[simp] theorem mat2_10 (a b c d : α) : mat2 a b c d 1 0 = c := by rfl
@[simp] theorem mat2_11 (a b c d : α) : mat2 a b c d 1 1 = d := by rfl

/-- Extensionality for $2 \times 2$ matrices. -/
theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Every $2 \times 2$ matrix equals `mat2` applied to its entries. -/
theorem eq_mat2 (A : Matrix (Fin 2) (Fin 2) α) : A = mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

/-- Equality of two `mat2` matrices reduces to entrywise equality. -/
theorem mat2_eq_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α} :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩
  · exact congr_fun (congr_fun h 0) 0
  · exact congr_fun (congr_fun h 0) 1
  · exact congr_fun (congr_fun h 1) 0
  · exact congr_fun (congr_fun h 1) 1

/-- Extensionality for length-$2$ vectors `Fin 2 → α`. -/
theorem vec2_ext {v w : Fin 2 → α} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

/-- Mapping entries of `mat2` commutes with `Matrix.map`. -/
@[simp] theorem mat2_map {β : Type*} (f : α → β) (a b c d : α) :
    (mat2 a b c d).map f = mat2 (f a) (f b) (f c) (f d) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

theorem mat2_one [Zero α] [One α] : (1 : Matrix (Fin 2) (Fin 2) α) = mat2 1 0 0 1 :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

theorem mat2_zero [Zero α] : (0 : Matrix (Fin 2) (Fin 2) α) = mat2 0 0 0 0 :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_add [Add α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_neg [Neg α] (a b c d : α) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_sub [Sub α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ - mat2 a₂ b₂ c₂ d₂ = mat2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_smul {R : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_mul [Semiring α] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : α) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) :=
  mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

@[simp] theorem mat2_conjTranspose [Star α] (a b c d : α) :
    (mat2 a b c d)ᴴ = mat2 (star a) (star c) (star b) (star d) :=
  mat2_ext (by rfl) (by rfl) (by rfl) (by rfl)

@[simp] theorem mat2_mulVec [Semiring α] (a b c d : α) (v : Fin 2 → α) :
    mat2 a b c d *ᵥ v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] :=
  vec2_ext (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

theorem unitary_conjTranspose_mul {K : Type*} [Ring K] [StarRing K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    Aᴴ * A = 1 := hA.1

theorem unitary_mul_conjTranspose {K : Type*} [Ring K] [StarRing K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    A * Aᴴ = 1 := hA.2

theorem unit_mul_inv {K : Type*} [Ring K] (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    g.1 * g⁻¹.1 = 1 := g.val_inv

theorem unit_inv_mul {K : Type*} [Ring K] (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    g⁻¹.1 * g.1 = 1 := g.inv_val

theorem unitary_inv_val {K : Type*} [Ring K] [StarRing K]
    {g : (Matrix (Fin 2) (Fin 2) K)ˣ} (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    g⁻¹.1 = g.1ᴴ := by
  calc g⁻¹.1 = g⁻¹.1 * (g.1 * g.1ᴴ) := by rw [unitary_mul_conjTranspose hg, Matrix.mul_one]
    _ = (g⁻¹.1 * g.1) * g.1ᴴ := by rw [Matrix.mul_assoc]
    _ = g.1ᴴ := by rw [unit_inv_mul, Matrix.one_mul]

/-- Construct a unit of `Matrix (Fin 2) (Fin 2) K` from a unitary matrix. -/
def unitOfUnitary {K : Type*} [Ring K] [StarRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := A
  inv := Aᴴ
  val_inv := hA.2
  inv_val := hA.1

@[simp] theorem val_unitOfUnitary {K : Type*} [Ring K] [StarRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    (unitOfUnitary A hA : Matrix (Fin 2) (Fin 2) K) = A := by rfl

@[simp] theorem val_inv_unitOfUnitary {K : Type*} [Ring K] [StarRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    ((unitOfUnitary A hA)⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ).1 = Aᴴ := by rfl

end Mat2

/-! ### 2. Right-$K$-Linear Action and Standard Inner Product -/

section RightLinear

variable (K : Type*) [DivisionRing K]

/-- Left multiplication by `A : Matrix (Fin 2) (Fin 2) K` as a right-$K$-linear map on `Fin 2 → K`
(modeled via `Module Kᵐᵒᵖ (Fin 2 → K)`). -/
def mulVecRightLinear (A : Matrix (Fin 2) (Fin 2) K) :
    (Fin 2 → K) →ₗ[Kᵐᵒᵖ] (Fin 2 → K) where
  toFun v := A *ᵥ v
  map_add' v w := Matrix.mulVec_add A v w
  map_smul' c v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, RingHom.id_apply]
    simp only [add_mul, mul_assoc]

@[simp] theorem mulVecRightLinear_apply (A : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    mulVecRightLinear K A v = A *ᵥ v := by rfl

@[simp] theorem mulVecRightLinear_one :
    mulVecRightLinear K (1 : Matrix (Fin 2) (Fin 2) K) = LinearMap.id :=
  LinearMap.ext fun v ↦ by simp

@[simp] theorem mulVecRightLinear_mul (A B : Matrix (Fin 2) (Fin 2) K) :
    mulVecRightLinear K (A * B) = (mulVecRightLinear K A).comp (mulVecRightLinear K B) :=
  LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec]

/-- Left multiplication by `g : (Matrix (Fin 2) (Fin 2) K)ˣ` as a right-$K$-linear equivalence
on `Fin 2 → K`. -/
def mulVecRightEquiv (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    (Fin 2 → K) ≃ₗ[Kᵐᵒᵖ] (Fin 2 → K) :=
  LinearEquiv.ofLinearMap (mulVecRightLinear K g.1) (mulVecRightLinear K g⁻¹.1)
    (by rw [← mulVecRightLinear_mul, unit_mul_inv, mulVecRightLinear_one])
    (by rw [← mulVecRightLinear_mul, unit_inv_mul, mulVecRightLinear_one])

@[simp] theorem mulVecRightEquiv_apply (g : (Matrix (Fin 2) (Fin 2) K)ˣ) (v : Fin 2 → K) :
    mulVecRightEquiv K g v = g.1 *ᵥ v := by rfl

@[simp] theorem mulVecRightEquiv_symm_apply (g : (Matrix (Fin 2) (Fin 2) K)ˣ) (v : Fin 2 → K) :
    (mulVecRightEquiv K g).symm v = g⁻¹.1 *ᵥ v := by rfl

@[simp] theorem mulVecRightEquiv_toLinearMap (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    (mulVecRightEquiv K g).toLinearMap = mulVecRightLinear K g.1 := by rfl

@[simp] theorem mulVecRightEquiv_symm_toLinearMap (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    (mulVecRightEquiv K g).symm.toLinearMap = mulVecRightLinear K g⁻¹.1 := by rfl

end RightLinear

section QuatInner

/-- Standard right-$K$-sesquilinear inner product $\langle v, w \rangle = \sum_j \overline{v_j} w_j$
on $K^2$. -/
def quatInner {K : Type*} [Ring K] [StarRing K] (v w : Fin 2 → K) : K :=
  star (v 0) * w 0 + star (v 1) * w 1

theorem quatInner_def {K : Type*} [Ring K] [StarRing K] (v w : Fin 2 → K) :
    quatInner v w = star (v 0) * w 0 + star (v 1) * w 1 := by rfl

@[simp] theorem quatInner_apply {K : Type*} [Ring K] [StarRing K] (v w : Fin 2 → K) :
    quatInner v w = star (v 0) * w 0 + star (v 1) * w 1 := by rfl

theorem quatInner_eq_sum {K : Type*} [Ring K] [StarRing K] (v w : Fin 2 → K) :
    quatInner v w = ∑ i : Fin 2, star (v i) * w i := by
  rw [Fin.sum_univ_two, quatInner_def]

theorem quatInner_smul_left {K : Type*} [Ring K] [StarRing K] (c : Kᵐᵒᵖ) (v w : Fin 2 → K) :
    quatInner (c • v) w = star (MulOpposite.unop c) * quatInner v w := by
  simp only [quatInner_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, star_mul, mul_add,
    mul_assoc]

theorem quatInner_smul_right {K : Type*} [Ring K] [StarRing K] (c : Kᵐᵒᵖ) (v w : Fin 2 → K) :
    quatInner v (c • w) = quatInner v w * MulOpposite.unop c := by
  simp only [quatInner_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, add_mul, mul_assoc]

theorem quatInner_add_left {K : Type*} [Ring K] [StarRing K] (u v w : Fin 2 → K) :
    quatInner (u + v) w = quatInner u w + quatInner v w := by
  simp only [quatInner_apply, Pi.add_apply, star_add, add_mul]; abel

theorem quatInner_add_right {K : Type*} [Ring K] [StarRing K] (u v w : Fin 2 → K) :
    quatInner u (v + w) = quatInner u v + quatInner u w := by
  simp only [quatInner_apply, Pi.add_apply, mul_add]; abel

theorem quatInner_zero_left {K : Type*} [Ring K] [StarRing K] (w : Fin 2 → K) :
    quatInner (0 : Fin 2 → K) w = 0 := by simp

theorem quatInner_zero_right {K : Type*} [Ring K] [StarRing K] (v : Fin 2 → K) :
    quatInner v (0 : Fin 2 → K) = 0 := by simp

/-- Adjoint identity $\langle A v, w \rangle = \langle v, A^* w \rangle$. -/
theorem quatInner_mulVec_left {K : Type*} [Ring K] [StarRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (v w : Fin 2 → K) :
    quatInner (A *ᵥ v) w = quatInner v (Aᴴ *ᵥ w) := by
  simp only [quatInner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, star_add, star_mul, mul_add, add_mul, mul_assoc]
  abel

/-- Unitary matrices preserve the standard inner product `quatInner`. -/
theorem quatInner_mulVec_unitary {K : Type*} [Ring K] [StarRing K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A ∈ unitary (Matrix (Fin 2) (Fin 2) K))
    (v w : Fin 2 → K) :
    quatInner (A *ᵥ v) (A *ᵥ w) = quatInner v w := by
  rw [quatInner_mulVec_left, Matrix.mulVec_mulVec, unitary_conjTranspose_mul hA, Matrix.one_mulVec]

end QuatInner

/-! ### 3. Systems of Imprimitivity, Orthogonality, Irreducibility, and Conjugacy -/

section Systems

variable (K : Type*) [DivisionRing K]

/-- A rank-$2$ direct-sum decomposition of $K^2$ is an unordered pair $\{V_1, V_2\}$ of nonzero
complementary right $K$-subspaces. -/
def IsDecomposition (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) : Prop :=
  ∃ V₁ V₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
    V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧ S = {V₁, V₂}

theorem isDecomposition_iff (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsDecomposition K S ↔
      ∃ V₁ V₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
        V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧ S = {V₁, V₂} := by exact Iff.rfl

/-- Equivalence of `IsDecomposition` with the general internal direct sum definition
$\mathbb{F}^2 = V_1 \oplus \cdots \oplus V_m$ ($m \ge 2$, $V_j \neq 0$). -/
theorem isDecomposition_iff_exists_internal (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsDecomposition K S ↔
      ∃ (m : ℕ) (W : Fin m → Submodule Kᵐᵒᵖ (Fin 2 → K)),
        2 ≤ m ∧ DirectSum.IsInternal W ∧ (∀ j, W j ≠ ⊥) ∧ S = Set.range W := by
  constructor
  · rintro ⟨V₁, V₂, h1, h2, hcompl, rfl⟩
    refine ⟨2, ![V₁, V₂], le_rfl, ?_, fun j ↦ by fin_cases j <;> assumption, ?_⟩
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro j; fin_cases j
        · have hsup : (⨆ (i : Fin 2) (_ : i ≠ 0), (![V₁, V₂] : Fin 2 → _) i) = V₂ :=
            le_antisymm
              (iSup₂_le fun | 0, hi => absurd rfl hi | 1, _ => le_rfl)
              (le_iSup₂_of_le (1 : Fin 2) (by decide) le_rfl)
          simpa [hsup] using hcompl.disjoint
        · have hsup : (⨆ (i : Fin 2) (_ : i ≠ 1), (![V₁, V₂] : Fin 2 → _) i) = V₁ :=
            le_antisymm
              (iSup₂_le fun | 0, _ => le_rfl | 1, hi => absurd rfl hi)
              (le_iSup₂_of_le (0 : Fin 2) (by decide) le_rfl)
          simpa [hsup] using hcompl.disjoint.symm
      · rw [eq_top_iff, ← hcompl.codisjoint.eq_top]
        exact sup_le (le_iSup (![V₁, V₂] : Fin 2 → _) 0) (le_iSup (![V₁, V₂] : Fin 2 → _) 1)
    · ext U; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      exact ⟨fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩),
        fun | ⟨0, hj⟩ => Or.inl hj.symm | ⟨1, hj⟩ => Or.inr hj.symm⟩
  · rintro ⟨m, W, hm, hint, hne, rfl⟩
    let eOpp : (Fin 2 → Kᵐᵒᵖ) ≃ₗ[Kᵐᵒᵖ] (Fin 2 → K) :=
      { toFun := fun v i ↦ MulOpposite.unop (v i)
        invFun := fun v i ↦ MulOpposite.op (v i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite Kᵐᵒᵖ (Fin 2 → K) := Module.Finite.equiv eOpp
    have hdim2 : Module.finrank Kᵐᵒᵖ (Fin 2 → K) = 2 := by
      rw [← eOpp.finrank_eq, Module.finrank_fin_fun]
    have hfin : ∑ j : Fin m, Module.finrank Kᵐᵒᵖ (W j) = Module.finrank Kᵐᵒᵖ (Fin 2 → K) := by
      have e1 : (⨁ j : Fin m, W j) ≃ₗ[Kᵐᵒᵖ] (Fin 2 → K) :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
      have e2 : (⨁ j : Fin m, W j) ≃ₗ[Kᵐᵒᵖ] (∀ j : Fin m, W j) :=
        DirectSum.linearEquivFunOnFintype Kᵐᵒᵖ (Fin m) (fun j ↦ W j)
      rw [← e1.finrank_eq, e2.finrank_eq, Module.finrank_pi_fintype]
    have hpos : ∀ j : Fin m, 1 ≤ Module.finrank Kᵐᵒᵖ (W j) := fun j ↦
      Nat.one_le_iff_ne_zero.mpr (mt (Submodule.finrank_eq_zero.mp) (hne j))
    have hsum_ge : m ≤ ∑ j : Fin m, Module.finrank Kᵐᵒᵖ (W j) := by
      calc m = ∑ _j : Fin m, 1 := by simp
        _ ≤ ∑ j : Fin m, Module.finrank Kᵐᵒᵖ (W j) := Finset.sum_le_sum fun j _ ↦ hpos j
    have hm2 : m = 2 := by omega
    subst hm2
    refine ⟨W 0, W 1, hne 0, hne 1, ?_, ?_⟩
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
      refine ⟨?_, ?_⟩
      · exact hint.1.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)
      · rw [codisjoint_iff, ← hint.2]
        exact le_antisymm (sup_le (le_iSup W 0) (le_iSup W 1))
          (iSup_le fun | 0 => le_sup_left | 1 => le_sup_right)
    · ext U; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun | ⟨0, hj⟩ => Or.inl hj.symm | ⟨1, hj⟩ => Or.inr hj.symm,
        fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

/-- An **orthogonal system** in $K^2$ is a rank-$2$ decomposition $\{V_1, V_2\}$ whose summands
are mutually orthogonal with respect to `quatInner`. -/
def IsOrthogonalSystem [StarRing K]
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) : Prop :=
  ∃ V₁ V₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
    V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
      (∀ v ∈ V₁, ∀ w ∈ V₂, quatInner v w = 0) ∧ S = {V₁, V₂}

theorem isOrthogonalSystem_iff [StarRing K]
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsOrthogonalSystem K S ↔
      ∃ V₁ V₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
        V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ IsCompl V₁ V₂ ∧
          (∀ v ∈ V₁, ∀ w ∈ V₂, quatInner v w = 0) ∧ S = {V₁, V₂} := by exact Iff.rfl

theorem IsOrthogonalSystem.isDecomposition [StarRing K]
    {S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))} (h : IsOrthogonalSystem K S) :
    IsDecomposition K S :=
  let ⟨V₁, V₂, h1, h2, hc, _, hS⟩ := h; ⟨V₁, V₂, h1, h2, hc, hS⟩

end Systems

section SystemsImplicit

variable {K : Type*} [DivisionRing K]

/-- `S` is a **system of imprimitivity** for a subgroup `G ≤ GL₂(K)` if `S` is a rank-$2$
decomposition of $K^2$ whose two summands are permuted by every element of `G`. -/
def IsImprimitivitySystem (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) : Prop :=
  IsDecomposition K S ∧ ∀ g ∈ G, ∀ V ∈ S, V.map (mulVecRightLinear K g.1) ∈ S

theorem isImprimitivitySystem_iff (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem G S ↔
      IsDecomposition K S ∧ ∀ g ∈ G, ∀ V ∈ S, V.map (mulVecRightLinear K g.1) ∈ S := by
  exact Iff.rfl

/-- **Observation 1**: Enlarging a group decreases its systems of imprimitivity. -/
theorem IsImprimitivitySystem.anti {H G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    {S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))} (hHG : H ≤ G)
    (hS : IsImprimitivitySystem G S) : IsImprimitivitySystem H S :=
  ⟨hS.1, fun g hg ↦ hS.2 g (hHG hg)⟩

/-- Helper: mapping both summands of a decomposition into `S` by an invertible linear map is
invertible on `S`. -/
private lemma map_inv_mem_of_map_mem {S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))}
    (hdec : IsDecomposition K S) (g : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (hg : ∀ V ∈ S, V.map (mulVecRightLinear K g.1) ∈ S) :
    ∀ V ∈ S, V.map (mulVecRightLinear K g⁻¹.1) ∈ S := by
  rcases hdec with ⟨V₁, V₂, h1, h2, hcompl, rfl⟩
  have hne : V₁ ≠ V₂ := fun heq ↦ by
    subst heq; exact h1 (disjoint_self.mp hcompl.disjoint)
  have hfold (A B : Matrix (Fin 2) (Fin 2) K) (U : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
      (U.map (mulVecRightLinear K B)).map (mulVecRightLinear K A) =
        U.map (mulVecRightLinear K (A * B)) := by
    rw [← Submodule.map_comp, mulVecRightLinear_mul]
  have hinj : ∀ U₁ U₂ : Submodule Kᵐᵒᵖ (Fin 2 → K),
      U₁.map (mulVecRightLinear K g.1) = U₂.map (mulVecRightLinear K g.1) → U₁ = U₂ := by
    intro U₁ U₂ h
    have h' := congrArg (Submodule.map (mulVecRightLinear K g⁻¹.1)) h
    simpa only [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using h'
  have hm1 := hg V₁ (Set.mem_insert _ _)
  have hm2 := hg V₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 ⊢
  rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
  · exact absurd (hinj V₁ V₂ (h11.trans h21.symm)) hne
  · intro V hV; rcases hV with rfl | rfl
    · left; conv_lhs => rw [← h11]
      rw [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id]
    · right; conv_lhs => rw [← h22]
      rw [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id]
  · intro V hV; rcases hV with rfl | rfl
    · right; conv_lhs => rw [← h21]
      rw [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id]
    · left; conv_lhs => rw [← h12]
      rw [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id]
  · exact absurd (hinj V₁ V₂ (h12.trans h22.symm)) hne

/-- **Observation 2**: A decomposition `S` is a system of imprimitivity for `Subgroup.closure T`
if and only if every generator in `T` preserves `S`. -/
theorem isImprimitivitySystem_closure_iff (T : Set (Matrix (Fin 2) (Fin 2) K)ˣ)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem (Subgroup.closure T) S ↔
      IsDecomposition K S ∧ ∀ g ∈ T, ∀ V ∈ S, V.map (mulVecRightLinear K g.1) ∈ S := by
  refine ⟨fun h ↦ ⟨h.1, fun g hg ↦ h.2 g (Subgroup.subset_closure hg)⟩, fun ⟨hdec, hT⟩ ↦ ⟨hdec, ?_⟩⟩
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hT x hx
  | one =>
    intro V hV
    simpa [Units.val_one, mulVecRightLinear_one, Submodule.map_id] using hV
  | mul x y _ _ ihx ihy =>
    intro V hV
    rw [Units.val_mul, mulVecRightLinear_mul, Submodule.map_comp]
    exact ihx _ (ihy V hV)
  | inv x _ ihx => exact map_inv_mem_of_map_mem hdec x ihx

/-- The invertible $2 \times 2$ scalar matrix $c I_2 = \mathrm{diag}(c, c) \in \mathrm{GL}_2(K)$
for a unit scalar `c : Kˣ`. -/
def scalarMatUnit (c : Kˣ) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := mat2 (c : K) 0 0 (c : K)
  inv := mat2 (c⁻¹ : K) 0 0 (c⁻¹ : K)
  val_inv := by rw [mat2_mul, mat2_one]; simp
  inv_val := by rw [mat2_mul, mat2_one]; simp

@[simp] theorem val_scalarMatUnit (c : Kˣ) :
    (scalarMatUnit c : Matrix (Fin 2) (Fin 2) K) = mat2 (c : K) 0 0 (c : K) := by rfl

theorem scalarMatUnit_one : scalarMatUnit (1 : Kˣ) = 1 := by
  apply Units.ext; simp [mat2_one]

theorem scalarMatUnit_mul (c₁ c₂ : Kˣ) :
    scalarMatUnit (c₁ * c₂) = scalarMatUnit c₁ * scalarMatUnit c₂ := by
  apply Units.ext; simp

theorem scalarMatUnit_inv (c : Kˣ) : scalarMatUnit c⁻¹ = (scalarMatUnit c)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← scalarMatUnit_mul, inv_mul_cancel, scalarMatUnit_one])

variable (K) in
/-- The subgroup of nonzero central scalar matrices
$\{c I_2 \mid c \in Z(K)^{\times}\} \le \mathrm{GL}_2(K)$. Over a field ($\mathbb{R}$ or
$\mathbb{C}$), this consists of all nonzero scalar matrices; over $\mathbb{H}$, it consists
of all nonzero real scalar matrices. -/
def centralScalarSubgroup :
    Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ where
  carrier := {g | ∃ c : Kˣ, (c : K) ∈ Subring.center K ∧ g = scalarMatUnit c}
  mul_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    exact ⟨c₁ * c₂, by simpa using mul_mem hc₁ hc₂, (scalarMatUnit_mul c₁ c₂).symm⟩
  one_mem' := ⟨1, one_mem _, scalarMatUnit_one.symm⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, ?_, (scalarMatUnit_inv c).symm⟩
    rw [Subring.mem_center_iff] at hc ⊢
    intro x
    have hmul : (c : K) * (x * ((c⁻¹ : Kˣ) : K)) = (c : K) * (((c⁻¹ : Kˣ) : K) * x) := by
      calc (c : K) * (x * ((c⁻¹ : Kˣ) : K))
          = ((c : K) * x) * ((c⁻¹ : Kˣ) : K) := (mul_assoc _ _ _).symm
        _ = (x * (c : K)) * ((c⁻¹ : Kˣ) : K) := by rw [← hc x]
        _ = x * ((c : K) * ((c⁻¹ : Kˣ) : K)) := mul_assoc _ _ _
        _ = x := by simp
        _ = ((c : K) * ((c⁻¹ : Kˣ) : K)) * x := by simp
        _ = (c : K) * (((c⁻¹ : Kˣ) : K) * x) := mul_assoc _ _ _
    exact mul_left_cancel₀ c.ne_zero hmul

theorem mem_centralScalarSubgroup_iff {g : (Matrix (Fin 2) (Fin 2) K)ˣ} :
    g ∈ centralScalarSubgroup K ↔
      ∃ c : Kˣ, (c : K) ∈ Subring.center K ∧ g = scalarMatUnit c := by exact Iff.rfl

/-- Left multiplication by a nonzero central scalar matrix fixes every right $K$-submodule of
$K^2$. -/
theorem map_mulVecRightLinear_scalarMatUnit_eq_self {c : Kˣ}
    (hc : (c : K) ∈ Subring.center K) (V : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
    V.map (mulVecRightLinear K (scalarMatUnit c).1) = V := by
  rw [Subring.mem_center_iff] at hc
  have hact (v : Fin 2 → K) :
      mulVecRightLinear K (scalarMatUnit c).1 v = MulOpposite.op (c : K) • v := by
    ext i
    simp only [mulVecRightLinear_apply, val_scalarMatUnit, mat2_mulVec, Pi.smul_apply,
      op_smul_eq_mul]
    fin_cases i <;> simp [hc]
  ext w
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hact]
    exact V.smul_mem (MulOpposite.op (c : K)) hv
  · intro hw
    refine ⟨MulOpposite.op (c⁻¹ : K) • w, V.smul_mem (MulOpposite.op (c⁻¹ : K)) hw, ?_⟩
    rw [hact, smul_smul, ← MulOpposite.op_mul]
    simp

/-- **Observation 1 (central scalar invariance)**: Adjoining all nonzero central scalar matrices
to a subgroup `G ≤ GL₂(K)` leaves its systems of imprimitivity unchanged. -/
theorem isImprimitivitySystem_sup_centralScalarSubgroup_iff
    (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem (G ⊔ centralScalarSubgroup K) S ↔ IsImprimitivitySystem G S := by
  refine ⟨IsImprimitivitySystem.anti le_sup_left, fun hS ↦ ?_⟩
  rw [Subgroup.sup_eq_closure, isImprimitivitySystem_closure_iff]
  refine ⟨hS.1, fun g hg V hV ↦ ?_⟩
  rcases hg with hgG | hgZ
  · exact hS.2 g hgG V hV
  · rcases hgZ with ⟨c, hc, rfl⟩
    rwa [map_mulVecRightLinear_scalarMatUnit_eq_self hc V]

/-- Adjoining any subgroup `Z` of central scalar matrices leaves the systems of imprimitivity
of `G` unchanged. -/
theorem isImprimitivitySystem_sup_le_centralScalarSubgroup_iff
    {G Z : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ} (hZ : Z ≤ centralScalarSubgroup K)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem (G ⊔ Z) S ↔ IsImprimitivitySystem G S := by
  refine ⟨IsImprimitivitySystem.anti le_sup_left, fun hS ↦ ?_⟩
  have hsup : G ⊔ Z ≤ G ⊔ centralScalarSubgroup K := sup_le le_sup_left (hZ.trans le_sup_right)
  exact ((isImprimitivitySystem_sup_centralScalarSubgroup_iff G S).mpr hS).anti hsup

/-- **Observation 1 (collineation-group invariance)**: Two subgroups of $\mathrm{GL}_2(K)$
defining the same subgroup modulo central scalar matrices (in particular, over $\mathbb{R}$ or
$\mathbb{C}$, defining the same collineation group) have identical systems of imprimitivity. -/
theorem isImprimitivitySystem_eq_of_sup_centralScalarSubgroup_eq
    {G₁ G₂ : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    (hcol : G₁ ⊔ centralScalarSubgroup K = G₂ ⊔ centralScalarSubgroup K)
    (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem G₁ S ↔ IsImprimitivitySystem G₂ S := by
  rw [← isImprimitivitySystem_sup_centralScalarSubgroup_iff G₁ S, hcol,
    isImprimitivitySystem_sup_centralScalarSubgroup_iff G₂ S]

/-- **Observation 1 (field scalar multiplication)**: Over a field $F$ (such as $\mathbb{R}$ or
$\mathbb{C}$), multiplying every generator in $T \subseteq \mathrm{GL}_2(F)$ by an arbitrary
nonzero scalar does not change the systems of imprimitivity of $\langle T \rangle$. -/
theorem isImprimitivitySystem_smul_generators_iff {F : Type*} [Field F]
    (T : Set (Matrix (Fin 2) (Fin 2) F)ˣ) (c : (Matrix (Fin 2) (Fin 2) F)ˣ → Fˣ)
    (S : Set (Submodule Fᵐᵒᵖ (Fin 2 → F))) :
    IsImprimitivitySystem (Subgroup.closure ((fun g ↦ scalarMatUnit (c g) * g) '' T)) S ↔
      IsImprimitivitySystem (Subgroup.closure T) S := by
  rw [isImprimitivitySystem_closure_iff, isImprimitivitySystem_closure_iff]
  have hmap (g : (Matrix (Fin 2) (Fin 2) F)ˣ) (V : Submodule Fᵐᵒᵖ (Fin 2 → F)) :
      V.map (mulVecRightLinear F (scalarMatUnit (c g) * g).1) =
        V.map (mulVecRightLinear F g.1) := by
    rw [Units.val_mul, mulVecRightLinear_mul, Submodule.map_comp]
    exact map_mulVecRightLinear_scalarMatUnit_eq_self
      (Subring.mem_center_iff.mpr fun x ↦ mul_comm x (c g : F)) _
  constructor
  · rintro ⟨hdec, hT⟩
    refine ⟨hdec, fun g hg V hV ↦ ?_⟩
    have := hT _ ⟨g, hg, rfl⟩ V hV
    rwa [hmap] at this
  · rintro ⟨hdec, hT⟩
    refine ⟨hdec, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ V hV
    rw [hmap]
    exact hT g hg V hV

/-- Over $\mathbb{H}$, every nonzero real scalar matrix `(r : Quaternion ℝ) • I₂` lies in
`centralScalarSubgroup (Quaternion ℝ)`, so adjoining real scalar matrices preserves quaternionic
systems of imprimitivity. -/
theorem scalarMatUnit_real_mem_centralScalarSubgroup (r : ℝˣ) :
    scalarMatUnit (Units.map (algebraMap ℝ (Quaternion ℝ)).toMonoidHom r) ∈
      centralScalarSubgroup (Quaternion ℝ) :=
  ⟨Units.map (algebraMap ℝ (Quaternion ℝ)).toMonoidHom r,
    Subring.mem_center_iff.mpr fun x ↦ (Algebra.commutes (r : ℝ) x).symm, rfl⟩

/-- A subgroup `G ≤ GL₂(K)` is **irreducible** if it leaves no proper nonzero right $K$-subspace
of $K^2$ invariant. -/
def IsIrreducible (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) : Prop :=
  ∀ V : Submodule Kᵐᵒᵖ (Fin 2 → K),
    (∀ g ∈ G, V.map (mulVecRightLinear K g.1) ≤ V) → V = ⊥ ∨ V = ⊤

theorem isIrreducible_iff (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsIrreducible G ↔
      ∀ V : Submodule Kᵐᵒᵖ (Fin 2 → K),
        (∀ g ∈ G, V.map (mulVecRightLinear K g.1) ≤ V) → V = ⊥ ∨ V = ⊤ := by exact Iff.rfl

theorem IsIrreducible.mono {H G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    (hHG : H ≤ G) (hH : IsIrreducible H) : IsIrreducible G :=
  fun V hV ↦ hH V fun g hg ↦ hV g (hHG hg)

/-- A subgroup `G ≤ GL₂(K)` is **unitary** if every element lies in
`unitary (Matrix (Fin 2) (Fin 2) K)`. -/
def IsUnitarySubgroup [StarRing K]
    (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) : Prop :=
  ∀ g ∈ G, g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) K)

theorem isUnitarySubgroup_iff [StarRing K]
    (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsUnitarySubgroup G ↔ ∀ g ∈ G, g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) K) := by exact Iff.rfl

theorem isUnitarySubgroup_closure_iff [StarRing K]
    (T : Set (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsUnitarySubgroup (Subgroup.closure T) ↔
      ∀ g ∈ T, g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨fun h g hg ↦ h g (Subgroup.subset_closure hg), fun hT g hg ↦ ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact Submonoid.one_mem _
  | mul x y _ _ ihx ihy => exact Submonoid.mul_mem _ ihx ihy
  | inv x _ ihx =>
    rw [unitary_inv_val ihx]
    exact Unitary.star_mem ihx

end SystemsImplicit

section Conjugacy

variable (K : Type*) [DivisionRing K]

/-- Two subgroups `G₁, G₂ ≤ GL₂(K)` are **conjugate** ($G_1 \cong_K G_2$) if there exists
$U \in \mathrm{GL}_2(K)$ such that $U G_1 U^{-1} = G_2$. -/
def AreConjugate (G₁ G₂ : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) : Prop :=
  ∃ U : (Matrix (Fin 2) (Fin 2) K)ˣ, G₁.map (MulAut.conj U).toMonoidHom = G₂

variable {K}

theorem areConjugate_refl (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) :
    AreConjugate K G G :=
  ⟨1, by ext x; simp⟩

theorem areConjugate_symm {G₁ G₂ : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    (h : AreConjugate K G₁ G₂) : AreConjugate K G₂ G₁ := by
  rcases h with ⟨U, rfl⟩
  refine ⟨U⁻¹, ?_⟩
  rw [Subgroup.map_map]
  ext x; simp [Subgroup.mem_map, MulAut.conj_apply, mul_assoc]

theorem areConjugate_trans {G₁ G₂ G₃ : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    (h₁₂ : AreConjugate K G₁ G₂) (h₂₃ : AreConjugate K G₂ G₃) :
    AreConjugate K G₁ G₃ := by
  rcases h₁₂ with ⟨U₁, rfl⟩; rcases h₂₃ with ⟨U₂, rfl⟩
  refine ⟨U₂ * U₁, ?_⟩
  rw [Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]

/-- Conjugation by `U` transports systems of imprimitivity bijectively. -/
theorem isImprimitivitySystem_conj_iff (U : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) (S : Set (Submodule Kᵐᵒᵖ (Fin 2 → K))) :
    IsImprimitivitySystem (G.map (MulAut.conj U).toMonoidHom)
        ((fun V : Submodule Kᵐᵒᵖ (Fin 2 → K) ↦ V.map (mulVecRightLinear K U.1)) '' S) ↔
      IsImprimitivitySystem G S := by
  have hmap_comp (A B : Matrix (Fin 2) (Fin 2) K) (V : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
      (V.map (mulVecRightLinear K B)).map (mulVecRightLinear K A) =
        V.map (mulVecRightLinear K (A * B)) := by
    rw [← Submodule.map_comp, mulVecRightLinear_mul]
  have hdec_iff :
      IsDecomposition K ((fun V ↦ V.map (mulVecRightLinear K U.1)) '' S) ↔
        IsDecomposition K S := by
    let e := mulVecRightEquiv K U
    constructor
    · rintro ⟨W₁, W₂, h1, h2, hcompl, hS⟩
      refine ⟨W₁.map e.symm.toLinearMap, W₂.map e.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
      · intro hbot; apply h1
        have := congrArg (Submodule.map e.toLinearMap) hbot
        simpa [e, hmap_comp, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id] using this
      · intro hbot; apply h2
        have := congrArg (Submodule.map e.toLinearMap) hbot
        simpa [e, hmap_comp, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id] using this
      · exact (Submodule.orderIsoMapComap e.symm).isCompl_iff.mp hcompl
      · ext V
        have hmem : V ∈ S ↔ V.map e.toLinearMap ∈
            (fun W ↦ W.map (mulVecRightLinear K U.1)) '' S := by
          constructor
          · exact fun h ↦ ⟨V, h, rfl⟩
          · rintro ⟨V', hV', heq⟩
            have := congrArg (Submodule.map e.symm.toLinearMap) heq
            have hEq : V' = V := by
              simpa [e, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
            exact hEq ▸ hV'
        rw [hmem, hS]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | h)
          · left
            have := congrArg (Submodule.map e.symm.toLinearMap) h
            simpa [e, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
          · right
            have := congrArg (Submodule.map e.symm.toLinearMap) h
            simpa [e, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
        · rintro (rfl | rfl)
          · left
            simp [e, hmap_comp, mulVecRightLinear_one, Submodule.map_id]
          · right
            simp [e, hmap_comp, mulVecRightLinear_one, Submodule.map_id]
    · rintro ⟨V₁, V₂, h1, h2, hcompl, rfl⟩
      refine ⟨V₁.map e.toLinearMap, V₂.map e.toLinearMap, ?_, ?_,
        (Submodule.orderIsoMapComap e).isCompl_iff.mp hcompl, ?_⟩
      · intro hbot; apply h1
        have := congrArg (Submodule.map e.symm.toLinearMap) hbot
        simpa [e, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
      · intro hbot; apply h2
        have := congrArg (Submodule.map e.symm.toLinearMap) hbot
        simpa [e, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
      · ext W; simp [e]
  constructor
  · intro ⟨hdec, hact⟩
    refine ⟨hdec_iff.mp hdec, fun g hg V hV ↦ ?_⟩
    have hmem := hact (U * g * U⁻¹) ⟨g, hg, rfl⟩ (V.map (mulVecRightLinear K U.1)) ⟨V, hV, rfl⟩
    rcases hmem with ⟨W, hW, hEq⟩
    have h1 : (V.map (mulVecRightLinear K U.1)).map (mulVecRightLinear K (U * g * U⁻¹).1) =
        (V.map (mulVecRightLinear K g.1)).map (mulVecRightLinear K U.1) := by
      rw [hmap_comp, hmap_comp, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        unit_inv_mul, Matrix.mul_one]
    rw [h1] at hEq
    have hVW : W = V.map (mulVecRightLinear K g.1) := by
      have h' := congrArg (Submodule.map (mulVecRightLinear K U⁻¹.1)) hEq
      dsimp only at h'
      rw [hmap_comp, hmap_comp, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id,
        Submodule.map_id] at h'
      exact h'
    exact hVW ▸ hW
  · intro ⟨hdec, hact⟩
    refine ⟨hdec_iff.mpr hdec, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ _ ⟨V, hV, rfl⟩
    refine ⟨V.map (mulVecRightLinear K g.1), hact g hg V hV, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hmap_comp, hmap_comp, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, unit_inv_mul, Matrix.mul_one]

/-- Conjugate subgroups have equinumerous sets of systems of imprimitivity. -/
noncomputable def imprimitivitySystemsEquivOfAreConjugate
    {G₁ G₂ : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ} (h : AreConjugate K G₁ G₂) :
    {S | IsImprimitivitySystem G₁ S} ≃ {S | IsImprimitivitySystem G₂ S} := by
  let U := h.choose
  have hU : G₁.map (MulAut.conj U).toMonoidHom = G₂ := h.choose_spec
  let f : Set (Submodule Kᵐᵒᵖ (Fin 2 → K)) → Set (Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
    fun S ↦ (fun V ↦ V.map (mulVecRightLinear K U.1)) '' S
  let g : Set (Submodule Kᵐᵒᵖ (Fin 2 → K)) → Set (Submodule Kᵐᵒᵖ (Fin 2 → K)) :=
    fun S ↦ (fun V ↦ V.map (mulVecRightLinear K U⁻¹.1)) '' S
  have hfold (A B : Matrix (Fin 2) (Fin 2) K) (V : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
      (V.map (mulVecRightLinear K B)).map (mulVecRightLinear K A) =
        V.map (mulVecRightLinear K (A * B)) := by
    rw [← Submodule.map_comp, mulVecRightLinear_mul]
  refine
    { toFun := fun S ↦ ⟨f S.1, hU ▸ (isImprimitivitySystem_conj_iff U G₁ S.1).mpr S.2⟩
      invFun := fun S ↦ ⟨g S.1, by
        have hS : IsImprimitivitySystem (G₁.map (MulAut.conj U).toMonoidHom) S.1 := hU.symm ▸ S.2
        have hfg : f (g S.1) = S.1 := by
          ext W; simp only [f, g, Set.mem_image]
          constructor
          · rintro ⟨_, ⟨W', hW', rfl⟩, rfl⟩
            rwa [hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id]
          · intro hW
            refine ⟨W.map (mulVecRightLinear K U⁻¹.1), ⟨W, hW, rfl⟩, ?_⟩
            rw [hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id]
        apply (isImprimitivitySystem_conj_iff U G₁ (g S.1)).mp
        change IsImprimitivitySystem (G₁.map (MulAut.conj U).toMonoidHom) (f (g S.1))
        rwa [hfg]⟩
      left_inv := fun S ↦ Subtype.ext (by
        ext W; simp only [f, g, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨W', hW', rfl⟩, rfl⟩
          rwa [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id]
        · intro hW
          refine ⟨W.map (mulVecRightLinear K U.1), ⟨W, hW, rfl⟩, ?_⟩
          rw [hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id])
      right_inv := fun S ↦ Subtype.ext (by
        ext W; simp only [f, g, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨W', hW', rfl⟩, rfl⟩
          rwa [hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id]
        · intro hW
          refine ⟨W.map (mulVecRightLinear K U⁻¹.1), ⟨W, hW, rfl⟩, ?_⟩
          rw [hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id]) }

/-- Conjugation preserves irreducibility. -/
theorem isIrreducible_conj_iff (U : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsIrreducible (G.map (MulAut.conj U).toMonoidHom) ↔ IsIrreducible G := by
  have hfold (A B : Matrix (Fin 2) (Fin 2) K) (V : Submodule Kᵐᵒᵖ (Fin 2 → K)) :
      (V.map (mulVecRightLinear K B)).map (mulVecRightLinear K A) =
        V.map (mulVecRightLinear K (A * B)) := by
    rw [← Submodule.map_comp, mulVecRightLinear_mul]
  let e := mulVecRightEquiv K U
  constructor
  · intro hirr V hV
    have hV' : ∀ g ∈ G.map (MulAut.conj U).toMonoidHom,
        (V.map e.toLinearMap).map (mulVecRightLinear K g.1) ≤ V.map e.toLinearMap := by
      rintro _ ⟨g, hg, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have heq : (V.map e.toLinearMap).map (mulVecRightLinear K (U * g * U⁻¹).1) =
          (V.map (mulVecRightLinear K g.1)).map e.toLinearMap := by
        simp only [e, mulVecRightEquiv_toLinearMap, hfold, Units.val_mul, Matrix.mul_assoc,
          unit_inv_mul, Matrix.mul_one]
      rw [heq]
      exact Submodule.map_mono (hV g hg)
    rcases hirr (V.map e.toLinearMap) hV' with hbot | htop
    · left
      have := congrArg (Submodule.map e.symm.toLinearMap) hbot
      simpa [e, hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
    · right
      have := congrArg (Submodule.map e.symm.toLinearMap) htop
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] at this
      simpa [e, hfold, unit_inv_mul, mulVecRightLinear_one, Submodule.map_id] using this
  · intro hirr W hW
    have hW' : ∀ g ∈ G,
        (W.map e.symm.toLinearMap).map (mulVecRightLinear K g.1) ≤ W.map e.symm.toLinearMap := by
      intro g hg
      have heq : (W.map e.symm.toLinearMap).map (mulVecRightLinear K g.1) =
          (W.map (mulVecRightLinear K (U * g * U⁻¹).1)).map e.symm.toLinearMap := by
        simp only [e, mulVecRightEquiv_symm_toLinearMap, hfold, Units.val_mul]
        congr 2
        calc g.1 * U⁻¹.1 = (U⁻¹.1 * U.1) * (g.1 * U⁻¹.1) := by rw [unit_inv_mul, Matrix.one_mul]
          _ = U⁻¹.1 * (U.1 * g.1 * U⁻¹.1) := by simp [Matrix.mul_assoc]
      rw [heq]
      exact Submodule.map_mono (hW (U * g * U⁻¹) ⟨g, hg, rfl⟩)
    rcases hirr (W.map e.symm.toLinearMap) hW' with hbot | htop
    · left
      have := congrArg (Submodule.map e.toLinearMap) hbot
      simpa [e, hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id] using this
    · right
      have := congrArg (Submodule.map e.toLinearMap) htop
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] at this
      simpa [e, hfold, unit_mul_inv, mulVecRightLinear_one, Submodule.map_id] using this

/-- A **finite-order reflection** on $K^2$ is an element $g \in \mathrm{GL}_2(K)$ of finite order
fixing a $1$-dimensional right $K$-subspace pointwise. -/
def IsFiniteOrderReflection (g : (Matrix (Fin 2) (Fin 2) K)ˣ) : Prop :=
  Module.finrank Kᵐᵒᵖ (LinearMap.ker (LinearMap.id - mulVecRightLinear K g.1)) = 1 ∧
    IsOfFinOrder g

theorem isFiniteOrderReflection_iff (g : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    IsFiniteOrderReflection g ↔
      Module.finrank Kᵐᵒᵖ (LinearMap.ker (LinearMap.id - mulVecRightLinear K g.1)) = 1 ∧
        IsOfFinOrder g := by exact Iff.rfl

end Conjugacy

end Papers.arxiv_2601_17075
end
