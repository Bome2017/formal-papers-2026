module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919,
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Block Linear Operators, Generalized Schur Complements, and Arrow Splitting

This module formalizes the algebraic and categorical Schur complement of a $2 \times 2$ block
linear operator in Lean with standard Lean axioms, including unitriangular block
diagonalization, the biproduct decomposition in `Arrow (ModuleCat ℝ)`, generalized-inverse
well-definedness, and the Moore–Penrose specialization.

## Main declarations

* `Papers.arxiv_2604_04919.blockLin`, `Papers.arxiv_2604_04919.diagBlockLin`,
  `Papers.arxiv_2604_04919.block₁₁`, `Papers.arxiv_2604_04919.block₁₂`,
  `Papers.arxiv_2604_04919.block₂₁`, `Papers.arxiv_2604_04919.block₂₂`,
  `Papers.arxiv_2604_04919.inl_comp_fst_add_inr_comp_snd`: $2 \times 2$ block
  linear operators, block extraction, and product identity resolution.
* `Papers.arxiv_2604_04919.arrowOfLin`, `Papers.arxiv_2604_04919.arrowDirectSum`: objects and
  direct sums of linear maps in `Arrow (ModuleCat ℝ)`.
* `Papers.arxiv_2604_04919.schurComplementEquiv`,
  `Papers.arxiv_2604_04919.schurLeftEquiv`, `Papers.arxiv_2604_04919.schurRightEquiv`,
  `Papers.arxiv_2604_04919.arrowSchurIsoOfEquiv`: classical Schur complement
  $\sigma = a_{22} - a_{21} a_{11}^{-1} a_{12}$, unitriangular block diagonalization
  $R \circ S \circ L = a_{11} \oplus \sigma$, arrow isomorphism $S \cong a_{11} \oplus \sigma$,
  and biproduct splitting $p_1 \gg v_1 + p_2 \gg v_2 = \mathbb{1}_S$.
* `Papers.arxiv_2604_04919.relationalSchurComplement`,
  `Papers.arxiv_2604_04919.genSchurComplement`,
  `Papers.arxiv_2604_04919.comp_genInverse_comp_eq_of_ker_le`,
  `Papers.arxiv_2604_04919.arrowGenSchurIso`,
  `Papers.arxiv_2604_04919.arrowRelationalSchurIso`: lift-defined and generalized-inverse Schur
  complements for singular $a_{11}$ under $\ker(a_{11}) \le \ker(a_{21})$ and
  $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, proof of independence of generalized
  inverse, and unconditional arrow-category isomorphism over $\mathbb{R}$.
* `Papers.arxiv_2604_04919.moorePenroseSchurComplement`,
  `Papers.arxiv_2604_04919.arrowMoorePenroseSchurIso`: specialization to the Moore–Penrose
  pseudoinverse $\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$.

## Source correspondence

* Section 4.1 (`prop:Schur`, Eq. `maps`, and proof lines 528–642 of `arXiv:2604.04919`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

universe u

/-! ### 1. $2 \times 2$ Block Linear Operators and Arrow Category Objects -/

section BlockOperators

variable {R : Type*} [Ring R]
  {C₁int : Type*} [AddCommGroup C₁int] [Module R C₁int]
  {C₁ext : Type*} [AddCommGroup C₁ext] [Module R C₁ext]
  {C₀int : Type*} [AddCommGroup C₀int] [Module R C₀int]
  {C₀ext : Type*} [AddCommGroup C₀ext] [Module R C₀ext]

/-- The $2 \times 2$ block linear map
$\begin{bmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{bmatrix} :
(C_1^{\mathrm{int}} \times C_1^{\mathrm{ext}}) \to_R
(C_0^{\mathrm{int}} \times C_0^{\mathrm{ext}})$ sending
$(x_1, x_2) \mapsto (a_{11} x_1 + a_{12} x_2, a_{21} x_1 + a_{22} x_2)$. -/
def blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext) :=
  (a₁₁.coprod a₁₂).prod (a₂₁.coprod a₂₂)

/-- Unfolding identity for `blockLin` in terms of `LinearMap.coprod` and `LinearMap.prod`. -/
theorem blockLin_def (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    blockLin a₁₁ a₁₂ a₂₁ a₂₂ = (a₁₁.coprod a₁₂).prod (a₂₁.coprod a₂₂) := rfl

/-- Pointwise evaluation of a $2 \times 2$ block linear map on a pair `(x.1, x.2)`. -/
@[simp, grind =]
theorem blockLin_apply (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) (x : C₁int × C₁ext) :
    blockLin a₁₁ a₁₂ a₂₁ a₂₂ x = (a₁₁ x.1 + a₁₂ x.2, a₂₁ x.1 + a₂₂ x.2) := rfl

/-- Composition of `blockLin` with the internal domain inclusion `LinearMap.inl`. -/
@[simp]
theorem blockLin_comp_inl (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    blockLin a₁₁ a₁₂ a₂₁ a₂₂ ∘ₗ LinearMap.inl R C₁int C₁ext = a₁₁.prod a₂₁ :=
  LinearMap.ext fun x₁ => Prod.ext (by simp) (by simp)

/-- Composition of `blockLin` with the external domain inclusion `LinearMap.inr`. -/
@[simp]
theorem blockLin_comp_inr (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    blockLin a₁₁ a₁₂ a₂₁ a₂₂ ∘ₗ LinearMap.inr R C₁int C₁ext = a₁₂.prod a₂₂ :=
  LinearMap.ext fun x₂ => Prod.ext (by simp) (by simp)

/-- Composition of the internal codomain projection `LinearMap.fst` with `blockLin`. -/
@[simp]
theorem fst_comp_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    LinearMap.fst R C₀int C₀ext ∘ₗ blockLin a₁₁ a₁₂ a₂₁ a₂₂ = a₁₁.coprod a₁₂ := rfl

/-- Composition of the external codomain projection `LinearMap.snd` with `blockLin`. -/
@[simp]
theorem snd_comp_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    LinearMap.snd R C₀int C₀ext ∘ₗ blockLin a₁₁ a₁₂ a₂₁ a₂₂ = a₂₁.coprod a₂₂ := rfl

/-- The block-diagonal direct sum linear map
$\begin{bmatrix} f & 0 \\ 0 & g \end{bmatrix} :
(C_1^{\mathrm{int}} \times C_1^{\mathrm{ext}}) \to_R
(C_0^{\mathrm{int}} \times C_0^{\mathrm{ext}})$. -/
def diagBlockLin (f : C₁int →ₗ[R] C₀int) (g : C₁ext →ₗ[R] C₀ext) :
    (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext) :=
  LinearMap.prodMap f g

/-- Unfolding identity for `diagBlockLin` as `LinearMap.prodMap`. -/
theorem diagBlockLin_def (f : C₁int →ₗ[R] C₀int) (g : C₁ext →ₗ[R] C₀ext) :
    diagBlockLin f g = LinearMap.prodMap f g := rfl

/-- Pointwise evaluation of `diagBlockLin` on a pair `(x.1, x.2)`. -/
@[simp, grind =]
theorem diagBlockLin_apply (f : C₁int →ₗ[R] C₀int) (g : C₁ext →ₗ[R] C₀ext) (x : C₁int × C₁ext) :
    diagBlockLin f g x = (f x.1, g x.2) := rfl

/-- A block-diagonal map `diagBlockLin f g` coincides with `blockLin f 0 0 g`. -/
theorem diagBlockLin_eq_blockLin (f : C₁int →ₗ[R] C₀int) (g : C₁ext →ₗ[R] C₀ext) :
    diagBlockLin f g = blockLin f 0 0 g :=
  LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext (by simp) (by simp)

/-- Upper-left block $\pi_{\mathrm{int}}^0 \circ S \circ \iota_{\mathrm{int}}^1$. -/
def block₁₁ (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) : C₁int →ₗ[R] C₀int :=
  LinearMap.fst R C₀int C₀ext ∘ₗ S ∘ₗ LinearMap.inl R C₁int C₁ext

/-- Upper-right block $\pi_{\mathrm{int}}^0 \circ S \circ \iota_{\mathrm{ext}}^1$. -/
def block₁₂ (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) : C₁ext →ₗ[R] C₀int :=
  LinearMap.fst R C₀int C₀ext ∘ₗ S ∘ₗ LinearMap.inr R C₁int C₁ext

/-- Lower-left block $\pi_{\mathrm{ext}}^0 \circ S \circ \iota_{\mathrm{int}}^1$. -/
def block₂₁ (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) : C₁int →ₗ[R] C₀ext :=
  LinearMap.snd R C₀int C₀ext ∘ₗ S ∘ₗ LinearMap.inl R C₁int C₁ext

/-- Lower-right block $\pi_{\mathrm{ext}}^0 \circ S \circ \iota_{\mathrm{ext}}^1$. -/
def block₂₂ (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) : C₁ext →ₗ[R] C₀ext :=
  LinearMap.snd R C₀int C₀ext ∘ₗ S ∘ₗ LinearMap.inr R C₁int C₁ext

/-- Pointwise evaluation of `block₁₁ S`. -/
@[simp, grind =]
theorem block₁₁_apply (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) (x₁ : C₁int) :
    block₁₁ S x₁ = (S (x₁, 0)).1 := rfl

/-- Pointwise evaluation of `block₁₂ S`. -/
@[simp, grind =]
theorem block₁₂_apply (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) (x₂ : C₁ext) :
    block₁₂ S x₂ = (S (0, x₂)).1 := rfl

/-- Pointwise evaluation of `block₂₁ S`. -/
@[simp, grind =]
theorem block₂₁_apply (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) (x₁ : C₁int) :
    block₂₁ S x₁ = (S (x₁, 0)).2 := rfl

/-- Pointwise evaluation of `block₂₂ S`. -/
@[simp, grind =]
theorem block₂₂_apply (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) (x₂ : C₁ext) :
    block₂₂ S x₂ = (S (0, x₂)).2 := rfl

/-- Extracting the `(1, 1)`-block of `blockLin a₁₁ a₁₂ a₂₁ a₂₂` recovers `a₁₁`. -/
@[simp, grind =]
theorem block₁₁_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    block₁₁ (blockLin a₁₁ a₁₂ a₂₁ a₂₂) = a₁₁ := by ext x₁; simp

/-- Extracting the `(1, 2)`-block of `blockLin a₁₁ a₁₂ a₂₁ a₂₂` recovers `a₁₂`. -/
@[simp, grind =]
theorem block₁₂_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    block₁₂ (blockLin a₁₁ a₁₂ a₂₁ a₂₂) = a₁₂ := by ext x₂; simp

/-- Extracting the `(2, 1)`-block of `blockLin a₁₁ a₁₂ a₂₁ a₂₂` recovers `a₂₁`. -/
@[simp, grind =]
theorem block₂₁_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    block₂₁ (blockLin a₁₁ a₁₂ a₂₁ a₂₂) = a₂₁ := by ext x₁; simp

/-- Extracting the `(2, 2)`-block of `blockLin a₁₁ a₁₂ a₂₁ a₂₂` recovers `a₂₂`. -/
@[simp, grind =]
theorem block₂₂_blockLin (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    block₂₂ (blockLin a₁₁ a₁₂ a₂₁ a₂₂) = a₂₂ := by ext x₂; simp

/-- Every linear map between binary direct-sum modules is canonically reassembled from its four
coordinate blocks. -/
@[simp, grind =]
theorem blockLin_blocks (S : (C₁int × C₁ext) →ₗ[R] (C₀int × C₀ext)) :
    blockLin (block₁₁ S) (block₁₂ S) (block₂₁ S) (block₂₂ S) = S := by
  refine LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext ?_ ?_
  · change (S (x₁, 0)).1 + (S (0, x₂)).1 = (S (x₁, x₂)).1
    rw [← Prod.fst_add, ← map_add]; simp
  · change (S (x₁, 0)).2 + (S (0, x₂)).2 = (S (x₁, x₂)).2
    rw [← Prod.snd_add, ← map_add]; simp

/-- Decomposition of the identity on a product module into canonical inclusions and projections. -/
theorem inl_comp_fst_add_inr_comp_snd :
    LinearMap.inl R C₁int C₁ext ∘ₗ LinearMap.fst R C₁int C₁ext +
      LinearMap.inr R C₁int C₁ext ∘ₗ LinearMap.snd R C₁int C₁ext = LinearMap.id :=
  LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext (by simp) (by simp)

end BlockOperators

section ArrowObjects

/-- The object in `Arrow (ModuleCat.{u} ℝ)` associated to an `ℝ`-linear map `f : V →ₗ[ℝ] W`. -/
def arrowOfLin {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) : Arrow (ModuleCat.{u} ℝ) :=
  Arrow.mk (ModuleCat.ofHom f)

/-- Unfolding identity for `arrowOfLin`. -/
theorem arrowOfLin_def {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) : arrowOfLin f = Arrow.mk (ModuleCat.ofHom f) := rfl

/-- Domain object of `arrowOfLin f`. -/
@[simp]
theorem arrowOfLin_left {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) : (arrowOfLin f).left = ModuleCat.of ℝ V := rfl

/-- Codomain object of `arrowOfLin f`. -/
@[simp]
theorem arrowOfLin_right {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) : (arrowOfLin f).right = ModuleCat.of ℝ W := rfl

/-- Underlying morphism of `arrowOfLin f`. -/
@[simp]
theorem arrowOfLin_hom {V W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) : (arrowOfLin f).hom = ModuleCat.ofHom f := rfl

/-- The direct-sum arrow `f ⊕ g` in `Arrow (ModuleCat.{u} ℝ)`, realized on binary product modules
via `LinearMap.prodMap f g`. -/
def arrowDirectSum {V₁ W₁ V₂ W₂ : Type u}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (f : V₁ →ₗ[ℝ] W₁) (g : V₂ →ₗ[ℝ] W₂) : Arrow (ModuleCat.{u} ℝ) :=
  Arrow.mk (ModuleCat.ofHom (LinearMap.prodMap f g))

/-- `arrowDirectSum f g` is `arrowOfLin (LinearMap.prodMap f g)`. -/
@[simp]
theorem arrowDirectSum_eq_arrowOfLin {V₁ W₁ V₂ W₂ : Type u}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    (f : V₁ →ₗ[ℝ] W₁) (g : V₂ →ₗ[ℝ] W₂) :
    arrowDirectSum f g = arrowOfLin (LinearMap.prodMap f g) := rfl

end ArrowObjects

/-! ### 2. Generalized Unitriangular Elimination and Invertible Schur Complement -/

section UnitriangularAndInvertible

variable {R : Type*} [Ring R]
  {C₁int : Type*} [AddCommGroup C₁int] [Module R C₁int]
  {C₁ext : Type*} [AddCommGroup C₁ext] [Module R C₁ext]
  {C₀int : Type*} [AddCommGroup C₀int] [Module R C₀int]
  {C₀ext : Type*} [AddCommGroup C₀ext] [Module R C₀ext]

/-- Generalized Schur complement $\sigma_g = a_{22} - a_{21} \circ g \circ a_{12}$ associated to
any candidate generalized inverse $g : C_0^{\mathrm{int}} \to_R C_1^{\mathrm{int}}$. -/
def genSchurComplement (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) : C₁ext →ₗ[R] C₀ext :=
  a₂₂ - a₂₁ ∘ₗ g ∘ₗ a₁₂

/-- Unfolding identity for `genSchurComplement`. -/
theorem genSchurComplement_def (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    genSchurComplement g a₁₂ a₂₁ a₂₂ = a₂₂ - a₂₁ ∘ₗ g ∘ₗ a₁₂ := rfl

/-- Pointwise evaluation of `genSchurComplement`. -/
@[simp, grind =]
theorem genSchurComplement_apply (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) (x₂ : C₁ext) :
    genSchurComplement g a₁₂ a₂₁ a₂₂ x₂ = a₂₂ x₂ - a₂₁ (g (a₁₂ x₂)) := rfl

/-- Upper-unitriangular column-elimination automorphism
$L_g = \begin{bmatrix} I & -g a_{12} \\ 0 & I \end{bmatrix}$ with inverse
$\begin{bmatrix} I & g a_{12} \\ 0 & I \end{bmatrix}$. -/
def genSchurLeftEquiv (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int) :
    (C₁int × C₁ext) ≃ₗ[R] (C₁int × C₁ext) :=
  LinearEquiv.ofLinearMap
    (blockLin LinearMap.id (-(g ∘ₗ a₁₂)) 0 LinearMap.id)
    (blockLin LinearMap.id (g ∘ₗ a₁₂) 0 LinearMap.id)
    (LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext (by simp) (by simp))
    (LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext (by simp) (by simp))

/-- Pointwise evaluation of `genSchurLeftEquiv`. -/
@[simp, grind =]
theorem genSchurLeftEquiv_apply (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (x : C₁int × C₁ext) :
    genSchurLeftEquiv g a₁₂ x = (x.1 - g (a₁₂ x.2), x.2) := by
  change (x.1 + -(g (a₁₂ x.2)), 0 + x.2) = _
  simp [sub_eq_add_neg]

/-- Pointwise evaluation of `(genSchurLeftEquiv g a₁₂).symm`. -/
@[simp, grind =]
theorem genSchurLeftEquiv_symm_apply (g : C₀int →ₗ[R] C₁int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (x : C₁int × C₁ext) :
    (genSchurLeftEquiv g a₁₂).symm x = (x.1 + g (a₁₂ x.2), x.2) := by
  change (x.1 + g (a₁₂ x.2), 0 + x.2) = _
  simp

/-- Lower-unitriangular row-elimination automorphism
$R_g = \begin{bmatrix} I & 0 \\ -a_{21} g & I \end{bmatrix}$ with inverse
$\begin{bmatrix} I & 0 \\ a_{21} g & I \end{bmatrix}$. -/
def genSchurRightEquiv (a₂₁ : C₁int →ₗ[R] C₀ext) (g : C₀int →ₗ[R] C₁int) :
    (C₀int × C₀ext) ≃ₗ[R] (C₀int × C₀ext) :=
  LinearEquiv.ofLinearMap
    (blockLin LinearMap.id 0 (-(a₂₁ ∘ₗ g)) LinearMap.id)
    (blockLin LinearMap.id 0 (a₂₁ ∘ₗ g) LinearMap.id)
    (LinearMap.ext fun ⟨y₁, y₂⟩ => Prod.ext (by simp) (by simp))
    (LinearMap.ext fun ⟨y₁, y₂⟩ => Prod.ext (by simp) (by simp))

/-- Pointwise evaluation of `genSchurRightEquiv`. -/
@[simp, grind =]
theorem genSchurRightEquiv_apply (a₂₁ : C₁int →ₗ[R] C₀ext) (g : C₀int →ₗ[R] C₁int)
    (y : C₀int × C₀ext) :
    genSchurRightEquiv a₂₁ g y = (y.1, y.2 - a₂₁ (g y.1)) := by
  change (y.1 + 0, -(a₂₁ (g y.1)) + y.2) = _
  simp [sub_eq_add_neg, add_comm]

/-- Pointwise evaluation of `(genSchurRightEquiv a₂₁ g).symm`. -/
@[simp, grind =]
theorem genSchurRightEquiv_symm_apply (a₂₁ : C₁int →ₗ[R] C₀ext) (g : C₀int →ₗ[R] C₁int)
    (y : C₀int × C₀ext) :
    (genSchurRightEquiv a₂₁ g).symm y = (y.1, y.2 + a₂₁ (g y.1)) := by
  change (y.1 + 0, a₂₁ (g y.1) + y.2) = _
  simp [add_comm]

/-- Fundamental block diagonalization identity $R_g \circ S \circ L_g = a_{11} \oplus \sigma_g$
whenever $a_{11} \circ g \circ a_{12} = a_{12}$ and $a_{21} \circ g \circ a_{11} = a_{21}$. -/
theorem genSchurRight_comp_blockLin_comp_genSchurLeft_of_comp_eq
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) (g : C₀int →ₗ[R] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    (genSchurRightEquiv a₂₁ g).toLinearMap ∘ₗ blockLin a₁₁ a₁₂ a₂₁ a₂₂ ∘ₗ
      (genSchurLeftEquiv g a₁₂).toLinearMap =
      LinearMap.prodMap a₁₁ (genSchurComplement g a₁₂ a₂₁ a₂₂) := by
  refine LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext ?_ ?_
  · have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
    simp [map_sub, hx₂]
  · have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
    have hx₁ : a₂₁ (g (a₁₁ x₁)) = a₂₁ x₁ := DFunLike.congr_fun h₂₁ x₁
    simp [map_sub, hx₂, hx₁]
    abel

/-- Classical Schur complement $\sigma = a_{22} - a_{21} a_{11}^{-1} a_{12}$ of an invertible
internal block $e_{11} : C_1^{\mathrm{int}} \simeq_R C_0^{\mathrm{int}}$. -/
def schurComplementEquiv (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) : C₁ext →ₗ[R] C₀ext :=
  a₂₂ - a₂₁ ∘ₗ e₁₁.symm.toLinearMap ∘ₗ a₁₂

/-- Unfolding identity for `schurComplementEquiv`. -/
theorem schurComplementEquiv_def (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂ = a₂₂ - a₂₁ ∘ₗ e₁₁.symm.toLinearMap ∘ₗ a₁₂ := rfl

/-- `schurComplementEquiv` is `genSchurComplement` at `e₁₁.symm.toLinearMap`. -/
theorem schurComplementEquiv_eq_genSchurComplement (e₁₁ : C₁int ≃ₗ[R] C₀int)
    (a₁₂ : C₁ext →ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂ =
      genSchurComplement e₁₁.symm.toLinearMap a₁₂ a₂₁ a₂₂ := rfl

/-- Pointwise evaluation of `schurComplementEquiv`. -/
@[simp, grind =]
theorem schurComplementEquiv_apply (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) (x₂ : C₁ext) :
    schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂ x₂ = a₂₂ x₂ - a₂₁ (e₁₁.symm (a₁₂ x₂)) := rfl

/-- Upper-unitriangular column-elimination automorphism $L$ for an invertible internal block. -/
def schurLeftEquiv (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int) :
    (C₁int × C₁ext) ≃ₗ[R] (C₁int × C₁ext) :=
  genSchurLeftEquiv e₁₁.symm.toLinearMap a₁₂

/-- Pointwise evaluation of `schurLeftEquiv`. -/
@[simp, grind =]
theorem schurLeftEquiv_apply (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (x : C₁int × C₁ext) :
    schurLeftEquiv e₁₁ a₁₂ x = (x.1 - e₁₁.symm (a₁₂ x.2), x.2) :=
  genSchurLeftEquiv_apply e₁₁.symm.toLinearMap a₁₂ x

/-- Pointwise evaluation of `(schurLeftEquiv e₁₁ a₁₂).symm`. -/
@[simp, grind =]
theorem schurLeftEquiv_symm_apply (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (x : C₁int × C₁ext) :
    (schurLeftEquiv e₁₁ a₁₂).symm x = (x.1 + e₁₁.symm (a₁₂ x.2), x.2) :=
  genSchurLeftEquiv_symm_apply e₁₁.symm.toLinearMap a₁₂ x

/-- Lower-unitriangular row-elimination automorphism $R$ for an invertible internal block. -/
def schurRightEquiv (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext) :
    (C₀int × C₀ext) ≃ₗ[R] (C₀int × C₀ext) :=
  genSchurRightEquiv a₂₁ e₁₁.symm.toLinearMap

/-- Pointwise evaluation of `schurRightEquiv`. -/
@[simp, grind =]
theorem schurRightEquiv_apply (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext)
    (y : C₀int × C₀ext) :
    schurRightEquiv e₁₁ a₂₁ y = (y.1, y.2 - a₂₁ (e₁₁.symm y.1)) :=
  genSchurRightEquiv_apply a₂₁ e₁₁.symm.toLinearMap y

/-- Pointwise evaluation of `(schurRightEquiv e₁₁ a₂₁).symm`. -/
@[simp, grind =]
theorem schurRightEquiv_symm_apply (e₁₁ : C₁int ≃ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext)
    (y : C₀int × C₀ext) :
    (schurRightEquiv e₁₁ a₂₁).symm y = (y.1, y.2 + a₂₁ (e₁₁.symm y.1)) :=
  genSchurRightEquiv_symm_apply a₂₁ e₁₁.symm.toLinearMap y

/-- Block diagonalization identity $R \circ S \circ L = a_{11} \oplus \sigma$ for an invertible
internal block $a_{11} = e_{11}$. -/
theorem schurRight_comp_blockLin_comp_schurLeft (e₁₁ : C₁int ≃ₗ[R] C₀int)
    (a₁₂ : C₁ext →ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    (schurRightEquiv e₁₁ a₂₁).toLinearMap ∘ₗ blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ ∘ₗ
      (schurLeftEquiv e₁₁ a₁₂).toLinearMap =
      LinearMap.prodMap e₁₁.toLinearMap (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂) :=
  genSchurRight_comp_blockLin_comp_genSchurLeft_of_comp_eq
    e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap (by ext x₂; simp) (by ext x₁; simp)

/-- Equivalent intertwining form $(a_{11} \oplus \sigma) \circ L^{-1} = R \circ S$ for an
invertible internal block $a_{11} = e_{11}$. -/
theorem prodMap_comp_schurLeft_symm (e₁₁ : C₁int ≃ₗ[R] C₀int)
    (a₁₂ : C₁ext →ₗ[R] C₀int) (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext) :
    LinearMap.prodMap e₁₁.toLinearMap (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂) ∘ₗ
      (schurLeftEquiv e₁₁ a₁₂).symm.toLinearMap =
      (schurRightEquiv e₁₁ a₂₁).toLinearMap ∘ₗ blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ := by
  rw [← schurRight_comp_blockLin_comp_schurLeft]
  exact LinearMap.ext fun ⟨x₁, x₂⟩ => Prod.ext (by simp) (by simp)

end UnitriangularAndInvertible

/-! ### 3. Arrow-Category Isomorphism and Biproduct Splitting (General and Invertible) -/

section ArrowDecomposition

variable {C₁int C₁ext C₀int C₀ext : Type u}
  [AddCommGroup C₁int] [Module ℝ C₁int]
  [AddCommGroup C₁ext] [Module ℝ C₁ext]
  [AddCommGroup C₀int] [Module ℝ C₀int]
  [AddCommGroup C₀ext] [Module ℝ C₀ext]

/-- Isomorphism $S \cong a_{11} \oplus \sigma_g$ in `Arrow (ModuleCat.{u} ℝ)` induced by the
unitriangular pair $(L_g^{-1}, R_g)$ whenever $a_{11} \circ g \circ a_{12} = a_{12}$ and
$a_{21} \circ g \circ a_{11} = a_{21}$. -/
def arrowGenSchurIsoOfCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≅
      arrowOfLin (LinearMap.prodMap a₁₁ (genSchurComplement g a₁₂ a₂₁ a₂₂)) :=
  Arrow.isoMk
    (genSchurLeftEquiv g a₁₂).symm.toModuleIso
    (genSchurRightEquiv a₂₁ g).toModuleIso
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨x₁, x₂⟩ => ?_
      have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
      have hx₁ : a₂₁ (g (a₁₁ x₁)) = a₂₁ x₁ := DFunLike.congr_fun h₂₁ x₁
      change ((LinearMap.prodMap a₁₁ (genSchurComplement g a₁₂ a₂₁ a₂₂))
          ((genSchurLeftEquiv g a₁₂).symm (x₁, x₂))) =
        (genSchurRightEquiv a₂₁ g) (blockLin a₁₁ a₁₂ a₂₁ a₂₂ (x₁, x₂))
      refine Prod.ext ?_ ?_
      · simp [map_add, hx₂]
      · simp [map_add, hx₁])

/-- Internal summand inclusion morphism $v_1 = (L_g \circ \iota_{\mathrm{int}}^1,
R_g^{-1} \circ \iota_{\mathrm{int}}^0) : a_{11} \longrightarrow S$ in `Arrow (ModuleCat.{u} ℝ)`. -/
def arrowGenSchurInlOfCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowOfLin a₁₁ ⟶ arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) :=
  Arrow.homMk
    (ModuleCat.ofHom ((genSchurLeftEquiv g a₁₂).toLinearMap ∘ₗ LinearMap.inl ℝ C₁int C₁ext))
    (ModuleCat.ofHom ((genSchurRightEquiv a₂₁ g).symm.toLinearMap ∘ₗ LinearMap.inl ℝ C₀int C₀ext))
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x₁ : C₁int) => ?_
      have hx₁ : a₂₁ (g (a₁₁ x₁)) = a₂₁ x₁ := DFunLike.congr_fun h₂₁ x₁
      change blockLin a₁₁ a₁₂ a₂₁ a₂₂ (genSchurLeftEquiv g a₁₂ (x₁, 0)) =
        (genSchurRightEquiv a₂₁ g).symm (a₁₁ x₁, 0)
      refine Prod.ext ?_ ?_
      · simp [sub_zero]
      · simp [sub_zero, hx₁])

/-- External summand inclusion morphism $v_2 = (L_g \circ \iota_{\mathrm{ext}}^1,
R_g^{-1} \circ \iota_{\mathrm{ext}}^0) : \sigma_g \longrightarrow S$ in
`Arrow (ModuleCat.{u} ℝ)`. -/
def arrowGenSchurInrOfCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) :
    arrowOfLin (genSchurComplement g a₁₂ a₂₁ a₂₂) ⟶ arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) :=
  Arrow.homMk
    (ModuleCat.ofHom ((genSchurLeftEquiv g a₁₂).toLinearMap ∘ₗ LinearMap.inr ℝ C₁int C₁ext))
    (ModuleCat.ofHom ((genSchurRightEquiv a₂₁ g).symm.toLinearMap ∘ₗ LinearMap.inr ℝ C₀int C₀ext))
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (x₂ : C₁ext) => ?_
      have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
      change blockLin a₁₁ a₁₂ a₂₁ a₂₂ (genSchurLeftEquiv g a₁₂ (0, x₂)) =
        (genSchurRightEquiv a₂₁ g).symm (0, genSchurComplement g a₁₂ a₂₁ a₂₂ x₂)
      refine Prod.ext ?_ ?_
      · simp [hx₂]
      · simp [genSchurComplement_apply, sub_eq_add_neg, add_comm])

/-- Internal summand projection morphism $p_1 = (\pi_{\mathrm{int}}^1 \circ L_g^{-1},
\pi_{\mathrm{int}}^0 \circ R_g) : S \longrightarrow a_{11}$ in `Arrow (ModuleCat.{u} ℝ)`. -/
def arrowGenSchurFstOfCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⟶ arrowOfLin a₁₁ :=
  Arrow.homMk
    (ModuleCat.ofHom (LinearMap.fst ℝ C₁int C₁ext ∘ₗ (genSchurLeftEquiv g a₁₂).symm.toLinearMap))
    (ModuleCat.ofHom (LinearMap.fst ℝ C₀int C₀ext ∘ₗ (genSchurRightEquiv a₂₁ g).toLinearMap))
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨x₁, x₂⟩ => ?_
      have hx₂ : a₁₁ (g (a₁₂ x₂)) = a₁₂ x₂ := DFunLike.congr_fun h₁₂ x₂
      change a₁₁ ((genSchurLeftEquiv g a₁₂).symm (x₁, x₂)).1 =
        ((genSchurRightEquiv a₂₁ g) (blockLin a₁₁ a₁₂ a₂₁ a₂₂ (x₁, x₂))).1
      simp [map_add, hx₂])

/-- External summand projection morphism $p_2 = (\pi_{\mathrm{ext}}^1 \circ L_g^{-1},
\pi_{\mathrm{ext}}^0 \circ R_g) : S \longrightarrow \sigma_g$ in `Arrow (ModuleCat.{u} ℝ)`. -/
def arrowGenSchurSndOfCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⟶ arrowOfLin (genSchurComplement g a₁₂ a₂₁ a₂₂) :=
  Arrow.homMk
    (ModuleCat.ofHom (LinearMap.snd ℝ C₁int C₁ext ∘ₗ (genSchurLeftEquiv g a₁₂).symm.toLinearMap))
    (ModuleCat.ofHom (LinearMap.snd ℝ C₀int C₀ext ∘ₗ (genSchurRightEquiv a₂₁ g).toLinearMap))
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨x₁, x₂⟩ => ?_
      have hx₁ : a₂₁ (g (a₁₁ x₁)) = a₂₁ x₁ := DFunLike.congr_fun h₂₁ x₁
      change genSchurComplement g a₁₂ a₂₁ a₂₂ ((genSchurLeftEquiv g a₁₂).symm (x₁, x₂)).2 =
        ((genSchurRightEquiv a₂₁ g) (blockLin a₁₁ a₁₂ a₂₁ a₂₂ (x₁, x₂))).2
      simp [map_add, hx₁, sub_eq_add_neg, add_assoc, add_left_comm, add_comm])

/-- Retraction identity $v_1 \gg p_1 = \mathbb{1}_{a_{11}}$ in `Arrow (ModuleCat.{u} ℝ)`. -/
@[simp]
theorem arrowGenSchurInl_comp_fst_ofCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowGenSchurInlOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ ≫
      arrowGenSchurFstOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ = 𝟙 (arrowOfLin a₁₁) := by
  apply Arrow.hom_ext
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x₁ : C₁int) => ?_
    change ((genSchurLeftEquiv g a₁₂).symm (genSchurLeftEquiv g a₁₂ (x₁, 0))).1 = x₁
    simp
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (y₁ : C₀int) => ?_
    change ((genSchurRightEquiv a₂₁ g) ((genSchurRightEquiv a₂₁ g).symm (y₁, 0))).1 = y₁
    simp

/-- Retraction identity $v_2 \gg p_2 = \mathbb{1}_{\sigma_g}$ in `Arrow (ModuleCat.{u} ℝ)`. -/
@[simp]
theorem arrowGenSchurInr_comp_snd_ofCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowGenSchurInrOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ ≫
      arrowGenSchurSndOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ =
      𝟙 (arrowOfLin (genSchurComplement g a₁₂ a₂₁ a₂₂)) := by
  apply Arrow.hom_ext
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x₂ : C₁ext) => ?_
    change ((genSchurLeftEquiv g a₁₂).symm (genSchurLeftEquiv g a₁₂ (0, x₂))).2 = x₂
    simp
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (y₂ : C₀ext) => ?_
    change ((genSchurRightEquiv a₂₁ g) ((genSchurRightEquiv a₂₁ g).symm (0, y₂))).2 = y₂
    simp

/-- Orthogonality identity $v_1 \gg p_2 = 0$ in `Arrow (ModuleCat.{u} ℝ)`. -/
@[simp]
theorem arrowGenSchurInl_comp_snd_ofCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowGenSchurInlOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ ≫
      arrowGenSchurSndOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ = 0 := by
  apply Arrow.hom_ext
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x₁ : C₁int) => ?_
    change ((genSchurLeftEquiv g a₁₂).symm (genSchurLeftEquiv g a₁₂ (x₁, 0))).2 = 0
    simp
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (y₁ : C₀int) => ?_
    change ((genSchurRightEquiv a₂₁ g) ((genSchurRightEquiv a₂₁ g).symm (y₁, 0))).2 = 0
    simp

/-- Orthogonality identity $v_2 \gg p_1 = 0$ in `Arrow (ModuleCat.{u} ℝ)`. -/
@[simp]
theorem arrowGenSchurInr_comp_fst_ofCompEq (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) :
    arrowGenSchurInrOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ ≫
      arrowGenSchurFstOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ = 0 := by
  apply Arrow.hom_ext
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (x₂ : C₁ext) => ?_
    change ((genSchurLeftEquiv g a₁₂).symm (genSchurLeftEquiv g a₁₂ (0, x₂))).1 = 0
    simp
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun (y₂ : C₀ext) => ?_
    change ((genSchurRightEquiv a₂₁ g) ((genSchurRightEquiv a₂₁ g).symm (0, y₂))).1 = 0
    simp

/-- Resolution of the identity $p_1 \gg v_1 + p_2 \gg v_2 = \mathbb{1}_S$ in
`Arrow (ModuleCat.{u} ℝ)`. -/
theorem arrowGenSchurFst_comp_inl_add_snd_comp_inr_ofCompEq
    (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (g : C₀int →ₗ[ℝ] C₁int)
    (h₁₂ : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) (h₂₁ : a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁) :
    arrowGenSchurFstOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ ≫
        arrowGenSchurInlOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ +
      arrowGenSchurSndOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₂₁ ≫
        arrowGenSchurInrOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g h₁₂ =
      𝟙 (arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) := by
  apply Arrow.hom_ext
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun ⟨x₁, x₂⟩ => ?_
    change (genSchurLeftEquiv g a₁₂ (((genSchurLeftEquiv g a₁₂).symm (x₁, x₂)).1, 0) +
        genSchurLeftEquiv g a₁₂ (0, ((genSchurLeftEquiv g a₁₂).symm (x₁, x₂)).2)) = (x₁, x₂)
    refine Prod.ext ?_ ?_ <;> simp
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun ⟨y₁, y₂⟩ => ?_
    change ((genSchurRightEquiv a₂₁ g).symm (((genSchurRightEquiv a₂₁ g) (y₁, y₂)).1, 0) +
        (genSchurRightEquiv a₂₁ g).symm (0, ((genSchurRightEquiv a₂₁ g) (y₁, y₂)).2)) = (y₁, y₂)
    refine Prod.ext ?_ ?_ <;> simp

/-- Explicit isomorphism $S \cong a_{11} \oplus \sigma$ in `Arrow (ModuleCat.{u} ℝ)` for an
invertible internal block $a_{11} = e_{11}$. -/
def arrowSchurIsoOfEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂) ≅
      arrowOfLin (LinearMap.prodMap e₁₁.toLinearMap (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurIsoOfCompEq e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap
    (by ext x₂; simp) (by ext x₁; simp)

/-- Left component of `(arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).hom`, equal to $L^{-1}$. -/
@[simp]
theorem arrowSchurIsoOfEquiv_hom_left (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    (arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).hom.left =
      ModuleCat.ofHom (schurLeftEquiv e₁₁ a₁₂).symm.toLinearMap := rfl

/-- Right component of `(arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).hom`, equal to $R$. -/
@[simp]
theorem arrowSchurIsoOfEquiv_hom_right (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    (arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).hom.right =
      ModuleCat.ofHom (schurRightEquiv e₁₁ a₂₁).toLinearMap := rfl

/-- Left component of `(arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).inv`, equal to $L$. -/
@[simp]
theorem arrowSchurIsoOfEquiv_inv_left (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    (arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).inv.left =
      ModuleCat.ofHom (schurLeftEquiv e₁₁ a₁₂).toLinearMap := rfl

/-- Right component of `(arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).inv`, equal to $R^{-1}$. -/
@[simp]
theorem arrowSchurIsoOfEquiv_inv_right (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    (arrowSchurIsoOfEquiv e₁₁ a₁₂ a₂₁ a₂₂).inv.right =
      ModuleCat.ofHom (schurRightEquiv e₁₁ a₂₁).symm.toLinearMap := rfl

/-- Internal summand inclusion $v_1 : a_{11} \longrightarrow S$ for an invertible block. -/
def arrowSchurInlOfEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowOfLin e₁₁.toLinearMap ⟶ arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurInlOfCompEq e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap (by ext x₁; simp)

/-- External summand inclusion $v_2 : \sigma \longrightarrow S$ for an invertible block. -/
def arrowSchurInrOfEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowOfLin (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂) ⟶
      arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurInrOfCompEq e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap (by ext x₂; simp)

/-- Internal summand projection $p_1 : S \longrightarrow a_{11}$ for an invertible block. -/
def arrowSchurFstOfEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂) ⟶ arrowOfLin e₁₁.toLinearMap :=
  arrowGenSchurFstOfCompEq e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap (by ext x₂; simp)

/-- External summand projection $p_2 : S \longrightarrow \sigma$ for an invertible block. -/
def arrowSchurSndOfEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂) ⟶
      arrowOfLin (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurSndOfCompEq e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ e₁₁.symm.toLinearMap (by ext x₁; simp)

/-- Retraction identity $v_1 \gg p_1 = \mathbb{1}_{a_{11}}$ for an invertible internal block. -/
@[simp]
theorem arrowSchurInlOfEquiv_comp_fst (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowSchurInlOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurFstOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ =
      𝟙 (arrowOfLin e₁₁.toLinearMap) :=
  arrowGenSchurInl_comp_fst_ofCompEq _ _ _ _ _ _ _

/-- Retraction identity $v_2 \gg p_2 = \mathbb{1}_\sigma$ for an invertible internal block. -/
@[simp]
theorem arrowSchurInrOfEquiv_comp_snd (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowSchurInrOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurSndOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ =
      𝟙 (arrowOfLin (schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurInr_comp_snd_ofCompEq _ _ _ _ _ _ _

/-- Orthogonality identity $v_1 \gg p_2 = 0$ for an invertible internal block. -/
@[simp]
theorem arrowSchurInlOfEquiv_comp_snd (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowSchurInlOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurSndOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ = 0 :=
  arrowGenSchurInl_comp_snd_ofCompEq _ _ _ _ _ _

/-- Orthogonality identity $v_2 \gg p_1 = 0$ for an invertible internal block. -/
@[simp]
theorem arrowSchurInrOfEquiv_comp_fst (e₁₁ : C₁int ≃ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowSchurInrOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurFstOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ = 0 :=
  arrowGenSchurInr_comp_fst_ofCompEq _ _ _ _ _ _

/-- Biproduct resolution of the identity $p_1 \gg v_1 + p_2 \gg v_2 = \mathbb{1}_S$ in
`Arrow (ModuleCat.{u} ℝ)` for an invertible internal block. -/
theorem arrowSchurFst_comp_inl_add_snd_comp_inr_ofEquiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    arrowSchurFstOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurInlOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ +
      arrowSchurSndOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ ≫ arrowSchurInrOfEquiv e₁₁ a₁₂ a₂₁ a₂₂ =
      𝟙 (arrowOfLin (blockLin e₁₁.toLinearMap a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurFst_comp_inl_add_snd_comp_inr_ofCompEq _ _ _ _ _ _ _

end ArrowDecomposition

/-! ### 4. Singular Internal Block: Lift-Independence and Generalized Inverses -/

section SingularGeneralized

variable {R : Type*} [Ring R]
  {C₁int : Type*} [AddCommGroup C₁int] [Module R C₁int]
  {C₁ext : Type*} [AddCommGroup C₁ext] [Module R C₁ext]
  {C₀int : Type*} [AddCommGroup C₀int] [Module R C₀int]
  {C₀ext : Type*} [AddCommGroup C₀ext] [Module R C₀ext]

/-- Under $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, every external vector
$x \in C_1^{\mathrm{ext}}$ admits an internal lift $y \in C_1^{\mathrm{int}}$ satisfying
$a_{11} y = a_{12} x$. -/
theorem exists_lift_of_range_le {a₁₁ : C₁int →ₗ[R] C₀int} {a₁₂ : C₁ext →ₗ[R] C₀int}
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) (x : C₁ext) :
    ∃ y : C₁int, a₁₁ y = a₁₂ x :=
  hrange ⟨x, rfl⟩

/-- Under $\ker(a_{11}) \le \ker(a_{21})$, any two vectors with the same image under $a_{11}$ also
have the same image under $a_{21}$. -/
theorem apply_eq_of_ker_le_of_apply_eq {a₁₁ : C₁int →ₗ[R] C₀int} {a₂₁ : C₁int →ₗ[R] C₀ext}
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) {y y' : C₁int} (hy : a₁₁ y = a₁₁ y') :
    a₂₁ y = a₂₁ y' := by
  have hmem : y - y' ∈ LinearMap.ker a₂₁ :=
    hker (LinearMap.mem_ker.mpr (by rw [map_sub, hy, sub_self]))
  exact sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hmem)

/-- Under $\ker(a_{11}) \le \ker(a_{21})$, any two lifts $y, y' \in C_1^{\mathrm{int}}$ of
$a_{12} x$ via $a_{11}$ have the same image under $a_{21}$. -/
theorem apply_eq_of_lifts {a₁₁ : C₁int →ₗ[R] C₀int} {a₁₂ : C₁ext →ₗ[R] C₀int}
    {a₂₁ : C₁int →ₗ[R] C₀ext} (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    {x : C₁ext} {y y' : C₁int} (hy : a₁₁ y = a₁₂ x) (hy' : a₁₁ y' = a₁₂ x) :
    a₂₁ y = a₂₁ y' :=
  apply_eq_of_ker_le_of_apply_eq hker (hy.trans hy'.symm)

/-- The canonical lift-defined Schur complement linear map $x \mapsto a_{22} x - a_{21} y$
(where $a_{11} y = a_{12} x$) for a possibly singular internal block satisfying
$\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$. -/
noncomputable def relationalSchurComplement
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    C₁ext →ₗ[R] C₀ext where
  toFun x := a₂₂ x - a₂₁ (exists_lift_of_range_le hrange x).choose
  map_add' x x' := by
    let y := (exists_lift_of_range_le hrange x).choose
    let y' := (exists_lift_of_range_le hrange x').choose
    let z := (exists_lift_of_range_le hrange (x + x')).choose
    have hy : a₁₁ y = a₁₂ x := (exists_lift_of_range_le hrange x).choose_spec
    have hy' : a₁₁ y' = a₁₂ x' := (exists_lift_of_range_le hrange x').choose_spec
    have hz : a₁₁ z = a₁₂ (x + x') := (exists_lift_of_range_le hrange (x + x')).choose_spec
    have hsum : a₁₁ (y + y') = a₁₂ (x + x') := by rw [map_add, map_add, hy, hy']
    have heq : a₂₁ z = a₂₁ y + a₂₁ y' := by rw [apply_eq_of_lifts hker hz hsum, map_add]
    change a₂₂ (x + x') - a₂₁ z = (a₂₂ x - a₂₁ y) + (a₂₂ x' - a₂₁ y')
    rw [map_add, heq]; abel
  map_smul' r x := by
    let y := (exists_lift_of_range_le hrange x).choose
    let z := (exists_lift_of_range_le hrange (r • x)).choose
    have hy : a₁₁ y = a₁₂ x := (exists_lift_of_range_le hrange x).choose_spec
    have hz : a₁₁ z = a₁₂ (r • x) := (exists_lift_of_range_le hrange (r • x)).choose_spec
    have hsmul : a₁₁ (r • y) = a₁₂ (r • x) := by rw [map_smul, map_smul, hy]
    have heq : a₂₁ z = r • a₂₁ y := by rw [apply_eq_of_lifts hker hz hsmul, map_smul]
    change a₂₂ (r • x) - a₂₁ z = r • (a₂₂ x - a₂₁ y)
    rw [map_smul, heq, smul_sub]

/-- Characterization of `relationalSchurComplement` on any explicit lift $a_{11} y = a_{12} x$. -/
theorem relationalSchurComplement_apply_of_eq
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    {x : C₁ext} {y : C₁int} (hy : a₁₁ y = a₁₂ x) :
    relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange x = a₂₂ x - a₂₁ y := by
  change a₂₂ x - a₂₁ (exists_lift_of_range_le hrange x).choose = a₂₂ x - a₂₁ y
  rw [apply_eq_of_lifts hker (exists_lift_of_range_le hrange x).choose_spec hy]

/-- Uniqueness of the relational Schur complement. -/
theorem eq_relationalSchurComplement_of_forall_lift
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) {τ : C₁ext →ₗ[R] C₀ext}
    (hτ : ∀ (x : C₁ext) (y : C₁int), a₁₁ y = a₁₂ x → τ x = a₂₂ x - a₂₁ y) :
    τ = relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange := by
  ext x
  obtain ⟨y, hy⟩ := exists_lift_of_range_le hrange x
  rw [hτ x y hy, relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange hy]

/-- Any map $g$ satisfying $a_{11} \circ g \circ a_{12} = a_{12}$ computes
`relationalSchurComplement`. -/
theorem genSchurComplement_eq_relational_of_comp_eq
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    {g : C₀int →ₗ[R] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) :
    a₂₂ - a₂₁ ∘ₗ g ∘ₗ a₁₂ = relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange := by
  ext x
  have hy : a₁₁ (g (a₁₂ x)) = a₁₂ x := DFunLike.congr_fun hg x
  rw [relationalSchurComplement_apply_of_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange hy]; rfl

/-- Two maps $g_1, g_2$ agreeing on $\mathrm{range}(a_{12})$ modulo $\ker(a_{11})$ yield
identical Schur complements. -/
theorem schurComplement_congr_of_sub_mem_ker
    {a₁₁ : C₁int →ₗ[R] C₀int} (a₁₂ : C₁ext →ₗ[R] C₀int)
    {a₂₁ : C₁int →ₗ[R] C₀ext} (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) {g₁ g₂ : C₀int →ₗ[R] C₁int}
    (hagree : ∀ z ∈ LinearMap.range a₁₂, g₁ z - g₂ z ∈ LinearMap.ker a₁₁) :
    a₂₂ - a₂₁ ∘ₗ g₁ ∘ₗ a₁₂ = a₂₂ - a₂₁ ∘ₗ g₂ ∘ₗ a₁₂ := by
  ext x
  have hmem : g₁ (a₁₂ x) - g₂ (a₁₂ x) ∈ LinearMap.ker a₂₁ := hker (hagree (a₁₂ x) ⟨x, rfl⟩)
  have heq : a₂₁ (g₁ (a₁₂ x)) = a₂₁ (g₂ (a₁₂ x)) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hmem)
  simp [heq]

/-- Independence of the Schur complement from the choice of $g$ satisfying
$a_{11} \circ g \circ a_{12} = a_{12}$. -/
theorem schurComplement_congr_of_comp_eq
    {a₁₁ : C₁int →ₗ[R] C₀int} (a₁₂ : C₁ext →ₗ[R] C₀int)
    {a₂₁ : C₁int →ₗ[R] C₀ext} (a₂₂ : C₁ext →ₗ[R] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) {g₁ g₂ : C₀int →ₗ[R] C₁int}
    (hg₁ : a₁₁ ∘ₗ g₁ ∘ₗ a₁₂ = a₁₂) (hg₂ : a₁₁ ∘ₗ g₂ ∘ₗ a₁₂ = a₁₂) :
    a₂₂ - a₂₁ ∘ₗ g₁ ∘ₗ a₁₂ = a₂₂ - a₂₁ ∘ₗ g₂ ∘ₗ a₁₂ := by
  refine schurComplement_congr_of_sub_mem_ker a₁₂ a₂₂ hker ?_
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, map_sub]
  have h₁ : a₁₁ (g₁ (a₁₂ x)) = a₁₂ x := DFunLike.congr_fun hg₁ x
  have h₂ : a₁₁ (g₂ (a₁₂ x)) = a₁₂ x := DFunLike.congr_fun hg₂ x
  rw [h₁, h₂, sub_self]

/-- If $g$ satisfies $a_{11} \circ g \circ a_{11} = a_{11}$ and
$\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, then $a_{11} \circ g \circ a_{12} = a_{12}$. -/
theorem comp_genInverse_comp_eq_of_range_le {a₁₁ : C₁int →ₗ[R] C₀int} {a₁₂ : C₁ext →ₗ[R] C₀int}
    {g : C₀int →ₗ[R] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂ := by
  ext x
  obtain ⟨y, hy⟩ := exists_lift_of_range_le hrange x
  change a₁₁ (g (a₁₂ x)) = a₁₂ x
  rw [← hy]; exact DFunLike.congr_fun hg y

/-- If $g$ satisfies $a_{11} \circ g \circ a_{11} = a_{11}$ and
$\ker(a_{11}) \le \ker(a_{21})$, then $a_{21} \circ g \circ a_{11} = a_{21}$. -/
theorem comp_genInverse_comp_eq_of_ker_le {a₁₁ : C₁int →ₗ[R] C₀int} {a₂₁ : C₁int →ₗ[R] C₀ext}
    {g : C₀int →ₗ[R] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    a₂₁ ∘ₗ g ∘ₗ a₁₁ = a₂₁ :=
  LinearMap.ext fun x => apply_eq_of_ker_le_of_apply_eq hker (DFunLike.congr_fun hg x)

/-- Under $\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$,
`genSchurComplement` equals `relationalSchurComplement` for any generalized inverse $g$. -/
theorem genSchurComplement_eq_relational
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    {g : C₀int →ₗ[R] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    genSchurComplement g a₁₂ a₂₁ a₂₂ =
      relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange :=
  genSchurComplement_eq_relational_of_comp_eq a₁₁ a₁₂ a₂₁ a₂₂ hker hrange
    (comp_genInverse_comp_eq_of_range_le hg hrange)

/-- Unitriangular block diagonalization $R_g \circ S \circ L_g = a_{11} \oplus \sigma_g$ for a
possibly singular internal block $a_{11}$ with generalized inverse $g$. -/
theorem genSchurRight_comp_blockLin_comp_genSchurLeft
    (a₁₁ : C₁int →ₗ[R] C₀int) (a₁₂ : C₁ext →ₗ[R] C₀int)
    (a₂₁ : C₁int →ₗ[R] C₀ext) (a₂₂ : C₁ext →ₗ[R] C₀ext)
    {g : C₀int →ₗ[R] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (genSchurRightEquiv a₂₁ g).toLinearMap ∘ₗ blockLin a₁₁ a₁₂ a₂₁ a₂₂ ∘ₗ
      (genSchurLeftEquiv g a₁₂).toLinearMap =
      LinearMap.prodMap a₁₁ (genSchurComplement g a₁₂ a₂₁ a₂₂) :=
  genSchurRight_comp_blockLin_comp_genSchurLeft_of_comp_eq a₁₁ a₁₂ a₂₁ a₂₂ g
    (comp_genInverse_comp_eq_of_range_le hg hrange)
    (comp_genInverse_comp_eq_of_ker_le hg hker)

end SingularGeneralized

section SingularArrowOverReal

/-- Every linear map between vector spaces over a division ring admits a linear generalized inverse
$g$ satisfying $f \circ g \circ f = f$. -/
theorem exists_genInverse {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    ∃ g : W →ₗ[K] V, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨q, hq⟩ := (LinearMap.ker f).exists_isCompl
  let p := f.rangeRestrict
  let e' : q ≃ₗ[K] LinearMap.range f := LinearEquiv.ofBijective (p.comp q.subtype)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => Subtype.ext <| sub_eq_zero.mp <|
      Submodule.disjoint_def.mp hq.disjoint (x - y)
        (by
          rw [LinearMap.mem_ker, map_sub]
          have hfxy : f x = f y := congrArg Subtype.val hxy
          rw [hfxy, sub_self])
        (sub_mem hx hy),
     fun ⟨y, x, hxy⟩ => by
      have hxmem : x ∈ LinearMap.ker f ⊔ q := hq.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hxmem
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      change f v = y
      have hfx : f x = f u + f v := by rw [← map_add, huv]
      rw [LinearMap.mem_ker.mp hu, zero_add] at hfx
      exact hfx.symm.trans hxy⟩
  let s : LinearMap.range f →ₗ[K] V := q.subtype ∘ₗ e'.symm.toLinearMap
  have hs : f ∘ₗ s = (LinearMap.range f).subtype := LinearMap.ext fun y => by
    have hy : (p.comp q.subtype) (e'.symm y) = y := e'.apply_symm_apply y
    exact congrArg Subtype.val hy
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have hx : g (f x) = s ⟨f x, ⟨x, rfl⟩⟩ := DFunLike.congr_fun hg ⟨f x, ⟨x, rfl⟩⟩
  change f (g (f x)) = f x
  rw [hx]; exact DFunLike.congr_fun hs ⟨f x, ⟨x, rfl⟩⟩

variable {C₁int C₁ext C₀int C₀ext : Type u}
  [AddCommGroup C₁int] [Module ℝ C₁int]
  [AddCommGroup C₁ext] [Module ℝ C₁ext]
  [AddCommGroup C₀int] [Module ℝ C₀int]
  [AddCommGroup C₀ext] [Module ℝ C₀ext]

/-- Singular arrow isomorphism $S \cong a_{11} \oplus \sigma_g$ in `Arrow (ModuleCat.{u} ℝ)` for
any generalized inverse $g$ ($a_{11} \circ g \circ a_{11} = a_{11}$) under
$\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$. -/
def arrowGenSchurIso (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (g : C₀int →ₗ[ℝ] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≅
      arrowOfLin (LinearMap.prodMap a₁₁ (genSchurComplement g a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurIsoOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g
    (comp_genInverse_comp_eq_of_range_le hg hrange)
    (comp_genInverse_comp_eq_of_ker_le hg hker)

/-- Biproduct resolution of the identity $p_1 \gg v_1 + p_2 \gg v_2 = \mathbb{1}_S$ in
`Arrow (ModuleCat.{u} ℝ)` for a singular internal block with generalized inverse $g$. -/
theorem arrowGenSchur_biproduct_id (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (g : C₀int →ₗ[ℝ] C₁int) (hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowGenSchurFstOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g
        (comp_genInverse_comp_eq_of_range_le hg hrange) ≫
      arrowGenSchurInlOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g
        (comp_genInverse_comp_eq_of_ker_le hg hker) +
    arrowGenSchurSndOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g
        (comp_genInverse_comp_eq_of_ker_le hg hker) ≫
      arrowGenSchurInrOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ g
        (comp_genInverse_comp_eq_of_range_le hg hrange) =
      𝟙 (arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurFst_comp_inl_add_snd_comp_inr_ofCompEq _ _ _ _ _ _ _

/-- Unconditional arrow-category isomorphism $S \cong a_{11} \oplus \sigma$ in
`Arrow (ModuleCat.{u} ℝ)` over arbitrary real vector spaces from the compatibility conditions
$\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$ alone. -/
noncomputable def arrowRelationalSchurIso (a₁₁ : C₁int →ₗ[ℝ] C₀int) (a₁₂ : C₁ext →ₗ[ℝ] C₀int)
    (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≅
      arrowOfLin (LinearMap.prodMap a₁₁
        (relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange)) := by
  let g := (exists_genInverse a₁₁).choose
  have hg : a₁₁ ∘ₗ g ∘ₗ a₁₁ = a₁₁ := (exists_genInverse a₁₁).choose_spec
  have hσ : genSchurComplement g a₁₂ a₂₁ a₂₂ =
      relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange :=
    genSchurComplement_eq_relational a₁₁ a₁₂ a₂₁ a₂₂ hg hker hrange
  exact hσ ▸ arrowGenSchurIso a₁₁ a₁₂ a₂₁ a₂₂ g hg hker hrange

end SingularArrowOverReal

/-! ### 5. Moore–Penrose Pseudoinverse Specialization -/

section MoorePenrose

variable {C₁int C₀int : Type u}
  [NormedAddCommGroup C₁int] [InnerProductSpace ℝ C₁int] [FiniteDimensional ℝ C₁int]
  [NormedAddCommGroup C₀int] [InnerProductSpace ℝ C₀int] [FiniteDimensional ℝ C₀int]
  {C₁ext C₀ext : Type u}
  [AddCommGroup C₁ext] [Module ℝ C₁ext]
  [AddCommGroup C₀ext] [Module ℝ C₀ext]

/-- Moore–Penrose Schur complement $\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$ on finite-dimensional
real inner product internal spaces and arbitrary real external modules. -/
noncomputable def moorePenroseSchurComplement (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    C₁ext →ₗ[ℝ] C₀ext :=
  a₂₂ - a₂₁ ∘ₗ a₁₁.moorePenroseInverse ∘ₗ a₁₂

/-- Unfolding identity for `moorePenroseSchurComplement`. -/
theorem moorePenroseSchurComplement_def (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ =
      a₂₂ - a₂₁ ∘ₗ a₁₁.moorePenroseInverse ∘ₗ a₁₂ := rfl

/-- Pointwise evaluation of `moorePenroseSchurComplement`. -/
@[simp, grind =]
theorem moorePenroseSchurComplement_apply (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) (x₂ : C₁ext) :
    moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ x₂ =
      a₂₂ x₂ - a₂₁ (a₁₁.moorePenroseInverse (a₁₂ x₂)) := rfl

/-- Under $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, the Moore–Penrose pseudoinverse
lifts $a_{12}$ through $a_{11}$: $a_{11} a_{11}^+ a_{12} = a_{12}$. -/
theorem comp_moorePenroseInverse_comp_eq_of_range_le
    {a₁₁ : C₁int →ₗ[ℝ] C₀int} {a₁₂ : C₁ext →ₗ[ℝ] C₀int}
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    a₁₁ ∘ₗ a₁₁.moorePenroseInverse ∘ₗ a₁₂ = a₁₂ :=
  comp_genInverse_comp_eq_of_range_le
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hrange

/-- Under $\ker(a_{11}) \le \ker(a_{21})$, the Moore–Penrose pseudoinverse satisfies
$a_{21} a_{11}^+ a_{11} = a_{21}$. -/
theorem comp_moorePenroseInverse_comp_eq_of_ker_le
    {a₁₁ : C₁int →ₗ[ℝ] C₀int} {a₂₁ : C₁int →ₗ[ℝ] C₀ext}
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    a₂₁ ∘ₗ a₁₁.moorePenroseInverse ∘ₗ a₁₁ = a₂₁ :=
  comp_genInverse_comp_eq_of_ker_le
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker

/-- Under $\ker(a_{11}) \le \ker(a_{21})$ and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$,
`moorePenroseSchurComplement` coincides with `relationalSchurComplement`. -/
theorem moorePenroseSchurComplement_eq_relational (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ =
      relationalSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ hker hrange :=
  genSchurComplement_eq_relational a₁₁ a₁₂ a₂₁ a₂₂
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Independence of generalized inverse for `moorePenroseSchurComplement`. -/
theorem moorePenroseSchurComplement_eq_of_genInverse (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁)
    {g : C₀int →ₗ[ℝ] C₁int} (hg : a₁₁ ∘ₗ g ∘ₗ a₁₂ = a₁₂) :
    moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂ = a₂₂ - a₂₁ ∘ₗ g ∘ₗ a₁₂ :=
  schurComplement_congr_of_comp_eq a₁₂ a₂₂ hker
    (comp_moorePenroseInverse_comp_eq_of_range_le hrange) hg

/-- When the internal block is a linear equivalence, the Moore–Penrose Schur complement reduces to
`schurComplementEquiv`. -/
@[simp]
theorem moorePenroseSchurComplement_equiv (e₁₁ : C₁int ≃ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext) :
    moorePenroseSchurComplement e₁₁.toLinearMap a₁₂ a₂₁ a₂₂ =
      schurComplementEquiv e₁₁ a₁₂ a₂₁ a₂₂ := by
  simp [moorePenroseSchurComplement, schurComplementEquiv, LinearEquiv.moorePenroseInverse_eq_symm]

/-- Unitriangular block diagonalization $R_{a_{11}^+} \circ S \circ L_{a_{11}^+} = a_{11} \oplus
\sigma$ for the Moore–Penrose Schur complement. -/
theorem moorePenroseRight_comp_blockLin_comp_moorePenroseLeft (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    (genSchurRightEquiv a₂₁ a₁₁.moorePenroseInverse).toLinearMap ∘ₗ
      blockLin a₁₁ a₁₂ a₂₁ a₂₂ ∘ₗ
      (genSchurLeftEquiv a₁₁.moorePenroseInverse a₁₂).toLinearMap =
      LinearMap.prodMap a₁₁ (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂) :=
  genSchurRight_comp_blockLin_comp_genSchurLeft a₁₁ a₁₂ a₂₁ a₂₂
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Isomorphism $S \cong a_{11} \oplus \sigma$ in `Arrow (ModuleCat.{u} ℝ)` for the Moore–Penrose
Schur complement $\sigma = a_{22} - a_{21} a_{11}^+ a_{12}$ under $\ker(a_{11}) \le \ker(a_{21})$
and $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$. -/
noncomputable def arrowMoorePenroseSchurIso (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ≅
      arrowOfLin (LinearMap.prodMap a₁₁ (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurIso a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    a₁₁.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self hker hrange

/-- Internal summand inclusion $v_1 : a_{11} \longrightarrow S$ for Moore–Penrose elimination. -/
noncomputable def arrowMoorePenroseInl (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    arrowOfLin a₁₁ ⟶ arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurInlOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    (comp_moorePenroseInverse_comp_eq_of_ker_le hker)

/-- External summand inclusion $v_2 : \sigma \longrightarrow S$ for Moore–Penrose elimination. -/
noncomputable def arrowMoorePenroseInr (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowOfLin (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂) ⟶
      arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurInrOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    (comp_moorePenroseInverse_comp_eq_of_range_le hrange)

/-- Internal summand projection $p_1 : S \longrightarrow a_{11}$ for Moore–Penrose elimination. -/
noncomputable def arrowMoorePenroseFst (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⟶ arrowOfLin a₁₁ :=
  arrowGenSchurFstOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    (comp_moorePenroseInverse_comp_eq_of_range_le hrange)

/-- External summand projection $p_2 : S \longrightarrow \sigma$ for Moore–Penrose elimination. -/
noncomputable def arrowMoorePenroseSnd (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂) ⟶
      arrowOfLin (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂) :=
  arrowGenSchurSndOfCompEq a₁₁ a₁₂ a₂₁ a₂₂ a₁₁.moorePenroseInverse
    (comp_moorePenroseInverse_comp_eq_of_ker_le hker)

/-- Retraction identity $v_1 \gg p_1 = \mathbb{1}_{a_{11}}$ for the Moore–Penrose splitting. -/
@[simp]
theorem arrowMoorePenroseInl_comp_fst (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowMoorePenroseInl a₁₁ a₁₂ a₂₁ a₂₂ hker ≫ arrowMoorePenroseFst a₁₁ a₁₂ a₂₁ a₂₂ hrange =
      𝟙 (arrowOfLin a₁₁) :=
  arrowGenSchurInl_comp_fst_ofCompEq _ _ _ _ _ _ _

/-- Retraction identity $v_2 \gg p_2 = \mathbb{1}_\sigma$ for the Moore–Penrose splitting. -/
@[simp]
theorem arrowMoorePenroseInr_comp_snd (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowMoorePenroseInr a₁₁ a₁₂ a₂₁ a₂₂ hrange ≫ arrowMoorePenroseSnd a₁₁ a₁₂ a₂₁ a₂₂ hker =
      𝟙 (arrowOfLin (moorePenroseSchurComplement a₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurInr_comp_snd_ofCompEq _ _ _ _ _ _ _

/-- Orthogonality identity $v_1 \gg p_2 = 0$ for the Moore–Penrose splitting. -/
@[simp]
theorem arrowMoorePenroseInl_comp_snd (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁) :
    arrowMoorePenroseInl a₁₁ a₁₂ a₂₁ a₂₂ hker ≫ arrowMoorePenroseSnd a₁₁ a₁₂ a₂₁ a₂₂ hker = 0 :=
  arrowGenSchurInl_comp_snd_ofCompEq _ _ _ _ _ _

/-- Orthogonality identity $v_2 \gg p_1 = 0$ for the Moore–Penrose splitting. -/
@[simp]
theorem arrowMoorePenroseInr_comp_fst (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowMoorePenroseInr a₁₁ a₁₂ a₂₁ a₂₂ hrange ≫ arrowMoorePenroseFst a₁₁ a₁₂ a₂₁ a₂₂ hrange =
      0 :=
  arrowGenSchurInr_comp_fst_ofCompEq _ _ _ _ _ _

/-- Biproduct resolution of the identity $p_1 \gg v_1 + p_2 \gg v_2 = \mathbb{1}_S$ in
`Arrow (ModuleCat.{u} ℝ)` for the Moore–Penrose Schur complement. -/
theorem arrowMoorePenroseFst_comp_inl_add_snd_comp_inr (a₁₁ : C₁int →ₗ[ℝ] C₀int)
    (a₁₂ : C₁ext →ₗ[ℝ] C₀int) (a₂₁ : C₁int →ₗ[ℝ] C₀ext) (a₂₂ : C₁ext →ₗ[ℝ] C₀ext)
    (hker : LinearMap.ker a₁₁ ≤ LinearMap.ker a₂₁)
    (hrange : LinearMap.range a₁₂ ≤ LinearMap.range a₁₁) :
    arrowMoorePenroseFst a₁₁ a₁₂ a₂₁ a₂₂ hrange ≫ arrowMoorePenroseInl a₁₁ a₁₂ a₂₁ a₂₂ hker +
      arrowMoorePenroseSnd a₁₁ a₁₂ a₂₁ a₂₂ hker ≫ arrowMoorePenroseInr a₁₁ a₁₂ a₂₁ a₂₂ hrange =
      𝟙 (arrowOfLin (blockLin a₁₁ a₁₂ a₂₁ a₂₂)) :=
  arrowGenSchurFst_comp_inl_add_snd_comp_inr_ofCompEq _ _ _ _ _ _ _

end MoorePenrose

end Papers.arxiv_2604_04919
