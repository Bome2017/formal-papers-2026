module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.ODE.UnitaryPropagator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Level Block Operators, Pauli Matrix Evolution, and Atomic Inversion

Foundational `2 × 2` block linear-operator calculus, Pauli `σ₃` expectation values, and exact
`2 × 2` Hermitian matrix exponential dynamics on invariant two-dimensional excitation subspaces,
supporting `arXiv:2610.39401v1`.

## Main declarations

* `Papers.arxiv_2610_39401.sigma3Matrix`, `Papers.arxiv_2610_39401.sigma3Op`,
  `Papers.arxiv_2610_39401.sigma3Lp`: Pauli `σ₃ = diag (1, -1)` via `TauCeti.pauli` and its
  direct-sum linear operator action on `E × F` and `WithLp 2 (E × F)`.
* `Papers.arxiv_2610_39401.blockOp`, `Papers.arxiv_2610_39401.blockOp_comp`,
  `Papers.arxiv_2610_39401.blockOp_ext`: `2 × 2` block linear operators on `E₀ × E₁` with
  composition and extensionality APIs.
* `Papers.arxiv_2610_39401.twoStateMap`, `Papers.arxiv_2610_39401.twoStateLp`,
  `Papers.arxiv_2610_39401.twoStateMatrix`, `Papers.arxiv_2610_39401.twoStateEvolution`,
  `Papers.arxiv_2610_39401.twoStateEvolution_eq_dressed_superposition`,
  `Papers.arxiv_2610_39401.twoStateEvolution_atomicInversion`,
  `Papers.arxiv_2610_39401.twoStateLp_evolution_atomicInversion`: exact unitary time evolution
  under `exp (-i t M)` on a two-dimensional excitation subspace and closed-form atomic inversion.

## Source correspondence

- Compiled source `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`):
  - Two-component direct sum space `\ref{PSI}` (`lines 173–183`, `650–660`),
  - Excitation-sector restriction `\ref{vn1}` (`lines 200–209`, `675–685`),
  - Unitary time evolution `U(t) = exp (-i t H)` and atomic inversion
    `\langle \Psi(t) | \sigma_3 | \Psi(t) \rangle` (`\ref{phys12a2}`, `\ref{wn}`,
    `\ref{phys12hh}`, `\ref{wnh}`).

## Formalization Notes

None.
-/

public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2610_39401

/-! ### 1. Pauli `σ₃` Matrix and Block Direct-Sum Action -/

/-- The Pauli matrix `σ₃ = diag (1, -1)` realized via `TauCeti.pauli ![0, 0, 1]`. -/
def sigma3Matrix : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Defining equality for `sigma3Matrix`. -/
theorem sigma3Matrix_def : sigma3Matrix = TauCeti.pauli ![0, 0, 1] := by
  exact sigma3Matrix.eq_1

@[simp]
theorem sigma3Matrix_apply (i j : Fin 2) :
    sigma3Matrix i j = if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigma3Matrix_def, TauCeti.pauli_apply]

/-- `sigma3Matrix` is Hermitian. -/
theorem isHermitian_sigma3Matrix : sigma3Matrix.IsHermitian := by
  rw [sigma3Matrix_def]
  exact TauCeti.isHermitian_pauli ![0, 0, 1]

/-- `sigma3Matrix * sigma3Matrix = 1`. -/
theorem sigma3Matrix_mul_self : sigma3Matrix * sigma3Matrix = 1 := by
  rw [sigma3Matrix_def, TauCeti.pauli_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]

/-- The block-diagonal Pauli `σ₃` operator `(u, v) ↦ (u, -v)` on `E × F`. -/
def sigma3Op (E F : Type*) [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] : (E × F) →ₗ[ℂ] (E × F) where
  toFun p := (p.1, -p.2)
  map_add' p q := by ext <;> [rfl; exact neg_add p.2 q.2]
  map_smul' c p := by ext <;> [rfl; exact (smul_neg c p.2).symm]

/-- Defining equation for `sigma3Op`. -/
theorem sigma3Op_def (E F : Type*) [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (p : E × F) :
    sigma3Op E F p = (p.1, -p.2) := by
  exact LinearMap.congr_fun (sigma3Op.eq_1 E F) p

@[simp]
theorem sigma3Op_apply {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (u : E) (v : F) :
    sigma3Op E F (u, v) = (u, -v) :=
  sigma3Op_def E F (u, v)

/-- The Pauli `σ₃` operator on the Hilbert-space direct sum `WithLp 2 (E × F)`. -/
def sigma3Lp (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    WithLp 2 (E × F) →ₗ[ℂ] WithLp 2 (E × F) where
  toFun p := WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    ext <;> [rfl; exact neg_add (WithLp.ofLp p).2 (WithLp.ofLp q).2]
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    ext <;> [rfl; exact (smul_neg c (WithLp.ofLp p).2).symm]

/-- Defining equation for `sigma3Lp`. -/
theorem sigma3Lp_def (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (p : WithLp 2 (E × F)) :
    sigma3Lp E F p = WithLp.toLp 2 ((WithLp.ofLp p).1, -(WithLp.ofLp p).2) := by
  exact LinearMap.congr_fun (sigma3Lp.eq_1 E F) p

@[simp]
theorem sigma3Lp_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u : E) (v : F) :
    sigma3Lp E F (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (u, -v) :=
  sigma3Lp_def E F (WithLp.toLp 2 (u, v))

/-- Expectation value of `sigma3Lp` on `WithLp 2 (E × F)`:
`⟪p, σ₃ p⟫ = ‖p.1‖² - ‖p.2‖²`. -/
theorem inner_sigma3Lp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (p : WithLp 2 (E × F)) :
    inner ℂ p (sigma3Lp E F p) =
      ((‖(WithLp.ofLp p).1‖ ^ 2 - ‖(WithLp.ofLp p).2‖ ^ 2 : ℝ) : ℂ) := by
  rw [WithLp.prod_inner_apply, sigma3Lp_def]
  simp only [inner_neg_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-! ### 2. `2 × 2` Block Linear Operators -/

/-- The `2 × 2` block linear operator `((u, v) ↦ (m₀₀ u + m₀₁ v, m₁₀ u + m₁₁ v))` on
`E₀ × E₁ →ₗ[ℂ] F₀ × F₁`. -/
def blockOp {E₀ E₁ F₀ F₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    (m00 : E₀ →ₗ[ℂ] F₀) (m01 : E₁ →ₗ[ℂ] F₀)
    (m10 : E₀ →ₗ[ℂ] F₁) (m11 : E₁ →ₗ[ℂ] F₁) : (E₀ × E₁) →ₗ[ℂ] (F₀ × F₁) :=
  LinearMap.prod
    (m00.comp (LinearMap.fst ℂ E₀ E₁) + m01.comp (LinearMap.snd ℂ E₀ E₁))
    (m10.comp (LinearMap.fst ℂ E₀ E₁) + m11.comp (LinearMap.snd ℂ E₀ E₁))

/-- Defining equation for `blockOp`. -/
theorem blockOp_def {E₀ E₁ F₀ F₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    (m00 : E₀ →ₗ[ℂ] F₀) (m01 : E₁ →ₗ[ℂ] F₀)
    (m10 : E₀ →ₗ[ℂ] F₁) (m11 : E₁ →ₗ[ℂ] F₁) :
    blockOp m00 m01 m10 m11 =
      LinearMap.prod
        (m00.comp (LinearMap.fst ℂ E₀ E₁) + m01.comp (LinearMap.snd ℂ E₀ E₁))
        (m10.comp (LinearMap.fst ℂ E₀ E₁) + m11.comp (LinearMap.snd ℂ E₀ E₁)) := by
  exact blockOp.eq_1 m00 m01 m10 m11

@[simp]
theorem blockOp_apply {E₀ E₁ F₀ F₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    (m00 : E₀ →ₗ[ℂ] F₀) (m01 : E₁ →ₗ[ℂ] F₀)
    (m10 : E₀ →ₗ[ℂ] F₁) (m11 : E₁ →ₗ[ℂ] F₁) (u : E₀) (v : E₁) :
    blockOp m00 m01 m10 m11 (u, v) = (m00 u + m01 v, m10 u + m11 v) := by
  rw [blockOp_def]; rfl

/-- Composition of `2 × 2` block linear operators is `2 × 2` block matrix multiplication. -/
theorem blockOp_comp {E₀ E₁ F₀ F₁ G₀ G₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    [AddCommGroup G₀] [Module ℂ G₀] [AddCommGroup G₁] [Module ℂ G₁]
    (a00 : F₀ →ₗ[ℂ] G₀) (a01 : F₁ →ₗ[ℂ] G₀) (a10 : F₀ →ₗ[ℂ] G₁) (a11 : F₁ →ₗ[ℂ] G₁)
    (b00 : E₀ →ₗ[ℂ] F₀) (b01 : E₁ →ₗ[ℂ] F₀) (b10 : E₀ →ₗ[ℂ] F₁) (b11 : E₁ →ₗ[ℂ] F₁) :
    (blockOp a00 a01 a10 a11).comp (blockOp b00 b01 b10 b11) =
      blockOp
        (a00.comp b00 + a01.comp b10) (a00.comp b01 + a01.comp b11)
        (a10.comp b00 + a11.comp b10) (a10.comp b01 + a11.comp b11) := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  ext <;> simp [blockOp_apply] <;> abel

/-- Endomorphism multiplication of `blockOp` agrees with `blockOp_comp`. -/
theorem blockOp_mul {E₀ E₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    (a00 : E₀ →ₗ[ℂ] E₀) (a01 : E₁ →ₗ[ℂ] E₀) (a10 : E₀ →ₗ[ℂ] E₁) (a11 : E₁ →ₗ[ℂ] E₁)
    (b00 : E₀ →ₗ[ℂ] E₀) (b01 : E₁ →ₗ[ℂ] E₀) (b10 : E₀ →ₗ[ℂ] E₁) (b11 : E₁ →ₗ[ℂ] E₁) :
    blockOp a00 a01 a10 a11 * blockOp b00 b01 b10 b11 =
      blockOp
        (a00 ∘ₗ b00 + a01 ∘ₗ b10) (a00 ∘ₗ b01 + a01 ∘ₗ b11)
        (a10 ∘ₗ b00 + a11 ∘ₗ b10) (a10 ∘ₗ b01 + a11 ∘ₗ b11) :=
  blockOp_comp a00 a01 a10 a11 b00 b01 b10 b11

/-- Identity block operator. -/
theorem blockOp_id (E₀ E₁ : Type*) [AddCommGroup E₀] [Module ℂ E₀]
    [AddCommGroup E₁] [Module ℂ E₁] :
    blockOp (LinearMap.id : E₀ →ₗ[ℂ] E₀) 0 0 (LinearMap.id : E₁ →ₗ[ℂ] E₁) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  simp [blockOp_apply]

/-- Componentwise extensionality for `2 × 2` block linear operators. -/
theorem blockOp_ext {E₀ E₁ F₀ F₁ : Type*}
    [AddCommGroup E₀] [Module ℂ E₀] [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup F₁] [Module ℂ F₁]
    {a00 b00 : E₀ →ₗ[ℂ] F₀} {a01 b01 : E₁ →ₗ[ℂ] F₀}
    {a10 b10 : E₀ →ₗ[ℂ] F₁} {a11 b11 : E₁ →ₗ[ℂ] F₁}
    (h00 : a00 = b00) (h01 : a01 = b01) (h10 : a10 = b10) (h11 : a11 = b11) :
    blockOp a00 a01 a10 a11 = blockOp b00 b01 b10 b11 := by
  subst h00 h01 h10 h11; rfl

/-! ### 3. Two-State Subspace Embedding and Exact `2 × 2` Unitary Evolution -/

/-- Linear embedding `(c₀, c₁) ↦ (c₀ • u, c₁ • v)` of `Fin 2 → ℂ` into `H₁ × H₂`. -/
def twoStateMap {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (u : H₁) (v : H₂) :
    (Fin 2 → ℂ) →ₗ[ℂ] (H₁ × H₂) where
  toFun c := (c 0 • u, c 1 • v)
  map_add' c d := by ext <;> simp [add_smul]
  map_smul' a c := by ext <;> simp [smul_smul]

/-- Defining equation for `twoStateMap`. -/
theorem twoStateMap_def {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (u : H₁) (v : H₂) (c : Fin 2 → ℂ) :
    twoStateMap u v c = (c 0 • u, c 1 • v) := by
  exact LinearMap.congr_fun (twoStateMap.eq_1 u v) c

@[simp]
theorem twoStateMap_apply {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁]
    [AddCommGroup H₂] [Module ℂ H₂] (u : H₁) (v : H₂) (c : Fin 2 → ℂ) :
    twoStateMap u v c = (c 0 • u, c 1 • v) :=
  twoStateMap_def u v c

/-- Hilbert direct-sum embedding `(c₀, c₁) ↦ WithLp.toLp 2 (c₀ • u, c₁ • v)` into
`WithLp 2 (H₁ × H₂)`. -/
def twoStateLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (u : H₁) (v : H₂) :
    (Fin 2 → ℂ) →ₗ[ℂ] WithLp 2 (H₁ × H₂) where
  toFun c := WithLp.toLp 2 (c 0 • u, c 1 • v)
  map_add' c d := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_smul]
  map_smul' a c := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [smul_smul]

/-- Defining equation for `twoStateLp`. -/
theorem twoStateLp_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (u : H₁) (v : H₂) (c : Fin 2 → ℂ) :
    twoStateLp u v c = WithLp.toLp 2 (c 0 • u, c 1 • v) := by
  exact LinearMap.congr_fun (twoStateLp.eq_1 u v) c

@[simp]
theorem twoStateLp_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (u : H₁) (v : H₂) (c : Fin 2 → ℂ) :
    twoStateLp u v c = WithLp.toLp 2 (c 0 • u, c 1 • v) :=
  twoStateLp_def u v c

/-- Expectation value of `sigma3Lp` on `twoStateLp u v c` when `‖u‖ = 1` and `‖v‖ = 1`. -/
theorem inner_sigma3Lp_twoStateLp {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {u : H₁} {v : H₂}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (c : Fin 2 → ℂ) :
    inner ℂ (twoStateLp u v c) (sigma3Lp H₁ H₂ (twoStateLp u v c)) =
      ((‖c 0‖ ^ 2 - ‖c 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_sigma3Lp, twoStateLp_def]
  simp [norm_smul, hu, hv]

/-- The `2 × 2` Hermitian matrix `[[E + δ, off], [off, E - δ]]` representing the restriction of
a generalized Jaynes–Cummings Hamiltonian to a two-dimensional excitation sector `V_n`. -/
def twoStateMatrix (E δ off : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then ((E + δ : ℝ) : ℂ) else (off : ℂ))
    else (if j = 0 then (off : ℂ) else ((E - δ : ℝ) : ℂ))

/-- Defining equation for `twoStateMatrix`. -/
theorem twoStateMatrix_def (E δ off : ℝ) :
    twoStateMatrix E δ off = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then ((E + δ : ℝ) : ℂ) else (off : ℂ))
      else (if j = 0 then (off : ℂ) else ((E - δ : ℝ) : ℂ)) := by
  exact twoStateMatrix.eq_1 E δ off

@[simp]
theorem twoStateMatrix_apply (E δ off : ℝ) (i j : Fin 2) :
    twoStateMatrix E δ off i j =
      if i = 0 then (if j = 0 then ((E + δ : ℝ) : ℂ) else (off : ℂ))
      else (if j = 0 then (off : ℂ) else ((E - δ : ℝ) : ℂ)) := by
  rw [twoStateMatrix_def]; rfl

/-- `twoStateMatrix E δ off` is Hermitian for all real parameters `E, δ, off`. -/
theorem isHermitian_twoStateMatrix (E δ off : ℝ) : (twoStateMatrix E δ off).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix exponential `exp ((-i t) • twoStateMatrix E δ off)` lies in `U(2)`. -/
theorem twoStateMatrix_exp_mem_unitaryGroup (E δ off t : ℝ) :
    NormedSpace.exp ((-I * (t : ℂ)) • twoStateMatrix E δ off) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hskew : ((-I) • twoStateMatrix E δ off)ᴴ = -((-I) • twoStateMatrix E δ off) := by
    rw [conjTranspose_smul, (isHermitian_twoStateMatrix E δ off).eq]
    simp [star_neg]
  have h := Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint hskew t
  have hsmul : (t : ℝ) • ((-I) • twoStateMatrix E δ off) =
      (-I * (t : ℂ)) • twoStateMatrix E δ off := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  rwa [hsmul] at h

/-- The evolved state vector `exp ((-i t) • twoStateMatrix E δ off) *ᵥ ![1, 0]` starting in the
excited atomic state `(1, 0)`. -/
noncomputable def twoStateEvolution (E δ off t : ℝ) : Fin 2 → ℂ :=
  NormedSpace.exp ((-I * (t : ℂ)) • twoStateMatrix E δ off) *ᵥ ![1, 0]

/-- Defining equation for `twoStateEvolution`. -/
theorem twoStateEvolution_def (E δ off t : ℝ) :
    twoStateEvolution E δ off t =
      NormedSpace.exp ((-I * (t : ℂ)) • twoStateMatrix E δ off) *ᵥ ![1, 0] := by
  exact twoStateEvolution.eq_1 E δ off t

private noncomputable def diagBasis (δ off R : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (δ + R : ℂ) else (δ - R : ℂ))
    else (off : ℂ)

private noncomputable def diagBasisInv (δ off R : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * R * off : ℝ)⁻¹ : ℂ) • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (off : ℂ) else -(δ - R : ℂ))
    else (if j = 0 then -(off : ℂ) else (δ + R : ℂ))

private lemma diagBasis_mul_diagBasisInv {δ off R : ℝ} (hR : R ≠ 0) (hoff : off ≠ 0) :
    diagBasis δ off R * diagBasisInv δ off R = 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hoffc : (off : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hoff
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hRc, hoffc] <;> ring

private lemma diagBasisInv_mul_diagBasis {δ off R : ℝ} (hR : R ≠ 0) (hoff : off ≠ 0) :
    diagBasisInv δ off R * diagBasis δ off R = 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hoffc : (off : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hoff
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hRc, hoffc] <;> ring

private lemma isUnit_diagBasis {δ off R : ℝ} (hR : R ≠ 0) (hoff : off ≠ 0) :
    IsUnit (diagBasis δ off R) :=
  ⟨⟨diagBasis δ off R, diagBasisInv δ off R,
    diagBasis_mul_diagBasisInv hR hoff, diagBasisInv_mul_diagBasis hR hoff⟩, rfl⟩

private lemma diagBasis_inv_eq {δ off R : ℝ} (hR : R ≠ 0) (hoff : off ≠ 0) :
    (diagBasis δ off R)⁻¹ = diagBasisInv δ off R :=
  Matrix.inv_eq_right_inv (diagBasis_mul_diagBasisInv hR hoff)

private lemma exp_diagonal_complex (v : Fin 2 → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Complex.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

private lemma complex_exp_negI_mul (x : ℝ) :
    Complex.exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Exact closed form of `NormedSpace.exp ((-i t) • twoStateMatrix E δ off)` when
`0 < δ ^ 2 + off ^ 2`. -/
theorem twoStateMatrix_exp_of_pos (E δ off t : ℝ) (hpos : 0 < δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    NormedSpace.exp ((-I * (t : ℂ)) • twoStateMatrix E δ off) =
      Complex.exp (-I * (t : ℂ) * (E : ℂ)) •
        ((Real.cos (R * t) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (I * ((Real.sin (R * t) / R : ℝ) : ℂ)) • twoStateMatrix 0 δ off) := by
  intro R
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hpos.le
  have hsqc : (R : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (off : ℂ) ^ 2 := by exact_mod_cast hRsq
  have hcos_plus : Complex.exp (-(I * (t : ℂ) * ((E : ℂ) + (R : ℂ)))) =
      Complex.exp (-(I * (t : ℂ) * (E : ℂ))) *
        ((Real.cos (R * t) : ℂ) - I * (Real.sin (R * t) : ℂ)) := by
    rw [← complex_exp_negI_mul (R * t), ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcos_minus : Complex.exp (-(I * (t : ℂ) * ((E : ℂ) - (R : ℂ)))) =
      Complex.exp (-(I * (t : ℂ) * (E : ℂ))) *
        ((Real.cos (R * t) : ℂ) + I * (Real.sin (R * t) : ℂ)) := by
    have hpm : Complex.exp (I * ((R * t : ℝ) : ℂ)) =
        (Real.cos (R * t) : ℂ) + I * (Real.sin (R * t) : ℂ) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
    rw [← hpm, ← Complex.exp_add]
    congr 1; push_cast; ring
  by_cases hoff : off = 0
  · subst hoff
    have hdiag : (-I * (t : ℂ)) • twoStateMatrix E δ 0 =
        Matrix.diagonal ![-I * (t : ℂ) * ((E + δ : ℝ) : ℂ),
          -I * (t : ℂ) * ((E - δ : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag, exp_diagonal_complex]
    have hRabs : R = |δ| := by simpa [R] using Real.sqrt_sq_eq_abs δ
    have hδne : δ ≠ 0 := fun h ↦ by simp [h] at hpos
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδne
    have hEplus : Complex.exp (-(I * (t : ℂ) * ((E : ℂ) + (δ : ℂ)))) =
        Complex.exp (-(I * (t : ℂ) * (E : ℂ))) *
          ((Real.cos (δ * t) : ℂ) - I * (Real.sin (δ * t) : ℂ)) := by
      rw [← complex_exp_negI_mul (δ * t), ← Complex.exp_add]; congr 1; push_cast; ring
    have hEminus : Complex.exp (-(I * (t : ℂ) * ((E : ℂ) - (δ : ℂ)))) =
        Complex.exp (-(I * (t : ℂ) * (E : ℂ))) *
          ((Real.cos (δ * t) : ℂ) + I * (Real.sin (δ * t) : ℂ)) := by
      have hp : Complex.exp (I * ((δ * t : ℝ) : ℂ)) =
          (Real.cos (δ * t) : ℂ) + I * (Real.sin (δ * t) : ℂ) := by
        rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
      rw [← hp, ← Complex.exp_add]; congr 1; push_cast; ring
    rcases le_or_gt 0 δ with hδ | hδ
    · have hReq : R = δ := hRabs.trans (abs_of_nonneg hδ)
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, ofReal_add, ofReal_sub,
          Fin.zero_eta, Fin.isValue, diagonal_apply_eq, cons_val_zero, ofReal_cos, ofReal_mul,
          ofReal_div, ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, smul_eq_mul,
          mul_one, twoStateMatrix_apply, ↓reduceIte, zero_add, hReq, hEplus]
        field_simp [hδc]
      · simp
      · simp
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, ofReal_add, ofReal_sub,
          Fin.mk_one, Fin.isValue, diagonal_apply_eq, cons_val_one, cons_val_fin_one, ofReal_cos,
          ofReal_mul, ofReal_div, ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq,
          smul_eq_mul, mul_one, twoStateMatrix_apply, one_ne_zero, ↓reduceIte, zero_sub,
          ofReal_neg, mul_neg, sub_neg_eq_add, hReq, hEminus]
        field_simp [hδc]
    · have hReq : R = -δ := hRabs.trans (abs_of_neg hδ)
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, ofReal_add, ofReal_sub,
          Fin.zero_eta, Fin.isValue, diagonal_apply_eq, cons_val_zero, ofReal_cos, ofReal_mul,
          ofReal_div, ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, smul_eq_mul,
          mul_one, twoStateMatrix_apply, ↓reduceIte, zero_add, hReq, neg_mul, Real.cos_neg,
          Real.sin_neg, hEplus]
        push_cast; field_simp [hδc]
      · simp
      · simp
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, ofReal_add, ofReal_sub,
          Fin.mk_one, Fin.isValue, diagonal_apply_eq, cons_val_one, cons_val_fin_one, ofReal_cos,
          ofReal_mul, ofReal_div, ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, one_apply_eq,
          smul_eq_mul, mul_one, twoStateMatrix_apply, one_ne_zero, ↓reduceIte, zero_sub,
          ofReal_neg, mul_neg, sub_neg_eq_add, hReq, Real.cos_neg, Real.sin_neg, hEminus]
        field_simp [hδc]
  · have hU : IsUnit (diagBasis δ off R) := isUnit_diagBasis hR_ne hoff
    have hinv := diagBasis_inv_eq (δ := δ) hR_ne hoff
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
    have hoffc : (off : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hoff
    have hR3 : (R : ℂ) ^ 3 = (R : ℂ) * ((δ : ℂ) ^ 2 + (off : ℂ) ^ 2) := by
      rw [show (R : ℂ) ^ 3 = (R : ℂ) * (R : ℂ) ^ 2 by ring, hsqc]
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![-I * (t : ℂ) * ((E + R : ℝ) : ℂ),
        -I * (t : ℂ) * ((E - R : ℝ) : ℂ)]
    have hconj : (-I * (t : ℂ)) • twoStateMatrix E δ off =
        diagBasis δ off R * D * (diagBasis δ off R)⁻¹ := by
      rw [hinv]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [D, diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hRc, hoffc]; ring_nf
      · simp [D, diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hRc, hoffc]; ring_nf; rw [hR3]; ring
      · simp [D, diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hRc, hoffc]; ring
      · simp [D, diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hRc, hoffc]; ring_nf
    rw [hconj, Matrix.exp_conj _ _ hU, exp_diagonal_complex, hinv]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, ofReal_add,
        ofReal_sub, Fin.zero_eta, Fin.isValue, ofReal_cos, ofReal_mul, ofReal_div, ofReal_sin,
        Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, smul_eq_mul, mul_one,
        twoStateMatrix_apply, ↓reduceIte, zero_add, Matrix.of_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        hcos_plus, hcos_minus]
      push_cast; field_simp [hRc, hoffc]; ring
    · simp only [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, ofReal_add,
        ofReal_sub, Fin.zero_eta, Fin.isValue, Fin.mk_one, ofReal_cos, ofReal_mul, ofReal_div,
        ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, Nat.reduceAdd, ne_eq, zero_ne_one,
        not_false_eq_true, one_apply_ne, smul_eq_mul, mul_zero, twoStateMatrix_apply, ↓reduceIte,
        one_ne_zero, zero_sub, mul_neg, Matrix.of_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_zero, hcos_plus, hcos_minus]
      push_cast; field_simp [hRc, hoffc]; ring_nf; rw [hsqc]; ring
    · simp only [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, ofReal_add,
        ofReal_sub, Fin.mk_one, Fin.isValue, Fin.zero_eta, ofReal_cos, ofReal_mul, ofReal_div,
        ofReal_sin, Matrix.smul_apply, Matrix.sub_apply, Nat.reduceAdd, ne_eq, one_ne_zero,
        not_false_eq_true, one_apply_ne, smul_eq_mul, mul_zero, twoStateMatrix_apply, ↓reduceIte,
        zero_sub, mul_neg, Matrix.of_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
        zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero,
        hcos_plus, hcos_minus]
      push_cast; field_simp [hRc, hoffc]; ring
    · simp only [diagBasis, diagBasisInv, Matrix.mul_apply, Fin.sum_univ_two, neg_mul, ofReal_add,
        ofReal_sub, Fin.mk_one, Fin.isValue, ofReal_cos, ofReal_mul, ofReal_div, ofReal_sin,
        Matrix.smul_apply, Matrix.sub_apply, one_apply_eq, smul_eq_mul, mul_one,
        twoStateMatrix_apply, one_ne_zero, ↓reduceIte, zero_sub, ofReal_neg, mul_neg,
        sub_neg_eq_add, Matrix.of_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero, hcos_plus, hcos_minus]
      push_cast; field_simp [hRc, hoffc]; ring

/-- Exact `twoStateEvolution` when `δ = 0` and `off = 0`. -/
theorem twoStateEvolution_zero (E t : ℝ) :
    twoStateEvolution E 0 0 t = ![Complex.exp (-I * (t : ℂ) * (E : ℂ)), 0] := by
  rw [twoStateEvolution_def]
  have hz : (-I * (t : ℂ)) • twoStateMatrix E 0 0 =
      Matrix.diagonal (fun _ : Fin 2 ↦ -I * (t : ℂ) * (E : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hz, exp_diagonal_complex]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact components of `twoStateEvolution E δ off t` when `0 < δ ^ 2 + off ^ 2`. -/
theorem twoStateEvolution_of_pos (E δ off t : ℝ) (hpos : 0 < δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    twoStateEvolution E δ off t =
      ![Complex.exp (-I * (t : ℂ) * (E : ℂ)) *
          ((Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)),
        Complex.exp (-I * (t : ℂ) * (E : ℂ)) *
          (-I * (((off / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ))] := by
  intro R
  rw [twoStateEvolution_def, twoStateMatrix_exp_of_pos E δ off t hpos]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Initial condition: `twoStateEvolution E δ off 0 = ![1, 0]`. -/
@[simp]
theorem twoStateEvolution_eval_zero (E δ off : ℝ) :
    twoStateEvolution E δ off 0 = ![1, 0] := by
  simp [twoStateEvolution_def, NormedSpace.exp_zero]

/-- Schrödinger ODE satisfied by `twoStateEvolution`:
`d/dt (twoStateEvolution E δ off t) = (-i) • (twoStateMatrix E δ off *ᵥ twoStateEvolution)`. -/
theorem hasDerivAt_twoStateEvolution (E δ off t : ℝ) :
    HasDerivAt (twoStateEvolution E δ off)
      ((-I) • (twoStateMatrix E δ off *ᵥ twoStateEvolution E δ off t)) t := by
  by_cases hpos : 0 < δ ^ 2 + off ^ 2
  · set R := Real.sqrt (δ ^ 2 + off ^ 2)
    have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hpos.le
    have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hfun : twoStateEvolution E δ off = fun s : ℝ ↦
        ![Complex.exp (-I * (s : ℂ) * (E : ℂ)) *
            ((Real.cos (R * s) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * s) : ℝ) : ℂ)),
          Complex.exp (-I * (s : ℂ) * (E : ℂ)) *
            (-I * (((off / R : ℝ) * Real.sin (R * s) : ℝ) : ℂ))] :=
      funext fun s ↦ twoStateEvolution_of_pos E δ off s hpos
    rw [hfun, hasDerivAt_pi]
    intro i
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * (s : ℂ) * (E : ℂ)))
        ((-I * (E : ℂ)) * Complex.exp (-I * (t : ℂ) * (E : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -I * (s : ℂ) * (E : ℂ)) (-I * (E : ℂ)) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I)).mul_const (E : ℂ)
      simpa [mul_comm] using hlin.cexp
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (R * s) : ℂ))
        ((-(R * Real.sin (R * t)) : ℝ) : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ Real.cos (R * s)) (-Real.sin (R * t) * R) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (R * t)).comp t ((hasDerivAt_id t).const_mul R)
      exact (Complex.ofRealCLM.hasDerivAt.scomp t hr).congr_deriv (by simp; ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (R * s) : ℂ))
        ((R * Real.cos (R * t) : ℝ) : ℂ) t := by
      have hr : HasDerivAt (fun s : ℝ ↦ Real.sin (R * s)) (Real.cos (R * t) * R) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (R * t)).comp t ((hasDerivAt_id t).const_mul R)
      exact (Complex.ofRealCLM.hasDerivAt.scomp t hr).congr_deriv (by simp; ring)
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_ne
    have hsqc : (R : ℂ) ^ 2 = (δ : ℂ) ^ 2 + (off : ℂ) ^ 2 := by exact_mod_cast hRsq
    fin_cases i
    · have hdf0 := hexp.mul (hcos.sub ((hsin.const_mul ((δ / R : ℝ) : ℂ)).const_mul I))
      have h0 : (fun s : ℝ ↦ Complex.exp (-I * (s : ℂ) * (E : ℂ)) *
          ((Real.cos (R * s) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * s) : ℝ) : ℂ))) =
          ((fun s : ℝ ↦ Complex.exp (-I * (s : ℂ) * (E : ℂ))) *
            ((fun s : ℝ ↦ (Real.cos (R * s) : ℂ)) -
              fun s : ℝ ↦ I * (((δ / R : ℝ) : ℂ) * (Real.sin (R * s) : ℂ)))) := by
        ext s; simp [Complex.ofReal_mul]
      rw [← h0] at hdf0
      refine hdf0.congr_deriv ?_
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, twoStateMatrix_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      push_cast; field_simp [hRc]; ring_nf; rw [hsqc]; simp only [Complex.I_sq]; ring
    · have hdf1 := hexp.mul ((hsin.const_mul ((off / R : ℝ) : ℂ)).const_mul (-I))
      have h1 : (fun s : ℝ ↦ Complex.exp (-I * (s : ℂ) * (E : ℂ)) *
          (-I * (((off / R : ℝ) * Real.sin (R * s) : ℝ) : ℂ))) =
          ((fun s : ℝ ↦ Complex.exp (-I * (s : ℂ) * (E : ℂ))) *
            fun s : ℝ ↦ (-I) * (((off / R : ℝ) : ℂ) * (Real.sin (R * s) : ℂ))) := by
        ext s; simp [Complex.ofReal_mul]
      rw [← h1] at hdf1
      refine hdf1.congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, twoStateMatrix_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      push_cast; field_simp [hRc]; ring
  · have hsum0 : δ ^ 2 + off ^ 2 = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    have hδ : δ = 0 := by nlinarith [sq_nonneg δ, sq_nonneg off]
    have hoff : off = 0 := by nlinarith [sq_nonneg δ, sq_nonneg off]
    subst hδ hoff
    have hfun : twoStateEvolution E 0 0 =
        fun s : ℝ ↦ ![Complex.exp (-I * (s : ℂ) * (E : ℂ)), 0] :=
      funext (twoStateEvolution_zero E)
    rw [hfun, hasDerivAt_pi]
    intro i
    fin_cases i
    · have hlin : HasDerivAt (fun s : ℝ ↦ -I * (s : ℂ) * (E : ℂ)) (-I * (E : ℂ)) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I)).mul_const (E : ℂ)
      refine hlin.cexp.congr_deriv ?_
      simp [Matrix.mulVec, dotProduct]; ring
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℂ)

/-- Dressed-state superposition formula: when `0 < δ ^ 2 + off ^ 2` with `R = √(δ ^ 2 + off ^ 2)`,
`twoStateEvolution E δ off t` equals the dressed-eigenstate time evolution
`(2 * R)⁻¹ • (exp (-i t (E + R)) • ![δ + R, off] - exp (-i t (E - R)) • ![δ - R, off])`. -/
theorem twoStateEvolution_eq_dressed_superposition (E δ off t : ℝ)
    (hpos : 0 < δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    twoStateEvolution E δ off t =
      ((1 / (2 * R : ℝ) : ℝ) : ℂ) •
        (Complex.exp (-I * (t : ℂ) * ((E + R : ℝ) : ℂ)) • ![(δ + R : ℂ), (off : ℂ)] -
         Complex.exp (-I * (t : ℂ) * ((E - R : ℝ) : ℂ)) • ![(δ - R : ℂ), (off : ℂ)]) := by
  intro R
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [twoStateEvolution_of_pos E δ off t hpos]
  have hplus : Complex.exp (-I * (t : ℂ) * ((E + R : ℝ) : ℂ)) =
      Complex.exp (-I * (t : ℂ) * (E : ℂ)) * Complex.exp (((-(R * t) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hminus : Complex.exp (-I * (t : ℂ) * ((E - R : ℝ) : ℂ)) =
      Complex.exp (-I * (t : ℂ) * (E : ℂ)) * Complex.exp (((R * t : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : Complex.exp (((-(R * t) : ℝ) : ℂ) * I) +
      Complex.exp (((R * t : ℝ) : ℂ) * I) = 2 * (Real.cos (R * t) : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin : Complex.exp (((-(R * t) : ℝ) : ℂ) * I) -
      Complex.exp (((R * t : ℝ) : ℂ) * I) = -2 * I * (Real.sin (R * t) : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hplus, hminus]
    have hre : Complex.exp (((-(R * t) : ℝ) : ℂ) * I) * (δ + R : ℂ) -
        Complex.exp (((R * t : ℝ) : ℂ) * I) * (δ - R : ℂ) =
        (R : ℂ) * (Complex.exp (((-(R * t) : ℝ) : ℂ) * I) +
          Complex.exp (((R * t : ℝ) : ℂ) * I)) +
        (δ : ℂ) * (Complex.exp (((-(R * t) : ℝ) : ℂ) * I) -
          Complex.exp (((R * t : ℝ) : ℂ) * I)) := by ring
    have hinner : ((Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)) =
        ((1 / (2 * R : ℝ) : ℝ) : ℂ) *
          (Complex.exp (((-(R * t) : ℝ) : ℂ) * I) * (δ + R : ℂ) -
           Complex.exp (((R * t : ℝ) : ℂ) * I) * (δ - R : ℂ)) := by
      rw [hre, hcos, hsin]; push_cast; field_simp [hR_ne]; ring
    dsimp; rw [hinner]; ring
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hplus, hminus]
    have hinner : (-I * (((off / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)) =
        ((1 / (2 * R : ℝ) : ℝ) : ℂ) *
          ((Complex.exp (((-(R * t) : ℝ) : ℂ) * I) -
            Complex.exp (((R * t : ℝ) : ℂ) * I)) * (off : ℂ)) := by
      rw [hsin]; push_cast; field_simp [hR_ne]
    dsimp; rw [hinner]; ring

/-- Exact two-level atomic inversion formula for `twoStateEvolution`:
`‖u₀(t)‖² - ‖u₁(t)‖² = (δ² + off² cos (2 R t)) / (δ² + off²)` when `0 < δ² + off²`. -/
theorem twoStateEvolution_atomicInversion (E δ off t : ℝ) (hpos : 0 < δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    ‖twoStateEvolution E δ off t 0‖ ^ 2 - ‖twoStateEvolution E δ off t 1‖ ^ 2 =
      (δ ^ 2 + off ^ 2 * Real.cos (2 * R * t)) / (δ ^ 2 + off ^ 2) := by
  intro R
  have hRsq : R ^ 2 = δ ^ 2 + off ^ 2 := Real.sq_sqrt hpos.le
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [twoStateEvolution_of_pos E δ off t hpos, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [norm_mul, norm_mul]
  have hexp_norm : ‖Complex.exp (-I * (t : ℂ) * (E : ℂ))‖ = 1 := by
    rw [show -I * (t : ℂ) * (E : ℂ) = ((-t * E : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h0_norm :
      ‖(Real.cos (R * t) : ℂ) - I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
        Real.cos (R * t) ^ 2 + (δ / R) ^ 2 * Real.sin (R * t) ^ 2 := by
    have hre : ((Real.cos (R * t) : ℂ) -
        I * (((δ / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)) =
        ((Real.cos (R * t) : ℝ) : ℂ) + (((-(δ / R * Real.sin (R * t)) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hre, Complex.sq_norm, Complex.normSq_add_mul_I]
    ring
  have h1_norm :
      ‖-I * (((off / R : ℝ) * Real.sin (R * t) : ℝ) : ℂ)‖ ^ 2 =
        (off / R) ^ 2 * Real.sin (R * t) ^ 2 := by
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexp_norm, one_mul, one_mul, h0_norm, h1_norm]
  have hcos2 : Real.cos (2 * R * t) = Real.cos (R * t) ^ 2 - Real.sin (R * t) ^ 2 := by
    rw [show 2 * R * t = 2 * (R * t) by ring, Real.cos_two_mul']
  have htrig : Real.sin (R * t) ^ 2 + Real.cos (R * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (R * t)
  rw [hcos2, show δ ^ 2 + off ^ 2 = R ^ 2 from hRsq.symm]
  field_simp [hR_ne]
  rw [hRsq]
  linear_combination δ ^ 2 * htrig

/-- Atomic inversion expectation value in `WithLp 2 (H₁ × H₂)` for the evolved two-level state
`twoStateLp u v (twoStateEvolution E δ off t)` with unit vectors `‖u‖ = 1`, `‖v‖ = 1`. -/
theorem twoStateLp_evolution_atomicInversion {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : H₁} {v : H₂} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (E δ off t : ℝ) (hpos : 0 < δ ^ 2 + off ^ 2) :
    let R := Real.sqrt (δ ^ 2 + off ^ 2)
    inner ℂ (twoStateLp u v (twoStateEvolution E δ off t))
        (sigma3Lp H₁ H₂ (twoStateLp u v (twoStateEvolution E δ off t))) =
      (((δ ^ 2 + off ^ 2 * Real.cos (2 * R * t)) / (δ ^ 2 + off ^ 2) : ℝ) : ℂ) := by
  rw [inner_sigma3Lp_twoStateLp hu hv, twoStateEvolution_atomicInversion E δ off t hpos]

/-- Atomic inversion expectation value in the trivial coupling-and-detuning case `δ = 0`,
`off = 0`. -/
theorem twoStateLp_evolution_atomicInversion_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {u : H₁} {v : H₂} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (E t : ℝ) :
    inner ℂ (twoStateLp u v (twoStateEvolution E 0 0 t))
        (sigma3Lp H₁ H₂ (twoStateLp u v (twoStateEvolution E 0 0 t))) = (1 : ℂ) := by
  rw [inner_sigma3Lp_twoStateLp hu hv, twoStateEvolution_zero]
  have hnorm : ‖Complex.exp (-I * (t : ℂ) * (E : ℂ))‖ = 1 := by
    rw [show -I * (t : ℂ) * (E : ℂ) = ((-t * E : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Matrix.cons_val_zero, Matrix.cons_val_one, hnorm]
  norm_num

/-- Generalized Rabi frequency `Ω = 2 √(δ² + off²)` for a two-level Jaynes–Cummings sector. -/
noncomputable def rabiFreq (δ off : ℝ) : ℝ :=
  2 * Real.sqrt (δ ^ 2 + off ^ 2)

/-- Defining equality for `rabiFreq`. -/
theorem rabiFreq_def (δ off : ℝ) : rabiFreq δ off = 2 * Real.sqrt (δ ^ 2 + off ^ 2) := by
  exact rabiFreq.eq_1 δ off

/-- Classical oscillation period `T_cl = 2π / Ω`. -/
noncomputable def classicalTime (Ω : ℝ) : ℝ :=
  2 * Real.pi / Ω

/-- Defining equality for `classicalTime`. -/
theorem classicalTime_def (Ω : ℝ) : classicalTime Ω = 2 * Real.pi / Ω := by
  exact classicalTime.eq_1 Ω

/-- Quantum revival time `T_rev = 2π / Ω'`. -/
noncomputable def revivalTime (dΩ : ℝ) : ℝ :=
  2 * Real.pi / dΩ

/-- Defining equality for `revivalTime`. -/
theorem revivalTime_def (dΩ : ℝ) : revivalTime dΩ = 2 * Real.pi / dΩ := by
  exact revivalTime.eq_1 dΩ

end Papers.arxiv_2610_39401
