module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Liouville Space, Lindblad Superoperators, and Hermitian Operator Bases

This module formalizes the Lindblad master equation superoperators, Liouville operator space with
the Hilbert--Schmidt inner product, orthonormal Hermitian matrix bases, superoperator matrix
representations, and column-major vectorization identities from `arXiv:2606.26477v1` (Sections
2--4).

## Main declarations

* `Papers.arxiv_2606_26477.liouvilleH`, `Papers.arxiv_2606_26477.liouvilleL`,
  `Papers.arxiv_2606_26477.liouvillian`: the Hamiltonian, dissipative Lindbladian, and total
  Liouville superoperators acting on finite-dimensional complex matrices.
* `Papers.arxiv_2606_26477.trace_liouvillian`,
  `Papers.arxiv_2606_26477.conjTranspose_liouvillian`,
  `Papers.arxiv_2606_26477.liouvillian_zero_rates`: trace annihilation, Hermiticity
  preservation, and reduction to the von Neumann generator when transition rates vanish.
* `Papers.arxiv_2606_26477.HermitianBasis`: finite orthonormal Hermitian basis of `Matrix κ κ ℂ`
  with respect to the Hilbert--Schmidt inner product, together with `expansion`, `coord`, and
  `superopMatrix`.
* `Papers.arxiv_2606_26477.vec_liouvilleH`, `Papers.arxiv_2606_26477.vec_liouvilleL`,
  `Papers.arxiv_2606_26477.erratum_vec_liouvilleL_paper_counterexample`:
  Kronecker-product column-major vectorization formulas for `liouvilleH` and `liouvilleL`, plus a
  counterexample to the transposed factor order printed in `eq:LLelementary`.

## Source correspondence

* Section 2 (`sec:liouvilleequation`): `eq:liouville01`, `eq:liouvilleHpart00`,
  `eq:liouvilleLpart00`, `eq:vonNeumann01`.
* Section 3 (`sec:liouvillespace`): `eq:matrixunitbasis01`, `eq:orthonormh00`, `eq:expansionA00`,
  `eq:rhoexpansion00`, `eq:orthonormalh00`.
* Section 4 (`sec:vectorization`): `eq:LHelementary`, repaired `eq:LLelementary`.

## Formalization Notes

* In `eq:LLelementary`, the paper writes the last Kronecker term as `A_k^* A_l^\top ⊗ I`; for
  column-major vectorization `vec (ρ * (A_kᴴ * A_l))`, the transposed factor is
  `(A_kᴴ * A_l)ᵀ = A_lᵀ * A_k^*`, so the corrected term is `((A l)ᵀ * (A k).map star) ⊗ₖ 1`
  (established in `vec_liouvilleL` and separated from the printed order in
  `erratum_vec_liouvilleL_paper_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace Kronecker Matrix.Norms.Frobenius

section Superoperators

variable {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]

/-- The Hamiltonian contribution `L_H(ρ) = -(i / ℏ) [H, ρ]` to the Liouville superoperator. -/
def liouvilleH (ℏ : ℝ) (H : Matrix κ κ ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun ρ := (-(Complex.I / (ℏ : ℂ))) • (H * ρ - ρ * H)
  map_add' ρ σ := by
    simp only [mul_add, add_mul]
    module
  map_smul' c ρ := by
    ext r s
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Pointwise evaluation of `liouvilleH`. -/
theorem liouvilleH_apply (ℏ : ℝ) (H ρ : Matrix κ κ ℂ) :
    liouvilleH ℏ H ρ = (-(Complex.I / (ℏ : ℂ))) • (H * ρ - ρ * H) := by
  rfl

/-- Definition of the Hamiltonian Liouville superoperator. -/
theorem liouvilleH_def (ℏ : ℝ) (H : Matrix κ κ ℂ) :
    liouvilleH ℏ H =
      { toFun := fun ρ ↦ (-(Complex.I / (ℏ : ℂ))) • (H * ρ - ρ * H)
        map_add' := fun ρ σ ↦ by simp only [mul_add, add_mul]; module
        map_smul' := fun c ρ ↦ by
          ext r s
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
            RingHom.id_apply, smul_eq_mul]
          ring } := by
  ext ρ r s
  rfl

/-- The dissipative Lindbladian contribution
`L_L(ρ) = (1/2) ∑ i j, γ i j • (2 A_j ρ A_iᴴ - {A_iᴴ A_j, ρ})` to the Liouville
superoperator. -/
def liouvilleL (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun ρ :=
    (1 / 2 : ℂ) • ∑ i, ∑ j, γ i j •
      ((2 : ℂ) • (A j * ρ * (A i)ᴴ) - ((A i)ᴴ * A j * ρ + ρ * ((A i)ᴴ * A j)))
  map_add' ρ σ := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]
    congr 1
    simp only [mul_add, add_mul, smul_add]
    abel
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub, smul_add,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Pointwise evaluation of `liouvilleL`. -/
theorem liouvilleL_apply (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) :
    liouvilleL γ A ρ =
      (1 / 2 : ℂ) • ∑ i, ∑ j, γ i j •
        ((2 : ℂ) • (A j * ρ * (A i)ᴴ) - ((A i)ᴴ * A j * ρ + ρ * ((A i)ᴴ * A j))) := by
  rfl

/-- Definition of the dissipative Lindblad superoperator. -/
theorem liouvilleL_def (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    liouvilleL γ A =
      { toFun := fun ρ ↦
          (1 / 2 : ℂ) • ∑ i, ∑ j, γ i j •
            ((2 : ℂ) • (A j * ρ * (A i)ᴴ) - ((A i)ᴴ * A j * ρ + ρ * ((A i)ᴴ * A j)))
        map_add' := fun ρ σ ↦ by
          rw [← smul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← smul_add]
          congr 1
          simp only [mul_add, add_mul, smul_add]
          abel
        map_smul' := fun c ρ ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub, smul_add,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ext r s
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring } := by
  ext ρ r s
  rfl

/-- The full Liouville superoperator `L = L_H + L_L`. -/
def liouvillian (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
  liouvilleH ℏ H + liouvilleL γ A

/-- Definition of the full Liouville superoperator as `L_H + L_L`. -/
theorem liouvillian_def (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) :
    liouvillian ℏ H γ A = liouvilleH ℏ H + liouvilleL γ A := by
  rfl

/-- Pointwise evaluation of `liouvillian`. -/
theorem liouvillian_apply (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ)
    (ρ : Matrix κ κ ℂ) :
    liouvillian ℏ H γ A ρ = liouvilleH ℏ H ρ + liouvilleL γ A ρ := by
  rfl

/-- When all transition rates `γ` vanish, the Lindbladian vanishes identically. -/
@[simp]
theorem liouvilleL_zero (A : μ → Matrix κ κ ℂ) :
    liouvilleL (0 : Matrix μ μ ℂ) A = 0 := by
  ext ρ r s
  simp [liouvilleL_apply]

/-- When all transition rates `γ` vanish, the Liouvillian reduces to the von Neumann
generator `liouvilleH`. -/
@[simp]
theorem liouvillian_zero_rates (ℏ : ℝ) (H : Matrix κ κ ℂ) (A : μ → Matrix κ κ ℂ) :
    liouvillian ℏ H (0 : Matrix μ μ ℂ) A = liouvilleH ℏ H := by
  simp [liouvillian_def]

/-- The Hamiltonian generator `liouvilleH` is traceless on every operator. -/
@[simp]
theorem trace_liouvilleH (ℏ : ℝ) (H ρ : Matrix κ κ ℂ) :
    (liouvilleH ℏ H ρ).trace = 0 := by
  simp [liouvilleH_apply, trace_mul_comm H ρ]

/-- The dissipative Lindbladian `liouvilleL` is traceless on every operator. -/
@[simp]
theorem trace_liouvilleL (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) :
    (liouvilleL γ A ρ).trace = 0 := by
  simp only [liouvilleL_apply, trace_smul, trace_sum, trace_sub, trace_add, smul_eq_mul]
  have hterm : ∀ i j : μ,
      (2 : ℂ) * (A j * ρ * (A i)ᴴ).trace -
        (((A i)ᴴ * A j * ρ).trace + (ρ * ((A i)ᴴ * A j)).trace) = 0 := by
    intro i j
    have h1 : (A j * ρ * (A i)ᴴ).trace = ((A i)ᴴ * A j * ρ).trace := by
      simpa [Matrix.mul_assoc] using Matrix.trace_mul_cycle (A j) ρ (A i)ᴴ
    have h2 : (ρ * ((A i)ᴴ * A j)).trace = ((A i)ᴴ * A j * ρ).trace :=
      Matrix.trace_mul_comm ρ ((A i)ᴴ * A j)
    rw [h1, h2]
    ring
  simp [hterm]

/-- The full Liouville superoperator `liouvillian` is traceless on every operator. -/
@[simp]
theorem trace_liouvillian (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ)
    (ρ : Matrix κ κ ℂ) :
    (liouvillian ℏ H γ A ρ).trace = 0 := by
  rw [liouvillian_apply, trace_add, trace_liouvilleH, trace_liouvilleL, add_zero]

/-- If `H` is Hermitian, then `liouvilleH ℏ H` commutes with conjugate transposition. -/
theorem conjTranspose_liouvilleH (ℏ : ℝ) {H : Matrix κ κ ℂ} (hH : H.IsHermitian)
    (ρ : Matrix κ κ ℂ) :
    (liouvilleH ℏ H ρ)ᴴ = liouvilleH ℏ H ρᴴ := by
  simp only [liouvilleH_apply, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    hH.eq, star_def, map_neg, map_div₀, conj_I, conj_ofReal]
  have hscal : -(-Complex.I / (ℏ : ℂ)) = Complex.I / (ℏ : ℂ) := by ring
  rw [hscal]
  module

/-- If `γ` is Hermitian, then `liouvilleL γ A` commutes with conjugate transposition. -/
theorem conjTranspose_liouvilleL {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian)
    (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) :
    (liouvilleL γ A ρ)ᴴ = liouvilleL γ A ρᴴ := by
  simp only [liouvilleL_apply, conjTranspose_smul, conjTranspose_sum, conjTranspose_sub,
    conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hγij : star (γ i j) = γ j i := hγ.apply j i
  have htwo : star (2 : ℂ) = (2 : ℂ) := by norm_num
  rw [hγij, htwo]
  simp only [Matrix.mul_assoc]
  module

/-- If `H` and `γ` are Hermitian, then `liouvillian` preserves Hermiticity (`L(ρ)ᴴ = L(ρᴴ)`). -/
theorem conjTranspose_liouvillian (ℏ : ℝ) {H : Matrix κ κ ℂ} (hH : H.IsHermitian)
    {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian) (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) :
    (liouvillian ℏ H γ A ρ)ᴴ = liouvillian ℏ H γ A ρᴴ := by
  rw [liouvillian_apply, conjTranspose_add, conjTranspose_liouvilleH ℏ hH,
    conjTranspose_liouvilleL hγ, liouvillian_apply]

end Superoperators

section HermitianBasisSec

/-- An orthonormal basis of Hermitian matrices on `κ × κ` with respect to the Hilbert--Schmidt
(Frobenius) inner product `⟪A, B⟫ = tr(Aᴴ * B)`. -/
@[ext]
structure HermitianBasis (κ ι : Type*) [Fintype κ] [Fintype ι] where
  /-- The basis operators `h_i ∈ M_κ(ℂ)`. -/
  op : ι → Matrix κ κ ℂ
  /-- Each basis element is Hermitian (`h_iᴴ = h_i`). -/
  isHermitian : ∀ i, (op i).IsHermitian
  /-- Unit normalization under the Hilbert--Schmidt product: `tr(h_i * h_i) = 1`. -/
  trace_mul_self : ∀ i, (op i * op i).trace = 1
  /-- Orthogonality under the Hilbert--Schmidt product: `tr(h_i * h_j) = 0` for `i ≠ j`. -/
  trace_mul_ne : ∀ {i j}, i ≠ j → (op i * op j).trace = 0
  /-- Dimension count matching `M_κ(ℂ)`. -/
  card_eq : Fintype.card ι = Fintype.card κ ^ 2

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

instance : CoeFun (HermitianBasis κ ι) (fun _ ↦ ι → Matrix κ κ ℂ) where
  coe b := b.op

/-- Each element `b i` of a `HermitianBasis` satisfies `(b i)ᴴ = b i`. -/
@[simp]
theorem HermitianBasis.conjTranspose_eq (b : HermitianBasis κ ι) (i : ι) :
    (b i)ᴴ = b i :=
  (b.isHermitian i).eq

/-- Orthonormality under the trace pairing: `tr(b i * b j) = δ_{i,j}`. -/
@[simp]
theorem HermitianBasis.trace_mul [DecidableEq ι] (b : HermitianBasis κ ι) (i j : ι) :
    (b i * b j).trace = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact b.trace_mul_self i
  · exact b.trace_mul_ne h

/-- The Frobenius inner product of two elements of a `HermitianBasis` is `δ_{i,j}`. -/
theorem HermitianBasis.inner_eq [DecidableEq ι] (b : HermitianBasis κ ι) (i j : ι) :
    ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, b.conjTranspose_eq i, b.trace_mul]

/-- The underlying family of a `HermitianBasis` is orthonormal in the Frobenius inner product. -/
theorem HermitianBasis.orthonormal (b : HermitianBasis κ ι) :
    Orthonormal ℂ (b : ι → Matrix κ κ ℂ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact b.inner_eq i j

private def matrixToFunLinearEquiv : Matrix κ κ ℂ ≃ₗ[ℂ] (κ × κ → ℂ) where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_matrix_frobenius :
    Module.finrank ℂ (Matrix κ κ ℂ) = Fintype.card κ ^ 2 := by
  rw [(matrixToFunLinearEquiv (κ := κ)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, sq]

/-- Any `HermitianBasis` is `ℂ`-linearly independent in `Matrix κ κ ℂ`. -/
theorem HermitianBasis.linearIndependent (b : HermitianBasis κ ι) :
    LinearIndependent ℂ (b : ι → Matrix κ κ ℂ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have htr : ((∑ j, c j • b j) * b i).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    b.trace_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  exact htr

private lemma hermitianBasis_span_top (b : HermitianBasis κ ι) :
    ⊤ ≤ Submodule.span ℂ (Set.range (b : ι → Matrix κ κ ℂ)) := by
  classical
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    have hfin : Fintype.card ι = Module.finrank ℂ (Matrix κ κ ℂ) :=
      b.card_eq.trans (finrank_matrix_frobenius (κ := κ)).symm
    have hsp := (basisOfLinearIndependentOfCardEqFinrank b.linearIndependent hfin).span_eq.ge
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank b.linearIndependent hfin] at hsp
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : Fintype.card κ ^ 2 = 0 := by
      rw [← b.card_eq, Fintype.card_eq_zero]
    have hκ0 : Fintype.card κ = 0 := by
      cases h : Fintype.card κ <;> simp_all
    have hempκ : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ0
    intro x _
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0]
    exact Submodule.zero_mem _

/-- The Mathlib `Module.Basis` associated with a `HermitianBasis`. -/
def HermitianBasis.toBasis (b : HermitianBasis κ ι) : Module.Basis ι ℂ (Matrix κ κ ℂ) :=
  Module.Basis.mk b.linearIndependent (hermitianBasis_span_top b)

/-- The coercion of `b.toBasis` equals `b`. -/
@[simp]
theorem HermitianBasis.coe_toBasis (b : HermitianBasis κ ι) (i : ι) :
    b.toBasis i = b i := by
  simp [HermitianBasis.toBasis]

/-- Expansion of any operator `O : Matrix κ κ ℂ` in the Hermitian basis:
`O = ∑ i, tr(O * b i) • b i` (Paper Eq. `eq:expansionA00`). -/
theorem HermitianBasis.expansion (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) :
    ∑ i, (O * b i).trace • b i = O := by
  classical
  have hrepr : ∑ i, (b.toBasis.repr O) i • b i = O := by
    simpa [HermitianBasis.coe_toBasis] using b.toBasis.sum_repr O
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrepr
  congr 1
  have htr : (O * b i).trace = ((∑ j, (b.toBasis.repr O) j • b j) * b i).trace := by
    conv_lhs => rw [← hrepr]
  rw [htr]
  simp [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, b.trace_mul]

/-- Alternate expansion ordering `∑ i, tr(b i * O) • b i = O`. -/
theorem HermitianBasis.expansion' (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) :
    ∑ i, (b i * O).trace • b i = O := by
  have h := b.expansion O
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  rw [Matrix.trace_mul_comm]

/-- Any `OrthonormalBasis ι ℂ (Matrix κ κ ℂ)` of Hermitian matrices gives a `HermitianBasis`. -/
def HermitianBasis.ofOrthonormalBasis
    (ob : OrthonormalBasis ι ℂ (Matrix κ κ ℂ)) (hHerm : ∀ i, (ob i).IsHermitian) :
    HermitianBasis κ ι where
  op := ob
  isHermitian := hHerm
  trace_mul_self i := by
    have hnorm : ‖ob i‖ = 1 := ob.orthonormal.1 i
    have hsq : (⟪ob i, ob i⟫_ℂ).re = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    have him : (⟪ob i, ob i⟫_ℂ).im = 0 := by
      simp
    have h1 : ⟪ob i, ob i⟫_ℂ = 1 := Complex.ext hsq him
    rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hHerm i).eq] at h1
  trace_mul_ne {i j} hij := by
    have horth := ob.orthonormal.2 hij
    dsimp only at horth
    rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hHerm i).eq] at horth
  card_eq := by
    classical
    have hinner : ∀ i j, (ob i * ob j).trace = if i = j then 1 else 0 := by
      intro i j
      rw [← (hHerm i).eq, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      exact orthonormal_iff_ite.mp ob.orthonormal i j
    have hli : LinearIndependent ℂ (ob : ι → Matrix κ κ ℂ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have htr : ((∑ j, c j • ob j) * ob i).trace = 0 := by
        rw [hc, Matrix.zero_mul, Matrix.trace_zero]
      simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
      exact htr
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (ob : ι → Matrix κ κ ℂ)) := by
      intro A _
      let E : Matrix κ κ ℂ := A - ∑ i, (A * ob i).trace • ob i
      have hE : ∀ j : ι, ⟪ob j, E⟫_ℂ = 0 := by
        intro j
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hHerm j).eq]
        simp only [E, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sum, Matrix.mul_smul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
        have hswap : ∀ i, (ob j * ob i).trace = if j = i then 1 else 0 := fun i ↦ hinner j i
        simp only [hswap, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Matrix.trace_mul_comm (ob j) A, sub_self]
      have hinnerE : ⟪E, E⟫_ℂ = 0 := by
        rw [← ob.sum_inner_mul_inner E E]
        simp [hE]
      have hsq0 : ∑ r, ∑ s, Complex.normSq (E r s) = 0 := by
        have hre := congrArg Complex.re hinnerE
        rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.zero_re] at hre
        simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add] at hre
        simpa [Complex.normSq_apply] using hre
      have hE0 : E = 0 := by
        ext r s
        have hrow : ∀ r ∈ Finset.univ, ∑ s, Complex.normSq (E r s) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsq0
        have hentry : ∀ s ∈ Finset.univ, Complex.normSq (E r s) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Complex.normSq_nonneg _).mp (hrow r (Finset.mem_univ r))
        exact Complex.normSq_eq_zero.mp (hentry s (Finset.mem_univ s))
      have hA : A = ∑ i, (A * ob i).trace • ob i := sub_eq_zero.mp hE0
      rw [hA]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let fb : Module.Basis ι ℂ (Matrix κ κ ℂ) := Module.Basis.mk hli hspan
    exact (Module.finrank_eq_card_basis fb).symm.trans (finrank_matrix_frobenius (κ := κ))

/-- Expansion coefficients (`coord b O i = tr(O * b i)`) of an operator `O` in basis `b`. -/
def HermitianBasis.coord (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) : ι → ℂ :=
  fun i ↦ (O * b i).trace

/-- Componentwise formula for `HermitianBasis.coord`. -/
@[simp]
theorem HermitianBasis.coord_apply (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) (i : ι) :
    b.coord O i = (O * b i).trace := by
  rfl

/-- Definitional formula for `HermitianBasis.coord`. -/
theorem HermitianBasis.coord_def (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) :
    b.coord O = fun i ↦ (O * b i).trace := by
  rfl

/-- `HermitianBasis.coord` as a `ℂ`-linear equivalence `Matrix κ κ ℂ ≃ₗ[ℂ] (ι → ℂ)`. -/
def HermitianBasis.coordEquiv (b : HermitianBasis κ ι) :
    Matrix κ κ ℂ ≃ₗ[ℂ] (ι → ℂ) where
  toFun := b.coord
  map_add' A B := by ext i; simp [add_mul, trace_add]
  map_smul' c A := by ext i; simp [Matrix.smul_mul, trace_smul]
  invFun v := ∑ i, v i • b i
  left_inv A := b.expansion A
  right_inv v := by
    ext i
    classical
    simp only [coord_apply, Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, b.trace_mul]
    simp

/-- Evaluation of `coordEquiv` on an operator `O`. -/
@[simp]
theorem HermitianBasis.coordEquiv_apply (b : HermitianBasis κ ι) (O : Matrix κ κ ℂ) :
    b.coordEquiv O = b.coord O := by
  rfl

/-- Inverse of `coordEquiv` reconstructs the matrix from its coherence coordinates. -/
@[simp]
theorem HermitianBasis.coordEquiv_symm_apply (b : HermitianBasis κ ι) (v : ι → ℂ) :
    b.coordEquiv.symm v = ∑ i, v i • b i := by
  rfl

/-- Extensionality via Hilbert--Schmidt projections onto a `HermitianBasis`. -/
theorem HermitianBasis.ext_trace_mul (b : HermitianBasis κ ι) {A B : Matrix κ κ ℂ}
    (h : ∀ i, (A * b i).trace = (B * b i).trace) : A = B := by
  have h1 : b.coord A = b.coord B := funext h
  exact b.coordEquiv.injective h1

/-- Completeness relation for the trace of a product:
`tr(A * B) = ∑ i, tr(A * b i) * tr(B * b i)`. -/
theorem HermitianBasis.trace_mul_eq_sum_trace (b : HermitianBasis κ ι) (A B : Matrix κ κ ℂ) :
    (A * B).trace = ∑ i, (A * b i).trace * (B * b i).trace := by
  conv_lhs => rw [← b.expansion A]
  simp only [Finset.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_mul_comm (b i) B]

/-- A Hermitian operator has real expansion coefficients in any `HermitianBasis`. -/
theorem HermitianBasis.coord_im_eq_zero_of_isHermitian (b : HermitianBasis κ ι)
    {O : Matrix κ κ ℂ} (hO : O.IsHermitian) (i : ι) :
    (b.coord O i).im = 0 := by
  have hconj : star ((O * b i).trace) = (O * b i).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hO.eq, b.conjTranspose_eq,
      Matrix.trace_mul_comm]
  rw [coord_apply]
  have him := congrArg Complex.im hconj
  simp only [star_def, conj_im] at him
  linarith

/-- Matrix representation `(S)_{i,j} = tr(b i * S(b j))` of a superoperator `S` in basis `b`
(Paper Eq. `eq:orthonormalh00`). -/
def HermitianBasis.superopMatrix (b : HermitianBasis κ ι)
    (S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ (b i * S (b j)).trace

/-- Entrywise formula `(b.superopMatrix S) i j = tr(b i * S(b j))`. -/
@[simp]
theorem HermitianBasis.superopMatrix_apply (b : HermitianBasis κ ι)
    (S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) (i j : ι) :
    b.superopMatrix S i j = (b i * S (b j)).trace := by
  rfl

/-- Definition of `superopMatrix`. -/
theorem HermitianBasis.superopMatrix_def (b : HermitianBasis κ ι)
    (S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    b.superopMatrix S = Matrix.of fun i j ↦ (b i * S (b j)).trace := by
  rfl

/-- Action of a superoperator on coordinates equals left multiplication by `superopMatrix`:
`b.superopMatrix S *ᵥ b.coord O = b.coord (S O)`. -/
theorem HermitianBasis.superopMatrix_mulVec_coord (b : HermitianBasis κ ι)
    (S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) (O : Matrix κ κ ℂ) :
    b.superopMatrix S *ᵥ b.coord O = b.coord (S O) := by
  ext i
  rw [mulVec, dotProduct, coord_apply]
  have hO : S O = ∑ j, b.coord O j • S (b j) := by
    conv_lhs => rw [← b.expansion O]
    simp [map_sum, map_smul, coord_apply]
  rw [hO, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [superopMatrix_apply, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (S (b j)) (b i), mul_comm]

/-- `superopMatrix` preserves the identity superoperator. -/
@[simp]
theorem HermitianBasis.superopMatrix_id [DecidableEq ι] (b : HermitianBasis κ ι) :
    b.superopMatrix LinearMap.id = 1 := by
  ext i j
  simp [b.trace_mul, Matrix.one_apply]

/-- `superopMatrix` respects superoperator addition. -/
@[simp]
theorem HermitianBasis.superopMatrix_add (b : HermitianBasis κ ι)
    (S T : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    b.superopMatrix (S + T) = b.superopMatrix S + b.superopMatrix T := by
  ext i j
  simp [mul_add, trace_add]

/-- `superopMatrix` respects scalar multiplication. -/
@[simp]
theorem HermitianBasis.superopMatrix_smul (b : HermitianBasis κ ι) (c : ℂ)
    (S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    b.superopMatrix (c • S) = c • b.superopMatrix S := by
  ext i j
  simp [Matrix.mul_smul, trace_smul]

/-- `superopMatrix` respects composition of superoperators:
`b.superopMatrix (S ∘ₗ T) = b.superopMatrix S * b.superopMatrix T`. -/
@[simp]
theorem HermitianBasis.superopMatrix_comp (b : HermitianBasis κ ι)
    (S T : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    b.superopMatrix (S ∘ₗ T) = b.superopMatrix S * b.superopMatrix T := by
  ext i j
  rw [superopMatrix_apply, LinearMap.comp_apply, Matrix.mul_apply]
  have hT : S (T (b j)) = ∑ k, b.superopMatrix T k j • S (b k) := by
    conv_lhs => rw [← b.expansion' (T (b j))]
    simp [map_sum, map_smul]
  rw [hT, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_smul, trace_smul, mul_comm]

/-- `superopMatrix` is injective: two superoperators with equal matrix representations coincide. -/
theorem HermitianBasis.superopMatrix_injective (b : HermitianBasis κ ι) :
    Function.Injective b.superopMatrix := by
  intro S T hST
  ext O : 1
  apply b.coordEquiv.injective
  have h1 := b.superopMatrix_mulVec_coord S O
  have h2 := b.superopMatrix_mulVec_coord T O
  rw [hST] at h1
  exact h1.symm.trans h2

/-- A Hermiticity-preserving superoperator has purely real matrix entries in `b`. -/
theorem HermitianBasis.superopMatrix_im_eq_zero (b : HermitianBasis κ ι)
    {S : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hS : ∀ j, (S (b j)).IsHermitian) (i j : ι) :
    (b.superopMatrix S i j).im = 0 := by
  rw [superopMatrix_apply, Matrix.trace_mul_comm]
  exact b.coord_im_eq_zero_of_isHermitian (hS j) i

/-- When `H` and `γ` are Hermitian, the matrix representation of the full Liouvillian in any
orthonormal Hermitian basis has purely real entries. -/
theorem HermitianBasis.superopMatrix_liouvillian_im_eq_zero [DecidableEq κ] {μ : Type*} [Fintype μ]
    (b : HermitianBasis κ ι) (ℏ : ℝ) {H : Matrix κ κ ℂ} (hH : H.IsHermitian)
    {γ : Matrix μ μ ℂ} (hγ : γ.IsHermitian) (A : μ → Matrix κ κ ℂ) (i j : ι) :
    (b.superopMatrix (liouvillian ℏ H γ A) i j).im = 0 := by
  refine b.superopMatrix_im_eq_zero (fun k ↦ ?_) i j
  rw [Matrix.IsHermitian, conjTranspose_liouvillian ℏ hH hγ, b.conjTranspose_eq]

end HermitianBasisSec

section MatrixUnits

variable {κ : Type*} [DecidableEq κ]

/-- Matrix-unit basis `e_{i,j} = |i⟩⟨j|` for `Matrix κ κ ℂ` (Paper Eq. `eq:matrixunitbasis01`). -/
def matrixUnit (i j : κ) : Matrix κ κ ℂ :=
  Matrix.single i j 1

/-- Definitional expansion of `matrixUnit`. -/
theorem matrixUnit_def (i j : κ) : matrixUnit i j = Matrix.single i j (1 : ℂ) := by
  rfl

/-- Entrywise evaluation of `matrixUnit`. -/
@[simp]
theorem matrixUnit_apply (i j r s : κ) :
    matrixUnit i j r s = if i = r ∧ j = s then 1 else 0 := by
  rfl

/-- Hilbert--Schmidt orthonormality of matrix units: `tr(e_{i,j}ᴴ * e_{k,l}) = δ_{(i,j),(k,l)}`. -/
@[simp]
theorem trace_conjTranspose_matrixUnit_mul [Fintype κ] (i j k l : κ) :
    ((matrixUnit i j)ᴴ * matrixUnit k l).trace = if i = k ∧ j = l then 1 else 0 := by
  have hmul : (matrixUnit i j)ᴴ * matrixUnit k l =
      if i = k then Matrix.single j l (1 : ℂ) else 0 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matrixUnit_apply]
    split_ifs with hik
    · subst hik
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.single_apply, true_and, apply_ite star, star_one, star_zero]
        by_cases hjr : j = r <;> by_cases hls : l = s <;> simp [hjr, hls]
      · intro a _ hai
        have hia : ¬i = a := fun h ↦ hai h.symm
        simp [hia]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hai : i = a
      · subst hai; simp [Ne.symm hik]
      · simp [hai]
  rw [hmul]
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik hjl
    simp [Matrix.trace]
  · simp [hik, hjl, Matrix.trace]
  · simp [hik, Matrix.trace]
  · simp [hik, Matrix.trace]

/-- Projection of `ρ` onto the matrix-unit basis equals column-major vectorization `ρ.vec`. -/
theorem trace_conjTranspose_matrixUnit_mul_eq_vec [Fintype κ] (ρ : Matrix κ κ ℂ) (i j : κ) :
    ((matrixUnit i j)ᴴ * ρ).trace = ρ.vec (j, i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixUnit_apply, Matrix.vec]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      have hia : ¬i = a := fun h ↦ hai h.symm
      simp [hia]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))
  · intro b _ hbj
    have hjb : ¬j = b := fun h ↦ hbj h.symm
    simp [hjb]
  · intro hj
    exact False.elim (hj (Finset.mem_univ _))

end MatrixUnits

section Vectorization

variable {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]

/-- Column-major vectorization of the Hamiltonian Liouville superoperator (Paper Eq.
`eq:LHelementary`): `vec (L_H ρ) = (-(i / ℏ) • (1 ⊗ₖ H - Hᵀ ⊗ₖ 1)) *ᵥ vec ρ`. -/
theorem vec_liouvilleH (ℏ : ℝ) (H ρ : Matrix κ κ ℂ) :
    (liouvilleH ℏ H ρ).vec =
      ((-(Complex.I / (ℏ : ℂ))) • ((1 : Matrix κ κ ℂ) ⊗ₖ H - Hᵀ ⊗ₖ (1 : Matrix κ κ ℂ))) *ᵥ
        ρ.vec := by
  rw [liouvilleH_apply, Matrix.vec_smul, Matrix.vec_sub, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.one_mul, Matrix.mul_one]

/-- Column-major vectorization of the dissipative Lindbladian (repaired Paper Eq.
`eq:LLelementary`): `vec (L_L ρ)` equals
`(1/2 • ∑ k l, γ k l • (2 • A_k^* ⊗ₖ A_l - 1 ⊗ₖ (A_kᴴ A_l) - (A_lᵀ A_k^*) ⊗ₖ 1)) *ᵥ vec ρ`. -/
theorem vec_liouvilleL (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ) (ρ : Matrix κ κ ℂ) :
    (liouvilleL γ A ρ).vec =
      ((1 / 2 : ℂ) • ∑ k, ∑ l, γ k l •
        ((2 : ℂ) • ((A k).map star ⊗ₖ A l) -
          (1 : Matrix κ κ ℂ) ⊗ₖ ((A k)ᴴ * A l) -
          (((A l)ᵀ * (A k).map star) ⊗ₖ (1 : Matrix κ κ ℂ)))) *ᵥ ρ.vec := by
  rw [liouvilleL_apply, Matrix.vec_smul, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.vec_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.sum_mulVec, Matrix.vec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vec_smul]
  congr 1
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.vec_sub, Matrix.vec_add,
    Matrix.vec_smul]
  have hstar : ((A k).map star)ᵀ = (A k)ᴴ := by
    ext r s
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hprod : ((A l)ᵀ * (A k).map star)ᵀ = (A k)ᴴ * A l := by
    rw [Matrix.transpose_mul, hstar, Matrix.transpose_transpose]
  rw [hstar, hprod]
  simp only [Matrix.mul_assoc]
  abel

/-- Column-major vectorization of the full Liouville superoperator `L = L_H + L_L`. -/
theorem vec_liouvillian (ℏ : ℝ) (H : Matrix κ κ ℂ) (γ : Matrix μ μ ℂ) (A : μ → Matrix κ κ ℂ)
    (ρ : Matrix κ κ ℂ) :
    (liouvillian ℏ H γ A ρ).vec =
      ((-(Complex.I / (ℏ : ℂ))) • ((1 : Matrix κ κ ℂ) ⊗ₖ H - Hᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) +
        (1 / 2 : ℂ) • ∑ k, ∑ l, γ k l •
          ((2 : ℂ) • ((A k).map star ⊗ₖ A l) -
            (1 : Matrix κ κ ℂ) ⊗ₖ ((A k)ᴴ * A l) -
            (((A l)ᵀ * (A k).map star) ⊗ₖ (1 : Matrix κ κ ℂ)))) *ᵥ ρ.vec := by
  rw [liouvillian_apply, Matrix.vec_add, Matrix.add_mulVec, vec_liouvilleH, vec_liouvilleL]

section VecErratum

open scoped ComplexOrder

/-- Counterexample to the literal factor order `A_k^* A_l^\top ⊗ I` printed in `eq:LLelementary`
on `M_2(ℂ)` (`κ = Fin 2`, `μ = Fin 1`): for the positive semidefinite rate matrix `γ = I_1`,
orthonormal jump operator `A 0 = E_{01}`, and density matrix `ρ = (1/2) I_2`, the printed
Kronecker operator differs from `(liouvilleL γ A ρ).vec` at `(1, 1)`. -/
theorem erratum_vec_liouvilleL_paper_counterexample :
    ∃ (γ : Matrix (Fin 1) (Fin 1) ℂ) (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      γ.IsHermitian ∧ γ.PosSemidef ∧
      (∀ i j, ((A i)ᴴ * A j).trace = if i = j then 1 else 0) ∧
      ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (liouvilleL γ A ρ).vec ≠
        ((1 / 2 : ℂ) • ∑ k, ∑ l, γ k l •
          ((2 : ℂ) • ((A k).map star ⊗ₖ A l) -
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((A k)ᴴ * A l) -
            (((A k).map star * (A l)ᵀ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))) *ᵥ ρ.vec := by
  let γ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.single 0 1 1
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1
  have hρ_psd : ρ.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hρ_tr : ρ.trace = 1 := by
    simp only [ρ, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨γ, A, ρ, Matrix.isHermitian_one, Matrix.PosSemidef.one, ?_, hρ_psd.isHermitian,
    hρ_psd, hρ_tr, ?_⟩
  · intro i j
    fin_cases i; fin_cases j
    simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h11 := congrFun h (1, 1)
    simp only [liouvilleL_apply, Matrix.vec, Matrix.mulVec_apply, dotProduct,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Complex.real_smul, γ, A, ρ] at h11
    norm_num at h11

end VecErratum

end Vectorization

end Papers.arxiv_2606_26477
