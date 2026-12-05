module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madalina Erascu, Johannes Middeke,
   "Automatic Generation of Polynomial Symmetry Breaking Constraints", arXiv:2602.08297,
   https://arxiv.org/abs/2602.08297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Polynomial Symmetry Breaking Constraints

This module formalizes the foundational definitions from Section 2 of Erascu and Middeke,
*Automatic Generation of Polynomial Symmetry Breaking Constraints* (`arXiv:2602.08297`):

- The group $\Pi_n \le \mathcal{O}_n(\mathbb{R})$ of $n \times n$ permutation matrices
  (`permMatrixGroup`), with $M_\tau$ satisfying $M_\tau e_{\tau(i)} = e_i$
  (`permMatrix_mulVec_single`).
- Matrix substitution $h(Px)$ and polynomial symmetry breakers $h(Px) - h(x)$ in
  $\mathbb{R}[x_1, \dots, x_n]$ (`substMatrix`, `polySymmetryBreaker`).
- Integer programming problems `(IP)` (`IntegerProgram`), feasibility (`IsFeasible`),
  optimality (`IsOptimal`), symmetries and the symmetry group $G$ (`IsSymmetry`,
  `symmetryGroup`), symmetry breakers (`IsSymmetryBreaker`), and constrained problems `(IP')`
  (`IsOptimalWithConstraint`).
- Fundamental regions with respect to a finite subgroup $G \le \mathcal{O}_n(\mathbb{R})$
  (`IsFundamentalRegion`, following Grove and Benson, Chpt. 3).
-/

public section

namespace Papers.arxiv_2602_08297

open Matrix MvPolynomial

/-! ### Permutation Matrices inside the Orthogonal Group -/

/-- A permutation matrix `σ.permMatrix ℝ` viewed as an element of
`Matrix.orthogonalGroup (Fin n) ℝ`, matching `M_σ e_{σ(i)} = e_i` (`main.tex:795-796`). -/
def permMatrixOrthogonal {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- Underlying matrix coercion of `permMatrixOrthogonal`. -/
@[simp]
theorem permMatrixOrthogonal_coe {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrixOrthogonal σ : Matrix (Fin n) (Fin n) ℝ) = σ.permMatrix ℝ := by
  rfl

/-- `permMatrixOrthogonal 1` is the identity element of `O_n(ℝ)`. -/
@[simp]
theorem permMatrixOrthogonal_one {n : ℕ} :
    permMatrixOrthogonal (1 : Equiv.Perm (Fin n)) = 1 :=
  Subtype.ext Matrix.permMatrix_one

/-- Anti-multiplicativity of `permMatrixOrthogonal` (matching `Matrix.permMatrix_mul`). -/
theorem permMatrixOrthogonal_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrixOrthogonal (σ * τ) = permMatrixOrthogonal τ * permMatrixOrthogonal σ :=
  Subtype.ext (Matrix.permMatrix_mul σ τ)

/-- Inverse of `permMatrixOrthogonal σ`. -/
@[simp]
theorem permMatrixOrthogonal_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrixOrthogonal σ)⁻¹ = permMatrixOrthogonal σ⁻¹ := by
  apply Subtype.ext
  change star (σ.permMatrix ℝ) = (σ⁻¹).permMatrix ℝ
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]

/-- Injectivity of `permMatrixOrthogonal`. -/
theorem permMatrixOrthogonal_injective (n : ℕ) :
    Function.Injective (permMatrixOrthogonal (n := n)) := by
  intro σ τ h
  have hmat : σ.permMatrix ℝ = τ.permMatrix ℝ := congrArg Subtype.val h
  refine Equiv.ext fun i ↦ ?_
  have hrow : (σ.permMatrix ℝ) i (σ i) = (τ.permMatrix ℝ) i (σ i) :=
    congrFun (congrFun hmat i) (σ i)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ↓reduceIte] at hrow
  by_cases hEq : τ i = σ i
  · exact hEq.symm
  · rw [ite_eq_right hEq] at hrow
    exact absurd hrow one_ne_zero

/-- The canonical basis action `M_τ e_{τ(i)} = e_i` defining permutation matrices in
`arXiv:2602.08297`, Section 3.3 (`main.tex:795-796`). -/
theorem permMatrix_mulVec_single {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    τ.permMatrix ℝ *ᵥ Pi.single (τ i) (1 : ℝ) = Pi.single i 1 := by
  rw [Matrix.permMatrix_mulVec]
  ext j
  simp only [Function.comp_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]

/-- The injective group homomorphism `Equiv.Perm (Fin n) →* Matrix.orthogonalGroup (Fin n) ℝ`
sending `σ` to `(σ⁻¹).permMatrix ℝ`. -/
def permMatrixOrthogonalHom (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun σ := permMatrixOrthogonal σ⁻¹
  map_one' := by simp
  map_mul' σ τ := by rw [_root_.mul_inv_rev, permMatrixOrthogonal_mul]

/-- Evaluation of `permMatrixOrthogonalHom`. -/
theorem permMatrixOrthogonalHom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrixOrthogonalHom n σ = permMatrixOrthogonal σ⁻¹ := by
  rfl

/-- Injectivity of `permMatrixOrthogonalHom`. -/
theorem permMatrixOrthogonalHom_injective (n : ℕ) :
    Function.Injective (permMatrixOrthogonalHom n) := by
  intro σ τ h
  exact inv_injective (permMatrixOrthogonal_injective n h)

/-- The subgroup `Π_n ≤ O_n(ℝ)` of all `n × n` permutation matrices (`main.tex:466-468`). -/
def permMatrixGroup (n : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (permMatrixOrthogonalHom n).range

/-- Characterization of membership in `permMatrixGroup n`. -/
theorem mem_permMatrixGroup_iff {n : ℕ} {P : Matrix.orthogonalGroup (Fin n) ℝ} :
    P ∈ permMatrixGroup n ↔ ∃ σ : Equiv.Perm (Fin n),
      (P : Matrix (Fin n) (Fin n) ℝ) = σ.permMatrix ℝ := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ⁻¹, rfl⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, Subtype.ext ?_⟩
    simpa [permMatrixOrthogonalHom_apply] using hσ.symm

/-- Every `permMatrixOrthogonal σ` belongs to `permMatrixGroup n`. -/
theorem permMatrixOrthogonal_mem_permMatrixGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrixOrthogonal σ ∈ permMatrixGroup n :=
  mem_permMatrixGroup_iff.mpr ⟨σ, rfl⟩

/-- The group isomorphism `S_n ≃* Π_n`. -/
noncomputable def permMatrixGroupEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃* permMatrixGroup n :=
  MulEquiv.ofBijective (permMatrixOrthogonalHom n).rangeRestrict
    ⟨fun _ _ h ↦ permMatrixOrthogonalHom_injective n (congrArg Subtype.val h),
     (permMatrixOrthogonalHom n).rangeRestrict_surjective⟩

noncomputable instance instFintypePermMatrixGroup (n : ℕ) : Fintype (permMatrixGroup n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (permMatrixGroupEquiv n).toEquiv

/-- The permutation matrix group `Π_n` has cardinality `n!`. -/
theorem card_permMatrixGroup (n : ℕ) :
    Fintype.card (permMatrixGroup n) = n.factorial := by
  rw [← Fintype.card_congr (permMatrixGroupEquiv n).toEquiv, Fintype.card_perm, Fintype.card_fin]

/-- A permutation matrix preserves membership in `U^n`. -/
theorem permMatrix_mulVec_mem_domain {n : ℕ} {P : Matrix.orthogonalGroup (Fin n) ℝ}
    (hP : P ∈ permMatrixGroup n) {U : Finset ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ U) :
    ∀ i, ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ∈ U := by
  rcases mem_permMatrixGroup_iff.mp hP with ⟨σ, hσ⟩
  intro i
  rw [hσ, Matrix.permMatrix_mulVec]
  exact hx (σ i)

/-- Left multiplication by a permutation matrix preserves componentwise nonnegativity. -/
theorem permMatrix_mulVec_nonneg_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    (0 : Fin n → ℝ) ≤ σ.permMatrix ℝ *ᵥ v ↔ (0 : Fin n → ℝ) ≤ v := by
  rw [Matrix.permMatrix_mulVec]
  constructor
  · intro h i
    simpa [Function.comp_apply] using h (σ⁻¹ i)
  · intro h i
    exact h (σ i)

/-- Left multiplication by a permutation matrix preserves componentwise equality with a
constant vector. -/
theorem permMatrix_mulVec_eq_const_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : ℝ) (v : Fin n → ℝ) :
    σ.permMatrix ℝ *ᵥ v = Function.const (Fin n) c ↔ v = Function.const (Fin n) c := by
  rw [Matrix.permMatrix_mulVec]
  constructor
  · intro h
    ext i
    have hi := congrFun h (σ⁻¹ i)
    simpa [Function.comp_apply, Function.const_apply] using hi
  · intro h
    ext i
    simp [Function.comp_apply, h, Function.const_apply]

/-- Orthogonal matrices act invertibly on `Fin n → ℝ` via `mulVec`. -/
theorem orthogonal_mulVec_inv_mulVec {n : ℕ} (P : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec]
  have hmul : (P : Matrix (Fin n) (Fin n) ℝ) *
      ((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    exact congrArg Subtype.val (mul_inv_cancel P)
  rw [hmul, Matrix.one_mulVec]

/-- Orthogonal matrices act invertibly on `Fin n → ℝ` on the left via `mulVec`. -/
theorem orthogonal_inv_mulVec_mulVec {n : ℕ} (P : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
      ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec]
  have hmul : ((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (P : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel P)
  rw [hmul, Matrix.one_mulVec]

/-- Matrix multiplication of orthogonal matrices corresponds to composition of `mulVec`. -/
private theorem orthogonal_mul_mulVec {n : ℕ} (P Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ((P * Q : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x =
      (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  rw [Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec]

/-! ### Polynomial Substitution and Polynomial Symmetry Breakers -/

/-- The polynomial `h(Px) ∈ ℝ[x₁, ..., xₙ]` obtained by substituting linear forms `(Px)_i` for
variables `x_i` (`main.tex:509-514`). -/
noncomputable def substMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin n, MvPolynomial.C (P i j) * MvPolynomial.X j

/-- Evaluating `substMatrix P h` at `x` equals evaluating `h` at `P *ᵥ x`. -/
@[simp]
theorem eval_substMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (substMatrix P h) = MvPolynomial.eval (P *ᵥ x) h := by
  rw [substMatrix]
  induction h using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [hp, Matrix.mulVec, dotProduct]

/-- For a permutation matrix `σ.permMatrix ℝ`, `substMatrix` coincides with variable renaming
`MvPolynomial.rename σ`. -/
theorem substMatrix_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : MvPolynomial (Fin n) ℝ) :
    substMatrix (σ.permMatrix ℝ) h = MvPolynomial.rename σ h := by
  have hX : ∀ i : Fin n,
      (∑ j : Fin n, MvPolynomial.C ((σ.permMatrix ℝ) i j) * MvPolynomial.X j :
        MvPolynomial (Fin n) ℝ) = MvPolynomial.X (σ i) := by
    intro i
    rw [Finset.sum_eq_single (σ i)]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro j _ hj
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hj.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [substMatrix, MvPolynomial.rename_eq_aeval]
  have hfun : (fun i : Fin n ↦ ∑ j : Fin n,
      MvPolynomial.C ((σ.permMatrix ℝ) i j) * MvPolynomial.X j) =
      (MvPolynomial.X ∘ σ) := funext hX
  rw [hfun]

/-- The polynomial symmetry breaker `h(Px) - h(x) ∈ ℝ[x₁, ..., xₙ]` (`main.tex:523`). -/
noncomputable def polySymmetryBreaker {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  substMatrix P h - h

/-- Formula for `polySymmetryBreaker` as the difference `substMatrix P h - h`. -/
theorem polySymmetryBreaker_eq_sub {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) :
    polySymmetryBreaker P h = substMatrix P h - h := by
  rfl

/-- Evaluating `polySymmetryBreaker P h` at `x` gives `h(Px) - h(x)`. -/
@[simp]
theorem eval_polySymmetryBreaker {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (polySymmetryBreaker P h) =
      MvPolynomial.eval (P *ᵥ x) h - MvPolynomial.eval x h := by
  simp [polySymmetryBreaker]

/-! ### Integer Programming Problem `(IP)`, Symmetries, and Symmetry Breakers -/

/-- An integer programming problem `(IP)` as formulated in `arXiv:2602.08297`, equation `(IP)`
(`main.tex:428-443`): minimize `f(x)` subject to `A x ≥ b` and `x ∈ U^n`, where `f ∈ ℝ[x]`,
`A ∈ ℝ^{m × n}`, `b ∈ ℝ^m`, and `U ⊂ ℝ` is a finite set. -/
@[ext]
structure IntegerProgram (m n : ℕ) where
  /-- The polynomial objective function `f ∈ ℝ[x₁, ..., xₙ]`. -/
  objective : MvPolynomial (Fin n) ℝ
  /-- The linear constraint matrix `A ∈ ℝ^{m × n}`. -/
  constraintMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- The linear constraint lower-bound vector `b ∈ ℝ^m`. -/
  constraintRhs : Fin m → ℝ
  /-- The finite decision-variable domain `U ⊂ ℝ`. -/
  domain : Finset ℝ

namespace IntegerProgram

/-- A vector `x ∈ ℝ^n` is feasible for `(IP)` if `x ∈ U^n` and `A x ≥ b`. -/
def IsFeasible {m n : ℕ} (ip : IntegerProgram m n) (x : Fin n → ℝ) : Prop :=
  (∀ i, x i ∈ ip.domain) ∧ ip.constraintRhs ≤ ip.constraintMatrix *ᵥ x

/-- Characterization of `IntegerProgram.IsFeasible`. -/
theorem isFeasible_iff {m n : ℕ} (ip : IntegerProgram m n) (x : Fin n → ℝ) :
    ip.IsFeasible x ↔ (∀ i, x i ∈ ip.domain) ∧ ip.constraintRhs ≤ ip.constraintMatrix *ᵥ x := by
  rfl

/-- A vector `x* ∈ ℝ^n` is an optimal solution of `(IP)` if it is feasible and minimizes `f`
over all feasible vectors. -/
def IsOptimal {m n : ℕ} (ip : IntegerProgram m n) (x : Fin n → ℝ) : Prop :=
  ip.IsFeasible x ∧
    ∀ y, ip.IsFeasible y → MvPolynomial.eval x ip.objective ≤ MvPolynomial.eval y ip.objective

/-- Characterization of `IntegerProgram.IsOptimal`. -/
theorem isOptimal_iff {m n : ℕ} (ip : IntegerProgram m n) (x : Fin n → ℝ) :
    ip.IsOptimal x ↔ ip.IsFeasible x ∧
      ∀ y, ip.IsFeasible y →
        MvPolynomial.eval x ip.objective ≤ MvPolynomial.eval y ip.objective := by
  rfl

/-- Every feasible integer program `(IP)` has an optimal solution, because `U^n` is finite. -/
theorem exists_isOptimal_of_exists_isFeasible {m n : ℕ} (ip : IntegerProgram m n)
    (hfeas : ∃ x, ip.IsFeasible x) : ∃ x, ip.IsOptimal x := by
  classical
  let domSet : Finset (Fin n → ℝ) := Fintype.piFinset fun _ : Fin n ↦ ip.domain
  let feasSet : Finset (Fin n → ℝ) :=
    domSet.filter fun x ↦ ip.constraintRhs ≤ ip.constraintMatrix *ᵥ x
  have hne : feasSet.Nonempty := by
    rcases hfeas with ⟨x, hxdom, hxcon⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, hxcon⟩⟩
    exact Fintype.mem_piFinset.mpr hxdom
  obtain ⟨x, hxmem, hxmin⟩ :=
    Finset.exists_min_image feasSet (fun y ↦ MvPolynomial.eval y ip.objective) hne
  rcases Finset.mem_filter.mp hxmem with ⟨hxdom, hxcon⟩
  refine ⟨x, ⟨Fintype.mem_piFinset.mp hxdom, hxcon⟩, ?_⟩
  intro y ⟨hydom, hycon⟩
  exact hxmin y (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hydom, hycon⟩)

/-- Definition (Symmetry) (`main.tex:458-464`): an `n × n` permutation matrix `P` is a symmetry of
`(IP)` if `f(P x) = f(x)` and `A (P x) ≥ b ↔ A x ≥ b` for all `x ∈ U^n`. -/
def IsSymmetry {m n : ℕ} (ip : IntegerProgram m n)
    (P : Matrix.orthogonalGroup (Fin n) ℝ) : Prop :=
  P ∈ permMatrixGroup n ∧
    ∀ x : Fin n → ℝ, (∀ i, x i ∈ ip.domain) →
      MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ip.objective =
        MvPolynomial.eval x ip.objective ∧
      (ip.constraintRhs ≤ ip.constraintMatrix *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ↔
        ip.constraintRhs ≤ ip.constraintMatrix *ᵥ x)

/-- Characterization of `IntegerProgram.IsSymmetry`. -/
theorem isSymmetry_iff {m n : ℕ} (ip : IntegerProgram m n)
    (P : Matrix.orthogonalGroup (Fin n) ℝ) :
    ip.IsSymmetry P ↔ P ∈ permMatrixGroup n ∧
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ ip.domain) →
        MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ip.objective =
          MvPolynomial.eval x ip.objective ∧
        (ip.constraintRhs ≤ ip.constraintMatrix *ᵥ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ↔
          ip.constraintRhs ≤ ip.constraintMatrix *ᵥ x) := by
  rfl

/-- The symmetry group `G` of `(IP)` as a subgroup of `Matrix.orthogonalGroup (Fin n) ℝ`
(`main.tex:461-464`). -/
def symmetryGroup {m n : ℕ} (ip : IntegerProgram m n) :
    Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := {P | ip.IsSymmetry P}
  one_mem' := by
    refine ⟨(permMatrixGroup n).one_mem, fun x _ ↦ ?_⟩
    simp
  mul_mem' := by
    intro P Q hP hQ
    refine ⟨(permMatrixGroup n).mul_mem hP.1 hQ.1, fun x hx ↦ ?_⟩
    have hQx : ∀ i, ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ∈ ip.domain :=
      permMatrix_mulVec_mem_domain hQ.1 hx
    rw [orthogonal_mul_mulVec]
    have h1 := hP.2 ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) hQx
    have h2 := hQ.2 x hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  inv_mem' := by
    intro P hP
    have hPinv : P⁻¹ ∈ permMatrixGroup n := (permMatrixGroup n).inv_mem hP.1
    refine ⟨hPinv, fun x hx ↦ ?_⟩
    have hPx : ∀ i, (((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i ∈ ip.domain :=
      permMatrix_mulVec_mem_domain hPinv hx
    have h1 := hP.2 (((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) *ᵥ x) hPx
    rw [orthogonal_mulVec_inv_mulVec] at h1
    exact ⟨h1.1.symm, h1.2.symm⟩

/-- Membership in `ip.symmetryGroup` is equivalent to `ip.IsSymmetry`. -/
theorem mem_symmetryGroup_iff {m n : ℕ} (ip : IntegerProgram m n)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} :
    P ∈ ip.symmetryGroup ↔ ip.IsSymmetry P :=
  Iff.rfl

/-- Every symmetry of `(IP)` is a permutation matrix, so `G ≤ Π_n`. -/
theorem symmetryGroup_le_permMatrixGroup {m n : ℕ} (ip : IntegerProgram m n) :
    ip.symmetryGroup ≤ permMatrixGroup n :=
  fun _ hP ↦ hP.1

/-- The symmetry group `G` of `(IP)` is finite (since `G ≤ Π_n`). -/
instance instFiniteSymmetryGroup {m n : ℕ} (ip : IntegerProgram m n) :
    Finite ip.symmetryGroup :=
  Finite.of_injective
    (fun P : ip.symmetryGroup ↦
      (⟨P.1, ip.symmetryGroup_le_permMatrixGroup P.2⟩ : permMatrixGroup n))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : permMatrixGroup n → _) h))

/-- A symmetry preserves feasibility of `(IP)`. -/
theorem isFeasible_mulVec_of_mem_symmetryGroup {m n : ℕ} (ip : IntegerProgram m n)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} (hP : P ∈ ip.symmetryGroup)
    {x : Fin n → ℝ} (hx : ip.IsFeasible x) :
    ip.IsFeasible ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  exact ⟨permMatrix_mulVec_mem_domain hP.1 hx.1, (hP.2 x hx.1).2.mpr hx.2⟩

/-- If `x*` is an optimal solution of `(IP)` and `P ∈ G`, then `P x*` is also optimal
(`main.tex:470-472`). -/
theorem isOptimal_mulVec_of_mem_symmetryGroup {m n : ℕ} (ip : IntegerProgram m n)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} (hP : P ∈ ip.symmetryGroup)
    {x : Fin n → ℝ} (hx : ip.IsOptimal x) :
    ip.IsOptimal ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  refine ⟨ip.isFeasible_mulVec_of_mem_symmetryGroup hP hx.1, fun y hy ↦ ?_⟩
  rw [(hP.2 x hx.1.1).1]
  exact hx.2 y hy

/-- Definition (Symmetry Breaker) (`main.tex:476-482`): a predicate `ψ` on the decision variables
is a symmetry breaker if there exist an optimal solution `x* ∈ U^n` and a symmetry `P ∈ G` such
that `ψ(x*)` holds while `ψ(P x*)` fails. -/
def IsSymmetryBreaker {m n : ℕ} (ip : IntegerProgram m n) (ψ : (Fin n → ℝ) → Prop) : Prop :=
  ∃ x : Fin n → ℝ, ip.IsOptimal x ∧ ψ x ∧
    ∃ P ∈ ip.symmetryGroup, ¬ ψ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)

/-- Characterization of `IntegerProgram.IsSymmetryBreaker`. -/
theorem isSymmetryBreaker_iff {m n : ℕ} (ip : IntegerProgram m n) (ψ : (Fin n → ℝ) → Prop) :
    ip.IsSymmetryBreaker ψ ↔ ∃ x : Fin n → ℝ, ip.IsOptimal x ∧ ψ x ∧
      ∃ P ∈ ip.symmetryGroup, ¬ ψ ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  rfl

/-- Optimal solution of the symmetry-constrained problem `(IP')` (`main.tex:486-496`), which
minimizes `f(x)` subject to `A x ≥ b`, `x ∈ U^n`, and `ψ(x)`. -/
def IsOptimalWithConstraint {m n : ℕ} (ip : IntegerProgram m n)
    (ψ : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) : Prop :=
  (ip.IsFeasible x ∧ ψ x) ∧
    ∀ y, ip.IsFeasible y → ψ y →
      MvPolynomial.eval x ip.objective ≤ MvPolynomial.eval y ip.objective

/-- Characterization of `IntegerProgram.IsOptimalWithConstraint`. -/
theorem isOptimalWithConstraint_iff {m n : ℕ} (ip : IntegerProgram m n)
    (ψ : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) :
    ip.IsOptimalWithConstraint ψ x ↔ (ip.IsFeasible x ∧ ψ x) ∧
      ∀ y, ip.IsFeasible y → ψ y →
        MvPolynomial.eval x ip.objective ≤ MvPolynomial.eval y ip.objective := by
  rfl

/-- If at least one optimal solution of `(IP)` satisfies `ψ`, then every optimal solution of the
constrained problem `(IP')` is optimal for `(IP)` (`main.tex:494-496`). -/
theorem isOptimal_of_isOptimalWithConstraint {m n : ℕ} (ip : IntegerProgram m n)
    {ψ : (Fin n → ℝ) → Prop} (hkeep : ∃ x, ip.IsOptimal x ∧ ψ x)
    {z : Fin n → ℝ} (hz : ip.IsOptimalWithConstraint ψ z) :
    ip.IsOptimal z := by
  rcases hkeep with ⟨x, hxopt, hxψ⟩
  refine ⟨hz.1.1, fun y hy ↦ ?_⟩
  exact le_trans (hz.2 x hxopt.1 hxψ) (hxopt.2 y hy)

/-- If at least one optimal solution of `(IP)` satisfies `ψ`, then the constrained problem `(IP')`
admits an optimal solution (and it achieves the same optimal value as `(IP)`). -/
theorem exists_isOptimalWithConstraint_of_exists_isOptimal {m n : ℕ} (ip : IntegerProgram m n)
    {ψ : (Fin n → ℝ) → Prop} (hkeep : ∃ x, ip.IsOptimal x ∧ ψ x) :
    ∃ z, ip.IsOptimalWithConstraint ψ z ∧ ip.IsOptimal z := by
  rcases hkeep with ⟨x, hxopt, hxψ⟩
  exact ⟨x, ⟨⟨hxopt.1, hxψ⟩, fun y hy _ ↦ hxopt.2 y hy⟩, hxopt⟩

end IntegerProgram

/-! ### Fundamental Regions -/

/-- Definition (`[GroveBenson1985, Chpt. 3]`, `main.tex:638-647`): a set `F ⊆ ℝ^n` is a
*fundamental region* with respect to a subgroup `G ≤ O_n(ℝ)` if:
1. `F` is open;
2. `P F ∩ F = ∅` for all `P ∈ G \ {1}`;
3. `⋃_{P ∈ G} closure (P F) = ℝ^n`. -/
def IsFundamentalRegion {n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (F : Set (Fin n → ℝ)) : Prop :=
  IsOpen F ∧
    (∀ P ∈ G, P ≠ 1 →
      ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' F) ∩ F = ∅) ∧
    (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
      closure ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' F)) = Set.univ

/-- Characterization of `IsFundamentalRegion`. -/
theorem isFundamentalRegion_iff {n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (F : Set (Fin n → ℝ)) :
    IsFundamentalRegion G F ↔
      IsOpen F ∧
      (∀ P ∈ G, P ≠ 1 →
        ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' F) ∩ F = ∅) ∧
      (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
        closure ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' F)) = Set.univ := by
  rfl

end Papers.arxiv_2602_08297

end
