module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2608_16501.HolonomySpectrum

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.GCD.Basic

/-!
# Lattice Units, Symmetry-Fixed Holonomies, and Invariant Hessians

This module formalizes Section 3.1 of Michel Planat's paper *Symmetry-Fixed
Holonomies and Spectral Isolation in Two-Cycle Photonic Geometries: A Square Parent Manifold for a
Qubit and a Hexagonal Qutrit Manifold* (`arXiv:2608.16501v1`).

## Main declarations

- `Papers.arxiv_2608_16501.squareModulus`, `Papers.arxiv_2608_16501.hexModulus`:
  the square modulus $\tau = i$ ($j = 1728$) and hexagonal modulus $\tau = \rho = e^{i\pi/3}$
  ($j = 0$).
- `Papers.arxiv_2608_16501.IsProperAutomorphism`,
  `Papers.arxiv_2608_16501.rotMat4`, `Papers.arxiv_2608_16501.rotMat3`,
  `Papers.arxiv_2608_16501.rotMat6`:
  the orientation-preserving unit group $\mathrm{Aut}^+(Q_\tau) \subset SL_2(\mathbb{Z})$ and its
  exceptional rotations $S_4, S_3, S_6$.
- `Papers.arxiv_2608_16501.fixedTorusSet`,
  `Papers.arxiv_2608_16501.fixedTorusSet_eq_range_inv`,
  `Papers.arxiv_2608_16501.natCard_fixedTorusSet`:
  **Theorem 3.1 (`thm:units`, Part (i))** identifying the fixed-point subgroup of $S$ on
  $\mathbb{R}^2/\mathbb{Z}^2$ with $(I - S)^{-1}\mathbb{Z}^2/\mathbb{Z}^2$ of order
  $|\det(I - S)|$.
- `Papers.arxiv_2608_16501.fixedTorusSet_rotMat4`,
  `Papers.arxiv_2608_16501.fixedTorusSet_rotMat3`:
  **Theorem 3.1 (`thm:units`, Part (ii), fixed sets)** showing $\det(I - S_4) = 2$,
  $\det(I - S_3) = 3$, $\mathrm{Fix}(S_4) = \{(0,0), (1/2, 1/2)\}$, and
  $\mathrm{Fix}(S_3) = \{(0,0), (1/3, 2/3), (2/3, 1/3)\}$.
- `Papers.arxiv_2608_16501.fderiv_eq_zero_of_isProperAutomorphism`,
  `Papers.arxiv_2608_16501.hessian_proportional_invGramMatrix`:
  **Theorem 3.1 (`thm:units`, Part (iii))** proving $\nabla F(a_0) = 0$ and
  $\mathrm{Hess}\,F(a_0) = c\,G_\tau^{-1}$ for any $C^2$ $S$-invariant function $F$ when $S$ has
  order $N \ge 3$.
- `Papers.arxiv_2608_16501.fixedTorusSet_rotMat6`,
  `Papers.arxiv_2608_16501.rotMat6_swaps_hex_deepHoles`,
  `Papers.arxiv_2608_16501.not_differentiableAt_minDualQuad_square_half`:
  **Remark 3.2 (`rem:delicate`)** showing that $S_6$ has $\det(I - S_6) = 1$ and swaps the two
  hexagonal deep holes, and that $\delta_i$ is non-differentiable at $(1/2, 1/2)$.

## Source correspondence

- `SymmetryFixedHolonomiesarxiv.tex` (`arXiv:2608.16501v1`):
  - Section 3.1: `squareModulus`, `hexModulus`, `IsProperAutomorphism`,
    `rotMat4`, `rotMat3`, `rotMat6`
  - Theorem: `fixedTorusSet_eq_range_inv`, `natCard_fixedTorusSet`,
    `fixedTorusSet_rotMat4`, `fixedTorusSet_rotMat3`, `fderiv_eq_zero_of_isProperAutomorphism`,
    `hessian_proportional_invGramMatrix`
  - Remark: `fixedTorusSet_rotMat6`, `rotMat6_swaps_hex_deepHoles`,
    `not_differentiableAt_minDualQuad_square_half`

## Formalization Notes

None.
-/

public section

open Complex Matrix UpperHalfPlane Matrix.SpecialLinearGroup
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Exceptional Moduli and Orientation-Preserving Automorphism Group -/

/-- The square modulus $\tau = i \in \mathbb{H}$ ($j = 1728$). -/
@[expose] noncomputable def squareModulus : ℍ :=
  ⟨Complex.I, zero_lt_one⟩

lemma squareModulus_def : squareModulus = ⟨Complex.I, zero_lt_one⟩ := rfl

@[simp]
lemma squareModulus_re : squareModulus.re = 0 := Complex.I_re

@[simp]
lemma squareModulus_im : squareModulus.im = 1 := Complex.I_im

/-- The hexagonal (Eisenstein) modulus $\tau = \rho = e^{i\pi/3} = \frac{1}{2} + \frac{\sqrt{3}}{2}i
\in \mathbb{H}$ ($j = 0$). -/
@[expose] noncomputable def hexModulus : ℍ :=
  ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩

@[simp]
lemma hexModulus_re : hexModulus.re = 1 / 2 := rfl

@[simp]
lemma hexModulus_im : hexModulus.im = Real.sqrt 3 / 2 := rfl

lemma hexModulus_normSq : Complex.normSq (hexModulus : ℂ) = 1 := by
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    hexModulus_re, hexModulus_im]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Real matrix coercion of an element of $SL_2(\mathbb{Z})$. -/
@[expose] def sl2Real (S : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  S.1.map Int.cast

lemma sl2Real_def (S : SpecialLinearGroup (Fin 2) ℤ) :
    sl2Real S = S.1.map Int.cast := rfl

@[simp]
lemma sl2Real_apply (S : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    sl2Real S i j = (S.1 i j : ℝ) := rfl

lemma det_sl2Real (S : SpecialLinearGroup (Fin 2) ℤ) : (sl2Real S).det = 1 := by
  rw [sl2Real, ← Int.cast_det, S.prop, Int.cast_one]

/-- $S \in SL_2(\mathbb{Z})$ belongs to the orientation-preserving unit group
$\mathrm{Aut}^+(Q_\tau)$ if $S^T G_\tau^{-1} S = G_\tau^{-1}$. -/
def IsProperAutomorphism (τ : ℍ) (S : SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  (sl2Real S)ᵀ * invGramMatrix τ * sl2Real S = invGramMatrix τ

lemma isProperAutomorphism_iff_quad (τ : ℍ) (S : SpecialLinearGroup (Fin 2) ℤ) :
    IsProperAutomorphism τ S ↔
      ∀ q : Fin 2 → ℝ, dualQuadForm τ (sl2Real S *ᵥ q) = dualQuadForm τ q := by
  have hquad_rewrite (q : Fin 2 → ℝ) :
      (sl2Real S *ᵥ q) ⬝ᵥ (invGramMatrix τ *ᵥ (sl2Real S *ᵥ q)) =
      q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ q) := by
    calc (sl2Real S *ᵥ q) ⬝ᵥ (invGramMatrix τ *ᵥ (sl2Real S *ᵥ q))
      _ = ((sl2Real S *ᵥ q) ᵥ* invGramMatrix τ) ⬝ᵥ (sl2Real S *ᵥ q) :=
        Matrix.dotProduct_mulVec _ _ _
      _ = ((q ᵥ* (sl2Real S)ᵀ) ᵥ* invGramMatrix τ) ⬝ᵥ (sl2Real S *ᵥ q) := by
        rw [← Matrix.vecMul_transpose (sl2Real S) q]
      _ = (q ᵥ* ((sl2Real S)ᵀ * invGramMatrix τ)) ⬝ᵥ (sl2Real S *ᵥ q) := by
        rw [Matrix.vecMul_vecMul]
      _ = q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ) *ᵥ (sl2Real S *ᵥ q)) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
      _ = q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ q) := by
        rw [Matrix.mulVec_mulVec]
  constructor
  · intro hS q
    rw [dualQuadForm_apply, dualQuadForm_apply, star_trivial, star_trivial, hquad_rewrite, hS]
  · intro hq
    ext i j
    have hpol (u v : Fin 2 → ℝ) :
        u ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ v) =
        u ⬝ᵥ (invGramMatrix τ *ᵥ v) := by
      have h1 := hq (u + v)
      have h2 := hq u
      have h3 := hq v
      simp only [dualQuadForm_apply, star_trivial, hquad_rewrite] at h1 h2 h3
      let B := (sl2Real S)ᵀ * invGramMatrix τ * sl2Real S
      have hB_symm : B.IsSymm := by
        dsimp [B]
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (invGramMatrix_isSymm τ).eq, Matrix.mul_assoc]
      have h1' : (u + v) ⬝ᵥ (B *ᵥ (u + v)) =
          u ⬝ᵥ (B *ᵥ u) + 2 * (u ⬝ᵥ (B *ᵥ v)) + v ⬝ᵥ (B *ᵥ v) := by
        simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply, hB_symm.apply 0 1]
        ring
      have h1'' : (u + v) ⬝ᵥ (invGramMatrix τ *ᵥ (u + v)) =
          u ⬝ᵥ (invGramMatrix τ *ᵥ u) + 2 * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) +
          v ⬝ᵥ (invGramMatrix τ *ᵥ v) := by
        simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply,
          (invGramMatrix_isSymm τ).apply 0 1]
        ring
      dsimp [B] at h1'
      linarith
    have hbasis := hpol (Pi.single i 1) (Pi.single j 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using hbasis

/-- $\delta_\tau(S a) = \delta_\tau(a)$ for every $S \in \mathrm{Aut}^+(Q_\tau)$. -/
theorem minDualQuad_sl2Real_of_isProperAutomorphism {τ : ℍ}
    {S : SpecialLinearGroup (Fin 2) ℤ} (hS : IsProperAutomorphism τ S) (a : Fin 2 → ℝ) :
    minDualQuad τ (sl2Real S *ᵥ a) = minDualQuad τ a := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun k ↦ S.1 *ᵥ k
      invFun := fun k ↦ S⁻¹.1 *ᵥ k
      left_inv := fun k ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : S⁻¹.1 * S.1 = 1 := Subtype.ext_iff.mp (inv_mul_cancel S)
        rw [h, Matrix.one_mulVec]
      right_inv := fun k ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec]
        have h : S.1 * S⁻¹.1 = 1 := Subtype.ext_iff.mp (mul_inv_cancel S)
        rw [h, Matrix.one_mulVec] }
  rw [minDualQuad_def, minDualQuad_def, ← e.iInf_congr]
  intro k
  have hvec : (fun i ↦ ((e k i : ℝ) + (sl2Real S *ᵥ a) i)) =
      sl2Real S *ᵥ (fun i ↦ (k i : ℝ) + a i) := by
    ext i
    change (((S.1 *ᵥ k) i : ℝ) + (sl2Real S *ᵥ a) i) =
      (sl2Real S *ᵥ (fun i ↦ (k i : ℝ) + a i)) i
    simp only [sl2Real, mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
    push_cast
    ring
  rw [hvec, (isProperAutomorphism_iff_quad τ S).mp hS]

/-- Helper constructing an element of $SL_2(\mathbb{Z})$ from integer entries of determinant $1$. -/
@[expose] def mkSL2 (a b c d : ℤ) (hdet : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact hdet⟩

/-- The order-four quarter-turn rotation $S_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ at
$\tau = i$. -/
@[expose] def rotMat4 : SpecialLinearGroup (Fin 2) ℤ :=
  mkSL2 0 (-1) 1 0 (by decide)

/-- The order-three $120^\circ$ rotation $S_3 = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}$ at
$\tau = \rho$. -/
@[expose] def rotMat3 : SpecialLinearGroup (Fin 2) ℤ :=
  mkSL2 0 (-1) 1 (-1) (by decide)

/-- The order-six $60^\circ$ rotation $S_6 = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$ at
$\tau = \rho$. -/
@[expose] def rotMat6 : SpecialLinearGroup (Fin 2) ℤ :=
  mkSL2 1 (-1) 1 0 (by decide)

lemma rotMat4_mulVec (a : Fin 2 → ℝ) : sl2Real rotMat4 *ᵥ a = ![-a 1, a 0] := by
  ext i; fin_cases i <;> simp [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, Fin.sum_univ_two]

lemma rotMat3_mulVec (a : Fin 2 → ℝ) : sl2Real rotMat3 *ᵥ a = ![-a 1, a 0 - a 1] := by
  ext i; fin_cases i <;>
    simp [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma rotMat6_mulVec (a : Fin 2 → ℝ) : sl2Real rotMat6 *ᵥ a = ![a 0 - a 1, a 0] := by
  ext i; fin_cases i <;>
    simp [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma rotMat4_orderOf : orderOf rotMat4 = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · interval_cases m <;> decide

lemma rotMat3_orderOf : orderOf rotMat3 = 3 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · interval_cases m <;> decide

lemma rotMat6_orderOf : orderOf rotMat6 = 6 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨?_, fun m hm hpos ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · interval_cases m <;> decide

lemma rotMat6_sq_eq_rotMat3 : rotMat6 ^ 2 = rotMat3 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma det_one_sub_rotMat4 : (1 - rotMat4.1).det = 2 := by decide

lemma det_one_sub_rotMat3 : (1 - rotMat3.1).det = 3 := by decide

lemma det_one_sub_rotMat6 : (1 - rotMat6.1).det = 1 := by decide

lemma dualQuadForm_squareModulus (q : Fin 2 → ℝ) :
    dualQuadForm squareModulus q = q 0 ^ 2 + q 1 ^ 2 := by
  rw [dualQuadForm_eq_eval, dualQuadEval_def]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, squareModulus_re, squareModulus_im]
  ring

@[simp]
lemma invGramMatrix_squareModulus : invGramMatrix squareModulus = 1 := by
  ext i j
  have hpol (u v : Fin 2 → ℝ) :
      u ⬝ᵥ (invGramMatrix squareModulus *ᵥ v) = u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
    have h1 := dualQuadForm_squareModulus (u + v)
    have h2 := dualQuadForm_squareModulus u
    have h3 := dualQuadForm_squareModulus v
    rw [dualQuadForm_apply, star_trivial] at h1 h2 h3
    have h1' : (u + v) ⬝ᵥ (invGramMatrix squareModulus *ᵥ (u + v)) =
        u ⬝ᵥ (invGramMatrix squareModulus *ᵥ u) +
        2 * (u ⬝ᵥ (invGramMatrix squareModulus *ᵥ v)) +
        v ⬝ᵥ (invGramMatrix squareModulus *ᵥ v) := by
      simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply,
        (invGramMatrix_isSymm squareModulus).apply 0 1]
      ring
    have h1'' : (u + v) 0 ^ 2 + (u + v) 1 ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) + 2 * (u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)) +
        (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [Pi.add_apply, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
      ring
    linarith
  have hbasis := hpol (Pi.single i 1) (Pi.single j 1)
  simpa [dotProduct, mulVec, Pi.single_apply] using hbasis

lemma rotMat4_isProperAutomorphism : IsProperAutomorphism squareModulus rotMat4 := by
  rw [IsProperAutomorphism, invGramMatrix_squareModulus, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Real, rotMat4, mkSL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma dualQuadForm_hexModulus (q : Fin 2 → ℝ) :
    dualQuadForm hexModulus q = (4 / 3 : ℝ) * (q 0 ^ 2 - q 0 * q 1 + q 1 ^ 2) := by
  rw [dualQuadForm_eq_eval, dualQuadEval_def]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hexModulus_re, hexModulus_im]
  field_simp
  nlinarith

lemma rotMat6_isProperAutomorphism : IsProperAutomorphism hexModulus rotMat6 := by
  rw [isProperAutomorphism_iff_quad]
  intro q
  rw [dualQuadForm_hexModulus, dualQuadForm_hexModulus]
  simp only [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    Int.cast_neg, Int.cast_zero]
  ring

lemma rotMat3_isProperAutomorphism : IsProperAutomorphism hexModulus rotMat3 := by
  rw [isProperAutomorphism_iff_quad]
  intro q
  rw [dualQuadForm_hexModulus, dualQuadForm_hexModulus]
  simp only [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    Int.cast_neg, Int.cast_zero]
  ring

/-! ### 2. Action on the Holonomy Torus and Fixed-Point Subgroups (`thm:units`, Parts (i)–(ii)) -/

/-- Action of $S \in SL_2(\mathbb{Z})$ on the holonomy torus $\mathbb{R}^2/\mathbb{Z}^2$ induced by
$a \mapsto S a$. -/
noncomputable def actTorus (S : SpecialLinearGroup (Fin 2) ℤ) (x : HolonomyTorus) : HolonomyTorus :=
  fun i ↦ ∑ j : Fin 2, S.1 i j • x j

lemma actTorus_toHolonomyTorus (S : SpecialLinearGroup (Fin 2) ℤ) (a : Fin 2 → ℝ) :
    actTorus S (toHolonomyTorus a) = toHolonomyTorus (sl2Real S *ᵥ a) := by
  ext i
  simp only [actTorus, toHolonomyTorus_apply, sl2Real, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul, AddCircle.coe_add]

/-- The fixed-point set of $S \in SL_2(\mathbb{Z})$ on the holonomy torus
$\mathbb{R}^2/\mathbb{Z}^2$. -/
def fixedTorusSet (S : SpecialLinearGroup (Fin 2) ℤ) : Set HolonomyTorus :=
  {x : HolonomyTorus | actTorus S x = x}

lemma toHolonomyTorus_surjective : Function.Surjective toHolonomyTorus := by
  intro x
  refine ⟨fun i ↦ (Quot.out (x i) : ℝ), ?_⟩
  ext i
  exact Quot.out_eq (x i)

lemma toHolonomyTorus_eq_iff_vec (a b : Fin 2 → ℝ) :
    toHolonomyTorus a = toHolonomyTorus b ↔ ∃ m : Fin 2 → ℤ, b - a = fun i ↦ (m i : ℝ) := by
  rw [toHolonomyTorus_eq_iff]
  constructor
  · intro h
    refine ⟨![-(h 0).choose, -(h 1).choose], ?_⟩
    ext i; fin_cases i
    · have h0 := (h 0).choose_spec
      simp only [Pi.sub_apply]
      push_cast
      linarith
    · have h1 := (h 1).choose_spec
      simp only [Pi.sub_apply]
      push_cast
      linarith
  · rintro ⟨m, hm⟩ i
    refine ⟨-m i, ?_⟩
    have hi := congrFun hm i
    simp only [Pi.sub_apply] at hi
    push_cast
    linarith

lemma toHolonomyTorus_mem_fixedTorusSet_iff (S : SpecialLinearGroup (Fin 2) ℤ) (a : Fin 2 → ℝ) :
    toHolonomyTorus a ∈ fixedTorusSet S ↔
      ∃ m : Fin 2 → ℤ, ((1 - sl2Real S) *ᵥ a) = fun i ↦ (m i : ℝ) := by
  simp only [fixedTorusSet, Set.mem_ofPred_eq, actTorus_toHolonomyTorus, toHolonomyTorus_eq_iff_vec]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    ext i
    have hi := congrFun hm i
    simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hi ⊢
    exact hi
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    ext i
    have hi := congrFun hm i
    simp only [Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hi ⊢
    exact hi

/-- If $S \in SL_2(\mathbb{Z})$ has order $N \ge 3$, then $1$ is not an eigenvalue of $S$, i.e.
$\det(I - S) \ne 0$. -/
theorem det_one_sub_ne_zero_of_orderOf_ge_three {S : SpecialLinearGroup (Fin 2) ℤ}
    (hord : 3 ≤ orderOf S) :
    (1 - S.1).det ≠ 0 := by
  intro hdet0
  let M : Matrix (Fin 2) (Fin 2) ℤ := S.1
  have h1' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := S.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have htr : M 0 0 + M 1 1 = 2 := by
    rw [Matrix.det_fin_two] at hdet0
    simp only [Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (zero_ne_one (α := Fin 2)),
      Matrix.one_apply_ne (zero_ne_one (α := Fin 2)).symm] at hdet0
    change (1 - M 0 0) * (1 - M 1 1) - (0 - M 0 1) * (0 - M 1 0) = 0 at hdet0
    linarith
  have hsq : (M - 1) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [sq, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq,
        Matrix.one_apply_ne (zero_ne_one (α := Fin 2)),
        Matrix.one_apply_ne (zero_ne_one (α := Fin 2)).symm]
      first
      | linear_combination (S.1 0 0) * htr - h1'
      | linear_combination (S.1 0 1) * htr
      | linear_combination (S.1 1 0) * htr
      | linear_combination (S.1 1 1) * htr - h1'
  have hpow (k : ℕ) : M ^ k = 1 + (k : ℤ) • (M - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      have hdecomp : M = 1 + (M - 1) := by abel
      calc (1 + (k : ℤ) • (M - 1)) * M
        _ = (1 + (k : ℤ) • (M - 1)) * (1 + (M - 1)) := by rw [← hdecomp]
        _ = 1 * (1 + (M - 1)) + ((k : ℤ) • (M - 1)) * (1 + (M - 1)) := add_mul _ _ _
        _ = 1 + (M - 1) + ((k : ℤ) • (M - 1)) * 1 + ((k : ℤ) • (M - 1)) * (M - 1) := by
          rw [one_mul, mul_add, ← add_assoc]
        _ = 1 + (M - 1) + (k : ℤ) • (M - 1) + (k : ℤ) • ((M - 1) ^ 2) := by
          rw [smul_mul_assoc, mul_one, smul_mul_assoc, sq]
        _ = 1 + ((k + 1 : ℕ) : ℤ) • (M - 1) := by
          rw [hsq, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel
  have hord_pow : S ^ orderOf S = 1 := pow_orderOf_eq_one S
  have hM_pow : M ^ orderOf S = 1 := Subtype.ext_iff.mp hord_pow
  rw [hpow] at hM_pow
  have hsub0 : ((orderOf S : ℤ) • (M - 1)) = 0 := by
    have := congrArg (· - 1) hM_pow
    simpa using this
  have hN_ne : (orderOf S : ℤ) ≠ 0 := by omega
  have hM_eq_one : M = 1 := by
    ext i j
    have hij := congrFun (congrFun hsub0 i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero, hN_ne,
      false_or, Matrix.sub_apply, sub_eq_zero] at hij
    exact hij
  have hS_eq_one : S = 1 := Subtype.ext hM_eq_one
  rw [hS_eq_one, orderOf_one] at hord
  omega

/-- **Theorem 3.1 (`thm:units`, Part (i), fixed-point group)**: Whenever $\det(I - S) \ne 0$
(in particular for any $S \in \mathrm{Aut}^+(Q_\tau)$ of order $N \ge 3$), the fixed-point set
of $S$ on $\mathbb{R}^2/\mathbb{Z}^2$ is $(I - S)^{-1}\mathbb{Z}^2/\mathbb{Z}^2$. -/
theorem fixedTorusSet_eq_range_inv {S : SpecialLinearGroup (Fin 2) ℤ}
    (hdet : (1 - S.1).det ≠ 0) :
    fixedTorusSet S = Set.range (fun m : Fin 2 → ℤ ↦
      toHolonomyTorus ((1 - sl2Real S)⁻¹ *ᵥ (fun i ↦ (m i : ℝ)))) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - sl2Real S
  have hA_cast : A = (1 - S.1).map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sl2Real]
  have hA_det : A.det ≠ 0 := by
    rw [hA_cast, ← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  have hA_inv1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det.isUnit
  have hA_inv2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det.isUnit
  ext x
  obtain ⟨a, rfl⟩ := toHolonomyTorus_surjective x
  rw [toHolonomyTorus_mem_fixedTorusSet_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    dsimp only
    congr 1
    calc A⁻¹ *ᵥ (fun i ↦ (m i : ℝ))
      _ = A⁻¹ *ᵥ (A *ᵥ a) := by rw [← hm]
      _ = (A⁻¹ * A) *ᵥ a := Matrix.mulVec_mulVec _ _ _
      _ = a := by rw [hA_inv2, Matrix.one_mulVec]
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := (toHolonomyTorus_eq_iff_vec _ _).mp hm
    refine ⟨m + (1 - S.1) *ᵥ k, ?_⟩
    have ha_eq : a = A⁻¹ *ᵥ (fun i ↦ (m i : ℝ)) + (fun i ↦ (k i : ℝ)) := by
      ext i
      have hi := congrFun hk i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
      have hi' : a i - (A⁻¹ *ᵥ fun j ↦ (m j : ℝ)) i = (k i : ℝ) := hi
      linarith
    rw [ha_eq]
    change A *ᵥ (A⁻¹ *ᵥ (fun i ↦ (m i : ℝ)) + (fun i ↦ (k i : ℝ))) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hA_inv1, Matrix.one_mulVec]
    ext i
    fin_cases i <;> simp [A, sl2Real]

/-- **Theorem 3.1 (`thm:units`, Part (i), cardinality)**: For any $S \in SL_2(\mathbb{Z})$ with
$\det(I - S) \ne 0$, the fixed-point set on $\mathbb{R}^2/\mathbb{Z}^2$ is finite of order
$|\det(I - S)|$. -/
theorem natCard_fixedTorusSet {S : SpecialLinearGroup (Fin 2) ℤ}
    (hdet : (1 - S.1).det ≠ 0) :
    Nat.card (fixedTorusSet S) = Int.natAbs (1 - S.1).det := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := 1 - S.1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - sl2Real S
  have hA_cast : A = M.map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, sl2Real]
  have hA_det : A.det ≠ 0 := by
    rw [hA_cast, ← Int.cast_det]; exact Int.cast_ne_zero.mpr hdet
  have hA_inv1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det.isUnit
  let a0 := M 0 0
  let b0 := M 0 1
  let c0 := M 1 0
  let d0 := M 1 1
  let g : ℤ := (Nat.gcd a0.natAbs b0.natAbs : ℤ)
  have hg_pos : 0 < g := by
    have hne : a0 ≠ 0 ∨ b0 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hdet
      rw [Matrix.det_fin_two]
      simp only [M, a0, b0] at hboth
      rw [hboth.1, hboth.2]
      ring
    have hgcd_pos : 0 < Nat.gcd a0.natAbs b0.natAbs := by
      rcases hne with ha | hb
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
    exact Int.ofNat_lt.mpr hgcd_pos
  obtain ⟨a', ha'⟩ : g ∣ a0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨b', hb'⟩ : g ∣ b0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let u0 : ℤ := Nat.gcdA a0.natAbs b0.natAbs * a0.sign
  let v0 : ℤ := Nat.gcdB a0.natAbs b0.natAbs * b0.sign
  have hbezout : a' * u0 + b' * v0 = 1 := by
    have hbez : (Nat.gcd a0.natAbs b0.natAbs : ℤ) =
        (a0.natAbs : ℤ) * Nat.gcdA a0.natAbs b0.natAbs +
        (b0.natAbs : ℤ) * Nat.gcdB a0.natAbs b0.natAbs :=
      Nat.gcd_eq_gcd_ab a0.natAbs b0.natAbs
    have hsign_of_ne (z : ℤ) (hz : z ≠ 0) : (z.natAbs : ℤ) * z.sign = z ∧ z.sign * z.sign = 1 := by
      rcases z with (_ | n) | n
      · exact absurd rfl hz
      · constructor <;> simp; omega
      · constructor
        · rw [Int.sign_negSucc, Int.natAbs_negSucc, Int.negSucc_eq]; push_cast; ring
        · rw [Int.sign_negSucc]; ring
    have hlin : g * (a' * u0 + b' * v0) = g * 1 := by
      calc g * (a' * u0 + b' * v0)
        _ = (g * a') * u0 + (g * b') * v0 := by ring
        _ = a0 * u0 + b0 * v0 := by rw [← ha', ← hb']
        _ = ((a0.natAbs : ℤ) * a0.sign) * (Nat.gcdA a0.natAbs b0.natAbs * a0.sign) +
            ((b0.natAbs : ℤ) * b0.sign) * (Nat.gcdB a0.natAbs b0.natAbs * b0.sign) := by
          by_cases ha0 : a0 = 0 <;> by_cases hb0 : b0 = 0
          · simp [ha0, hb0]
          · have ha0' : (a0.natAbs : ℤ) * a0.sign = 0 := by simp [ha0]
            dsimp [u0, v0]; rw [ha0', (hsign_of_ne b0 hb0).1, ha0]
          · have hb0' : (b0.natAbs : ℤ) * b0.sign = 0 := by simp [hb0]
            dsimp [u0, v0]; rw [(hsign_of_ne a0 ha0).1, hb0', hb0]
          · rw [(hsign_of_ne a0 ha0).1, (hsign_of_ne b0 hb0).1]
        _ = (a0.natAbs : ℤ) * Nat.gcdA a0.natAbs b0.natAbs * (a0.sign * a0.sign) +
            (b0.natAbs : ℤ) * Nat.gcdB a0.natAbs b0.natAbs * (b0.sign * b0.sign) := by ring
        _ = (a0.natAbs : ℤ) * Nat.gcdA a0.natAbs b0.natAbs +
            (b0.natAbs : ℤ) * Nat.gcdB a0.natAbs b0.natAbs := by
          by_cases ha0 : a0 = 0 <;> by_cases hb0 : b0 = 0
          · simp [ha0, hb0]
          · simp [ha0, (hsign_of_ne b0 hb0).2]
          · simp [hb0, (hsign_of_ne a0 ha0).2]
          · rw [(hsign_of_ne a0 ha0).2, (hsign_of_ne b0 hb0).2]; ring
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_pos.ne' hlin
  let V : Matrix (Fin 2) (Fin 2) ℤ := ![![u0, -b'], ![v0, a']]
  have hV_det : V.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  let r0 : ℤ := c0 * u0 + d0 * v0
  let h0 : ℤ := -c0 * b' + d0 * a'
  let L : Matrix (Fin 2) (Fin 2) ℤ := ![![g, 0], ![r0, h0]]
  have hMV : M * V = L := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      first
      | (change a0 * u0 + b0 * v0 = g; rw [ha', hb']; linear_combination g * hbezout)
      | (change a0 * (-b') + b0 * a' = 0; rw [ha', hb']; ring)
      | (change c0 * u0 + d0 * v0 = r0; rfl)
      | (change c0 * (-b') + d0 * a' = h0; ring)
  have hgh : g * h0 = M.det := by
    have h1 := congrArg Matrix.det hMV
    rw [Matrix.det_mul, hV_det, mul_one, Matrix.det_fin_two, Matrix.det_fin_two] at h1
    dsimp [L] at h1
    rw [Matrix.det_fin_two]
    linarith
  have hh_ne : h0 ≠ 0 := by
    intro hh0
    rw [hh0, mul_zero] at hgh
    exact hdet hgh.symm
  have hnatAbs_D : M.det.natAbs = g.natAbs * h0.natAbs := by
    rw [← hgh, Int.natAbs_mul]
  let φ : Fin g.natAbs × Fin h0.natAbs → fixedTorusSet S := fun p ↦
    ⟨toHolonomyTorus (A⁻¹ *ᵥ (fun i ↦ ((![(p.1 : ℤ), (p.2 : ℤ)] i : ℤ) : ℝ))), by
      rw [fixedTorusSet_eq_range_inv hdet]
      exact ⟨![(p.1 : ℤ), (p.2 : ℤ)], rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have htor : toHolonomyTorus (A⁻¹ *ᵥ (fun i ↦ ((![(p.1 : ℤ), (p.2 : ℤ)] i : ℤ) : ℝ))) =
          toHolonomyTorus (A⁻¹ *ᵥ (fun i ↦ ((![(q.1 : ℤ), (q.2 : ℤ)] i : ℤ) : ℝ))) :=
        Subtype.ext_iff.mp hpq
      obtain ⟨k, hk⟩ := (toHolonomyTorus_eq_iff_vec _ _).mp htor
      have hdiff_real : (fun i ↦ (((![(q.1 : ℤ), (q.2 : ℤ)] i -
          ![(p.1 : ℤ), (p.2 : ℤ)] i : ℤ) : ℝ))) = A *ᵥ (fun i ↦ (k i : ℝ)) := by
        calc (fun i ↦ (((![(q.1 : ℤ), (q.2 : ℤ)] i - ![(p.1 : ℤ), (p.2 : ℤ)] i : ℤ) : ℝ)))
          _ = A *ᵥ (A⁻¹ *ᵥ (fun i ↦ ((![(q.1 : ℤ), (q.2 : ℤ)] i : ℤ) : ℝ)) -
              A⁻¹ *ᵥ (fun i ↦ ((![(p.1 : ℤ), (p.2 : ℤ)] i : ℤ) : ℝ))) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA_inv1,
              Matrix.one_mulVec, Matrix.one_mulVec]
            ext i; simp [Int.cast_sub]
          _ = A *ᵥ (fun i ↦ (k i : ℝ)) := by rw [hk]
      have hdiff_int : ![(q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ)] = M *ᵥ k := by
        ext i
        have hi := congrFun hdiff_real i
        rw [hA_cast] at hi
        have hcast_eq : ((M.map Int.cast) *ᵥ (fun j ↦ (k j : ℝ))) i = ((M *ᵥ k) i : ℝ) := by
          simp [mulVec, dotProduct, Fin.sum_univ_two]
        rw [hcast_eq] at hi
        fin_cases i <;> exact Int.cast_inj.mp hi
      let w : Fin 2 → ℤ := V⁻¹ *ᵥ k
      have hw_L : L *ᵥ w = ![(q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ)] := by
        have h1 : (M * V) *ᵥ (V⁻¹ *ᵥ k) = M *ᵥ (V *ᵥ (V⁻¹ *ᵥ k)) :=
          (Matrix.mulVec_mulVec (V⁻¹ *ᵥ k) M V).symm
        have h2 : V *ᵥ (V⁻¹ *ᵥ k) = (V * V⁻¹) *ᵥ k := Matrix.mulVec_mulVec k V V⁻¹
        calc L *ᵥ w = (M * V) *ᵥ (V⁻¹ *ᵥ k) := by rw [hMV]
          _ = M *ᵥ (V *ᵥ (V⁻¹ *ᵥ k)) := h1
          _ = M *ᵥ ((V * V⁻¹) *ᵥ k) := by rw [h2]
          _ = M *ᵥ k := by
            have hV_unit : IsUnit V.det := by rw [hV_det]; exact isUnit_one
            have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV_unit
            rw [hVV, Matrix.one_mulVec]
          _ = ![(q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ)] := hdiff_int.symm
      have hw0_eq : g * w 0 = (q.1 : ℤ) - (p.1 : ℤ) := by
        have := congrFun hw_L 0
        simpa [L, mulVec, dotProduct, Fin.sum_univ_two] using this
      have hw0_zero : w 0 = 0 := by
        have hg_abs : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hg_pos.le
        have hlt1 : (p.1 : ℤ) < g := by
          have h := Int.ofNat_lt.mpr p.1.isLt
          linarith [hg_abs]
        have hlt2 : (q.1 : ℤ) < g := by
          have h := Int.ofNat_lt.mpr q.1.isLt
          linarith [hg_abs]
        have hge1 : (0 : ℤ) ≤ p.1 := Int.natCast_nonneg _
        have hge2 : (0 : ℤ) ≤ q.1 := Int.natCast_nonneg _
        by_contra hw0_ne
        rcases lt_trichotomy (w 0) 0 with hneg | heq0 | hpos
        · have : g * w 0 ≤ g * (-1) := mul_le_mul_of_nonneg_left (by omega) hg_pos.le
          linarith
        · exact hw0_ne heq0
        · have : g * 1 ≤ g * w 0 := mul_le_mul_of_nonneg_left (by omega) hg_pos.le
          linarith
      have hp1 : p.1 = q.1 := by
        ext
        have : (q.1 : ℤ) - (p.1 : ℤ) = 0 := by rw [← hw0_eq, hw0_zero, mul_zero]
        omega
      have hw1_eq : h0 * w 1 = (q.2 : ℤ) - (p.2 : ℤ) := by
        have := congrFun hw_L 1
        simp only [L, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hw0_zero, mul_zero, zero_add] at this
        exact this
      have hw1_zero : w 1 = 0 := by
        have habs_lt : |(q.2 : ℤ) - (p.2 : ℤ)| < (h0.natAbs : ℤ) := by
          have hlt1 : ((p.2 : ℕ) : ℤ) < h0.natAbs := Int.ofNat_lt.mpr p.2.isLt
          have hlt2 : ((q.2 : ℕ) : ℤ) < h0.natAbs := Int.ofNat_lt.mpr q.2.isLt
          rw [abs_lt]
          constructor <;> omega
        have hmul_abs : (h0.natAbs : ℤ) * |w 1| < (h0.natAbs : ℤ) * 1 := by
          calc (h0.natAbs : ℤ) * |w 1|
            _ = |h0| * |w 1| := by rw [← Int.abs_eq_natAbs]
            _ = |h0 * w 1| := (abs_mul _ _).symm
            _ = |(q.2 : ℤ) - (p.2 : ℤ)| := by rw [hw1_eq]
            _ < (h0.natAbs : ℤ) * 1 := by linarith
        have hw1_lt : |w 1| < 1 := lt_of_mul_lt_mul_left hmul_abs (Int.natCast_nonneg _)
        have : -1 < w 1 ∧ w 1 < 1 := abs_lt.mp hw1_lt
        omega
      have hp2 : p.2 = q.2 := by
        ext
        have : (q.2 : ℤ) - (p.2 : ℤ) = 0 := by rw [← hw1_eq, hw1_zero, mul_zero]
        omega
      exact Prod.ext hp1 hp2
    · rintro ⟨x, hx⟩
      rw [fixedTorusSet_eq_range_inv hdet] at hx
      obtain ⟨m, rfl⟩ := hx
      let q0 : ℤ := m 0 / g
      let i0 : ℤ := m 0 % g
      have hi0_nonneg : 0 ≤ i0 := Int.emod_nonneg _ hg_pos.ne'
      have hi0_lt : i0 < g := Int.emod_lt_of_pos _ hg_pos
      have hm0_eq : g * q0 + i0 = m 0 := Int.mul_ediv_add_emod _ _
      let m1' : ℤ := m 1 - r0 * q0
      let habs : ℤ := (h0.natAbs : ℤ)
      have hhabs_pos : 0 < habs := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr hh_ne)
      let q1_abs : ℤ := m1' / habs
      let j0 : ℤ := m1' % habs
      have hj0_nonneg : 0 ≤ j0 := Int.emod_nonneg _ hhabs_pos.ne'
      have hj0_lt : j0 < habs := Int.emod_lt_of_pos _ hhabs_pos
      have hm1'_eq : habs * q1_abs + j0 = m1' := Int.mul_ediv_add_emod _ _
      let q1 : ℤ := h0.sign * q1_abs
      have hh0_q1 : h0 * q1 = habs * q1_abs := by
        have hsign_pair : (h0.natAbs : ℤ) * h0.sign = h0 ∧ h0.sign * h0.sign = 1 := by
          rcases h0 with (_ | n) | n
          · exact absurd rfl hh_ne
          · constructor <;> simp; omega
          · constructor
            · rw [Int.sign_negSucc, Int.natAbs_negSucc, Int.negSucc_eq]; push_cast; ring
            · rw [Int.sign_negSucc]; ring
        calc h0 * q1 = ((h0.natAbs : ℤ) * h0.sign) * (h0.sign * q1_abs) := by rw [hsign_pair.1]
          _ = habs * (h0.sign * h0.sign) * q1_abs := by dsimp [habs]; ring
          _ = habs * q1_abs := by rw [hsign_pair.2]; ring
      let k : Fin 2 → ℤ := V *ᵥ ![q0, q1]
      have hdiff_m : m - ![(i0.toNat : ℤ), (j0.toNat : ℤ)] = M *ᵥ k := by
        have hi0_cast : (i0.toNat : ℤ) = i0 := Int.toNat_of_nonneg hi0_nonneg
        have hj0_cast : (j0.toNat : ℤ) = j0 := Int.toNat_of_nonneg hj0_nonneg
        have hMk : M *ᵥ k = L *ᵥ ![q0, q1] := by
          calc M *ᵥ k = (M * V) *ᵥ ![q0, q1] := Matrix.mulVec_mulVec _ _ _
            _ = L *ᵥ ![q0, q1] := by rw [hMV]
        rw [hMk]
        ext i; fin_cases i
        · simp [L, hi0_cast, mulVec, dotProduct, Fin.sum_univ_two]
          linarith
        · simp [L, hj0_cast, mulVec, dotProduct, Fin.sum_univ_two]
          linarith [hm1'_eq, hh0_q1]
      have hi0_fin : i0.toNat < g.natAbs := by
        have : (i0.toNat : ℤ) < (g.natAbs : ℤ) := by
          rw [Int.toNat_of_nonneg hi0_nonneg, Int.natAbs_of_nonneg hg_pos.le]
          exact hi0_lt
        exact Int.ofNat_lt.mp this
      have hj0_fin : j0.toNat < h0.natAbs := by
        have : (j0.toNat : ℤ) < (h0.natAbs : ℤ) := by
          rw [Int.toNat_of_nonneg hj0_nonneg]
          exact hj0_lt
        exact Int.ofNat_lt.mp this
      refine ⟨(⟨i0.toNat, hi0_fin⟩, ⟨j0.toNat, hj0_fin⟩), Subtype.ext ?_⟩
      refine (toHolonomyTorus_eq_iff_vec _ _).mpr ⟨k, ?_⟩
      ext i
      have hA_diff : A *ᵥ ((A⁻¹ *ᵥ fun j ↦ (m j : ℝ)) -
          (A⁻¹ *ᵥ fun j ↦ ((![(i0.toNat : ℤ), (j0.toNat : ℤ)] j : ℤ) : ℝ))) =
          A *ᵥ (fun j ↦ (k j : ℝ)) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA_inv1,
          Matrix.one_mulVec, Matrix.one_mulVec]
        ext j
        have hj := congrArg (Int.cast : ℤ → ℝ) (congrFun hdiff_m j)
        rw [hA_cast]
        simpa [mulVec, dotProduct, Fin.sum_univ_two, Int.cast_sub] using hj
      have hvec_eq := congrArg (fun v ↦ A⁻¹ *ᵥ v) hA_diff
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det.isUnit,
        Matrix.one_mulVec, Matrix.one_mulVec] at hvec_eq
      exact congrFun hvec_eq i
  have hcard := Nat.card_congr (Equiv.ofBijective φ hφ_bij)
  rw [← hcard, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, hnatAbs_D]

private lemma eq_of_sub_eq_intCast {a b : Fin 2 → ℝ} {k : Fin 2 → ℤ}
    (hk : b - a = fun i ↦ (k i : ℝ)) :
    a 0 = b 0 - (k 0 : ℝ) ∧ a 1 = b 1 - (k 1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h0 := congrFun hk 0
    simp only [Pi.sub_apply] at h0
    linarith
  · have h1 := congrFun hk 1
    simp only [Pi.sub_apply] at h1
    linarith

/-- **Theorem 3.1 (`thm:units`, Part (ii), square fixed set)**:
$\mathrm{Fix}(S_4) = \{(0,0), (1/2, 1/2)\}$ on $\mathbb{R}^2/\mathbb{Z}^2$. -/
theorem fixedTorusSet_rotMat4 :
    fixedTorusSet rotMat4 = {toHolonomyTorus ![0, 0], toHolonomyTorus ![1 / 2, 1 / 2]} := by
  ext x
  obtain ⟨a, rfl⟩ := toHolonomyTorus_surjective x
  rw [toHolonomyTorus_mem_fixedTorusSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, toHolonomyTorus_eq_iff_vec]
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : a 0 + a 1 = (m 0 : ℝ) := by
      have := congrFun hm 0
      simpa [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] using this
    have hm1 : -a 0 + a 1 = (m 1 : ℝ) := by
      have := congrFun hm 1
      simpa [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] using this
    have ha0 : a 0 = ((m 0 - m 1 : ℤ) : ℝ) / 2 := by push_cast; linarith
    have ha1 : a 1 = ((m 0 + m 1 : ℤ) : ℝ) / 2 := by push_cast; linarith
    have hpar : (m 0 - m 1) % 2 = (m 0 + m 1) % 2 := by omega
    rcases Int.emod_two_eq_zero_or_one (m 0 - m 1) with h0 | h1
    · left
      refine ⟨![-((m 0 - m 1) / 2), -((m 0 + m 1) / 2)], ?_⟩
      have hdiv0 : (m 0 - m 1 : ℤ) = 2 * ((m 0 - m 1) / 2) := by omega
      have hdiv1 : (m 0 + m 1 : ℤ) = 2 * ((m 0 + m 1) / 2) := by omega
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have : ((m 0 - m 1 : ℤ) : ℝ) = 2 * (((m 0 - m 1) / 2 : ℤ) : ℝ) := by exact_mod_cast hdiv0
        push_cast; linarith
      · simp only [Pi.sub_apply]
        have : ((m 0 + m 1 : ℤ) : ℝ) = 2 * (((m 0 + m 1) / 2 : ℤ) : ℝ) := by exact_mod_cast hdiv1
        push_cast; linarith
    · right
      refine ⟨![-((m 0 - m 1 - 1) / 2), -((m 0 + m 1 - 1) / 2)], ?_⟩
      have hdiv0 : (m 0 - m 1 : ℤ) = 2 * ((m 0 - m 1 - 1) / 2) + 1 := by omega
      have hdiv1 : (m 0 + m 1 : ℤ) = 2 * ((m 0 + m 1 - 1) / 2) + 1 := by omega
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have : ((m 0 - m 1 : ℤ) : ℝ) = 2 * (((m 0 - m 1 - 1) / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast hdiv0
        push_cast; linarith
      · simp only [Pi.sub_apply]
        have : ((m 0 + m 1 : ℤ) : ℝ) = 2 * (((m 0 + m 1 - 1) / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast hdiv1
        push_cast; linarith
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨![-(k 0 + k 1), k 0 - k 1], ?_⟩
      obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub] at ha0 ha1
      ext i; fin_cases i <;>
      · simp [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub, Int.cast_add,
          Int.cast_neg]
        ring
    · refine ⟨![1 - (k 0 + k 1), k 0 - k 1], ?_⟩
      obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
      ext i; fin_cases i
      · simp [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub, Int.cast_neg]
        ring
      · simp [sl2Real, rotMat4, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub]

/-- **Theorem 3.1 (`thm:units`, Part (ii), hexagonal fixed set)**:
$\mathrm{Fix}(S_3) = \{(0,0), (1/3, 2/3), (2/3, 1/3)\}$ on $\mathbb{R}^2/\mathbb{Z}^2$. -/
theorem fixedTorusSet_rotMat3 :
    fixedTorusSet rotMat3 =
      {toHolonomyTorus ![0, 0], toHolonomyTorus ![1 / 3, 2 / 3],
       toHolonomyTorus ![2 / 3, 1 / 3]} := by
  ext x
  obtain ⟨a, rfl⟩ := toHolonomyTorus_surjective x
  rw [toHolonomyTorus_mem_fixedTorusSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, toHolonomyTorus_eq_iff_vec]
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : a 0 + a 1 = (m 0 : ℝ) := by
      have := congrFun hm 0
      simpa [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] using this
    have hm1 : -a 0 + 2 * a 1 = (m 1 : ℝ) := by
      have := congrFun hm 1
      simp [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] at this
      linarith
    have ha0 : a 0 = ((2 * m 0 - m 1 : ℤ) : ℝ) / 3 := by push_cast; linarith
    have ha1 : a 1 = ((m 0 + m 1 : ℤ) : ℝ) / 3 := by push_cast; linarith
    let r : ℤ := (2 * m 0 - m 1) % 3
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · left
      refine ⟨![-((2 * m 0 - m 1) / 3), -((m 0 + m 1) / 3)], ?_⟩
      have hd0 : (2 * m 0 - m 1 : ℤ) = 3 * ((2 * m 0 - m 1) / 3) := by omega
      have hd1 : (m 0 + m 1 : ℤ) = 3 * ((m 0 + m 1) / 3) := by omega
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have : ((2 * m 0 - m 1 : ℤ) : ℝ) = 3 * (((2 * m 0 - m 1) / 3 : ℤ) : ℝ) := by
          exact_mod_cast hd0
        push_cast; linarith
      · simp only [Pi.sub_apply]
        have : ((m 0 + m 1 : ℤ) : ℝ) = 3 * (((m 0 + m 1) / 3 : ℤ) : ℝ) := by
          exact_mod_cast hd1
        push_cast; linarith
    · right; left
      refine ⟨![-((2 * m 0 - m 1 - 1) / 3), -((m 0 + m 1 - 2) / 3)], ?_⟩
      have hd0 : (2 * m 0 - m 1 : ℤ) = 3 * ((2 * m 0 - m 1 - 1) / 3) + 1 := by omega
      have hd1 : (m 0 + m 1 : ℤ) = 3 * ((m 0 + m 1 - 2) / 3) + 2 := by omega
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have : ((2 * m 0 - m 1 : ℤ) : ℝ) = 3 * (((2 * m 0 - m 1 - 1) / 3 : ℤ) : ℝ) + 1 := by
          exact_mod_cast hd0
        push_cast; linarith
      · simp only [Pi.sub_apply]
        have : ((m 0 + m 1 : ℤ) : ℝ) = 3 * (((m 0 + m 1 - 2) / 3 : ℤ) : ℝ) + 2 := by
          exact_mod_cast hd1
        push_cast; linarith
    · right; right
      refine ⟨![-((2 * m 0 - m 1 - 2) / 3), -((m 0 + m 1 - 1) / 3)], ?_⟩
      have hd0 : (2 * m 0 - m 1 : ℤ) = 3 * ((2 * m 0 - m 1 - 2) / 3) + 2 := by omega
      have hd1 : (m 0 + m 1 : ℤ) = 3 * ((m 0 + m 1 - 1) / 3) + 1 := by omega
      ext i; fin_cases i
      · simp only [Pi.sub_apply]
        have : ((2 * m 0 - m 1 : ℤ) : ℝ) = 3 * (((2 * m 0 - m 1 - 2) / 3 : ℤ) : ℝ) + 2 := by
          exact_mod_cast hd0
        push_cast; linarith
      · simp only [Pi.sub_apply]
        have : ((m 0 + m 1 : ℤ) : ℝ) = 3 * (((m 0 + m 1 - 1) / 3 : ℤ) : ℝ) + 1 := by
          exact_mod_cast hd1
        push_cast; linarith
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨![-(k 0 + k 1), k 0 - 2 * k 1], ?_⟩
      obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub] at ha0 ha1
      ext i; fin_cases i <;>
      · simp [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub, Int.cast_add,
          Int.cast_neg, Int.cast_mul]
        ring
    · refine ⟨![1 - (k 0 + k 1), 1 + k 0 - 2 * k 1], ?_⟩
      obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
      ext i; fin_cases i <;>
      · simp [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub, Int.cast_add,
          Int.cast_neg, Int.cast_mul]
        ring
    · refine ⟨![1 - (k 0 + k 1), k 0 - 2 * k 1], ?_⟩
      obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
      ext i; fin_cases i <;>
      · simp [sl2Real, rotMat3, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub, Int.cast_add,
          Int.cast_neg, Int.cast_mul]
        ring

/-- **Remark 3.2 (`rem:delicate`, Part 1)**: The order-six rotation $S_6$ fixes only the origin
$(0,0)$ on $\mathbb{R}^2/\mathbb{Z}^2$ and swaps the two hexagonal deep holes $(1/3, 2/3)$ and
$(2/3, 1/3)$. -/
theorem fixedTorusSet_rotMat6 :
    fixedTorusSet rotMat6 = {toHolonomyTorus ![0, 0]} := by
  ext x
  obtain ⟨a, rfl⟩ := toHolonomyTorus_surjective x
  rw [toHolonomyTorus_mem_fixedTorusSet_iff]
  simp only [Set.mem_singleton_iff, toHolonomyTorus_eq_iff_vec]
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : a 1 = (m 0 : ℝ) := by
      have := congrFun hm 0
      simpa [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] using this
    have hm1 : -a 0 + a 1 = (m 1 : ℝ) := by
      have := congrFun hm 1
      simpa [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, Fin.sum_univ_two] using this
    refine ⟨![m 1 - m 0, -m 0], ?_⟩
    ext i; fin_cases i
    · simp [Int.cast_sub]; linarith
    · simp [hm0, Int.cast_neg]
  · rintro ⟨k, hk⟩
    obtain ⟨ha0, ha1⟩ := eq_of_sub_eq_intCast hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub] at ha0 ha1
    refine ⟨![-k 1, k 0 - k 1], ?_⟩
    ext i; fin_cases i
    · simp [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_neg]
    · simp [sl2Real, rotMat6, mkSL2, mulVec, dotProduct, ha0, ha1, Int.cast_sub]
      ring

theorem rotMat6_swaps_hex_deepHoles :
    actTorus rotMat6 (toHolonomyTorus ![1 / 3, 2 / 3]) = toHolonomyTorus ![2 / 3, 1 / 3] ∧
    actTorus rotMat6 (toHolonomyTorus ![2 / 3, 1 / 3]) = toHolonomyTorus ![1 / 3, 2 / 3] := by
  constructor
  · rw [actTorus_toHolonomyTorus, toHolonomyTorus_eq_iff_vec]
    refine ⟨![1, 0], ?_⟩
    ext i; fin_cases i
    · simp [sl2Real, rotMat6, mkSL2]
      norm_num
    · simp [sl2Real, rotMat6, mkSL2]
  · rw [actTorus_toHolonomyTorus, toHolonomyTorus_eq_iff_vec]
    refine ⟨![0, 0], ?_⟩
    ext i; fin_cases i
    · simp [sl2Real, rotMat6, mkSL2]
      norm_num
    · simp [sl2Real, rotMat6, mkSL2]

/-! ### 3. Gradient Vanishing and Hessian Isotropy (`thm:units`, Part (iii) & `rem:delicate`) -/

/-- **Theorem 3.1 (`thm:units`, Part (iii), gradient vanishing)**: If $S \in SL_2(\mathbb{Z})$ has
order $N \ge 3$, $a_0$ projects to a fixed point of $S$ on $\mathbb{R}^2/\mathbb{Z}^2$, and $F$ is
differentiable and invariant under $S$ and $\mathbb{Z}^2$, then $\nabla F(a_0) = 0$. -/
theorem fderiv_eq_zero_of_isProperAutomorphism {S : SpecialLinearGroup (Fin 2) ℤ}
    (hord : 3 ≤ orderOf S) {a₀ : Fin 2 → ℝ} (hfix : toHolonomyTorus a₀ ∈ fixedTorusSet S)
    {F : (Fin 2 → ℝ) → ℝ} (hF_diff : Differentiable ℝ F)
    (hF_S : ∀ x : Fin 2 → ℝ, F (sl2Real S *ᵥ x) = F x)
    (hF_Z : ∀ (k : Fin 2 → ℤ) (x : Fin 2 → ℝ), F (fun i ↦ x i + (k i : ℝ)) = F x) :
    fderiv ℝ F a₀ = 0 := by
  obtain ⟨m, hm⟩ := (toHolonomyTorus_mem_fixedTorusSet_iff S a₀).mp hfix
  have ha₀_S : sl2Real S *ᵥ a₀ = fun i ↦ a₀ i + ((-m i : ℤ) : ℝ) := by
    ext i
    have hi := congrFun hm i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Int.cast_neg] at hi ⊢
    linarith
  let L_S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (sl2Real S))
  have hcomp : fderiv ℝ (fun x ↦ F (sl2Real S *ᵥ x)) a₀ =
      (fderiv ℝ F (sl2Real S *ᵥ a₀)).comp L_S :=
    (hF_diff (sl2Real S *ᵥ a₀)).hasFDerivAt.comp a₀ L_S.hasFDerivAt |>.fderiv
  have hshift_deriv : fderiv ℝ F (sl2Real S *ᵥ a₀) = fderiv ℝ F a₀ := by
    let c : Fin 2 → ℝ := fun i ↦ ((-m i : ℤ) : ℝ)
    have hfun : (fun x ↦ F (x + c)) = F := funext fun x ↦ hF_Z (-m) x
    have htr : fderiv ℝ (fun x ↦ F (x + c)) a₀ = fderiv ℝ F (a₀ + c) :=
      ((hF_diff (a₀ + c)).hasFDerivAt.comp a₀ ((hasFDerivAt_id a₀).add_const c)).fderiv
    have htr' : fderiv ℝ F (a₀ + c) = fderiv ℝ F a₀ := by
      rw [← htr, hfun]
    have ha_eq : sl2Real S *ᵥ a₀ = a₀ + c := ha₀_S
    rw [ha_eq]
    exact htr'
  have hinv_deriv : (fderiv ℝ F a₀).comp L_S = fderiv ℝ F a₀ := by
    have h0 := congrFun (congrArg (fderiv ℝ) (funext hF_S)) a₀
    rw [hcomp, hshift_deriv] at h0
    exact h0
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - sl2Real S
  have hA_cast : A = (1 - S.1).map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sl2Real]
  have hA_det : A.det ≠ 0 := by
    rw [hA_cast, ← Int.cast_det]
    exact Int.cast_ne_zero.mpr (det_one_sub_ne_zero_of_orderOf_ge_three hord)
  let g : Fin 2 → ℝ := fun i ↦ fderiv ℝ F a₀ (Pi.single i 1)
  have hg_orth : Aᵀ *ᵥ g = 0 := by
    ext i
    have h0 := congrArg (fun f ↦ f (Pi.single i 1)) hinv_deriv
    simp only [ContinuousLinearMap.comp_apply, L_S] at h0
    change fderiv ℝ F a₀ (sl2Real S *ᵥ Pi.single i 1) = fderiv ℝ F a₀ (Pi.single i 1) at h0
    have hexp : fderiv ℝ F a₀ (sl2Real S *ᵥ Pi.single i 1) =
        sl2Real S 0 i * g 0 + sl2Real S 1 i * g 1 := by
      have hv : sl2Real S *ᵥ Pi.single i 1 =
          sl2Real S 0 i • (Pi.single 0 1 : Fin 2 → ℝ) +
          sl2Real S 1 i • (Pi.single 1 1 : Fin 2 → ℝ) := by
        ext k; fin_cases k <;> fin_cases i <;>
          simp [mulVec, dotProduct, Pi.single_apply]
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · simp at h0 hexp
      have hgi : fderiv ℝ F a₀ (Pi.single 0 1) = g 0 := rfl
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp at h0 hexp
      have hgi : fderiv ℝ F a₀ (Pi.single 1 1) = g 1 := rfl
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  have hg0 : g = 0 := by
    have hdetT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    calc g = (Aᵀ⁻¹ * Aᵀ) *ᵥ g := by
          rw [Matrix.nonsing_inv_mul Aᵀ hdetT.isUnit, Matrix.one_mulVec]
      _ = Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ g) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hg_orth, Matrix.mulVec_zero]
  have hg0' : g 0 = 0 ∧ g 1 = 0 := ⟨congrFun hg0 0, congrFun hg0 1⟩
  ext v
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
    ext k; fin_cases k <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change v 0 * g 0 + v 1 * g 1 = 0
  rw [hg0'.1, hg0'.2]
  ring

/-- **Theorem 3.1 (`thm:units`, Part (iii), Hessian isotropy / Schur's lemma)**: If
$S \in \mathrm{Aut}^+(Q_\tau)$ has order $N \ge 3$, $a_0$ projects to a fixed point of $S$, and
$F$ is $C^2$ and invariant under $S$ and $\mathbb{Z}^2$, then
$\mathrm{Hess}\,F(a_0) = c\,G_\tau^{-1}$ for some scalar $c \in \mathbb{R}$. -/
theorem hessian_proportional_invGramMatrix {τ : ℍ} {S : SpecialLinearGroup (Fin 2) ℤ}
    (hS : IsProperAutomorphism τ S) (hord : 3 ≤ orderOf S)
    {a₀ : Fin 2 → ℝ} (hfix : toHolonomyTorus a₀ ∈ fixedTorusSet S)
    {F : (Fin 2 → ℝ) → ℝ} (hF_c2 : ContDiff ℝ 2 F)
    (hF_S : ∀ x : Fin 2 → ℝ, F (sl2Real S *ᵥ x) = F x)
    (hF_Z : ∀ (k : Fin 2 → ℤ) (x : Fin 2 → ℝ), F (fun i ↦ x i + (k i : ℝ)) = F x) :
    ∃ c : ℝ, ∀ u v : Fin 2 → ℝ,
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v = c * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
  have hF_diff : Differentiable ℝ F := hF_c2.differentiable (by decide)
  obtain ⟨m, hm⟩ := (toHolonomyTorus_mem_fixedTorusSet_iff S a₀).mp hfix
  let cShift : Fin 2 → ℝ := fun i ↦ ((-m i : ℤ) : ℝ)
  have ha₀_S : sl2Real S *ᵥ a₀ = a₀ + cShift := by
    ext i
    have hi := congrFun hm i
    simp only [cShift, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Int.cast_neg] at hi ⊢
    linarith
  let L_S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (sl2Real S))
  have h1st (x : Fin 2 → ℝ) (u : Fin 2 → ℝ) :
      fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u) = fderiv ℝ F x u := by
    have hc : fderiv ℝ (fun y ↦ F (sl2Real S *ᵥ y)) x =
        (fderiv ℝ F (sl2Real S *ᵥ x)).comp L_S :=
      (hF_diff (sl2Real S *ᵥ x)).hasFDerivAt.comp x L_S.hasFDerivAt |>.fderiv
    have hfun : (fun y ↦ F (sl2Real S *ᵥ y)) = F := funext hF_S
    rw [hfun] at hc
    exact (congrArg (fun f ↦ f u) hc).symm
  have h2nd_inv (u v : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ fderiv ℝ F x (sl2Real S *ᵥ u)) a₀ (sl2Real S *ᵥ v) =
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v := by
    have hdiff_grad : Differentiable ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) :=
      ((hF_c2.fderiv_right (m := 1) le_rfl).differentiable (by decide)).clm_apply
        (differentiable_const _)
    have hcomp2 : fderiv ℝ (fun x ↦ fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u)) a₀ =
        (fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀)).comp L_S :=
      (hdiff_grad (sl2Real S *ᵥ a₀)).hasFDerivAt.comp a₀ L_S.hasFDerivAt |>.fderiv
    have hshift2 : fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀) =
        fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) a₀ := by
      have hgrad_Z (y : Fin 2 → ℝ) :
          fderiv ℝ F (y + cShift) (sl2Real S *ᵥ u) = fderiv ℝ F y (sl2Real S *ᵥ u) := by
        have htr : fderiv ℝ (fun z ↦ F (z + cShift)) y = fderiv ℝ F (y + cShift) :=
          (((hF_diff (y + cShift)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).add_const cShift)).fderiv).trans
            (ContinuousLinearMap.comp_id _)
        have hfun : (fun z ↦ F (z + cShift)) = F := funext (hF_Z (-m))
        rw [hfun] at htr
        exact congrArg (fun f ↦ f (sl2Real S *ᵥ u)) htr.symm
      have htr2 : fderiv ℝ (fun z ↦ fderiv ℝ F (z + cShift) (sl2Real S *ᵥ u)) a₀ =
          fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (a₀ + cShift) :=
        (((hdiff_grad (a₀ + cShift)).hasFDerivAt.comp a₀
          ((hasFDerivAt_id a₀).add_const cShift)).fderiv).trans
          (ContinuousLinearMap.comp_id _)
      rw [ha₀_S, ← htr2]
      exact congrFun (congrArg (fderiv ℝ) (funext hgrad_Z)) a₀
    rw [← hshift2]
    have h1 := congrArg (fun f ↦ f v) hcomp2
    simp only [ContinuousLinearMap.comp_apply, L_S] at h1
    change fderiv ℝ (fun x ↦ fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u)) a₀ v =
      fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀) (sl2Real S *ᵥ v) at h1
    rw [← h1]
    exact congrArg (fun f ↦ f v) (congrFun (congrArg (fderiv ℝ) (funext fun x ↦ h1st x u)) a₀)
  have h2nd_symm (u v : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v = fderiv ℝ (fun x ↦ fderiv ℝ F x v) a₀ u := by
    have hsym := ((hF_c2.contDiffAt (x := a₀)).isSymmSndFDerivAt (by simp)).eq u v
    have hclm (w₁ w₂ : Fin 2 → ℝ) :
        fderiv ℝ (fderiv ℝ F) a₀ w₁ w₂ = fderiv ℝ (fun x ↦ fderiv ℝ F x w₂) a₀ w₁ := by
      have hd : DifferentiableAt ℝ (fderiv ℝ F) a₀ :=
        (hF_c2.fderiv_right (m := 1) le_rfl).differentiable (by decide) a₀
      exact (congrArg (fun L ↦ L w₁)
        ((ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt.comp a₀ hd.hasFDerivAt).fderiv).symm
    rw [← hclm v u, ← hclm u v, hsym]
  let x := (τ : ℂ).re
  let y := (τ : ℂ).im
  have hy : y ≠ 0 := τ.im_pos.ne'
  have hy' : τ.im ≠ 0 := τ.im_pos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := mat2 (-x / y) (1 / y) (-1) 0
  have hMtM : Mᵀ * M = invGramMatrix τ := by
    rw [invGramMatrix_def]
    apply mat2_ext
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]
      field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]
      field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]
      field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, mat2_00, mat2_01, mat2_10, mat2_11]
    have : -x / y * 0 - 1 / y * -1 = 1 / y := by ring
    rw [this]
    exact one_div_ne_zero hy
  have hM_inv1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det.isUnit
  have hM_inv2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det.isUnit
  let R : Matrix (Fin 2) (Fin 2) ℝ := M * sl2Real S * M⁻¹
  have hR_orth : Rᵀ * R = 1 := by
    have hMt_det : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hMt_inv : Mᵀ⁻¹ * (Mᵀ * M) * M⁻¹ = 1 := by
      calc Mᵀ⁻¹ * (Mᵀ * M) * M⁻¹
        _ = (Mᵀ⁻¹ * Mᵀ) * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul Mᵀ hMt_det.isUnit, hM_inv1, Matrix.one_mul]
    calc Rᵀ * R
      _ = M⁻¹ᵀ * ((sl2Real S)ᵀ * (Mᵀ * M) * sl2Real S) * M⁻¹ := by
        simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M⁻¹ᵀ * invGramMatrix τ * M⁻¹ := by
        rw [hMtM, hS, Matrix.mul_assoc]
      _ = Mᵀ⁻¹ * (Mᵀ * M) * M⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMtM]
      _ = 1 := hMt_inv
  have hR_det : R.det = 1 := by
    simp only [R, Matrix.det_mul, det_sl2Real, Matrix.det_nonsing_inv, mul_one,
      Ring.inverse_eq_inv']
    exact mul_inv_cancel₀ hM_det
  have hR_rot : R 0 0 = R 1 1 ∧ R 1 0 = -R 0 1 ∧ R 0 0 ^ 2 + R 0 1 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hR_orth 0) 0
    have h11 := congrFun (congrFun hR_orth 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply_eq] at h00 h11
    rw [Matrix.det_fin_two] at hR_det
    have hsum_sq : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by
      linear_combination h00 + h11 - 2 * hR_det
    have h11_eq : R 0 0 = R 1 1 := sub_eq_zero.mp
      ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by linarith [sq_nonneg (R 0 1 + R 1 0)]) (sq_nonneg _)))
    have h10_eq : R 1 0 = -R 0 1 := eq_neg_of_add_eq_zero_right
      ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by linarith [sq_nonneg (R 0 0 - R 1 1)]) (sq_nonneg _)))
    refine ⟨h11_eq, h10_eq, ?_⟩
    linear_combination h00 - (R 1 0 - R 0 1) * h10_eq
  have hR01_ne : R 0 1 ≠ 0 := by
    intro h01
    have h00_sq : R 0 0 * R 0 0 = 1 := by
      have hsq1 : R 0 0 ^ 2 = 1 := by linear_combination hR_rot.2.2 - R 0 1 * h01
      rwa [sq] at hsq1
    have h11_sq : R 1 1 * R 1 1 = 1 := by rwa [← hR_rot.1]
    have hR_sq : R * R = 1 := by
      apply mat2_ext <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR_rot.2.1, h01, h00_sq, h11_sq,
          Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one (α := Fin 2)),
          Matrix.one_apply_ne (zero_ne_one (α := Fin 2)).symm]
        ring
    have hS_sq_real : sl2Real S * sl2Real S = 1 := by
      calc sl2Real S * sl2Real S
        _ = (M⁻¹ * R * M) * (M⁻¹ * R * M) := by
          simp only [R, Matrix.mul_assoc, Matrix.mul_one, ← Matrix.mul_assoc M⁻¹ M,
            hM_inv2, Matrix.one_mul]
        _ = M⁻¹ * (R * (M * M⁻¹) * R) * M := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * (R * R) * M := by rw [hM_inv1, Matrix.mul_one]
        _ = 1 := by rw [hR_sq, Matrix.mul_one, hM_inv2]
    have hS_sq : S ^ 2 = 1 := by
      ext i j
      have hij := congrFun (congrFun hS_sq_real i) j
      rw [sq]
      have hcast : (((S * S).1 i j : ℤ) : ℝ) = ((sl2Real S * sl2Real S) i j) := by
        simp [sl2Real, Matrix.mul_apply, Fin.sum_univ_two]
      have hcast_eq :
          (((S * S).1 i j : ℤ) : ℝ) = (((1 : SpecialLinearGroup (Fin 2) ℤ).1 i j : ℤ) : ℝ) := by
        rw [hcast, hij]
        fin_cases i <;> fin_cases j <;> simp
      exact Int.cast_inj.mp hcast_eq
    have hord_le : orderOf S ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hS_sq
    omega
  let b0 : Fin 2 → ℝ := M⁻¹ *ᵥ ![1, 0]
  let b1 : Fin 2 → ℝ := M⁻¹ *ᵥ ![0, 1]
  let H00 := fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ b0
  let H01 := fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ b1
  let H11 := fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ b1
  have hH10 : fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ b0 = H01 := h2nd_symm b1 b0
  have hSb0 : sl2Real S *ᵥ b0 = R 0 0 • b0 + R 1 0 • b1 := by
    have hmat : sl2Real S * M⁻¹ = M⁻¹ * R := by
      simp only [R, ← Matrix.mul_assoc, hM_inv2, Matrix.one_mul]
    have h1 : sl2Real S *ᵥ b0 = M⁻¹ *ᵥ (R *ᵥ ![1, 0]) := by
      dsimp [b0]
      rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    rw [h1]
    have hvec : R *ᵥ ![1, 0] = R 0 0 • ![1, 0] + R 1 0 • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hSb1 : sl2Real S *ᵥ b1 = R 0 1 • b0 + R 1 1 • b1 := by
    have hmat : sl2Real S * M⁻¹ = M⁻¹ * R := by
      simp only [R, ← Matrix.mul_assoc, hM_inv2, Matrix.one_mul]
    have h1 : sl2Real S *ᵥ b1 = M⁻¹ *ᵥ (R *ᵥ ![0, 1]) := by
      dsimp [b1]
      rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    rw [h1]
    have hvec : R *ᵥ ![0, 1] = R 0 1 • ![1, 0] + R 1 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hbilin (u₁ u₂ v₁ v₂ : ℝ) :
      fderiv ℝ (fun z ↦ fderiv ℝ F z (u₁ • b0 + u₂ • b1)) a₀ (v₁ • b0 + v₂ • b1) =
      u₁ * v₁ * H00 + (u₁ * v₂ + u₂ * v₁) * H01 + u₂ * v₂ * H11 := by
    have hlin1 (w : Fin 2 → ℝ) :
        fderiv ℝ (fun z ↦ fderiv ℝ F z (u₁ • b0 + u₂ • b1)) a₀ w =
        u₁ * fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ w +
        u₂ * fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ w := by
      rw [h2nd_symm (u₁ • b0 + u₂ • b1) w, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        h2nd_symm w b0, h2nd_symm w b1]
    rw [hlin1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hH10]
    ring
  have heq00 := h2nd_inv b0 b0
  rw [hSb0, hbilin] at heq00
  have heq01 := h2nd_inv b0 b1
  rw [hSb0, hSb1, hbilin] at heq01
  rcases hR_rot with ⟨hR11, hR10, hRsq⟩
  rw [← hR11] at heq01
  rw [hR10] at heq00 heq01
  have h1 : R 0 1 * (-2 * R 0 0 * H01 + R 0 1 * (H11 - H00)) = 0 := by
    linear_combination heq00 - H00 * hRsq
  have h2 : R 0 1 * (-2 * R 0 1 * H01 - R 0 0 * (H11 - H00)) = 0 := by
    linear_combination heq01 - H01 * hRsq
  have h1' : -2 * R 0 0 * H01 + R 0 1 * (H11 - H00) = 0 :=
    (mul_eq_zero.mp h1).resolve_left hR01_ne
  have h2' : -2 * R 0 1 * H01 - R 0 0 * (H11 - H00) = 0 :=
    (mul_eq_zero.mp h2).resolve_left hR01_ne
  have hH01_zero : H01 = 0 := by
    have hsum : -2 * (R 0 0 ^ 2 + R 0 1 ^ 2) * H01 = 0 := by
      linear_combination R 0 0 * h1' + R 0 1 * h2'
    rw [hRsq, mul_one] at hsum
    linarith
  have hH11_eq : H11 = H00 := by
    have hsum : (R 0 0 ^ 2 + R 0 1 ^ 2) * (H11 - H00) = 0 := by
      linear_combination R 0 1 * h1' - R 0 0 * h2'
    rw [hRsq, one_mul] at hsum
    linarith
  refine ⟨H00, fun u v ↦ ?_⟩
  let mu := M *ᵥ u
  let mv := M *ᵥ v
  have hu_decomp : u = mu 0 • b0 + mu 1 • b1 := by
    have hmu : mu = mu 0 • ![1, 0] + mu 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    calc u = M⁻¹ *ᵥ mu := by dsimp [mu]; rw [Matrix.mulVec_mulVec, hM_inv2, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (mu 0 • ![1, 0] + mu 1 • ![0, 1]) := by conv_lhs => rw [hmu]
      _ = mu 0 • b0 + mu 1 • b1 := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hv_decomp : v = mv 0 • b0 + mv 1 • b1 := by
    have hmv : mv = mv 0 • ![1, 0] + mv 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    calc v = M⁻¹ *ᵥ mv := by dsimp [mv]; rw [Matrix.mulVec_mulVec, hM_inv2, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (mv 0 • ![1, 0] + mv 1 • ![0, 1]) := by conv_lhs => rw [hmv]
      _ = mv 0 • b0 + mv 1 • b1 := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hquad_M : u ⬝ᵥ (invGramMatrix τ *ᵥ v) = mu 0 * mv 0 + mu 1 * mv 1 := by
    rw [← hMtM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [mu, mv, dotProduct, Fin.sum_univ_two]
  rw [hquad_M, hu_decomp, hv_decomp, hbilin, hH01_zero, hH11_eq]
  ring

/-- **Remark 3.2 (`rem:delicate`, Part 2)**: The lowest spectral function $\delta_\tau(a)$ has a
conical singularity at a deep hole and is not differentiable there. -/
theorem not_differentiableAt_minDualQuad_square_half :
    ¬ DifferentiableAt ℝ (minDualQuad squareModulus) ![1 / 2, 1 / 2] := by
  intro hdiff
  have hsq_eq : squareModulus = imaginaryModulus (by norm_num : (0 : ℝ) < 1) := by
    ext
    rw [squareModulus_def, imaginaryModulus_def]
    simp
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 / 2 + t, 1 / 2]
  have hγ_diff : Differentiable ℝ γ := by
    rw [differentiable_pi]
    intro i; fin_cases i
    · exact (differentiable_id.const_add (1 / 2 : ℝ))
    · exact differentiable_const _
  have hγ0 : γ 0 = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [γ]
  have hdiff' : DifferentiableAt ℝ (minDualQuad squareModulus) (γ 0) :=
    hγ0.symm ▸ hdiff
  have hcomp : DifferentiableAt ℝ (fun t ↦ minDualQuad squareModulus (γ t)) 0 :=
    hdiff'.comp 0 (hγ_diff 0)
  have hval (t : ℝ) (ht0 : -1 / 2 ≤ t) (ht1 : t ≤ 1 / 2) :
      minDualQuad squareModulus (γ t) = (1 / 2 - |t|) ^ 2 + 1 / 4 := by
    rw [hsq_eq, minDualQuad_imaginary_axis (t := 1) (by norm_num : (0 : ℝ) < 1)]
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, distInt_half, one_pow, div_one]
    have hdist : distInt (1 / 2 + t) = 1 / 2 - |t| := by
      rcases le_or_gt 0 t with hpos | hneg
      · rw [abs_of_nonneg hpos]
        refine le_antisymm ?_ (le_ciInf fun m ↦ ?_)
        · have := distInt_le_abs_add (1 / 2 + t) (-1)
          rw [show ((-1 : ℤ) : ℝ) + (1 / 2 + t) = -(1 / 2 - t) by push_cast; ring,
            abs_neg, abs_of_nonneg (by linarith)] at this
          exact this
        · rcases le_or_gt m 0 with hm0 | hm1
          · have hm_le : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
            have : 1 / 2 + t - (m : ℝ) ≥ 1 / 2 - t := by linarith
            exact (le_abs_self _).trans' this
          · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            have : (m : ℝ) - (1 / 2 + t) ≥ 1 / 2 - t := by linarith
            rw [abs_sub_comm]
            exact (le_abs_self _).trans' this
      · rw [abs_of_neg hneg]
        refine le_antisymm ?_ (le_ciInf fun m ↦ ?_)
        · have := distInt_le_abs_add (1 / 2 + t) 0
          rw [Int.cast_zero, zero_add, abs_of_nonneg (by linarith)] at this
          linarith
        · rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
          · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
            have : 1 / 2 + t - (m : ℝ) ≥ 1 / 2 - -t := by linarith
            exact (le_abs_self _).trans' this
          · rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
            linarith
          · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            have : (m : ℝ) - (1 / 2 + t) ≥ 1 / 2 - -t := by linarith
            rw [abs_sub_comm]
            exact (le_abs_self _).trans' this
    rw [hdist]
    norm_num
  have hderiv_eq : HasDerivAt (fun t ↦ minDualQuad squareModulus (γ t))
      (deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0) 0 := hcomp.hasDerivAt
  have hlim : Filter.Tendsto
      (fun t ↦ t⁻¹ • (minDualQuad squareModulus (γ t) - minDualQuad squareModulus (γ 0)))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0)) := by
    simpa only [zero_add] using hderiv_eq.tendsto_slope_zero
  have hr : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (minDualQuad squareModulus (γ t) - minDualQuad squareModulus (γ 0)) = -1 + t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [hval t (by linarith [ht.1]) ht.2.le, hval 0 (by norm_num) (by norm_num),
      abs_of_pos ht.1, abs_zero, smul_eq_mul]
    have ht_ne : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  have hl : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      t⁻¹ • (minDualQuad squareModulus (γ t) - minDualQuad squareModulus (γ 0)) = 1 + t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with t ht
    rw [hval t ht.1.le (by linarith [ht.2]), hval 0 (by norm_num) (by norm_num),
      abs_of_neg ht.2, abs_zero, smul_eq_mul]
    have ht_ne : t ≠ 0 := ht.2.ne
    field_simp
    ring
  have hlim_r : Filter.Tendsto
      (fun t ↦ t⁻¹ • (minDualQuad squareModulus (γ t) - minDualQuad squareModulus (γ 0)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0)) :=
    hlim.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hlim_l : Filter.Tendsto
      (fun t ↦ t⁻¹ • (minDualQuad squareModulus (γ t) - minDualQuad squareModulus (γ 0)))
      (nhdsWithin 0 (Set.Iio 0))
      (nhds (deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0)) :=
    hlim.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
  have hd_r : deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0 = -1 := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -1 + t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 + 0)) :=
      (continuous_const.add continuous_id).continuousWithinAt
    rw [add_zero] at h1
    exact tendsto_nhds_unique (hlim_r.congr' hr) h1
  have hd_l : deriv (fun t ↦ minDualQuad squareModulus (γ t)) 0 = 1 := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 + t) (nhdsWithin 0 (Set.Iio 0)) (nhds (1 + 0)) :=
      (continuous_const.add continuous_id).continuousWithinAt
    rw [add_zero] at h1
    exact tendsto_nhds_unique (hlim_l.congr' hl) h1
  linarith

end Papers.arxiv_2608_16501
