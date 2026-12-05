module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33422.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Characterizations
import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.TwoDimNum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Two-Dimensional Numerical Radius Orthographs (`arXiv:2610.33422`, Section 3)

This module formalizes Section 3 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`), establishing two-dimensional numerical radius orthogonality
characterizations and the exact diameters `(matNumRadiusGraph 2).ediam = 3` and
`(hermNumRadiusGraph 2).ediam = 2`.

## Main declarations

- `Papers.arxiv_2610_33422.prop_6_1`: equivalence `x ⊗ y ⊥_w u ⊗ v ↔ ‖⟪u, x⟫_ℂ‖ ≤ ‖⟪u, y⟫_ℂ‖`
  for orthonormal pairs `{x, y}` and `{u, v}` in `ℂ^2`.
- `Papers.arxiv_2610_33422.prop_4_2`: off-diagonal modulus rigidity when `‖A 0 0‖ = w(A)`.
- `Papers.arxiv_2610_33422.prop_6_2`: mutual orthogonality of `A` with `x ⊗ y` and `y ⊗ x`
  for an attaining unit vector `x` and orthogonal unit vector `y`.
- `Papers.arxiv_2610_33422.prop_7_1`: mutual numerical radius orthogonality between
  `diagonal ![1, (a : ℂ)]` (`|a| ≤ 1`) and `B_θ = ![![0, exp (i θ)], ![exp (-i θ), 0]]`.
- `Papers.arxiv_2610_33422.claim_prop6_3`: vanishing of any `C` with `A ⊥⊥_w C ⊥⊥_w B` for the
  witness pair `A = !![5, i; i, 1]`, `B = !![2, 1; 0, 4]`.
- `Papers.arxiv_2610_33422.thm_3_1_mat`: `(matNumRadiusGraph 2).ediam = 3`.
- `Papers.arxiv_2610_33422.thm_3_1_herm`: `(hermNumRadiusGraph 2).ediam = 2`.

## Source correspondence

- `orthograph-SQH.tex`, Section 3 (lines 282–607):
  - `\label{prop6.1}` (lines 303–305): `prop_6_1`.
  - `\label{prop4.2}` (lines 333–340): `prop_4_2`.
  - `\label{prop6.2}` (lines 363–366): `prop_6_2`.
  - `\label{prop7.1}` (lines 412–424): `prop_7_1`.
  - `\label{prop6.3}` (lines 295–298, 458–607): `claim_prop6_3`, `thm_3_1_mat`, `thm_3_1_herm`
    (Case 1 of the proof in lines 501–505 asserts uniqueness of the attaining ray when `W(C)`
    has nonzero center, which fails in general; `claim_prop6_3` proves the Claim unconditionally
    via Bloch-sphere analysis).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate Topology
open Matrix

namespace Papers.arxiv_2610_33422

/-! ### Elementary Helpers for `2 × 2` Matrices and Graphs -/

section Helpers

private lemma norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 := by nlinarith [norm_nonneg x]

private lemma norm_sq_finTwo (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_finThree_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(!₂[x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_eq_one_of_sq (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 1
    simpa [Real.norm_eq_abs, sq_abs] using h)

private lemma finThree_eq_coords {v : EuclideanSpace ℝ (Fin 3)} {x y z : ℝ}
    (hv : v = !₂[x, y, z]) : v 0 = x ∧ v 1 = y ∧ v 2 = z := by rw [hv]; exact ⟨rfl, rfl, rfl⟩

private lemma inner_finTwo_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, ← RCLike.star_def]; ring

private lemma inner_toEuclideanLin_finTwo (A : ComplexMat 2) (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, A.toEuclideanLin y⟫_ℂ =
      star (x 0) * (A 0 0 * y 0 + A 0 1 * y 1) + star (x 1) * (A 1 0 * y 0 + A 1 1 * y 1) := by
  simp only [inner_finTwo_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

private lemma star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf

private lemma exp_phase_matrix_isHermitian (θ : ℝ) :
    (Matrix.of ![![0, Complex.exp (Complex.I * θ)],
      ![Complex.exp (-(Complex.I * θ)), 0]]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, ← Complex.exp_conj]

private lemma exp_phase_matrix_ne_zero (θ : ℝ) :
    Matrix.of ![![0, Complex.exp (Complex.I * θ)],
      ![Complex.exp (-(Complex.I * θ)), 0]] ≠ 0 := by
  intro h; have h01 := congrArg (fun M : ComplexMat 2 ↦ M 0 1) h; simp at h01

private lemma exp_phase_matrix_sq (θ : ℝ) :
    let B : ComplexMat 2 := Matrix.of ![![0, Complex.exp (Complex.I * θ)],
      ![Complex.exp (-(Complex.I * θ)), 0]]
    B * B = 1 := by
  intro B
  have hexp : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp' : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 :=
    (mul_comm _ _).trans hexp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two, hexp, hexp']

private lemma edist_le_one_of_eq_or_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : u = v ∨ G.Adj u v) : G.edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · simpa using G.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)

private lemma one_lt_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 1 < G.edist u v := by
  by_contra hle; push Not at hle
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle)
  have hp1 : p.length ≤ 1 := Nat.cast_le.mp (hp.symm ▸ hle)
  match p, hp1 with
  | .nil, _ => exact hne rfl
  | .cons h1 .nil, _ => exact hnadj h1

private lemma ofReal_norm_sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_sq_ofReal_add_I (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma mat_edist_le_one {A B : ComplexMat 2} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : matMutualNumRadiusOrth A B) : (matNumRadiusGraph 2).edist
      (Projectivization.mk ℂ A hA) (Projectivization.mk ℂ B hB) ≤ 1 := by
  apply edist_le_one_of_eq_or_adj
  by_cases heq : Projectivization.mk ℂ A hA = Projectivization.mk ℂ B hB
  · exact Or.inl heq
  · rw [matNumRadiusGraph_eq, Matrix.numRadiusOrthograph_adj_mk]
    rw [matMutualNumRadiusOrth_iff] at h; exact Or.inr ⟨heq, h.1, h.2⟩

private lemma herm_edist_le_one {A B : HermitianMat 2} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : matMutualNumRadiusOrth A.1 B.1) : (hermNumRadiusGraph 2).edist
      (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB) ≤ 1 := by
  apply edist_le_one_of_eq_or_adj
  by_cases heq : Projectivization.mk ℝ A hA = Projectivization.mk ℝ B hB
  · exact Or.inl heq
  · rw [hermNumRadiusGraph_eq, Matrix.numRadiusOrthographHermitian_adj_mk]
    rw [matMutualNumRadiusOrth_iff] at h; exact Or.inr ⟨heq, h.1, h.2⟩

end Helpers

/-! ### Section 3 Propositions (`prop6.1`, `prop4.2`, `prop6.2`, `prop7.1`) -/

section Propositions

/-- **Proposition 3.2**: for orthonormal pairs `{x, y}` and `{u, v}` in
`ℂ^2`, `x ⊗ y ⊥_w u ⊗ v` holds if and only if `|⟨u, x⟩| ≤ |⟨u, y⟩|`. -/
theorem prop_6_1 {x y u v : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ unitSphere (EuclideanSpace ℂ (Fin 2)))
    (hy : y ∈ unitSphere (EuclideanSpace ℂ (Fin 2))) (hxy : ⟪x, y⟫_ℂ = 0)
    (hu : u ∈ unitSphere (EuclideanSpace ℂ (Fin 2)))
    (hv : v ∈ unitSphere (EuclideanSpace ℂ (Fin 2))) (huv : ⟪u, v⟫_ℂ = 0) :
    matNumRadiusOrth (Matrix.rankOne ℂ x y) (Matrix.rankOne ℂ u v) ↔
      ‖⟪u, x⟫_ℂ‖ ≤ ‖⟪u, y⟫_ℂ‖ := by
  rw [mem_unitSphere_iff] at hx hy hu hv
  rw [matNumRadiusOrth_iff]
  exact Matrix.isNumericalRadiusOrthogonal_rankOne_iff hx hy hxy hu hv huv

/-- **Proposition 3.3**: if the `(0, 0)` diagonal entry of `A ∈ M₂(ℂ)`
attains `w(A)`, then `‖A 0 1‖ = ‖A 1 0‖ ≤ ‖A 0 0‖`. -/
theorem prop_4_2 (A : ComplexMat 2) (h : ‖A 0 0‖ = A.numericalRadius) :
    ‖A 0 1‖ = ‖A 1 0‖ ∧ ‖A 0 1‖ ≤ ‖A 0 0‖ :=
  Matrix.norm_offDiag_le_of_norm_diag_eq_numericalRadius A h

/-- **Proposition 3.4**: if a unit vector `x ∈ ℂ^2` satisfies
`|⟨Ax, x⟩| = w(A)`, then `A ⊥⊥_w x ⊗ y` and `A ⊥⊥_w y ⊗ x` for every unit vector `y` orthogonal
to `x`. -/
theorem prop_6_2 (A : ComplexMat 2) {x : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ unitSphere (EuclideanSpace ℂ (Fin 2)))
    (hmax : ‖⟪x, A.toEuclideanLin x⟫_ℂ‖ = A.numericalRadius) :
    ∀ y ∈ unitSphere (EuclideanSpace ℂ (Fin 2)), ⟪x, y⟫_ℂ = 0 →
      matMutualNumRadiusOrth A (Matrix.rankOne ℂ x y) ∧
        matMutualNumRadiusOrth A (Matrix.rankOne ℂ y x) := by
  intro y hy hxy
  rw [mem_unitSphere_iff] at hx hy
  obtain ⟨h1, h2, h3, h4⟩ :=
    Matrix.isNumericalRadiusOrthogonal_rankOne_of_norm_inner_eq_numericalRadius
      A hx hy hxy hmax
  simp only [matMutualNumRadiusOrth_iff]
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

private lemma diag_mutualNumRadiusOrth_expPhase {a : ℝ} (ha : |a| ≤ 1) (θ : ℝ) :
    matMutualNumRadiusOrth (Matrix.diagonal ![1, (a : ℂ)])
      (Matrix.of ![![0, Complex.exp (Complex.I * θ)],
        ![Complex.exp (-(Complex.I * θ)), 0]]) := by
  let A : ComplexMat 2 := Matrix.diagonal ![1, (a : ℂ)]
  let B : ComplexMat 2 := Matrix.of ![![0, Complex.exp (Complex.I * θ)],
    ![Complex.exp (-(Complex.I * θ)), 0]]
  have hA_le : A.numericalRadius ≤ 1 := by
    rw [Matrix.numericalRadius_le_iff zero_le_one]
    simp only [Matrix.mem_numericalRange_iff]
    rintro _ ⟨u, hu, rfl⟩
    have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by simpa [hu] using (norm_sq_finTwo u).symm
    have hinner : ⟪u, A.toEuclideanLin u⟫_ℂ = ((‖u 0‖ ^ 2 + a * ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_toEuclideanLin_finTwo]
      simp only [A, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, add_zero, zero_add]
      have h0 : star (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := (ofReal_norm_sq_eq (u 0)).symm
      have h1 : star (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := (ofReal_norm_sq_eq (u 1)).symm
      push_cast at h0 h1 ⊢
      linear_combination h0 + (a : ℂ) * h1
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have ha_bounds := abs_le.mp ha
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]
  have hB_le : B.numericalRadius ≤ 1 := by
    rw [Matrix.numericalRadius_le_iff zero_le_one]
    simp only [Matrix.mem_numericalRange_iff]
    rintro _ ⟨u, hu, rfl⟩
    have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by simpa [hu] using (norm_sq_finTwo u).symm
    have hexp1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hexp2 : ‖Complex.exp (-(Complex.I * θ))‖ = 1 := by
      rw [show -(Complex.I * ↑θ) = (-θ : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [inner_toEuclideanLin_finTwo]
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      add_zero]
    calc ‖star (u 0) * (Complex.exp (Complex.I * ↑θ) * u 1) +
          star (u 1) * (Complex.exp (-(Complex.I * ↑θ)) * u 0)‖
        ≤ ‖star (u 0) * (Complex.exp (Complex.I * ↑θ) * u 1)‖ +
          ‖star (u 1) * (Complex.exp (-(Complex.I * ↑θ)) * u 0)‖ := norm_add_le _ _
      _ = 2 * (‖u 0‖ * ‖u 1‖) := by
          simp only [norm_mul, norm_star, hexp1, hexp2, one_mul]; ring
      _ ≤ ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by nlinarith [sq_nonneg (‖u 0‖ - ‖u 1‖)]
      _ = 1 := hu_sq
  rw [matMutualNumRadiusOrth_iff, Matrix.isNumericalRadiusOrthogonal_def,
    Matrix.isNumericalRadiusOrthogonal_def]
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · calc A.numericalRadius ≤ 1 := hA_le
      _ = ‖(A + c • B) 0 0‖ := by simp [A, B]
      _ ≤ (A + c • B).numericalRadius := (A + c • B).norm_diag_le_numericalRadius 0
  · let s : ℝ := Real.sqrt 2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by positivity)
    let eθ : ℂ := Complex.exp (Complex.I * θ)
    have heθ_norm : ‖eθ‖ = 1 := by
      dsimp only [eθ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have heθ_star : star eθ = Complex.exp (-(Complex.I * θ)) := star_exp_I_mul θ
    have heθ_mul : star eθ * eθ = 1 := by rw [← ofReal_norm_sq_eq, heθ_norm]; norm_num
    have hs_inv_sq : star ((s : ℂ)⁻¹) * (s : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← ofReal_norm_sq_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        inv_pow, hs_sq]; norm_num
    let w : ℂ := c * (((1 + a : ℝ) : ℂ) / 2)
    have hpt (ε : ℝ) (hε : ε ^ 2 = 1) : ‖(ε : ℂ) + w‖ ≤ (B + c • A).numericalRadius := by
      let x : EuclideanSpace ℂ (Fin 2) := !₂[(s : ℂ)⁻¹ * eθ, (ε : ℂ) * (s : ℂ)⁻¹]
      have hx : ‖x‖ = 1 := norm_eq_one_of_sq (by
        rw [norm_sq_finTwo]
        change ‖(s : ℂ)⁻¹ * eθ‖ ^ 2 + ‖(ε : ℂ) * (s : ℂ)⁻¹‖ ^ 2 = 1
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          heθ_norm, mul_one, Real.norm_eq_abs, mul_pow, sq_abs, hε, one_mul, inv_pow, hs_sq]
        norm_num)
      have hε_star : star (ε : ℂ) = (ε : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hBx : ⟪x, B.toEuclideanLin x⟫_ℂ = (ε : ℂ) := by
        rw [inner_toEuclideanLin_finTwo]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
        rw [show B 0 0 = 0 by simp [B], show B 0 1 = eθ by rfl,
          show B 1 0 = star eθ by exact heθ_star.symm, show B 1 1 = 0 by simp [B], hε_star]
        calc _ = (star ((s : ℂ)⁻¹) * (s : ℂ)⁻¹) * (star eθ * eθ) * (2 * (ε : ℂ)) := by ring
          _ = (ε : ℂ) := by rw [hs_inv_sq, heθ_mul]; ring
      have hAx : ⟪x, A.toEuclideanLin x⟫_ℂ = ((1 + a : ℝ) : ℂ) / 2 := by
        rw [inner_toEuclideanLin_finTwo]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul']
        rw [show A 0 0 = 1 by simp [A], show A 0 1 = 0 by simp [A],
          show A 1 0 = 0 by simp [A], show A 1 1 = (a : ℂ) by simp [A], hε_star]
        have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
        calc _ = (star ((s : ℂ)⁻¹) * (s : ℂ)⁻¹) *
              (star eθ * eθ + ((ε : ℂ) * (ε : ℂ)) * (a : ℂ)) := by ring
          _ = ((1 + a : ℝ) : ℂ) / 2 := by rw [hs_inv_sq, heθ_mul, hεC]; push_cast; ring
      have hz : ⟪x, (B + c • A).toEuclideanLin x⟫_ℂ = (ε : ℂ) + w := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
          inner_smul_right, hBx, hAx, w]
      rw [← hz]
      exact (B + c • A).norm_le_numericalRadius_of_mem
        (Matrix.mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩)
    have hle₁ : ‖1 + w‖ ≤ (B + c • A).numericalRadius := by simpa using hpt 1 (by norm_num)
    have hle₂ : ‖-1 + w‖ ≤ (B + c • A).numericalRadius := by simpa using hpt (-1) (by norm_num)
    have htri : (2 : ℝ) ≤ ‖1 + w‖ + ‖-1 + w‖ := by
      calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
        _ = ‖(1 + w) - (-1 + w)‖ := by ring_nf
        _ ≤ ‖1 + w‖ + ‖-1 + w‖ := norm_sub_le _ _
    linarith

/-- **Proposition 3.5**: `A = diagonal ![1, (a : ℂ)]` with `|a| ≤ 1` and
`B_θ = ![![0, exp (i θ)], ![exp (-i θ), 0]]` satisfy `A ⊥⊥_w B_θ` (valid for arbitrary `θ : ℝ`,
generalizing `θ ∈ [0, 2π)`). -/
theorem prop_7_1 {a : ℝ} (ha : |a| ≤ 1) (θ : ℝ) :
    matMutualNumRadiusOrth (Matrix.diagonal ![1, (a : ℂ)])
      (Matrix.of ![![0, Complex.exp (Complex.I * θ)],
        ![Complex.exp (-(Complex.I * θ)), 0]]) :=
  diag_mutualNumRadiusOrth_expPhase ha θ

end Propositions

/-! ### Hermitian Diameter: `Diam Γ(ℍ₂, ⊥⊥_w) = 2` -/

section HermitianDiameter

private lemma exists_unitary_diag_abs_le_hermTwo {A : ComplexMat 2} (hA : A.IsHermitian)
    (hAne : A ≠ 0) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (a₁ a₂ : ℝ),
      a₁ ≠ 0 ∧ |a₂| ≤ |a₁| ∧
        (U : ComplexMat 2)ᴴ * A * U = Matrix.diagonal ![(a₁ : ℂ), (a₂ : ℂ)] := by
  let l := hA.eigenvalues
  let swap : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hswap_unit : swap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag0 : (hA.eigenvectorUnitary : ComplexMat 2)ᴴ * A * hA.eigenvectorUnitary =
      Matrix.diagonal ![(l 0 : ℂ), (l 1 : ℂ)] := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    have hsub : Matrix.diagonal (RCLike.ofReal ∘ l) =
        Matrix.diagonal ![(l 0 : ℂ), (l 1 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [l]
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using
      h.trans hsub
  have hl_ne : l 0 ≠ 0 ∨ l 1 ≠ 0 := by
    by_contra h0; push Not at h0; apply hAne
    have hU : (hA.eigenvectorUnitary : ComplexMat 2) *
        (hA.eigenvectorUnitary : ComplexMat 2)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    have hzero : Matrix.diagonal ![(l 0 : ℂ), (l 1 : ℂ)] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0.1, h0.2]
    rw [hzero] at hdiag0
    calc A = ((hA.eigenvectorUnitary : ComplexMat 2) *
          (hA.eigenvectorUnitary : ComplexMat 2)ᴴ) * A *
          ((hA.eigenvectorUnitary : ComplexMat 2) *
          (hA.eigenvectorUnitary : ComplexMat 2)ᴴ) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = (hA.eigenvectorUnitary : ComplexMat 2) * ((hA.eigenvectorUnitary : ComplexMat 2)ᴴ *
          A * (hA.eigenvectorUnitary : ComplexMat 2)) *
          (hA.eigenvectorUnitary : ComplexMat 2)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hdiag0]; simp
  by_cases hle : |l 1| ≤ |l 0|
  · have hl0 : l 0 ≠ 0 := hl_ne.elim id
      (fun h1 h0 ↦ by rw [h0, abs_zero] at hle; exact h1 (abs_nonpos_iff.mp hle))
    exact ⟨hA.eigenvectorUnitary, l 0, l 1, hl0, hle, hdiag0⟩
  · push Not at hle
    have hl1 : l 1 ≠ 0 := fun h1 ↦ by rw [h1, abs_zero] at hle; linarith [abs_nonneg (l 0)]
    let V : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨(hA.eigenvectorUnitary : ComplexMat 2) * swap,
        Submonoid.mul_mem _ hA.eigenvectorUnitary.2 hswap_unit⟩
    refine ⟨V, l 1, l 0, hl1, hle.le, ?_⟩
    have hV_mul : (V : ComplexMat 2)ᴴ * A * V = swapᴴ * ((hA.eigenvectorUnitary : ComplexMat 2)ᴴ *
        A * (hA.eigenvectorUnitary : ComplexMat 2)) * swap := by
      dsimp only [V]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hV_mul, hdiag0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swap, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma herm_mutual_expPhase_of_diag {A : ComplexMat 2} {U : ComplexMat 2}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (hle : |a₂| ≤ |a₁|)
    (hdiag : Uᴴ * A * U = Matrix.diagonal ![(a₁ : ℂ), (a₂ : ℂ)]) (θ : ℝ) :
    matMutualNumRadiusOrth A
      (U * Matrix.of ![![0, Complex.exp (Complex.I * θ)],
        ![Complex.exp (-(Complex.I * θ)), 0]] * Uᴴ) := by
  let M : ComplexMat 2 := Matrix.of ![![0, Complex.exp (Complex.I * θ)],
    ![Complex.exp (-(Complex.I * θ)), 0]]
  have hU_mul : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUMU : Uᴴ * (U * M * Uᴴ) * U = M := by
    calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hdiv : |a₂ / a₁| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr ha₁)]; exact hle
  have horth_diag := diag_mutualNumRadiusOrth_expPhase hdiv θ
  change matMutualNumRadiusOrth (Matrix.diagonal ![1, ((a₂ / a₁ : ℝ) : ℂ)]) M at horth_diag
  have hscale : (a₁⁻¹ : ℂ) • (Uᴴ * A * U) = Matrix.diagonal ![1, ((a₂ / a₁ : ℝ) : ℂ)] := by
    rw [hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha₁),
        div_eq_mul_inv, mul_comm]
  have ha₁_inv : (a₁⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ha₁)
  rw [matMutualNumRadiusOrth_iff] at horth_diag ⊢
  rw [← hscale, Matrix.isNumericalRadiusOrthogonal_smul_left_iff ha₁_inv,
    Matrix.isNumericalRadiusOrthogonal_smul_right_iff ha₁_inv, ← hUMU] at horth_diag
  exact ⟨(Matrix.isNumericalRadiusOrthogonal_conjTranspose_mul_mul_unitary hU _ _).mp
      horth_diag.1,
    (Matrix.isNumericalRadiusOrthogonal_conjTranspose_mul_mul_unitary hU _ _).mp horth_diag.2⟩

/-- **Theorem 3.1 (`\label{prop6.3}`, Hermitian case)**: the diameter of `Γ(ℍ₂, ⊥⊥_w)` is `2`. -/
theorem thm_3_1_herm : (hermNumRadiusGraph 2).ediam = 2 := by
  refine ediam_eq_of_le_of_exists_gt ?_ ?_
  · rw [SimpleGraph.ediam_le_iff]
    intro p q
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    have hA1 : A.1 ≠ 0 := fun h ↦ hA (Subtype.ext h)
    have hB1 : B.1 ≠ 0 := fun h ↦ hB (Subtype.ext h)
    have hAherm : A.1.IsHermitian := selfAdjoint.mem_iff.mp A.2
    have hBherm : B.1.IsHermitian := selfAdjoint.mem_iff.mp B.2
    obtain ⟨U, a₁, a₂, ha₁, ha₂_le, hU_diag⟩ :=
      exists_unitary_diag_abs_le_hermTwo hAherm hA1
    obtain ⟨V, b₁, b₂, hb₁, hb₂_le, hV_diag⟩ :=
      exists_unitary_diag_abs_le_hermTwo hBherm hB1
    let Um : ComplexMat 2 := U.1
    let Vm : ComplexMat 2 := V.1
    have hU_mul : Um * Umᴴ = 1 := by
      simpa [Um, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hU_mul' : Umᴴ * Um = 1 := by
      simpa [Um, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hV_mul : Vm * Vmᴴ = 1 := by
      simpa [Vm, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
    have hV_mul' : Vmᴴ * Vm = 1 := by
      simpa [Vm, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    let Z : ComplexMat 2 := Umᴴ * Vm
    let w : ℂ := star (Z 0 0) * Z 1 0
    let θ₀ : ℝ := Real.pi / 2 - w.arg
    let M₀ : ComplexMat 2 := Matrix.of ![![0, Complex.exp (Complex.I * θ₀)],
      ![Complex.exp (-(Complex.I * θ₀)), 0]]
    let C1 : ComplexMat 2 := Um * M₀ * Umᴴ
    have hC1_herm : C1.IsHermitian := by
      dsimp only [C1]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (exp_phase_matrix_isHermitian θ₀).eq]
      simp only [Matrix.mul_assoc]; rfl
    have hC1_ne : C1 ≠ 0 := by
      intro h0
      have hM0 : M₀ = 0 := by
        calc M₀ = (Umᴴ * Um) * M₀ * (Umᴴ * Um) := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
          _ = Umᴴ * C1 * Um := by simp only [C1, Matrix.mul_assoc]
          _ = 0 := by rw [h0]; simp
      exact exp_phase_matrix_ne_zero θ₀ hM0
    let C : HermitianMat 2 := ⟨C1, hC1_herm⟩
    have hC : C ≠ 0 := fun h ↦ hC1_ne (congrArg Subtype.val h)
    have hAC : matMutualNumRadiusOrth A.1 C.1 :=
      herm_mutual_expPhase_of_diag U.2 ha₁ ha₂_le hU_diag θ₀
    let N : ComplexMat 2 := Vmᴴ * C1 * Vm
    have hN_herm : N.IsHermitian := by
      dsimp only [N]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hC1_herm.eq]
      simp only [Matrix.mul_assoc]
    have hN00 : N 0 0 = 0 := by
      have hNV : N = Zᴴ * M₀ * Z := by
        dsimp only [N, C1, Z]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      have hprod : N 0 0 = ((2 * (Complex.exp (Complex.I * θ₀) * w).re : ℝ) : ℂ) := by
        rw [hNV]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M₀, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, (star_exp_I_mul θ₀).symm]
        have hterm :
            (star (Z 0 0) * 0 + star (Z 1 0) * star (Complex.exp (Complex.I * ↑θ₀))) * Z 0 0 +
              (star (Z 0 0) * Complex.exp (Complex.I * ↑θ₀) + star (Z 1 0) * 0) * Z 1 0 =
              Complex.exp (Complex.I * ↑θ₀) * w + star (Complex.exp (Complex.I * ↑θ₀) * w) := by
          dsimp only [w]; simp only [star_mul', star_star]; ring
        rw [hterm, Complex.star_def, Complex.add_conj]
      have hre : (Complex.exp (Complex.I * ↑θ₀) * w).re = 0 := by
        have hexp_mul :
            Complex.exp (Complex.I * ↑θ₀) * Complex.exp (↑w.arg * Complex.I) = Complex.I := by
          rw [← Complex.exp_add,
            show Complex.I * ↑θ₀ + ↑w.arg * Complex.I = (Real.pi / 2 : ℝ) * Complex.I by
              dsimp only [θ₀]; push_cast; ring,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
        have hrot : Complex.exp (Complex.I * ↑θ₀) * w = Complex.I * (‖w‖ : ℂ) := by
          conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
          calc Complex.exp (Complex.I * ↑θ₀) * ((‖w‖ : ℂ) * Complex.exp (↑w.arg * Complex.I))
              = (‖w‖ : ℂ) *
                  (Complex.exp (Complex.I * ↑θ₀) * Complex.exp (↑w.arg * Complex.I)) := by ring
            _ = Complex.I * (‖w‖ : ℂ) := by rw [hexp_mul, mul_comm]
        rw [hrot]; simp
      rw [hprod, hre]; simp
    have hN_sq : N * N = 1 := by
      have hC_sq : C1 * C1 = 1 := by
        calc C1 * C1 = Um * (M₀ * (Umᴴ * Um) * M₀) * Umᴴ := by
              dsimp only [C1]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [hU_mul', Matrix.mul_one, exp_phase_matrix_sq θ₀, Matrix.mul_one, hU_mul]
      calc N * N = Vmᴴ * C1 * (Vm * Vmᴴ) * C1 * Vm := by
            dsimp only [N]; simp only [Matrix.mul_assoc]
        _ = Vmᴴ * (C1 * C1) * Vm := by rw [hV_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hC_sq, Matrix.mul_one]; exact hV_mul'
    have hN11 : N 1 1 = 0 := by
      have htr : N.trace = 0 := by
        calc N.trace = (Vmᴴ * (C1 * Vm)).trace := by dsimp only [N]; simp only [Matrix.mul_assoc]
          _ = (C1 * (Vm * Vmᴴ)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (Um * (M₀ * Umᴴ)).trace := by
              rw [hV_mul, Matrix.mul_one]; dsimp only [C1]; simp only [Matrix.mul_assoc]
          _ = (M₀ * (Umᴴ * Um)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hU_mul', Matrix.mul_one]; simp [M₀, Matrix.trace, Fin.sum_univ_two]
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hN00] using htr
    have hN10 : N 1 0 = star (N 0 1) := by
      have h := congrArg (fun M : ComplexMat 2 ↦ M 1 0) hN_herm.eq
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hN01_norm : ‖N 0 1‖ = 1 := by
      have hsq00 := congrArg (fun M : ComplexMat 2 ↦ M 0 0) hN_sq
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hN00, zero_mul,
        zero_add, hN10] at hsq00
      rw [mul_comm, ← ofReal_norm_sq_eq] at hsq00
      exact norm_eq_one_of_sq (Complex.ofReal_injective (by simpa using hsq00))
    let ψ : ℝ := (N 0 1).arg
    have hN01_exp : N 0 1 = Complex.exp (Complex.I * ψ) := by
      have h := Complex.norm_mul_exp_arg_mul_I (N 0 1)
      rw [hN01_norm, Complex.ofReal_one, one_mul] at h
      simpa [ψ, mul_comm] using h.symm
    have hN10_exp : N 1 0 = Complex.exp (-(Complex.I * ψ)) := by
      rw [hN10, hN01_exp, star_exp_I_mul]
    have hN_eq : N = Matrix.of ![![0, Complex.exp (Complex.I * ψ)],
        ![Complex.exp (-(Complex.I * ψ)), 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hN00, hN11, hN01_exp, hN10_exp]
    have hC1_eq : C1 = Vm * Matrix.of ![![0, Complex.exp (Complex.I * ψ)],
        ![Complex.exp (-(Complex.I * ψ)), 0]] * Vmᴴ := by
      calc C1 = (Vm * Vmᴴ) * C1 * (Vm * Vmᴴ) := by rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Vm * N * Vmᴴ := by dsimp only [N]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hN_eq]
    have hBC : matMutualNumRadiusOrth B.1 C.1 := by
      change matMutualNumRadiusOrth B.1 C1
      rw [hC1_eq]; exact herm_mutual_expPhase_of_diag V.2 hb₁ hb₂_le hV_diag ψ
    let r : ℙ ℝ (HermitianMat 2) := Projectivization.mk ℝ C hC
    have hCB : matMutualNumRadiusOrth C.1 B.1 := by
      rw [matMutualNumRadiusOrth_iff] at hBC ⊢; exact ⟨hBC.2, hBC.1⟩
    calc (hermNumRadiusGraph 2).edist (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB)
        ≤ (hermNumRadiusGraph 2).edist (Projectivization.mk ℝ A hA) r +
            (hermNumRadiusGraph 2).edist r (Projectivization.mk ℝ B hB) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (herm_edist_le_one hA hC hAC) (herm_edist_le_one hC hB hCB)
      _ = 2 := by norm_num
  · let S1 : ComplexMat 2 := Matrix.diagonal ![1, ((1 / 2 : ℝ) : ℂ)]
    let T1 : ComplexMat 2 := Matrix.diagonal ![1, ((1 / 3 : ℝ) : ℂ)]
    have hS1 : S1.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S1, Matrix.conjTranspose_apply]
    have hT1 : T1.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T1, Matrix.conjTranspose_apply]
    let S : HermitianMat 2 := ⟨S1, hS1⟩
    let T : HermitianMat 2 := ⟨T1, hT1⟩
    have hSne : S ≠ 0 := fun h ↦ by
      simpa [S, S1] using congrArg (fun M : HermitianMat 2 ↦ M.1 0 0) h
    have hTne : T ≠ 0 := fun h ↦ by
      simpa [T, T1] using congrArg (fun M : HermitianMat 2 ↦ M.1 0 0) h
    let pS : ℙ ℝ (HermitianMat 2) := Projectivization.mk ℝ S hSne
    let pT : ℙ ℝ (HermitianMat 2) := Projectivization.mk ℝ T hTne
    refine ⟨pS, pT, ?_⟩
    have hne : pS ≠ pT := by
      intro heq; rw [Projectivization.mk_eq_mk_iff] at heq; obtain ⟨r, hr⟩ := heq
      have hr_val : (r : ℝ) • T1 = S1 := by
        simpa [Units.smul_def, selfAdjoint.val_smul, S, T] using congrArg Subtype.val hr
      have hr00 := congrArg (fun M : ComplexMat 2 ↦ M 0 0) hr_val
      have hr11 := congrArg (fun M : ComplexMat 2 ↦ M 1 1) hr_val
      simp only [S1, T1, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.real_smul, mul_one] at hr00 hr11
      have hr1 : (r : ℝ) = 1 := Complex.ofReal_injective (by simpa using hr00)
      rw [hr1, Complex.ofReal_one, one_mul] at hr11
      have h123 : (1 / 3 : ℝ) = 1 / 2 := Complex.ofReal_injective hr11
      norm_num at h123
    have hnot_orth : ¬ matNumRadiusOrth S1 T1 := by
      intro h; rw [matNumRadiusOrth_iff, Matrix.isNumericalRadiusOrthogonal_def] at h
      have h1 := h (-1)
      have hwS : 1 ≤ S1.numericalRadius := by simpa [S1] using S1.norm_diag_le_numericalRadius 0
      have hsub_le : (S1 + (-1 : ℂ) • T1).numericalRadius ≤ 1 / 6 := by
        have hdiff : S1 + (-1 : ℂ) • T1 = Matrix.diagonal ![0, ((1 / 6 : ℝ) : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [S1, T1]; norm_num
        rw [hdiff, Matrix.numericalRadius_le_iff (by norm_num)]
        simp only [Matrix.mem_numericalRange_iff]; rintro _ ⟨u, hu, rfl⟩
        have hu_sq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by simpa [hu] using (norm_sq_finTwo u).symm
        rw [inner_toEuclideanLin_finTwo]
        simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_mul, mul_zero, zero_add]
        have hu1_sq : ‖u 1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖u 0‖]
        have hn : ‖star (u 1) * (((1 / 6 : ℝ) : ℂ) * u 1)‖ = (1 / 6 : ℝ) * ‖u 1‖ ^ 2 := by
          simp only [norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
          ring
        linarith
      linarith
    have hnadj : ¬ (hermNumRadiusGraph 2).Adj pS pT := by
      intro hadj; rw [hermNumRadiusGraph_eq, Matrix.numRadiusOrthographHermitian_adj_mk] at hadj
      exact hnot_orth ((matNumRadiusOrth_iff).mpr hadj.2.1)
    exact one_lt_edist_of_ne_of_not_adj hne hnadj

end HermitianDiameter

/-! ### Matrix Diameter: `Diam Γ(M₂(ℂ), ⊥⊥_w) = 3` -/

section MatrixDiameter

private lemma norm_sq_inner_orthonormal_finTwo
    {x y : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℂ = 0)
    (a : EuclideanSpace ℂ (Fin 2)) :
    ‖⟪x, a⟫_ℂ‖ ^ 2 + ‖⟪y, a⟫_ℂ‖ ^ 2 = ‖a‖ ^ 2 := by
  let U := Matrix.unitaryOfOrthonormalFinTwo hx hy hxy
  have hU_mul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (Matrix.unitaryOfOrthonormalFinTwo_mem_unitaryGroup hx hy hxy)
  have h00 := congrFun (congrFun hU_mul 0) 0
  have h01 := congrFun (congrFun hU_mul 0) 1
  have h10 := congrFun (congrFun hU_mul 1) 0
  have h11 := congrFun (congrFun hU_mul 1) 1
  simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.unitaryOfOrthonormalFinTwo_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
  have hc : ((‖⟪x, a⟫_ℂ‖ ^ 2 + ‖⟪y, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ofReal_norm_sq_eq, ofReal_norm_sq_eq, norm_sq_finTwo a,
      Complex.ofReal_add, ofReal_norm_sq_eq, ofReal_norm_sq_eq, inner_finTwo_eq, inner_finTwo_eq]
    simp only [star_add, star_mul', star_star]
    linear_combination (star (a 0) * a 0) * h00 + (star (a 0) * a 1) * h01 +
      (star (a 1) * a 0) * h10 + (star (a 1) * a 1) * h11
  exact Complex.ofReal_injective hc

private lemma rankOne_mutualNumRadiusOrth_iff {x y u v : EuclideanSpace ℂ (Fin 2)}
    (hx : x ∈ unitSphere (EuclideanSpace ℂ (Fin 2)))
    (hy : y ∈ unitSphere (EuclideanSpace ℂ (Fin 2))) (hxy : ⟪x, y⟫_ℂ = 0)
    (hu : u ∈ unitSphere (EuclideanSpace ℂ (Fin 2)))
    (hv : v ∈ unitSphere (EuclideanSpace ℂ (Fin 2))) (huv : ⟪u, v⟫_ℂ = 0) :
    matMutualNumRadiusOrth (Matrix.rankOne ℂ x y) (Matrix.rankOne ℂ u v) ↔
      ‖⟪u, x⟫_ℂ‖ ≤ ‖⟪u, y⟫_ℂ‖ := by
  rw [matMutualNumRadiusOrth_iff]
  rw [mem_unitSphere_iff] at hx hy hu hv
  have hsx := norm_sq_inner_orthonormal_finTwo hu hv huv x
  have hsu := norm_sq_inner_orthonormal_finTwo hx hy hxy u
  rw [hx, one_pow] at hsx; rw [hu, one_pow] at hsu
  have hux : ‖⟪x, u⟫_ℂ‖ = ‖⟪u, x⟫_ℂ‖ := by rw [norm_inner_symm]
  have hvy : ‖⟪x, v⟫_ℂ‖ = ‖⟪u, y⟫_ℂ‖ := by
    have hvx : ‖⟪v, x⟫_ℂ‖ = ‖⟪x, v⟫_ℂ‖ := by rw [norm_inner_symm]
    have hyu : ‖⟪y, u⟫_ℂ‖ = ‖⟪u, y⟫_ℂ‖ := by rw [norm_inner_symm]
    rw [hux, hyu] at hsu; rw [hvx] at hsx
    have hsq : ‖⟪x, v⟫_ℂ‖ ^ 2 = ‖⟪u, y⟫_ℂ‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [Matrix.isNumericalRadiusOrthogonal_rankOne_iff hx hy hxy hu hv huv,
    Matrix.isNumericalRadiusOrthogonal_rankOne_iff hu hv huv hx hy hxy, hux, hvy]
  exact and_self_iff

private lemma inner_eq_bloch (M : ComplexMat 2) {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪u, M.toEuclideanLin u⟫_ℂ =
      (M 0 0 + M 1 1) / 2 + ((M 0 0 - M 1 1) / 2) * (Matrix.blochMap u 0 : ℂ) +
        ((M 0 1 + M 1 0) / 2) * (Matrix.blochMap u 1 : ℂ) +
        (Complex.I * (M 0 1 - M 1 0) / 2) * (Matrix.blochMap u 2 : ℂ) := by
  rw [Matrix.inner_fin_two_eq_trace_div_two_add_blochLinear M hu, Matrix.blochLinear_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  ring

private lemma blochMap_norm_sq_coords {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    Matrix.blochMap u 0 ^ 2 + Matrix.blochMap u 1 ^ 2 + Matrix.blochMap u 2 ^ 2 = 1 := by
  have h1 : ‖Matrix.blochMap u‖ = 1 := Matrix.norm_blochMap_of_norm_eq_one hu
  have h2 := EuclideanSpace.norm_sq_eq (Matrix.blochMap u)
  rw [h1, one_pow, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2; linarith

private lemma not_isNumericalRadiusOrthogonal_of_re_lt_zero (C B : ComplexMat 2) (φ m : ℝ)
    (hm : m < 0)
    (hle : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ‖⟪u, C.toEuclideanLin u⟫_ℂ‖ = C.numericalRadius →
      (Complex.exp (Complex.I * φ) * star ⟪u, C.toEuclideanLin u⟫_ℂ *
        ⟪u, B.toEuclideanLin u⟫_ℂ).re ≤ m) :
    ¬ C.IsNumericalRadiusOrthogonal B := by
  intro horth
  rw [← Matrix.isNumericalRadiusOrthogonal_toEuclideanCLM_iff] at horth
  obtain ⟨x, hx_norm, hC_tend, L, hL_nonneg, hL_tend⟩ :=
    (ContinuousLinearMap.isNumericalRadiusOrthogonal_iff_exists_seq
      (Matrix.toEuclideanCLM (𝕜 := ℂ) C) (Matrix.toEuclideanCLM (𝕜 := ℂ) B)).mp horth φ
  have hx_mem : ∀ n, x n ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun n ↦ by simpa using hx_norm n
  obtain ⟨u, hu_mem, ψ, hψ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).tendsto_subseq hx_mem
  have hu : ‖u‖ = 1 := by simpa using hu_mem
  have hcontC : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦
      ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℂ) C) v⟫_ℂ) :=
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℂ) C).continuous
  have hcontB : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦
      ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℂ) B) v⟫_ℂ) :=
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℂ) B).continuous
  have hmax : ‖⟪u, C.toEuclideanLin u⟫_ℂ‖ = C.numericalRadius := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ) C u]
    have hlim2 := hC_tend.comp hψ_mono.tendsto_atTop
    rw [Matrix.numericalRadius_toEuclideanCLM] at hlim2
    exact tendsto_nhds_unique ((hcontC.norm).continuousAt.tendsto.comp hu_tend) hlim2
  have hre_cont : Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦
      (Complex.exp (-(φ : ℂ) * Complex.I) * ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℂ) C) v⟫_ℂ *
        star ⟪v, (Matrix.toEuclideanCLM (𝕜 := ℂ) B) v⟫_ℂ).re) :=
    Complex.continuous_re.comp ((continuous_const.mul hcontC).mul hcontB.star)
  have hre_lim :
      (Complex.exp (-(φ : ℂ) * Complex.I) * ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℂ) C) u⟫_ℂ *
        star ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℂ) B) u⟫_ℂ).re = L :=
    tendsto_nhds_unique (hre_cont.continuousAt.tendsto.comp hu_tend)
      (hL_tend.comp hψ_mono.tendsto_atTop)
  have hexp : star (Complex.exp (-(φ : ℂ) * Complex.I)) = Complex.exp (Complex.I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1; ring
  have hconj_eq :
      (Complex.exp (-(φ : ℂ) * Complex.I) * ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℂ) C) u⟫_ℂ *
          star ⟪u, (Matrix.toEuclideanCLM (𝕜 := ℂ) B) u⟫_ℂ).re =
        (Complex.exp (Complex.I * φ) * star ⟪u, C.toEuclideanLin u⟫_ℂ *
          ⟪u, B.toEuclideanLin u⟫_ℂ).re := by
    rw [← Complex.conj_re, ← Complex.star_def, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply]
    congr 1; simp only [star_mul', star_star, hexp]
  have hle_u := hle u hu hmax
  linarith

private lemma exp_pi_sub_arg_mul (z : ℂ) :
    Complex.exp (Complex.I * ((Real.pi - z.arg : ℝ) : ℂ)) * z = -((‖z‖ : ℝ) : ℂ) := by
  have hexp : Complex.exp (Complex.I * ((Real.pi - z.arg : ℝ) : ℂ)) *
      Complex.exp (↑z.arg * Complex.I) = -1 := by
    rw [← Complex.exp_add, Complex.ofReal_sub,
      show Complex.I * (↑Real.pi - ↑z.arg) + ↑z.arg * Complex.I = (Real.pi : ℂ) * Complex.I by
        ring,
      Complex.exp_pi_mul_I]
  calc Complex.exp (Complex.I * ((Real.pi - z.arg : ℝ) : ℂ)) * z
      = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ((Real.pi - z.arg : ℝ) : ℂ)) *
          Complex.exp (↑z.arg * Complex.I)) := by
          conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
          ring
    _ = -((‖z‖ : ℝ) : ℂ) := by rw [hexp]; ring

private lemma inner_eq_zero_of_isNumericalRadiusOrthogonal_of_unique_bloch (T C : ComplexMat 2)
    {u₀ : EuclideanSpace ℂ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    (hTne : ⟪u₀, T.toEuclideanLin u₀⟫_ℂ ≠ 0)
    (huniq : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ‖⟪u, T.toEuclideanLin u⟫_ℂ‖ = T.numericalRadius →
      Matrix.blochMap u = Matrix.blochMap u₀)
    (hTC : T.IsNumericalRadiusOrthogonal C) :
    ⟪u₀, C.toEuclideanLin u₀⟫_ℂ = 0 := by
  by_contra hC0
  set w : ℂ := star ⟪u₀, T.toEuclideanLin u₀⟫_ℂ * ⟪u₀, C.toEuclideanLin u₀⟫_ℂ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mul_ne_zero (star_ne_zero.mpr hTne) hC0)
  let φ : ℝ := Real.pi - w.arg
  have hrot : Complex.exp (Complex.I * φ) * w = -((‖w‖ : ℝ) : ℂ) := by
    dsimp only [φ]; exact exp_pi_sub_arg_mul w
  apply not_isNumericalRadiusOrthogonal_of_re_lt_zero T C φ (-‖w‖) (by linarith) _ hTC
  intro u hu hmax
  obtain ⟨ω, hω, rfl⟩ :=
    (Matrix.blochMap_eq_iff_exists_norm_one hu₀ hu).mp (huniq u hu hmax).symm
  have hω_mul : star ω * ω = 1 := by rw [← ofReal_norm_sq_eq, hω]; norm_num
  have hsmul (M : ComplexMat 2) :
      ⟪ω • u₀, M.toEuclideanLin (ω • u₀)⟫_ℂ = ⟪u₀, M.toEuclideanLin u₀⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.star_def, hω_mul,
      one_mul]
  rw [hsmul T, hsmul C, mul_assoc, hrot]; simp

private def matA0 : ComplexMat 2 := Matrix.of ![![5, Complex.I], ![Complex.I, 1]]

private def matB0 : ComplexMat 2 := Matrix.of ![![2, 1], ![0, 4]]

private lemma matA0_inner_bloch {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪u, matA0.toEuclideanLin u⟫_ℂ =
      ((3 + 2 * Matrix.blochMap u 0 : ℝ) : ℂ) +
        Complex.I * (Matrix.blochMap u 1 : ℂ) := by
  rw [inner_eq_bloch matA0 hu]
  simp only [matA0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

private lemma matA0_numericalRadius_and_unique :
    matA0.numericalRadius = 5 ∧
      ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        ‖⟪u, matA0.toEuclideanLin u⟫_ℂ‖ = matA0.numericalRadius →
        Matrix.blochMap u = Matrix.blochMap !₂[(1 : ℂ), 0] := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq (by rw [norm_sq_finTwo]; simp [e₀])
  have hAe₀ : ⟪e₀, matA0.toEuclideanLin e₀⟫_ℂ = 5 := by
    rw [inner_toEuclideanLin_finTwo]; simp [e₀, matA0]
  have hsq_id : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      25 - ‖⟪u, matA0.toEuclideanLin u⟫_ℂ‖ ^ 2 =
        3 * (1 - Matrix.blochMap u 0) * (5 + Matrix.blochMap u 0) +
          Matrix.blochMap u 2 ^ 2 ∧
      -1 ≤ Matrix.blochMap u 0 ∧ Matrix.blochMap u 0 ≤ 1 := by
    intro u hu
    have hr_sq := blochMap_norm_sq_coords hu
    rw [matA0_inner_bloch hu, norm_sq_ofReal_add_I]
    set r0 := Matrix.blochMap u 0
    set r1 := Matrix.blochMap u 1
    set r2 := Matrix.blochMap u 2
    have hbnd : -1 ≤ r0 ∧ r0 ≤ 1 :=
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg r1, sq_nonneg r2]))
    exact ⟨by linarith, hbnd⟩
  have hle : matA0.numericalRadius ≤ 5 := by
    rw [Matrix.numericalRadius_le_iff (by norm_num)]
    simp only [Matrix.mem_numericalRange_iff]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hid, h0, h1⟩ := hsq_id u hu
    have hsq : ‖⟪u, matA0.toEuclideanLin u⟫_ℂ‖ ^ 2 ≤ 5 ^ 2 := by
      nlinarith [sq_nonneg (Matrix.blochMap u 2)]
    exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hsq
  have hge : 5 ≤ matA0.numericalRadius := by
    have h := matA0.norm_le_numericalRadius_of_mem
      (Matrix.mem_numericalRange_iff.mpr ⟨e₀, he₀, rfl⟩)
    rw [hAe₀] at h; simpa using h
  have hw : matA0.numericalRadius = 5 := le_antisymm hle hge
  refine ⟨hw, fun u hu hmax ↦ ?_⟩
  rw [hw] at hmax
  obtain ⟨hid, h0, h1⟩ := hsq_id u hu
  set r := Matrix.blochMap u
  have hsq : ‖⟪u, matA0.toEuclideanLin u⟫_ℂ‖ ^ 2 = 25 := by rw [hmax]; norm_num
  have hzero : 3 * (1 - r 0) * (5 + r 0) + r 2 ^ 2 = 0 := by linarith
  have hr_sq := blochMap_norm_sq_coords hu
  have hr0_eq : r 0 = 1 := by nlinarith [sq_nonneg (r 2)]
  have hr2_eq : r 2 = 0 := by nlinarith [sq_nonneg (r 2)]
  have hr1_eq : r 1 = 0 := by nlinarith [sq_nonneg (r 1)]
  have hbl : Matrix.blochMap !₂[(1 : ℂ), 0] = !₂[1, 0, 0] := by
    rw [Matrix.blochMap_def]; ext i; fin_cases i <;> simp
  rw [hbl]; ext i; fin_cases i <;> [exact hr0_eq; exact hr1_eq; exact hr2_eq]

private lemma matA0_orth_e0_zero (C : ComplexMat 2) (hAC : matA0.IsNumericalRadiusOrthogonal C) :
    C 0 0 = 0 := by
  have hA_uniq := matA0_numericalRadius_and_unique
  let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have he₀ : ‖e₀‖ = 1 := norm_eq_one_of_sq (by rw [norm_sq_finTwo]; simp [e₀])
  have hAe₀_val : ⟪e₀, matA0.toEuclideanLin e₀⟫_ℂ = 5 := by
    rw [inner_toEuclideanLin_finTwo]; simp [e₀, matA0]
  have hAe₀_ne : ⟪e₀, matA0.toEuclideanLin e₀⟫_ℂ ≠ 0 := by rw [hAe₀_val]; norm_num
  have hCe₀ := inner_eq_zero_of_isNumericalRadiusOrthogonal_of_unique_bloch matA0 C
    he₀ hAe₀_ne hA_uniq.2 hAC
  rw [inner_toEuclideanLin_finTwo] at hCe₀
  simpa [e₀] using hCe₀

private lemma matB0_inner_bloch {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪u, matB0.toEuclideanLin u⟫_ℂ =
      ((3 - Matrix.blochMap u 0 + Matrix.blochMap u 1 / 2 : ℝ) : ℂ) +
        Complex.I * ((Matrix.blochMap u 2 / 2 : ℝ) : ℂ) := by
  rw [inner_eq_bloch matB0 hu]
  simp only [matB0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring

private lemma matB0_norm_sq_id {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    let s : ℝ := Real.sqrt 5
    let r := Matrix.blochMap u
    let t : ℝ := -r 0 + r 1 / 2
    let v : ℝ := r 0 / 2 + r 1
    (-s / 2 ≤ t) ∧ (t ≤ s / 2) ∧
      ((3 + s / 2) ^ 2 - ‖⟪u, matB0.toEuclideanLin u⟫_ℂ‖ ^ 2 =
        (s / 2 - t) * (6 + (2 * s + 4 * t) / 5) + v ^ 2 / 5) := by
  intro s r t v
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hr_sq := blochMap_norm_sq_coords hu
  have htv : t ^ 2 + v ^ 2 = (5 / 4 : ℝ) * (1 - r 2 ^ 2) := by dsimp only [t, v]; linarith
  have htsq : t ^ 2 ≤ (s / 2) ^ 2 := by
    rw [div_pow, hs_sq]; nlinarith [sq_nonneg v, sq_nonneg (r 2)]
  have htbnd := abs_le_of_sq_le_sq' htsq (by positivity)
  have hnorm_sq : ‖⟪u, matB0.toEuclideanLin u⟫_ℂ‖ ^ 2 = (3 + t) ^ 2 + (r 2 / 2) ^ 2 := by
    rw [matB0_inner_bloch hu, norm_sq_ofReal_add_I]; dsimp only [t]; ring
  refine ⟨by linarith [htbnd.1], htbnd.2, ?_⟩
  rw [hnorm_sq]; linear_combination -(1 / 5 : ℝ) * htv + (1 / 20 : ℝ) * hs_sq

private lemma matB0_sq_zero_solve (s t v : ℝ) (ht_le : t ≤ s / 2) (ht_ge : -s / 2 ≤ t)
    (h0 : (s / 2 - t) * (6 + (2 * s + 4 * t) / 5) + v ^ 2 / 5 = 0) :
    t = s / 2 ∧ v = 0 := by
  have h6 : 6 ≤ 6 + (2 * s + 4 * t) / 5 := by linarith
  exact ⟨by nlinarith [sq_nonneg v], by nlinarith⟩

private lemma matB0_numericalRadius_and_unique :
    let s : ℝ := Real.sqrt 5
    ∃ uB : EuclideanSpace ℂ (Fin 2), ‖uB‖ = 1 ∧
      Matrix.blochMap uB = !₂[-2 / s, 1 / s, 0] ∧
      matB0.numericalRadius = 3 + s / 2 ∧
      ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
        ‖⟪u, matB0.toEuclideanLin u⟫_ℂ‖ = matB0.numericalRadius →
        Matrix.blochMap u = Matrix.blochMap uB := by
  let s : ℝ := Real.sqrt 5
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by positivity)
  let rB : EuclideanSpace ℝ (Fin 3) := !₂[-2 / s, 1 / s, 0]
  have hrB_norm : ‖rB‖ = 1 :=
    norm_finThree_eq_one (by field_simp [hs_pos.ne']; linarith)
  obtain ⟨uB, huB, hbuB⟩ := Matrix.blochMap_surjective_sphere hrB_norm
  obtain ⟨hbuB0, hbuB1, hbuB2⟩ := finThree_eq_coords hbuB
  have hBuB : ⟪uB, matB0.toEuclideanLin uB⟫_ℂ = ((3 + s / 2 : ℝ) : ℂ) := by
    rw [matB0_inner_bloch huB, hbuB0, hbuB1, hbuB2]
    have hsum : 3 - (-2 / s) + (1 / s) / 2 = 3 + s / 2 := by field_simp [hs_pos.ne']; linarith
    rw [hsum]; simp
  have hle : matB0.numericalRadius ≤ 3 + s / 2 := by
    rw [Matrix.numericalRadius_le_iff (by positivity)]
    simp only [Matrix.mem_numericalRange_iff]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨ht1, ht2, hid⟩ := matB0_norm_sq_id hu
    set t := -Matrix.blochMap u 0 + Matrix.blochMap u 1 / 2
    set v := Matrix.blochMap u 0 / 2 + Matrix.blochMap u 1
    have h6 : 0 ≤ 6 + (2 * s + 4 * t) / 5 := by linarith
    have hsq_le : ‖⟪u, matB0.toEuclideanLin u⟫_ℂ‖ ^ 2 ≤ (3 + s / 2) ^ 2 := by
      have : 0 ≤ (s / 2 - t) * (6 + (2 * s + 4 * t) / 5) + v ^ 2 / 5 :=
        add_nonneg (mul_nonneg (by linarith) h6) (by positivity)
      linarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq_le
  have hge : 3 + s / 2 ≤ matB0.numericalRadius := by
    have h := matB0.norm_le_numericalRadius_of_mem
      (Matrix.mem_numericalRange_iff.mpr ⟨uB, huB, rfl⟩)
    rw [hBuB, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h; exact h
  have hw : matB0.numericalRadius = 3 + s / 2 := le_antisymm hle hge
  refine ⟨uB, huB, hbuB, hw, fun u hu hmax ↦ ?_⟩
  rw [hw] at hmax
  obtain ⟨ht1, ht2, hid⟩ := matB0_norm_sq_id hu
  set r := Matrix.blochMap u
  set t := -r 0 + r 1 / 2
  set v := r 0 / 2 + r 1
  have h0 : (s / 2 - t) * (6 + (2 * s + 4 * t) / 5) + v ^ 2 / 5 = 0 := by rw [← hid, hmax]; ring
  obtain ⟨ht0, hv0⟩ := matB0_sq_zero_solve s t v ht2 ht1 h0
  have hr0 : r 0 = -2 / s := by
    have hsol : r 0 = -(2 / 5 : ℝ) * s := by dsimp only [t, v] at ht0 hv0; linarith
    rw [hsol]; field_simp [hs_pos.ne']; linarith [hs_sq]
  have hr1 : r 1 = 1 / s := by
    have hsol : r 1 = (1 / 5 : ℝ) * s := by dsimp only [t, v] at ht0 hv0; linarith
    rw [hsol]; field_simp [hs_pos.ne']; linarith [hs_sq]
  have hr2 : r 2 = 0 := by
    have hr_sq := blochMap_norm_sq_coords hu
    have h5 : (-2 / s) ^ 2 + (1 / s) ^ 2 = 1 := by field_simp [hs_pos.ne']; linarith
    change r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1 at hr_sq
    rw [hr0, hr1] at hr_sq; exact sq_eq_zero_iff.mp (by linarith)
  rw [hbuB]; ext i; fin_cases i <;> [exact hr0; exact hr1; exact hr2]

private lemma bloch_norm_id (p a t : ℝ) (ha_pos : 0 < a) (ha_sq : a ^ 2 = 1 + p ^ 2) :
    (-t / a) ^ 2 + (p * t / a) ^ 2 = t ^ 2 ∧ -(-t / a) + p * (p * t / a) = a * t := by
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 ha_pos.ne')]; nlinarith
  · rw [neg_div, neg_neg, mul_div_assoc', ← add_div, div_eq_iff ha_pos.ne']
    rw [show a * t * a = a ^ 2 * t by ring, ha_sq]; ring

private lemma maximizer_bloch_of_c11_ne_zero (C' : ComplexMat 2) (p x y : ℝ)
    (hbloch : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ⟪u, C'.toEuclideanLin u⟫_ℂ =
        ((1 - Matrix.blochMap u 0 + p * Matrix.blochMap u 1 +
            x * Matrix.blochMap u 2 : ℝ) : ℂ) +
          Complex.I * ((y * Matrix.blochMap u 2 : ℝ) : ℂ))
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1)
    (hmax : ‖⟪u, C'.toEuclideanLin u⟫_ℂ‖ = C'.numericalRadius) :
    let r := Matrix.blochMap u
    let t := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
    let a := Real.sqrt (1 + p ^ 2)
    0 ≤ t ∧ t ≤ 1 ∧ r 0 = -t / a ∧ r 1 = p * t / a ∧ 0 ≤ x * r 2 ∧
      1 ≤ (⟪u, C'.toEuclideanLin u⟫_ℂ).re := by
  set r := Matrix.blochMap u
  set t := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
  set a := Real.sqrt (1 + p ^ 2)
  have hr_sq := blochMap_norm_sq_coords hu
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = r 0 ^ 2 + r 1 ^ 2 := Real.sq_sqrt (by positivity)
  have htsq1 : t ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (r 2)]
  have ht_le_one : t ≤ 1 := le_of_pow_le_pow_left₀ (by decide) zero_le_one htsq1
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hbn1, hbn2⟩ := bloch_norm_id p a t ha_pos ha_sq
  let r2' : ℝ := if 0 ≤ x then |r 2| else -|r 2|
  let r' : EuclideanSpace ℝ (Fin 3) := !₂[-t / a, p * t / a, r2']
  have hr2'_sq : r2' ^ 2 = r 2 ^ 2 := by dsimp only [r2']; split_ifs <;> simp [sq_abs]
  have hxr2' : x * r2' = |x * r 2| := by
    dsimp only [r2']; split_ifs with hx
    · rw [abs_mul, abs_of_nonneg hx]
    · push Not at hx; rw [abs_mul, abs_of_neg hx]; ring
  have hr'_norm : ‖r'‖ = 1 := norm_finThree_eq_one (by rw [hr2'_sq, hbn1]; linarith)
  obtain ⟨u', hu', hbu'⟩ := Matrix.blochMap_surjective_sphere hr'_norm
  have hle' : ‖⟪u', C'.toEuclideanLin u'⟫_ℂ‖ ^ 2 ≤ ‖⟪u, C'.toEuclideanLin u⟫_ℂ‖ ^ 2 := by
    rw [hmax]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (C'.norm_le_numericalRadius_of_mem (Matrix.mem_numericalRange_iff.mpr ⟨u', hu', rfl⟩)) 2
  have hnorm_u : ‖⟪u, C'.toEuclideanLin u⟫_ℂ‖ ^ 2 =
      (1 - r 0 + p * r 1 + x * r 2) ^ 2 + (y * r 2) ^ 2 := by
    rw [hbloch u hu, norm_sq_ofReal_add_I]
  have hnorm_u' : ‖⟪u', C'.toEuclideanLin u'⟫_ℂ‖ ^ 2 =
      (1 + a * t + |x * r 2|) ^ 2 + (y * r 2) ^ 2 := by
    obtain ⟨hr0', hr1', hr2'⟩ := finThree_eq_coords hbu'
    rw [hbloch u' hu', hr0', hr1', hr2', norm_sq_ofReal_add_I, hxr2',
      show 1 - (-t / a) + p * (p * t / a) + |x * r 2| = 1 + a * t + |x * r 2| by linarith [hbn2],
      show (y * r2') ^ 2 = (y * r 2) ^ 2 by rw [mul_pow, hr2'_sq, ← mul_pow]]
  set L : ℝ := 1 - r 0 + p * r 1 + x * r 2
  set M : ℝ := 1 + a * t + |x * r 2|
  have hLM_sq : M ^ 2 ≤ L ^ 2 := by linarith
  have hcs_sq : (-r 0 + p * r 1) ^ 2 ≤ (a * t) ^ 2 := by
    have hid : (a * t) ^ 2 - (-r 0 + p * r 1) ^ 2 = (p * r 0 + r 1) ^ 2 := by
      rw [mul_pow, ha_sq, ht_sq]; ring
    exact sub_nonneg.mp (by rw [hid]; exact sq_nonneg _)
  have hcs_abs : |-r 0 + p * r 1| ≤ a * t :=
    abs_le.mpr (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg ha_pos.le ht_nonneg))
  have hL_abs_le : L ≤ M := by
    have h1 := (abs_le.mp hcs_abs).2; have h2 := le_abs_self (x * r 2)
    dsimp only [L, M]; linarith
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (mul_nonneg ha_pos.le ht_nonneg))
      (abs_nonneg _)
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg; push Not at hneg
    have h1 := (abs_le.mp hcs_abs).1; have h2 := neg_le_abs (x * r 2)
    have hsq : (-L) ^ 2 < M ^ 2 := sq_lt_sq' (by linarith) (by dsimp only [L, M]; linarith)
    nlinarith
  have hLM_eq : L = M :=
    le_antisymm hL_abs_le (le_of_pow_le_pow_left₀ (by decide) hL_nonneg hLM_sq)
  have heq_cs : -r 0 + p * r 1 = a * t := by
    have h1 := (abs_le.mp hcs_abs).2; have h2 := le_abs_self (x * r 2)
    dsimp only [L, M] at hLM_eq; linarith
  have heq_xr2 : x * r 2 = |x * r 2| := by
    have h1 := (abs_le.mp hcs_abs).2; dsimp only [L, M] at hLM_eq; linarith
  have hpr : p * r 0 + r 1 = 0 := by
    have hid : (p * r 0 + r 1) ^ 2 = (a * t) ^ 2 - (-r 0 + p * r 1) ^ 2 := by
      rw [mul_pow, ha_sq, ht_sq]; ring
    rw [heq_cs, sub_self] at hid; exact sq_eq_zero_iff.mp hid
  have hr0_eq : r 0 = -t / a := by
    have hcomb : a ^ 2 * r 0 = -a * t := by rw [ha_sq]; linear_combination -heq_cs + p * hpr
    have h0 := (mul_eq_zero.mp (by linarith : a * (a * r 0 + t) = 0)).resolve_left ha_pos.ne'
    exact eq_div_of_mul_eq ha_pos.ne' (by linarith)
  have hr1_eq : r 1 = p * t / a := by
    have h1 : r 1 = -p * r 0 := by linarith
    rw [h1, hr0_eq]; ring
  refine ⟨ht_nonneg, ht_le_one, hr0_eq, hr1_eq, by rw [heq_xr2]; exact abs_nonneg _, ?_⟩
  have hre_u : (⟪u, C'.toEuclideanLin u⟫_ℂ).re = L := by
    rw [hbloch u hu]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    rfl
  linarith [hre_u, hLM_eq, hM_ge1]

private lemma neg_star_I_mul_re (r : ℝ) :
    ((-1 : ℂ) * star (Complex.I * (r : ℂ)) *
      ((3 : ℂ) + Complex.I * ((r / 2 : ℝ) : ℂ))).re = -r ^ 2 / 2 := by
  simp [Complex.mul_re, Complex.mul_im, sq]; ring

private lemma claim_prop6_3_c11_eq_zero (C : ComplexMat 2) (hCne : C ≠ 0)
    (hC00 : C 0 0 = 0) (hC11 : C 1 1 = 0)
    (hCsum : C 0 1 + C 1 0 = -((2 + Real.sqrt 5 : ℝ) : ℂ) * C 1 1)
    (hCB : C.IsNumericalRadiusOrthogonal matB0) : False := by
  rw [hC11, mul_zero] at hCsum
  have hC10 : C 1 0 = -C 0 1 := by linear_combination hCsum
  have hC01_ne : C 0 1 ≠ 0 := fun h0 ↦
    hCne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hC00, hC11, hC10, h0])
  let c0 : ℂ := (C 0 1)⁻¹
  have hc0_ne : c0 ≠ 0 := inv_ne_zero hC01_ne
  let C' : ComplexMat 2 := c0 • C
  have hC'B : C'.IsNumericalRadiusOrthogonal matB0 :=
    (Matrix.isNumericalRadiusOrthogonal_smul_left_iff hc0_ne).mpr hCB
  have hC'_eq : C' = Matrix.of ![![0, 1], ![-1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C', c0, hC00, hC11, hC10, inv_mul_cancel₀ hC01_ne]
  have hC'_inner : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ⟪u, C'.toEuclideanLin u⟫_ℂ = Complex.I * (Matrix.blochMap u 2 : ℂ) := by
    intro u hu; rw [inner_eq_bloch C' hu, hC'_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hC'_w : C'.numericalRadius = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.numericalRadius_le_iff zero_le_one]
      simp only [Matrix.mem_numericalRange_iff]
      rintro _ ⟨u, hu, rfl⟩
      rw [hC'_inner u hu, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hr_sq := blochMap_norm_sq_coords hu
      exact (sq_le_one_iff_abs_le_one _).mp (by
        nlinarith [sq_nonneg (Matrix.blochMap u 0), sq_nonneg (Matrix.blochMap u 1)])
    · obtain ⟨u₀, hu₀, hbu₀⟩ := Matrix.blochMap_surjective_sphere
        (r := !₂[0, 0, 1]) (norm_finThree_eq_one (by norm_num))
      have h := C'.norm_le_numericalRadius_of_mem
        (Matrix.mem_numericalRange_iff.mpr ⟨u₀, hu₀, rfl⟩)
      rw [hC'_inner u₀ hu₀, hbu₀] at h; simpa using h
  apply not_isNumericalRadiusOrthogonal_of_re_lt_zero C' matB0 Real.pi (-1 / 2)
    (by norm_num) _ hC'B
  intro u hu hmax
  rw [hC'_w] at hmax
  set r := Matrix.blochMap u
  have hr2_abs : |r 2| = 1 := by
    rw [hC'_inner u hu, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at hmax
    exact hmax
  have hr2_sq : r 2 ^ 2 = 1 := by rw [← sq_abs, hr2_abs, one_pow]
  have hr_sq := blochMap_norm_sq_coords hu
  have hr0 : r 0 = 0 := by nlinarith [sq_nonneg (r 1)]
  have hr1 : r 1 = 0 := by nlinarith [sq_nonneg (r 0)]
  rw [hC'_inner u hu, matB0_inner_bloch hu]
  change (Complex.exp (Complex.I * ↑Real.pi) * star (Complex.I * (r 2 : ℂ)) *
    (((3 - r 0 + r 1 / 2 : ℝ) : ℂ) + Complex.I * ((r 2 / 2 : ℝ) : ℂ))).re ≤ -1 / 2
  rw [hr0, hr1, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  have hBsim : ((3 - 0 + 0 / 2 : ℝ) : ℂ) + Complex.I * ((r 2 / 2 : ℝ) : ℂ) =
      (3 : ℂ) + Complex.I * ((r 2 / 2 : ℝ) : ℂ) := by norm_num
  rw [hBsim, neg_star_I_mul_re, hr2_sq]

private lemma re_exp_pi_div_four_mul (u_re u_im α β : ℝ) :
    (-((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) *
        star ((u_re : ℂ) + Complex.I * (u_im : ℂ)) * ((α : ℂ) + Complex.I * (β : ℂ))).re =
      -(Real.sqrt 2 / 2) * (u_re * (α - β) + u_im * (α + β)) := by
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma re_neg_one_mul (u_re u_im α β : ℝ) :
    ((-1 : ℂ) * star ((u_re : ℂ) + Complex.I * (u_im : ℂ)) *
        ((α : ℂ) + Complex.I * (β : ℂ))).re = -(u_re * α + u_im * β) := by
  simp [Complex.mul_re, Complex.mul_im]; ring

private lemma bloch_g_unique (a y t tStar : ℝ) (ha4 : 4 < a) (ht_nn : 0 ≤ t) (ht_le : t ≤ 1)
    (htStar : tStar = if y ^ 2 ≤ a ^ 2 + a then 1 else a / (y ^ 2 - a ^ 2))
    (hge : (1 + a * tStar) ^ 2 + y ^ 2 * (1 - tStar ^ 2) ≤
      (1 + a * t) ^ 2 + y ^ 2 * (1 - t ^ 2)) : t = tStar := by
  rw [htStar] at hge ⊢
  split_ifs at hge ⊢ with h
  · by_contra hne
    have ht_lt : t < 1 := lt_of_le_of_ne ht_le hne
    have hdiff : ((1 + a * 1) ^ 2 + y ^ 2 * (1 - 1 ^ 2)) -
        ((1 + a * t) ^ 2 + y ^ 2 * (1 - t ^ 2)) =
        (1 - t) * ((a ^ 2 - y ^ 2) * (1 + t) + 2 * a) := by ring
    have hfac : 0 < (a ^ 2 - y ^ 2) * (1 + t) + 2 * a := by
      by_cases hy2 : y ^ 2 ≤ a ^ 2
      · nlinarith
      · push Not at hy2
        have : (y ^ 2 - a ^ 2) * (1 + t) < 2 * a := by nlinarith
        linarith
    have hgt : 0 < ((1 + a * 1) ^ 2 + y ^ 2 * (1 - 1 ^ 2)) -
        ((1 + a * t) ^ 2 + y ^ 2 * (1 - t ^ 2)) := by
      rw [hdiff]; exact mul_pos (by linarith) hfac
    linarith
  · push Not at h
    set d : ℝ := y ^ 2 - a ^ 2
    have hd_pos : 0 < d := by linarith
    have hy_eq : y ^ 2 = d + a ^ 2 := by dsimp only [d]; ring
    have hid : ((1 + a * (a / d)) ^ 2 + (d + a ^ 2) * (1 - (a / d) ^ 2)) -
        ((1 + a * t) ^ 2 + (d + a ^ 2) * (1 - t ^ 2)) = d * (t - a / d) ^ 2 := by
      field_simp [hd_pos.ne']; ring
    rw [← hy_eq] at hid
    have hle0 : d * (t - a / d) ^ 2 ≤ 0 := by linarith
    have hsq0 : (t - a / d) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 hd_pos) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq0]

private lemma maximizer_matA0_eval (C' : ComplexMat 2) (p x y : ℝ)
    (hp_neg : p < 0) (hp4 : p < -4)
    (hbloch : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ⟪u, C'.toEuclideanLin u⟫_ℂ =
        ((1 - Matrix.blochMap u 0 + p * Matrix.blochMap u 1 +
            x * Matrix.blochMap u 2 : ℝ) : ℂ) +
          Complex.I * ((y * Matrix.blochMap u 2 : ℝ) : ℂ))
    {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1)
    (hmax : ‖⟪u, C'.toEuclideanLin u⟫_ℂ‖ = C'.numericalRadius) :
    let r := Matrix.blochMap u
    let t := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
    let a := Real.sqrt (1 + p ^ 2)
    let u_re := (⟪u, C'.toEuclideanLin u⟫_ℂ).re
    let u_im := (⟪u, C'.toEuclideanLin u⟫_ℂ).im
    let α := 3 - 2 * t / a
    let β := p * t / a
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ x * r 2 ∧ 1 ≤ u_re ∧ u_im = y * r 2 ∧
      ⟪u, C'.toEuclideanLin u⟫_ℂ = (u_re : ℂ) + Complex.I * (u_im : ℂ) ∧
      ⟪u, matA0.toEuclideanLin u⟫_ℂ = (α : ℂ) + Complex.I * (β : ℂ) ∧
      5 / 2 ≤ α ∧ β ≤ 0 ∧ 0 ≤ α + β := by
  obtain ⟨ht_nn, ht_le, hr0, hr1, hxr2, hre⟩ :=
    maximizer_bloch_of_c11_ne_zero C' p x y hbloch hu hmax
  set r := Matrix.blochMap u
  set t := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
  set a := Real.sqrt (1 + p ^ 2)
  set u_re := (⟪u, C'.toEuclideanLin u⟫_ℂ).re; set u_im := (⟪u, C'.toEuclideanLin u⟫_ℂ).im
  set α := 3 - 2 * t / a; set β := p * t / a
  have ha_sq : a ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have ha_gt_negp : -p < a := by
    have : (-p) ^ 2 < a ^ 2 := by rw [ha_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 + p ^ 2)]
  have ha_gt4 : 4 < a := by linarith
  have hu_im_eq : u_im = y * r 2 := by
    dsimp only [u_im]; rw [hbloch u hu]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  have hu_C_eq : ⟪u, C'.toEuclideanLin u⟫_ℂ = (u_re : ℂ) + Complex.I * (u_im : ℂ) := by
    apply Complex.ext <;> simp [u_re, u_im]
  have hAu : ⟪u, matA0.toEuclideanLin u⟫_ℂ = (α : ℂ) + Complex.I * (β : ℂ) := by
    rw [matA0_inner_bloch hu]
    change ((3 + 2 * r 0 : ℝ) : ℂ) + Complex.I * (r 1 : ℂ) = _
    rw [hr0, hr1]; dsimp only [α, β]; push_cast; ring
  have halpha_ge : 5 / 2 ≤ α := by
    have : 2 * t / a ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [α]; linarith
  have hbeta_np : β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp_neg.le ht_nn) (by linarith)
  have hapb_pos : 0 ≤ α + β := by
    have hmul : (2 - p) * t ≤ 2 - p := by nlinarith
    have hdiv : (2 - p) * t / a ≤ (2 - p) / a := div_le_div_of_nonneg_right hmul (by linarith)
    have hnum : (2 - p) / a ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    have halg : α + β = 3 - (2 - p) * t / a := by dsimp only [α, β]; ring
    linarith
  exact ⟨ht_nn, ht_le, hxr2, hre, hu_im_eq, hu_C_eq, hAu, halpha_ge, hbeta_np, hapb_pos⟩

private lemma claim_prop6_3_c11_ne_zero (C : ComplexMat 2) (hC11 : C 1 1 ≠ 0)
    (hC00 : C 0 0 = 0)
    (hCsum : C 0 1 + C 1 0 = -((2 + Real.sqrt 5 : ℝ) : ℂ) * C 1 1)
    (hCA : C.IsNumericalRadiusOrthogonal matA0) : False := by
  let c0 : ℂ := (2 : ℂ) / C 1 1
  have hc0_ne : c0 ≠ 0 := div_ne_zero (by norm_num) hC11
  let C' : ComplexMat 2 := c0 • C
  have hC'A : C'.IsNumericalRadiusOrthogonal matA0 :=
    (Matrix.isNumericalRadiusOrthogonal_smul_left_iff hc0_ne).mpr hCA
  let p : ℝ := -(2 + Real.sqrt 5)
  have hs_gt2 : 2 < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hp_neg4 : p < -4 := by dsimp only [p]; linarith
  have hp_neg : p < 0 := by linarith
  have hC'00 : C' 0 0 = 0 := by simp [C', hC00]
  have hC'11 : C' 1 1 = 2 := by simp [C', c0, div_mul_cancel₀ _ hC11]
  have hC'sum : C' 0 1 + C' 1 0 = ((2 * p : ℝ) : ℂ) := by
    dsimp only [C', c0, p]; simp only [Matrix.smul_apply, smul_eq_mul]
    calc (2 / C 1 1) * C 0 1 + (2 / C 1 1) * C 1 0
        = (2 / C 1 1) * (C 0 1 + C 1 0) := by ring
      _ = (2 / C 1 1) * (-((2 + Real.sqrt 5 : ℝ) : ℂ) * C 1 1) := by rw [hCsum]
      _ = ((2 * -(2 + Real.sqrt 5) : ℝ) : ℂ) := by push_cast; field_simp [hC11]
  let q : ℂ := Complex.I * (C' 0 1 - C' 1 0) / 2
  set x : ℝ := q.re; set y : ℝ := q.im
  have hq_eq : q = (x : ℂ) + Complex.I * (y : ℂ) := by apply Complex.ext <;> simp [x, y]
  have hbloch : ∀ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 →
      ⟪u, C'.toEuclideanLin u⟫_ℂ =
        ((1 - Matrix.blochMap u 0 + p * Matrix.blochMap u 1 +
            x * Matrix.blochMap u 2 : ℝ) : ℂ) +
          Complex.I * ((y * Matrix.blochMap u 2 : ℝ) : ℂ) := by
    intro u hu
    rw [inner_eq_bloch C' hu, hC'00, hC'11, hC'sum]
    change (0 + 2) / 2 + ((0 - 2) / 2) * (Matrix.blochMap u 0 : ℂ) +
        (((2 * p : ℝ) : ℂ) / 2) * (Matrix.blochMap u 1 : ℂ) +
        q * (Matrix.blochMap u 2 : ℂ) = _
    rw [hq_eq]; push_cast; ring
  set a : ℝ := Real.sqrt (1 + p ^ 2)
  have ha_sq : a ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have ha_gt4 : 4 < a := by
    have : (-p) ^ 2 < a ^ 2 := by rw [ha_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 + p ^ 2)]
  by_cases hx_gt : (0 < x ∧ 0 ≤ y) ∨ (x < 0 ∧ y ≤ 0)
  · let φ : ℝ := Real.pi + Real.pi / 4
    have hexp : Complex.exp (Complex.I * φ) = -((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
      rw [show Complex.I * ↑φ = (Real.pi : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
          dsimp only [φ]; push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I]
      norm_cast; rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
    have hm : -(5 / 2) * (Real.sqrt 2 / 2) < 0 := by
      have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity); linarith
    apply not_isNumericalRadiusOrthogonal_of_re_lt_zero C' matA0 φ
      (-(5 / 2) * (Real.sqrt 2 / 2)) hm _ hC'A
    intro u hu hmax
    obtain ⟨_, _, hxr2, hre, hu_im_eq, hu_C_eq, hAu, halpha_ge, hbeta_np, hapb_pos⟩ :=
      maximizer_matA0_eval C' p x y hp_neg hp_neg4 hbloch hu hmax
    have hu_im_nn : 0 ≤ y * Matrix.blochMap u 2 := by
      rcases hx_gt with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact mul_nonneg hy (by nlinarith)
      · exact mul_nonneg_of_nonpos_of_nonpos hy (by nlinarith)
    rw [hexp, hu_C_eq, hAu, re_exp_pi_div_four_mul]
    set u_re := (⟪u, C'.toEuclideanLin u⟫_ℂ).re; set u_im := (⟪u, C'.toEuclideanLin u⟫_ℂ).im
    set α := 3 - 2 * Real.sqrt (Matrix.blochMap u 0 ^ 2 + Matrix.blochMap u 1 ^ 2) / a
    set β := p * Real.sqrt (Matrix.blochMap u 0 ^ 2 + Matrix.blochMap u 1 ^ 2) / a
    have hprod : 5 / 2 ≤ u_re * (α - β) + u_im * (α + β) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ u_im) hapb_pos]
    have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  · push Not at hx_gt
    by_cases hx_lt : (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)
    · apply not_isNumericalRadiusOrthogonal_of_re_lt_zero C' matA0 Real.pi
        (-5 / 2) (by norm_num) _ hC'A
      intro u hu hmax
      obtain ⟨_, _, hxr2, hre, hu_im_eq, hu_C_eq, hAu, halpha_ge, hbeta_np, _⟩ :=
        maximizer_matA0_eval C' p x y hp_neg hp_neg4 hbloch hu hmax
      have hu_im_np : y * Matrix.blochMap u 2 ≤ 0 := by
        rcases hx_lt with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact mul_nonpos_of_nonpos_of_nonneg hy.le (by nlinarith)
        · exact mul_nonpos_of_nonneg_of_nonpos hy.le (by nlinarith)
      rw [mul_comm Complex.I _, Complex.exp_pi_mul_I, hu_C_eq, hAu, re_neg_one_mul]
      nlinarith
    · push Not at hx_lt
      have hx0 : x = 0 := by
        rcases lt_trichotomy x 0 with hx | hx | hx
        · exfalso; linarith [hx_gt.2 hx, hx_lt.2 hx]
        · exact hx
        · exfalso; linarith [hx_gt.1 hx, hx_lt.1 hx]
      let tStar : ℝ := if y ^ 2 ≤ a ^ 2 + a then 1 else a / (y ^ 2 - a ^ 2)
      have htStar_nn : 0 ≤ tStar := by
        dsimp only [tStar]; split_ifs with h
        exacts [by norm_num, div_nonneg (by linarith) (by push Not at h; linarith)]
      have htStar_le : tStar ≤ 1 := by
        dsimp only [tStar]; split_ifs with h
        · exact le_rfl
        · push Not at h; exact (div_le_one (by linarith)).mpr (by linarith)
      let rStar : EuclideanSpace ℝ (Fin 3) :=
        !₂[-tStar / a, p * tStar / a, Real.sqrt (1 - tStar ^ 2)]
      have h1tStar : 0 ≤ 1 - tStar ^ 2 := by nlinarith
      obtain ⟨hbn1, hbn2⟩ := bloch_norm_id p a tStar (by linarith) ha_sq
      have hrStar_norm : ‖rStar‖ = 1 :=
        norm_finThree_eq_one (by rw [Real.sq_sqrt h1tStar, hbn1]; linarith)
      obtain ⟨uStar, huStar, hbuStar⟩ := Matrix.blochMap_surjective_sphere hrStar_norm
      obtain ⟨hr0', hr1', hr2'⟩ := finThree_eq_coords hbuStar
      have hg_uStar : ‖⟪uStar, C'.toEuclideanLin uStar⟫_ℂ‖ ^ 2 =
          (1 + a * tStar) ^ 2 + y ^ 2 * (1 - tStar ^ 2) := by
        rw [hbloch uStar huStar, hr0', hr1', hr2', hx0, norm_sq_ofReal_add_I,
          show 1 - (-tStar / a) + p * (p * tStar / a) + 0 * Real.sqrt (1 - tStar ^ 2) =
            1 + a * tStar by linarith [hbn2],
          show (y * Real.sqrt (1 - tStar ^ 2)) ^ 2 = y ^ 2 * (1 - tStar ^ 2) by
            rw [mul_pow, Real.sq_sqrt h1tStar]]
      have hg_uStar_le :
          (1 + a * tStar) ^ 2 + y ^ 2 * (1 - tStar ^ 2) ≤ C'.numericalRadius ^ 2 := by
        rw [← hg_uStar]
        exact pow_le_pow_left₀ (norm_nonneg _) (C'.norm_le_numericalRadius_of_mem
          (Matrix.mem_numericalRange_iff.mpr ⟨uStar, huStar, rfl⟩)) 2
      let AStar : ℂ := ((3 - 2 * tStar / a : ℝ) : ℂ) + Complex.I * ((p * tStar / a : ℝ) : ℂ)
      have hAStar_re : 5 / 2 ≤ AStar.re := by
        have : 2 * tStar / a ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        dsimp only [AStar]; simp; linarith
      have hAStar_ne : AStar ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hAStar_pos : 0 < ‖AStar‖ := norm_pos_iff.mpr hAStar_ne
      let φ : ℝ := Real.pi - AStar.arg
      have hrot : Complex.exp (Complex.I * φ) * AStar = -((‖AStar‖ : ℝ) : ℂ) :=
        exp_pi_sub_arg_mul AStar
      apply not_isNumericalRadiusOrthogonal_of_re_lt_zero C' matA0 φ
        (-‖AStar‖) (by linarith) _ hC'A
      intro u hu hmax
      obtain ⟨ht_nn, ht_le, hr0, hr1, _, hre⟩ :=
        maximizer_bloch_of_c11_ne_zero C' p x y hbloch hu hmax
      set r := Matrix.blochMap u; set t := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
      have hr2_sq : r 2 ^ 2 = 1 - t ^ 2 := by
        have hr_sq := blochMap_norm_sq_coords hu
        have ht_sq : t ^ 2 = r 0 ^ 2 + r 1 ^ 2 := Real.sq_sqrt (by positivity)
        linarith
      obtain ⟨_, hbn_u⟩ := bloch_norm_id p a t (by linarith) ha_sq
      have hg_u : ‖⟪u, C'.toEuclideanLin u⟫_ℂ‖ ^ 2 = (1 + a * t) ^ 2 + y ^ 2 * (1 - t ^ 2) := by
        rw [hbloch u hu, hx0, norm_sq_ofReal_add_I, hr0, hr1,
          show 1 - (-t / a) + p * (p * t / a) + 0 * r 2 = 1 + a * t by linarith [hbn_u],
          mul_pow, hr2_sq]
      have hgt_ge : (1 + a * tStar) ^ 2 + y ^ 2 * (1 - tStar ^ 2) ≤
          (1 + a * t) ^ 2 + y ^ 2 * (1 - t ^ 2) := by rw [← hg_u, hmax]; exact hg_uStar_le
      have ht_eq : t = tStar := bloch_g_unique a y t tStar ha_gt4 ht_nn ht_le rfl hgt_ge
      have hAu : ⟪u, matA0.toEuclideanLin u⟫_ℂ = AStar := by
        rw [matA0_inner_bloch hu]
        change ((3 + 2 * r 0 : ℝ) : ℂ) + Complex.I * (r 1 : ℂ) = AStar
        rw [hr0, hr1, ht_eq]; dsimp only [AStar]; push_cast; ring
      rw [hAu, mul_assoc, mul_comm (star ⟪u, C'.toEuclideanLin u⟫_ℂ) AStar, ← mul_assoc, hrot]
      simp only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.star_def,
        Complex.conj_re]
      linarith [mul_le_mul_of_nonneg_left hre hAStar_pos.le]

/-- **Claim**: for `A = !![5, i; i, 1]` and `B = !![2, 1; 0, 4]` in
`M_2(ℂ)`, any `C ∈ M_2(ℂ)` satisfying `A ⊥⊥_w C` and `C ⊥⊥_w B` must be `0`. -/
theorem claim_prop6_3 (C : ComplexMat 2)
    (hAC : matMutualNumRadiusOrth (Matrix.of ![![5, Complex.I], ![Complex.I, 1]]) C)
    (hCB : matMutualNumRadiusOrth C (Matrix.of ![![2, 1], ![0, 4]])) :
    C = 0 := by
  change matMutualNumRadiusOrth matA0 C at hAC
  change matMutualNumRadiusOrth C matB0 at hCB
  rw [matMutualNumRadiusOrth_iff] at hAC hCB
  by_contra hCne
  have hC00 : C 0 0 = 0 := matA0_orth_e0_zero C hAC.1
  obtain ⟨uB, huB, hbuB, hwB, hB_uniq⟩ := matB0_numericalRadius_and_unique
  let s : ℝ := Real.sqrt 5
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hbuB0, hbuB1, hbuB2⟩ := finThree_eq_coords hbuB
  have hBuB_val : ⟪uB, matB0.toEuclideanLin uB⟫_ℂ = ((3 + s / 2 : ℝ) : ℂ) := by
    rw [matB0_inner_bloch huB, hbuB0, hbuB1, hbuB2]
    have hs_sq : s ^ 2 = 5 := Real.sq_sqrt (by positivity)
    rw [show 3 - (-2 / s) + (1 / s) / 2 = 3 + s / 2 by field_simp [hs_pos.ne']; linarith]; simp
  have hBuB_ne : ⟪uB, matB0.toEuclideanLin uB⟫_ℂ ≠ 0 := by
    rw [hBuB_val]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hCuB : ⟪uB, C.toEuclideanLin uB⟫_ℂ = 0 :=
    inner_eq_zero_of_isNumericalRadiusOrthogonal_of_unique_bloch matB0 C huB hBuB_ne
      hB_uniq hCB.2
  have hCsum : C 0 1 + C 1 0 = -((2 + s : ℝ) : ℂ) * C 1 1 := by
    rw [inner_eq_bloch C huB, hC00, hbuB0, hbuB1, hbuB2] at hCuB
    have hmul : (2 * (s : ℂ)) * (((0 + C 1 1) / 2) + ((0 - C 1 1) / 2) * ((-2 / s : ℝ) : ℂ) +
        ((C 0 1 + C 1 0) / 2) * ((1 / s : ℝ) : ℂ) +
        (Complex.I * (C 0 1 - C 1 0) / 2) * ((0 : ℝ) : ℂ)) =
        C 1 1 * ((2 + s : ℝ) : ℂ) + (C 0 1 + C 1 0) := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast; field_simp [hsC]; ring
    rw [hCuB, mul_zero] at hmul; linear_combination -hmul
  by_cases hC11 : C 1 1 = 0
  · exact claim_prop6_3_c11_eq_zero C hCne hC00 hC11 hCsum hCB.1
  · exact claim_prop6_3_c11_ne_zero C hC11 hC00 hCsum hAC.2

/-- **Theorem 3.1 (`\label{prop6.3}`, complex matrix case)**: the diameter of `Γ(M₂(ℂ), ⊥⊥_w)`
is `3`. -/
theorem thm_3_1_mat : (matNumRadiusGraph 2).ediam = 3 := by
  refine ediam_eq_of_le_of_exists_gt ?_ ?_
  · rw [SimpleGraph.ediam_le_iff]
    intro p q
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    obtain ⟨zA, hzA_mem, hzA_norm⟩ := A.exists_mem_numericalRange_norm_eq_numericalRadius
    obtain ⟨x, hx_norm, hx_eq⟩ := Matrix.mem_numericalRange_iff.mp hzA_mem
    obtain ⟨zB, hzB_mem, hzB_norm⟩ := B.exists_mem_numericalRange_norm_eq_numericalRadius
    obtain ⟨u, hu_norm, hu_eq⟩ := Matrix.mem_numericalRange_iff.mp hzB_mem
    rw [← hx_eq] at hzA_norm; rw [← hu_eq] at hzB_norm
    let y : EuclideanSpace ℂ (Fin 2) := Matrix.orthComplementFinTwo x
    let v : EuclideanSpace ℂ (Fin 2) := Matrix.orthComplementFinTwo u
    have hy_norm : ‖y‖ = 1 := Matrix.norm_orthComplementFinTwo hx_norm
    have hv_norm : ‖v‖ = 1 := Matrix.norm_orthComplementFinTwo hu_norm
    have hxy : ⟪x, y⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo x
    have huv : ⟪u, v⟫_ℂ = 0 := Matrix.inner_orthComplementFinTwo u
    have hx_mem : x ∈ unitSphere (EuclideanSpace ℂ (Fin 2)) := mem_unitSphere_iff.mpr hx_norm
    have hy_mem : y ∈ unitSphere (EuclideanSpace ℂ (Fin 2)) := mem_unitSphere_iff.mpr hy_norm
    have hu_mem : u ∈ unitSphere (EuclideanSpace ℂ (Fin 2)) := mem_unitSphere_iff.mpr hu_norm
    have hv_mem : v ∈ unitSphere (EuclideanSpace ℂ (Fin 2)) := mem_unitSphere_iff.mpr hv_norm
    have hAR := prop_6_2 A hx_mem hzA_norm y hy_mem hxy
    have hBR := prop_6_2 B hu_mem hzB_norm v hv_mem huv
    let R₂ : ComplexMat 2 := Matrix.rankOne ℂ u v
    have hR₂_ne : R₂ ≠ 0 := by
      dsimp only [R₂]; rw [ne_eq, Matrix.rankOne_eq_zero_iff]
      rintro (h0 | h0) <;> simp [h0] at hu_norm hv_norm
    let p₂ : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ R₂ hR₂_ne
    have h_R₂_B : matMutualNumRadiusOrth R₂ B := by
      rw [matMutualNumRadiusOrth_iff] at hBR ⊢; exact ⟨hBR.1.2, hBR.1.1⟩
    let R₁ : ComplexMat 2 :=
      if ‖⟪u, x⟫_ℂ‖ ≤ ‖⟪u, y⟫_ℂ‖ then Matrix.rankOne ℂ x y else Matrix.rankOne ℂ y x
    have hR₁_ne : R₁ ≠ 0 := by
      dsimp only [R₁]; split_ifs <;>
        (rw [ne_eq, Matrix.rankOne_eq_zero_iff]
         rintro (h0 | h0) <;> simp [h0] at hx_norm hy_norm)
    let p₁ : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ R₁ hR₁_ne
    have h_A_R₁ : matMutualNumRadiusOrth A R₁ := by
      dsimp only [R₁]; split_ifs <;> [exact hAR.1; exact hAR.2]
    have h_R₁_R₂ : matMutualNumRadiusOrth R₁ R₂ := by
      dsimp only [R₁]; split_ifs with hle
      · exact (rankOne_mutualNumRadiusOrth_iff hx_mem hy_mem hxy hu_mem hv_mem huv).mpr hle
      · push Not at hle
        have hyx : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) y x, hxy, map_zero]
        exact (rankOne_mutualNumRadiusOrth_iff hy_mem hx_mem hyx hu_mem hv_mem huv).mpr hle.le
    calc (matNumRadiusGraph 2).edist (Projectivization.mk ℂ A hA) (Projectivization.mk ℂ B hB)
        ≤ (matNumRadiusGraph 2).edist (Projectivization.mk ℂ A hA) p₁ +
            (matNumRadiusGraph 2).edist p₁ (Projectivization.mk ℂ B hB) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add (mat_edist_le_one hA hR₁_ne h_A_R₁)
          (le_trans SimpleGraph.edist_triangle
            (add_le_add (mat_edist_le_one hR₁_ne hR₂_ne h_R₁_R₂)
              (mat_edist_le_one hR₂_ne hB h_R₂_B)))
      _ = 3 := by norm_num
  · have hA0 : matA0 ≠ 0 := fun h ↦ by
      simpa [matA0] using congrArg (fun M : ComplexMat 2 ↦ M 0 0) h
    have hB0 : matB0 ≠ 0 := fun h ↦ by
      simpa [matB0] using congrArg (fun M : ComplexMat 2 ↦ M 0 0) h
    let pA : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ matA0 hA0
    let pB : ℙ ℂ (ComplexMat 2) := Projectivization.mk ℂ matB0 hB0
    refine ⟨pA, pB, ?_⟩
    change (2 : ℕ∞) < (matNumRadiusGraph 2).edist pA pB
    rw [two_lt_edist_iff_no_path2]
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [Projectivization.mk_eq_mk_iff] at heq; obtain ⟨c, hc⟩ := heq
      have h10 := congrArg (fun M : ComplexMat 2 ↦ M 1 0) hc
      simp [matA0, matB0] at h10; exact Complex.I_ne_zero h10.symm
    · intro hadj; rw [matNumRadiusGraph_eq, Matrix.numRadiusOrthograph_adj_mk] at hadj
      have h0 := matA0_orth_e0_zero matB0 hadj.2.1; simp [matB0] at h0
    · intro w ⟨h1, h2⟩
      induction w using Projectivization.ind with | h C hC =>
      rw [matNumRadiusGraph_eq, Matrix.numRadiusOrthograph_adj_mk] at h1 h2
      exact hC (claim_prop6_3 C (matMutualNumRadiusOrth_iff.mpr h1.2)
        (matMutualNumRadiusOrth_iff.mpr h2.2))

end MatrixDiameter

end Papers.arxiv_2610_33422
