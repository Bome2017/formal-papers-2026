module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "What R₀ Deletes:
Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number",
arXiv:2607.03979 (v1), https://arxiv.org/abs/2607.03979. Original paper copyright (c) 2026
Fabio Sanchez, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/
public import Papers.arxiv_2607_03979.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Kantorovich Misalignment Bound, Reciprocity Symmetrization, and Susceptibility Contrast

Diagonal symmetrization of susceptibility-weighted next-generation matrices $K = Q C$, exact
Perron-mass expectation formulas for $\kappa$ and $\theta$, sharp Kantorovich bounds in the
susceptibility contrast $r = q_{\max} / q_{\min}$, reciprocity-symmetrized angle decomposition, and
the 16-band susceptibility profile of Davies et al., formalizing Sections 4 and 6 of Fabio Sanchez,
*What $R_0$ Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction
Number* (`arXiv:2607.03979v1`).

## Main declarations

* Diagonal symmetrization (`symmetrizedNextGen`, `perronSymmVec`,
  `susceptibilityNextGen_eq_sqrt_conj`, `susceptibilityNextGen_mulVec_sqrt_perronSymmVec`,
  `vecMul_susceptibilityNextGen_inv_sqrt_perronSymmVec`).
* Squared-Perron weights and expectations (`perronMass`, `sum_perronMass_eq_one`,
  `operatorConditionNumber_susceptibilityNextGen_eq`, `eigConditionNumber_susceptibilityNextGen_eq`,
  `cos_operatorAngle_susceptibilityNextGen`, `cos_sourceBurdenAngle_susceptibilityNextGen`).
* Kantorovich bounds, equality, attainment, and supremum (`minSusceptibility`, `maxSusceptibility`,
  `susceptibilityContrast`, `kantorovichCap`, `kantorovichAngleCap`,
  `operatorConditionNumber_susceptibilityNextGen_bounds`,
  `eigConditionNumber_le_kantorovichCap_iff_sourceBurdenAngle_le`,
  `operatorConditionNumber_susceptibilityNextGen_eq_one_iff_scalar`,
  `operatorConditionNumber_susceptibilityNextGen_eq_kantorovichCap_iff`,
  `exists_contact_operatorConditionNumber_eq_kantorovichCap`,
  `isLUB_operatorConditionNumber_susceptibilityNextGen`).
* Proportional profiles, reciprocity symmetrization, and Davies profile (`symmetrizeContact`,
  `susceptibilityAngleComponent`, `contactAsymmetryRemainder`, `daviesSusceptibility`,
  `susceptibilityContrast_daviesSusceptibility`,
  `susceptibilityAngleComponent_daviesSusceptibility_lt`).

## Source correspondence

* Section 4 (`\label{sec:bound}`), Proposition 4.1 (`\label{prop:kant}`) and Remark 4.1.
* Section 6 (`\label{sec:empirical}`), Footnote 1 and Figure 1(c).
-/

public section

open Polynomial
open scoped Matrix NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_03979.EpidemicEigenstructure
private lemma isIrreducible_of_pos_imp {n : Type*} {A B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (himp : ∀ i j, 0 < A i j → 0 < B i j) (hA : A.IsIrreducible) : B.IsIrreducible := by
  refine ⟨hB, fun i j ↦ ?_⟩; let _ : Quiver n := A.toQuiver
  have hmap : ∀ {x y : n} (p : Quiver.Path x y),
      ∃ q : @Quiver.Path n B.toQuiver x y, @Quiver.Path.length n B.toQuiver x y q = p.length := by
    intro x y p; induction p with
    | nil => exact ⟨@Quiver.Path.nil n B.toQuiver x, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons n B.toQuiver x b c q' (PLift.up (himp b c e.down)),
        by simpa only [Quiver.Path.length_cons] using congrArg Nat.succ hq'⟩
  obtain ⟨p, hp⟩ := hA.connected i j; obtain ⟨q, hq⟩ := hmap p; exact ⟨q, hq.symm ▸ hp⟩
private lemma isIrreducible_of_forall_pos {n : Type*} {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  ⟨fun i j ↦ (hA i j).le, fun i j ↦
    ⟨@Quiver.Path.cons n A.toQuiver i i j (@Quiver.Path.nil n A.toQuiver i) (PLift.up (hA i j)),
      Nat.one_pos⟩⟩

/-! ### 1. Diagonal symmetrization and Perron eigenstructure of $K = Q C$ -/

section DiagonalSymmetrization
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Symmetrized next-generation matrix $S = Q^{1/2} C Q^{1/2}$. -/
noncomputable def symmetrizedNextGen (q : n → ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ √(q i)) * C * Matrix.diagonal (fun i ↦ √(q i))
/-- Definitional unfolding of `symmetrizedNextGen`. -/
theorem symmetrizedNextGen_def (q : n → ℝ) (C : Matrix n n ℝ) : symmetrizedNextGen q C =
    Matrix.diagonal (fun i ↦ √(q i)) * C * Matrix.diagonal (fun i ↦ √(q i)) := by rfl
@[simp, grind =] theorem symmetrizedNextGen_apply (q : n → ℝ) (C : Matrix n n ℝ) (i j : n) :
    symmetrizedNextGen q C i j = √(q i) * C i j * √(q j) := by
  rw [symmetrizedNextGen_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
/-- Symmetry of `symmetrizedNextGen q C` when `C` is symmetric. -/
theorem isSymm_symmetrizedNextGen (q : n → ℝ) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) :
    (symmetrizedNextGen q C).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  simp only [symmetrizedNextGen_apply, hCsymm.apply j i]; ring
/-- Irreducibility of `symmetrizedNextGen q C` when `q > 0` and `C` is irreducible. -/
theorem isIrreducible_symmetrizedNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ}
    (hCirred : C.IsIrreducible) : (symmetrizedNextGen q C).IsIrreducible := by
  rw [show symmetrizedNextGen q C = nextGenMatrix (fun i ↦ √(q i)) C (fun i ↦ √(q i)) by
    ext i j; simp]
  exact isIrreducible_nextGenMatrix (fun i ↦ Real.sqrt_pos.mpr (hq i))
    (fun i ↦ Real.sqrt_pos.mpr (hq i)) hCirred
/-- Diagonal symmetrization $K = Q^{1/2} S Q^{-1/2}$ of `susceptibilityNextGen q C` for `q > 0`. -/
theorem susceptibilityNextGen_eq_sqrt_conj {q : n → ℝ} (hq : ∀ i, 0 < q i) (C : Matrix n n ℝ) :
    susceptibilityNextGen q C = Matrix.diagonal (fun i ↦ √(q i)) * symmetrizedNextGen q C *
      Matrix.diagonal (fun i ↦ (√(q i))⁻¹) := by
  ext i j; simp only [susceptibilityNextGen_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    symmetrizedNextGen_apply]
  calc q i * C i j = (√(q i) * √(q i)) * C i j * (√(q j) * (√(q j))⁻¹) := by
        rw [Real.mul_self_sqrt (hq i).le, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hq j)).ne', mul_one]
    _ = √(q i) * (√(q i) * C i j * √(q j)) * (√(q j))⁻¹ := by ring
private lemma diagonal_inv_sqrt_mul_diagonal_sqrt {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    Matrix.diagonal (fun i ↦ (√(q i))⁻¹) * Matrix.diagonal (fun i ↦ √(q i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
  ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne'
/-- Similarity equality of characteristic polynomials for `susceptibilityNextGen q C`. -/
theorem charpoly_susceptibilityNextGen_eq_symmetrizedNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i)
    (C : Matrix n n ℝ) :
    (susceptibilityNextGen q C).charpoly = (symmetrizedNextGen q C).charpoly := by
  rw [susceptibilityNextGen_eq_sqrt_conj hq C, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
    Matrix.mul_assoc, diagonal_inv_sqrt_mul_diagonal_sqrt hq, Matrix.mul_one]
private lemma charpoly_map_susceptibilityNextGen_eq {q : n → ℝ} (hq : ∀ i, 0 < q i)
    (C : Matrix n n ℝ) : ((susceptibilityNextGen q C).map Complex.ofReal).charpoly =
      ((symmetrizedNextGen q C).map Complex.ofReal).charpoly := by
  let P : Matrix n n ℂ := Matrix.diagonal fun i ↦ (√(q i) : ℂ)
  let P' : Matrix n n ℂ := Matrix.diagonal fun i ↦ (((√(q i))⁻¹ : ℝ) : ℂ)
  have hK : (susceptibilityNextGen q C).map Complex.ofReal =
      P * (symmetrizedNextGen q C).map Complex.ofReal * P' := by
    rw [susceptibilityNextGen_eq_sqrt_conj hq C]; ext i j
    simp [P, P', Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hP'P : P' * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext i
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne'
  rw [hK, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hP'P, Matrix.mul_one]
/-- Every complex characteristic root of `susceptibilityNextGen q C` has `im = 0` when `q > 0` and
`C` is symmetric. -/
theorem im_eq_zero_of_mem_roots_charpoly_susceptibilityNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) {z : ℂ}
    (hz : z ∈ ((susceptibilityNextGen q C).map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  rw [← nextGenMatrix_one_right] at hz
  exact im_eq_zero_of_mem_roots_charpoly_nextGenMatrix hq hCsymm (fun _ ↦ one_pos) hz
/-- Every complex eigenvalue of `susceptibilityNextGen q C` has `im = 0` when `q > 0` and `C` is
symmetric. -/
theorem im_eq_zero_of_mem_spectrum_susceptibilityNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((susceptibilityNextGen q C).map Complex.ofReal)) : z.im = 0 :=
  im_eq_zero_of_mem_roots_charpoly_susceptibilityNextGen hq hCsymm
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
/-- Equality of basic reproduction numbers between `susceptibilityNextGen q C` and
`symmetrizedNextGen q C` for `q > 0`. -/
theorem basicReproductionNumber_susceptibilityNextGen_eq_symmetrizedNextGen {q : n → ℝ}
    (hq : ∀ i, 0 < q i) (C : Matrix n n ℝ) : basicReproductionNumber (susceptibilityNextGen q C) =
      basicReproductionNumber (symmetrizedNextGen q C) := by
  have hsrad : spectralRadius ℂ ((susceptibilityNextGen q C).map Complex.ofReal) =
      spectralRadius ℂ ((symmetrizedNextGen q C).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]; congr 1; ext z
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_susceptibilityNextGen_eq hq C]
  rw [spectralRadius_eq_ofReal_basicReproductionNumber,
    spectralRadius_eq_ofReal_basicReproductionNumber] at hsrad
  rw [← ENNReal.toReal_ofReal (basicReproductionNumber_nonneg (susceptibilityNextGen q C)), hsrad,
    ENNReal.toReal_ofReal (basicReproductionNumber_nonneg (symmetrizedNextGen q C))]
/-- Canonical unit Perron eigenvector $\varphi$ of `symmetrizedNextGen q C`. -/
noncomputable def perronSymmVec (q : n → ℝ) (C : Matrix n n ℝ) : n → ℝ :=
  Matrix.perronVec (symmetrizedNextGen q C)
/-- Definitional unfolding of `perronSymmVec`. -/
theorem perronSymmVec_def (q : n → ℝ) (C : Matrix n n ℝ) :
    perronSymmVec q C = Matrix.perronVec (symmetrizedNextGen q C) := by rfl
/-- Strict positivity of `perronSymmVec q C` for `q > 0` and irreducible `C`. -/
theorem perronSymmVec_pos {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ}
    (hCirred : C.IsIrreducible) (i : n) : 0 < perronSymmVec q C i :=
  Matrix.perronVec_pos (isIrreducible_symmetrizedNextGen hq hCirred) i
/-- Unit self-inner-product `perronSymmVec q C ⬝ᵥ perronSymmVec q C = 1` on `[Nonempty n]`. -/
@[simp, grind =] theorem perronSymmVec_dotProduct_self [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    perronSymmVec q C ⬝ᵥ perronSymmVec q C = 1 :=
  Matrix.perronVec_dotProduct_self (isIrreducible_symmetrizedNextGen hq hCirred)
/-- Right Perron eigenvalue equation for `perronSymmVec q C` on `symmetrizedNextGen q C`. -/
theorem symmetrizedNextGen_mulVec_perronSymmVec {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) : symmetrizedNextGen q C *ᵥ perronSymmVec q C =
      basicReproductionNumber (symmetrizedNextGen q C) • perronSymmVec q C := by
  rw [perronSymmVec_def, basicReproductionNumber_def]
  exact Matrix.mulVec_perronVec (isIrreducible_symmetrizedNextGen hq hCirred)
/-- Strict positivity of every entry of $Q^{1/2} \varphi$. -/
theorem diagonal_sqrt_mulVec_perronSymmVec_pos {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) (j : n) :
    0 < (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) j := by
  rw [Matrix.mulVec_diagonal]
  exact mul_pos (Real.sqrt_pos.mpr (hq j)) (perronSymmVec_pos hq hCirred j)
/-- Strict positivity of every entry of $Q^{-1/2} \varphi$. -/
theorem diagonal_inv_sqrt_mulVec_perronSymmVec_pos {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) (j : n) :
    0 < (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) j := by
  rw [Matrix.mulVec_diagonal]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hq j))) (perronSymmVec_pos hq hCirred j)
/-- Right Perron eigenvector formula $K (Q^{1/2} \varphi) = R_0 (Q^{1/2} \varphi)$. -/
theorem susceptibilityNextGen_mulVec_sqrt_perronSymmVec {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    susceptibilityNextGen q C *ᵥ (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) =
      basicReproductionNumber (susceptibilityNextGen q C) •
        (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) := by
  conv_lhs => rw [susceptibilityNextGen_eq_sqrt_conj hq C]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, diagonal_inv_sqrt_mul_diagonal_sqrt hq,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, symmetrizedNextGen_mulVec_perronSymmVec hq hCirred,
    Matrix.mulVec_smul, basicReproductionNumber_susceptibilityNextGen_eq_symmetrizedNextGen hq C]
/-- Left Perron eigenvector formula $(Q^{-1/2} \varphi)^{\top} K = R_0 (Q^{-1/2} \varphi)^{\top}$
when `C` is symmetric and irreducible and `q > 0`. -/
theorem vecMul_susceptibilityNextGen_inv_sqrt_perronSymmVec {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) •
        (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) := by
  have hcancel : (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) ᵥ*
      Matrix.diagonal (fun i ↦ √(q i)) = perronSymmVec q C := by
    ext i; rw [Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_right_comm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne', one_mul]
  have hleft : perronSymmVec q C ᵥ* symmetrizedNextGen q C =
      basicReproductionNumber (symmetrizedNextGen q C) • perronSymmVec q C := by
    rw [perronSymmVec_def, basicReproductionNumber_def]
    exact Matrix.vecMul_perronVec (isIrreducible_symmetrizedNextGen hq hCirred)
      (isSymm_symmetrizedNextGen q hCsymm)
  conv_lhs => rw [susceptibilityNextGen_eq_sqrt_conj hq C]
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hcancel, hleft, Matrix.smul_vecMul,
    basicReproductionNumber_susceptibilityNextGen_eq_symmetrizedNextGen hq C]
  ext i; simp [Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm]
/-- Uniqueness up to positive scaling of positive right Perron eigenvectors of
`susceptibilityNextGen q C`. -/
theorem exists_pos_smul_sqrt_perronSymmVec_of_mulVec {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) {v : n → ℝ} (hv_pos : ∀ i, 0 < v i)
    (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v) :
    ∃ c : ℝ, 0 < c ∧ v = c • (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩; · exact ⟨1, one_pos, funext isEmptyElim⟩
  have hK := isIrreducible_susceptibilityNextGen hq hCirred
  let v₀ := Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C
  obtain ⟨c₁, hc₁, hv_eq⟩ := exists_pos_smul_burdenVec hK (fun i ↦ (hv_pos i).le)
    (fun h ↦ (hv_pos i₀).ne' (congrFun h i₀)) hv
  obtain ⟨c₀, hc₀, hv₀_eq⟩ := exists_pos_smul_burdenVec (v := v₀) hK
    (fun i ↦ (diagonal_sqrt_mulVec_perronSymmVec_pos hq hCirred i).le)
    (fun h ↦ (diagonal_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
    (susceptibilityNextGen_mulVec_sqrt_perronSymmVec hq hCirred)
  exact ⟨c₁ / c₀, div_pos hc₁ hc₀, by
    change v = (c₁ / c₀) • v₀; rw [hv_eq, hv₀_eq, smul_smul, div_mul_cancel₀ _ hc₀.ne']⟩
/-- Uniqueness up to positive scaling of positive left Perron eigenvectors of
`susceptibilityNextGen q C` when `C` is symmetric and irreducible and `q > 0`. -/
theorem exists_pos_smul_inv_sqrt_perronSymmVec_of_vecMul {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) {w : n → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) := by
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩; · exact ⟨1, one_pos, funext isEmptyElim⟩
  have hK := isIrreducible_susceptibilityNextGen hq hCirred
  let w₀ := Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C
  obtain ⟨c₁, hc₁, hw_eq⟩ := exists_pos_smul_sourceVec hK (fun i ↦ (hw_pos i).le)
    (fun h ↦ (hw_pos i₀).ne' (congrFun h i₀)) hw
  obtain ⟨c₀, hc₀, hw₀_eq⟩ := exists_pos_smul_sourceVec (w := w₀) hK
    (fun i ↦ (diagonal_inv_sqrt_mulVec_perronSymmVec_pos hq hCirred i).le)
    (fun h ↦ (diagonal_inv_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
    (vecMul_susceptibilityNextGen_inv_sqrt_perronSymmVec hq hCsymm hCirred)
  exact ⟨c₁ / c₀, div_pos hc₁ hc₀, by
    change w = (c₁ / c₀) • w₀; rw [hw_eq, hw₀_eq, smul_smul, div_mul_cancel₀ _ hc₀.ne']⟩
end DiagonalSymmetrization

/-! ### 2. Squared-Perron probability weights and exact $\kappa, \theta$ expectation formulas -/

private lemma dotProduct_ne_zero_of_eigenvectors {n : Type*} [Fintype n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : K *ᵥ v = basicReproductionNumber K • v) (hw : w ᵥ* K = basicReproductionNumber K • w) :
    w ⬝ᵥ v ≠ 0 := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv0; have : Nonempty n := ⟨i₀⟩
  obtain ⟨c₁, rfl⟩ := exists_eq_smul_burdenVec hK hv
  obtain ⟨c₂, rfl⟩ := exists_eq_smul_sourceVec hK hw
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_ne_zero (fun h ↦ hw0 (by simp [h]))
    (mul_ne_zero (fun h ↦ hv0 (by simp [h])) (sourceVec_dotProduct_burdenVec_pos hK).ne')

section PerronMassAndExpectation
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Squared-Perron group weight $p_i = \varphi_i^2$ associated with `symmetrizedNextGen q C`. -/
noncomputable def perronMass (q : n → ℝ) (C : Matrix n n ℝ) (i : n) : ℝ :=
  (perronSymmVec q C i) ^ 2
/-- Definitional unfolding of `perronMass`. -/
theorem perronMass_def (q : n → ℝ) (C : Matrix n n ℝ) (i : n) :
    perronMass q C i = (perronSymmVec q C i) ^ 2 := by rfl
private lemma perronMass_nonneg (q : n → ℝ) (C : Matrix n n ℝ) (i : n) :
    0 ≤ perronMass q C i := sq_nonneg _
/-- Strict positivity of `perronMass q C i` for `q > 0` and irreducible `C`. -/
theorem perronMass_pos {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ}
    (hCirred : C.IsIrreducible) (i : n) : 0 < perronMass q C i :=
  sq_pos_of_pos (perronSymmVec_pos hq hCirred i)
/-- The squared-Perron weights `perronMass q C` sum to `1` on `[Nonempty n]`. -/
@[simp, grind =] theorem sum_perronMass_eq_one [Nonempty n] {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) : ∑ i : n, perronMass q C i = 1 := by
  rw [show ∑ i : n, perronMass q C i = perronSymmVec q C ⬝ᵥ perronSymmVec q C from
    Finset.sum_congr rfl fun i _ ↦ by rw [perronMass_def, sq],
    perronSymmVec_dotProduct_self hq hCirred]
private lemma inv_sqrt_perronSymmVec_dot_sqrt [Nonempty n] {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) ⬝ᵥ
        (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) = 1 := by
  rw [← sum_perronMass_eq_one hq hCirred]; simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [perronMass_def]; field_simp [(Real.sqrt_pos.mpr (hq i)).ne']
private lemma vecNorm_sq_sqrt_perronSymmVec {q : n → ℝ} (hq : ∀ i, 0 < q i) (C : Matrix n n ℝ) :
    vecNorm (Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C) ^ 2 =
      ∑ i : n, perronMass q C i * q i := by
  rw [vecNorm_sq]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [perronMass_def, show √(q i) * perronSymmVec q C i * (√(q i) * perronSymmVec q C i) =
      perronSymmVec q C i ^ 2 * (√(q i) * √(q i)) by ring, Real.mul_self_sqrt (hq i).le]
private lemma vecNorm_sq_inv_sqrt_perronSymmVec {q : n → ℝ} (hq : ∀ i, 0 < q i) (C : Matrix n n ℝ) :
    vecNorm (Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C) ^ 2 =
      ∑ i : n, perronMass q C i * (q i)⁻¹ := by
  rw [vecNorm_sq]; simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [perronMass_def]; field_simp [(Real.sqrt_pos.mpr (hq i)).ne', (hq i).ne']
  rw [Real.sq_sqrt (hq i).le]; ring
/-- Exact Perron-mass expectation formula for `operatorConditionNumber (susceptibilityNextGen q C)`
when `C` is symmetric and irreducible and `q > 0` on `[Nonempty n]`. -/
theorem operatorConditionNumber_susceptibilityNextGen_eq [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    operatorConditionNumber (susceptibilityNextGen q C) =
      √(∑ i : n, perronMass q C i * q i) * √(∑ i : n, perronMass q C i * (q i)⁻¹) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set v₀ := Matrix.diagonal (fun i ↦ √(q i)) *ᵥ perronSymmVec q C
  set w₀ := Matrix.diagonal (fun i ↦ (√(q i))⁻¹) *ᵥ perronSymmVec q C
  have hdot : w₀ ⬝ᵥ v₀ = 1 := inv_sqrt_perronSymmVec_dot_sqrt hq hCirred
  rw [← eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
      (isIrreducible_susceptibilityNextGen hq hCirred)
      (fun h ↦ (diagonal_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
      (fun h ↦ (diagonal_inv_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
      (susceptibilityNextGen_mulVec_sqrt_perronSymmVec hq hCirred)
      (vecMul_susceptibilityNextGen_inv_sqrt_perronSymmVec hq hCsymm hCirred),
    eigConditionNumber_of_pos_dotProduct (by linarith), hdot, div_one,
    ← Real.sqrt_sq (vecNorm_nonneg v₀), ← Real.sqrt_sq (vecNorm_nonneg w₀),
    vecNorm_sq_sqrt_perronSymmVec hq C, vecNorm_sq_inv_sqrt_perronSymmVec hq C]
/-- Exact Perron-mass expectation formula for `eigConditionNumber v w` of any nonzero right and left
Perron eigenvectors `v, w` of `susceptibilityNextGen q C`. -/
theorem eigConditionNumber_susceptibilityNextGen_eq {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) {v w : n → ℝ}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v)
    (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) : eigConditionNumber v w =
      √(∑ i : n, perronMass q C i * q i) * √(∑ i : n, perronMass q C i * (q i)⁻¹) := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv0; have : Nonempty n := ⟨i₀⟩
  rw [eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
      (isIrreducible_susceptibilityNextGen hq hCirred) hv0 hw0 hv hw,
    operatorConditionNumber_susceptibilityNextGen_eq hq hCsymm hCirred]
/-- Cosine identity $\cos \theta(Q C) = \kappa(Q C)^{-1}$ for `susceptibilityNextGen q C`. -/
theorem cos_operatorAngle_susceptibilityNextGen [Nonempty n] {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    Real.cos (operatorAngle (susceptibilityNextGen q C)) =
      (operatorConditionNumber (susceptibilityNextGen q C))⁻¹ := by
  rw [operatorAngle_def, operatorConditionNumber_def]
  exact cos_sourceBurdenAngle
    (sourceVec_dotProduct_burdenVec_pos (isIrreducible_susceptibilityNextGen hq hCirred)).ne'
/-- Cosine identity $\cos \theta(v, w) = \kappa(v, w)^{-1}$ for nonzero right and left Perron
eigenvectors `v, w` of `susceptibilityNextGen q C`. -/
theorem cos_sourceBurdenAngle_susceptibilityNextGen {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v)
    (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) :
    Real.cos (sourceBurdenAngle v w) = (eigConditionNumber v w)⁻¹ :=
  cos_sourceBurdenAngle (dotProduct_ne_zero_of_eigenvectors
    (isIrreducible_susceptibilityNextGen hq hCirred) hv0 hw0 hv hw)
end PerronMassAndExpectation

/-! ### 3. Susceptibility contrast, Kantorovich bounds, equality, attainment, and supremum -/

section KantorovichFunctions
/-- Kantorovich condition-number cap $(\sqrt{r} + (\sqrt{r})^{-1}) / 2$ at contrast `r`. -/
noncomputable def kantorovichCap (r : ℝ) : ℝ := (√r + (√r)⁻¹) / 2
/-- Definitional unfolding of `kantorovichCap`. -/
theorem kantorovichCap_def (r : ℝ) : kantorovichCap r = (√r + (√r)⁻¹) / 2 := by rfl
/-- Kantorovich misalignment-angle cap $\arccos(2\sqrt{r} / (1 + r))$ at contrast `r`. -/
noncomputable def kantorovichAngleCap (r : ℝ) : ℝ := Real.arccos (2 * √r / (1 + r))
/-- Definitional unfolding of `kantorovichAngleCap`. -/
theorem kantorovichAngleCap_def (r : ℝ) :
    kantorovichAngleCap r = Real.arccos (2 * √r / (1 + r)) := by rfl
@[simp, grind =] theorem kantorovichCap_one : kantorovichCap 1 = 1 := by simp [kantorovichCap_def]
@[simp, grind =] theorem kantorovichAngleCap_one : kantorovichAngleCap 1 = 0 := by
  simp [kantorovichAngleCap_def]; norm_num
/-- For `0 < r`, `1 ≤ kantorovichCap r`. -/
theorem one_le_kantorovichCap {r : ℝ} (hr : 0 < r) : 1 ≤ kantorovichCap r := by
  have hsr : 0 < √r := Real.sqrt_pos.mpr hr; rw [kantorovichCap_def]
  have hstep : 1 ≤ (r + 1) / (2 * √r) :=
    (one_le_div (by positivity)).mpr (by nlinarith [sq_nonneg (√r - 1), Real.sq_sqrt hr.le])
  have heq : (r + 1) / (2 * √r) = (√r + (√r)⁻¹) / 2 := by
    field_simp [hsr.ne']; rw [Real.sq_sqrt hr.le]
  linarith
private lemma kantorovichCap_pos {r : ℝ} (hr : 0 < r) : 0 < kantorovichCap r :=
  one_pos.trans_le (one_le_kantorovichCap hr)
/-- Reciprocal identity `(kantorovichCap r)⁻¹ = 2 * √r / (1 + r)` for `0 < r`. -/
theorem inv_kantorovichCap {r : ℝ} (hr : 0 < r) : (kantorovichCap r)⁻¹ = 2 * √r / (1 + r) := by
  rw [kantorovichCap_def]; field_simp [(Real.sqrt_pos.mpr hr).ne']; rw [Real.sq_sqrt hr.le]; ring
/-- Strict monotonicity of `kantorovichCap` on `[1, ∞)`. -/
theorem kantorovichCap_strictMonoOn : StrictMonoOn kantorovichCap (Set.Ici 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := one_pos.trans_le hr₁
  have ha_ge : 1 ≤ √r₁ := Real.one_le_sqrt.mpr hr₁
  have hab : √r₁ < √r₂ := Real.sqrt_lt_sqrt hr₁_pos.le hlt
  have ha_pos : 0 < √r₁ := one_pos.trans_le ha_ge; have hb_pos : 0 < √r₂ := ha_pos.trans hab
  rw [kantorovichCap_def, kantorovichCap_def]
  have hdiff : (√r₂ + (√r₂)⁻¹) / 2 - (√r₁ + (√r₁)⁻¹) / 2 =
      (√r₂ - √r₁) * (√r₁ * √r₂ - 1) / (2 * √r₁ * √r₂) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hpos : 0 < (√r₂ - √r₁) * (√r₁ * √r₂ - 1) / (2 * √r₁ * √r₂) :=
    div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (by nlinarith))) (by positivity)
  linarith
private lemma kantorovichAngleCap_eq_arccos_inv {r : ℝ} (hr : 0 < r) :
    kantorovichAngleCap r = Real.arccos (kantorovichCap r)⁻¹ := by
  rw [kantorovichAngleCap_def, inv_kantorovichCap hr]
private lemma kantorovichCap_div_sq {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    kantorovichCap (M / m) ^ 2 = (m + M) ^ 2 / (4 * m * M) := by
  have hsm : 0 < √m := Real.sqrt_pos.mpr hm; have hsM : 0 < √M := Real.sqrt_pos.mpr hM
  have hdiv : kantorovichCap (M / m) = (m + M) / (2 * √(m * M)) := by
    rw [kantorovichCap_def, Real.sqrt_div hM.le, Real.sqrt_mul hm.le]
    field_simp [hsm.ne', hsM.ne']; rw [Real.sq_sqrt hm.le, Real.sq_sqrt hM.le]; ring
  rw [hdiv, div_pow, mul_pow, Real.sq_sqrt (mul_pos hm hM).le]; ring
end KantorovichFunctions

section SusceptibilityExtrema
variable {n : Type*} [Fintype n] [Nonempty n]

/-- Minimum susceptibility $m = \min_i q_i$ across a nonempty finite set of groups. -/
def minSusceptibility (q : n → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty q
/-- Definitional unfolding of `minSusceptibility`. -/
theorem minSusceptibility_def (q : n → ℝ) :
    minSusceptibility q = Finset.univ.inf' Finset.univ_nonempty q := by rfl
/-- Maximum susceptibility $M = \max_i q_i$ across a nonempty finite set of groups. -/
def maxSusceptibility (q : n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty q
/-- Definitional unfolding of `maxSusceptibility`. -/
theorem maxSusceptibility_def (q : n → ℝ) :
    maxSusceptibility q = Finset.univ.sup' Finset.univ_nonempty q := by rfl
/-- Susceptibility contrast $r = q_{\max} / q_{\min}$ across a nonempty finite set of groups. -/
noncomputable def susceptibilityContrast (q : n → ℝ) : ℝ :=
  maxSusceptibility q / minSusceptibility q
/-- Definitional unfolding of `susceptibilityContrast`. -/
theorem susceptibilityContrast_def (q : n → ℝ) :
    susceptibilityContrast q = maxSusceptibility q / minSusceptibility q := by rfl
private lemma minSusceptibility_le (q : n → ℝ) (i : n) : minSusceptibility q ≤ q i :=
  Finset.inf'_le q (Finset.mem_univ i)
private lemma le_maxSusceptibility (q : n → ℝ) (i : n) : q i ≤ maxSusceptibility q :=
  Finset.le_sup' q (Finset.mem_univ i)
private lemma exists_eq_minSusceptibility (q : n → ℝ) : ∃ i : n, q i = minSusceptibility q := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q; exact ⟨i, hi.symm⟩
private lemma exists_eq_maxSusceptibility (q : n → ℝ) : ∃ i : n, q i = maxSusceptibility q := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q; exact ⟨i, hi.symm⟩
private lemma minSusceptibility_le_maxSusceptibility (q : n → ℝ) :
    minSusceptibility q ≤ maxSusceptibility q := by
  obtain ⟨i₀⟩ := ‹Nonempty n›; exact (minSusceptibility_le q i₀).trans (le_maxSusceptibility q i₀)
/-- Strict positivity of `minSusceptibility q` when `q > 0`. -/
theorem minSusceptibility_pos {q : n → ℝ} (hq : ∀ i, 0 < q i) : 0 < minSusceptibility q := by
  obtain ⟨i, hi⟩ := exists_eq_minSusceptibility q; exact hi ▸ hq i
private lemma maxSusceptibility_pos {q : n → ℝ} (hq : ∀ i, 0 < q i) : 0 < maxSusceptibility q :=
  (minSusceptibility_pos hq).trans_le (minSusceptibility_le_maxSusceptibility q)
/-- For `q > 0`, `1 ≤ susceptibilityContrast q`. -/
theorem one_le_susceptibilityContrast {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    1 ≤ susceptibilityContrast q :=
  (one_le_div (minSusceptibility_pos hq)).mpr (minSusceptibility_le_maxSusceptibility q)
private lemma susceptibilityContrast_pos {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    0 < susceptibilityContrast q := one_pos.trans_le (one_le_susceptibilityContrast hq)
private lemma kantorovich_deficit_identity {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {p : n → ℝ} (hp_sum : ∑ i : n, p i = 1) :
    let m := minSusceptibility q; let M := maxSusceptibility q
    let a := ∑ i : n, p i * q i; let b := m * M * ∑ i : n, p i * (q i)⁻¹
    let Δ := ∑ i : n, p i * ((M - q i) * (q i - m) / q i)
    a + b + Δ = m + M ∧ (m + M) ^ 2 - 4 * a * b = (m + M + a + b) * Δ + (a - b) ^ 2 := by
  intro m M a b Δ
  have hsum_eq : a + b + Δ = m + M := by
    dsimp only [a, b, Δ]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : n, (p i * q i + m * M * (p i * (q i)⁻¹) + p i * ((M - q i) * (q i - m) / q i))
        = ∑ i : n, p i * (m + M) := Finset.sum_congr rfl fun i _ ↦ by
            have hqi : q i ≠ 0 := (hq i).ne'; field_simp [hqi]; ring
      _ = (∑ i : n, p i) * (m + M) := (Finset.sum_mul _ _ _).symm
      _ = m + M := by rw [hp_sum, one_mul]
  exact ⟨hsum_eq, by calc (m + M) ^ 2 - 4 * a * b
      = (m + M + a + b) * (m + M - (a + b)) + (a - b) ^ 2 := by ring
    _ = (m + M + a + b) * Δ + (a - b) ^ 2 := by rw [show m + M - (a + b) = Δ by linarith]⟩
end SusceptibilityExtrema

section AngleEquivalence
variable {n : Type*} [Fintype n]
private lemma arccos_lt_arccos_iff_of_mem {x y : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1)
    (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1) : Real.arccos x < Real.arccos y ↔ y < x := by
  refine ⟨fun hlt ↦ lt_of_not_ge fun hxy ↦ ?_, fun hyx ↦ Real.arccos_lt_arccos hy_lo hyx hx_hi⟩
  rcases hxy.eq_or_lt with rfl | hlt'
  · exact hlt.false
  · exact (hlt.trans (Real.arccos_lt_arccos hx_lo hlt' hy_hi)).false
private lemma arccos_le_arccos_iff_of_mem {x y : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1)
    (hy_lo : -1 ≤ y) (hy_hi : y ≤ 1) : Real.arccos x ≤ Real.arccos y ↔ y ≤ x := by
  rw [← not_lt, arccos_lt_arccos_iff_of_mem hy_lo hy_hi hx_lo hx_hi, not_lt]
private lemma eigConditionNumber_lt_kantorovichCap_iff_sourceBurdenAngle_lt {v w : n → ℝ}
    (h : w ⬝ᵥ v ≠ 0) {r : ℝ} (hr : 0 < r) :
    eigConditionNumber v w < kantorovichCap r ↔ sourceBurdenAngle v w < kantorovichAngleCap r := by
  have hκ1 := one_le_eigConditionNumber h; have hκ_pos : 0 < eigConditionNumber v w := by linarith
  have hKr1 := one_le_kantorovichCap hr; have hKr_pos : 0 < kantorovichCap r := by linarith
  rw [sourceBurdenAngle_eq_arccos_inv h, kantorovichAngleCap_eq_arccos_inv hr,
    arccos_lt_arccos_iff_of_mem (by linarith [inv_nonneg.mpr hκ_pos.le])
      (inv_le_one_of_one_le₀ hκ1) (by linarith [inv_nonneg.mpr hKr_pos.le])
      (inv_le_one_of_one_le₀ hKr1), inv_lt_inv₀ hKr_pos hκ_pos]
/-- Equivalence between `eigConditionNumber v w ≤ kantorovichCap r` and
`sourceBurdenAngle v w ≤ kantorovichAngleCap r` for `0 < r` and `w ⬝ᵥ v ≠ 0`. -/
theorem eigConditionNumber_le_kantorovichCap_iff_sourceBurdenAngle_le {v w : n → ℝ}
    (h : w ⬝ᵥ v ≠ 0) {r : ℝ} (hr : 0 < r) :
    eigConditionNumber v w ≤ kantorovichCap r ↔ sourceBurdenAngle v w ≤ kantorovichAngleCap r := by
  have hκ1 := one_le_eigConditionNumber h; have hκ_pos : 0 < eigConditionNumber v w := by linarith
  have hKr1 := one_le_kantorovichCap hr; have hKr_pos : 0 < kantorovichCap r := by linarith
  rw [sourceBurdenAngle_eq_arccos_inv h, kantorovichAngleCap_eq_arccos_inv hr,
    arccos_le_arccos_iff_of_mem (by linarith [inv_nonneg.mpr hκ_pos.le])
      (inv_le_one_of_one_le₀ hκ1) (by linarith [inv_nonneg.mpr hKr_pos.le])
      (inv_le_one_of_one_le₀ hKr1), inv_le_inv₀ hKr_pos hκ_pos]
private lemma operatorConditionNumber_lt_kantorovichCap_iff_operatorAngle_lt [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {r : ℝ} (hr : 0 < r) :
    operatorConditionNumber K < kantorovichCap r ↔ operatorAngle K < kantorovichAngleCap r := by
  rw [operatorConditionNumber_def, operatorAngle_def]
  exact eigConditionNumber_lt_kantorovichCap_iff_sourceBurdenAngle_lt
    (sourceVec_dotProduct_burdenVec_pos hK).ne' hr
private lemma operatorConditionNumber_le_kantorovichCap_iff_operatorAngle_le [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible) {r : ℝ} (hr : 0 < r) :
    operatorConditionNumber K ≤ kantorovichCap r ↔ operatorAngle K ≤ kantorovichAngleCap r := by
  rw [operatorConditionNumber_def, operatorAngle_def]
  exact eigConditionNumber_le_kantorovichCap_iff_sourceBurdenAngle_le
    (sourceVec_dotProduct_burdenVec_pos hK).ne' hr
private lemma operatorAngle_eq_kantorovichAngleCap_of_eq [Nonempty n] {K : Matrix n n ℝ}
    (hK : K.IsIrreducible) {r : ℝ} (hr : 0 < r)
    (heq : operatorConditionNumber K = kantorovichCap r) :
    operatorAngle K = kantorovichAngleCap r :=
  le_antisymm ((operatorConditionNumber_le_kantorovichCap_iff_operatorAngle_le hK hr).mp heq.le)
    (le_of_not_gt fun hlt ↦
      ((operatorConditionNumber_lt_kantorovichCap_iff_operatorAngle_lt hK hr).mpr hlt).ne heq)
end AngleEquivalence

section KantorovichBoundsAndSharpness
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma operatorConditionNumber_susceptibilityNextGen_le_kantorovichCap [Nonempty n]
    {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm)
    (hCirred : C.IsIrreducible) : operatorConditionNumber (susceptibilityNextGen q C) ≤
      kantorovichCap (susceptibilityContrast q) := by
  set m := minSusceptibility q; set M := maxSusceptibility q; set p := perronMass q C
  set E₁ := ∑ i : n, p i * q i; set E₂ := ∑ i : n, p i * (q i)⁻¹
  have hm := minSusceptibility_pos hq; have hM := maxSusceptibility_pos hq
  have hE₁ : 0 ≤ E₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronMass_nonneg q C i) (hq i).le
  have hE₂ : 0 ≤ E₂ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronMass_nonneg q C i) (inv_nonneg.mpr (hq i).le)
  have hΔ : 0 ≤ ∑ i : n, p i * ((M - q i) * (q i - m) / q i) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (perronMass_nonneg q C i) (div_nonneg (mul_nonneg
      (sub_nonneg.mpr (le_maxSusceptibility q i)) (sub_nonneg.mpr (minSusceptibility_le q i)))
      (hq i).le)
  have hid := (kantorovich_deficit_identity hq (sum_perronMass_eq_one hq hCirred)).2
  have hsq_le : E₁ * E₂ ≤ kantorovichCap (susceptibilityContrast q) ^ 2 := by
    rw [susceptibilityContrast_def, kantorovichCap_div_sq hm hM, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (E₁ - m * M * E₂),
      mul_nonneg (by positivity : 0 ≤ m + M + E₁ + m * M * E₂) hΔ]
  rw [operatorConditionNumber_susceptibilityNextGen_eq hq hCsymm hCirred, ← Real.sqrt_mul hE₁,
    ← Real.sqrt_sq (kantorovichCap_pos (susceptibilityContrast_pos hq)).le]
  exact Real.sqrt_le_sqrt hsq_le
/-- Two-sided Kantorovich bounds `1 ≤ κ(Q C) ≤ kantorovichCap (susceptibilityContrast q)`. -/
theorem operatorConditionNumber_susceptibilityNextGen_bounds [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    1 ≤ operatorConditionNumber (susceptibilityNextGen q C) ∧
      operatorConditionNumber (susceptibilityNextGen q C) ≤
        kantorovichCap (susceptibilityContrast q) :=
  ⟨one_le_operatorConditionNumber (isIrreducible_susceptibilityNextGen hq hCirred),
    operatorConditionNumber_susceptibilityNextGen_le_kantorovichCap hq hCsymm hCirred⟩
/-- Kantorovich upper bound on `operatorAngle (susceptibilityNextGen q C)`. -/
theorem operatorAngle_susceptibilityNextGen_le_kantorovichAngleCap [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    operatorAngle (susceptibilityNextGen q C) ≤ kantorovichAngleCap (susceptibilityContrast q) :=
  (operatorConditionNumber_le_kantorovichCap_iff_operatorAngle_le
      (isIrreducible_susceptibilityNextGen hq hCirred) (susceptibilityContrast_pos hq)).mp
    (operatorConditionNumber_susceptibilityNextGen_le_kantorovichCap hq hCsymm hCirred)
/-- Two-sided Kantorovich bounds for nonzero right and left Perron eigenvectors `v, w` of
`susceptibilityNextGen q C`. -/
theorem eigConditionNumber_susceptibilityNextGen_bounds [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible)
    {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v)
    (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) : 1 ≤ eigConditionNumber v w ∧
      eigConditionNumber v w ≤ kantorovichCap (susceptibilityContrast q) := by
  rw [eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
    (isIrreducible_susceptibilityNextGen hq hCirred) hv0 hw0 hv hw]
  exact operatorConditionNumber_susceptibilityNextGen_bounds hq hCsymm hCirred
/-- Kantorovich angle bound for nonzero right and left Perron eigenvectors `v, w` of
`susceptibilityNextGen q C`. -/
theorem sourceBurdenAngle_susceptibilityNextGen_le_kantorovichAngleCap [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible)
    {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v)
    (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) :
    sourceBurdenAngle v w ≤ kantorovichAngleCap (susceptibilityContrast q) := by
  rw [sourceBurdenAngle_eq_operatorAngle_of_eigenvectors
    (isIrreducible_susceptibilityNextGen hq hCirred) hv0 hw0 hv hw]
  exact operatorAngle_susceptibilityNextGen_le_kantorovichAngleCap hq hCsymm hCirred
/-- Lower-bound equality characterization: `operatorConditionNumber (susceptibilityNextGen q C) = 1`
iff `Matrix.diagonal q` is a scalar multiple of `1`. -/
theorem operatorConditionNumber_susceptibilityNextGen_eq_one_iff_scalar [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    operatorConditionNumber (susceptibilityNextGen q C) = 1 ↔
      ∃ c : ℝ, Matrix.diagonal q = c • 1 := by
  constructor
  · intro h1; obtain ⟨i₀⟩ := ‹Nonempty n›
    have heq := eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
      (isIrreducible_susceptibilityNextGen hq hCirred)
      (fun h ↦ (diagonal_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
      (fun h ↦ (diagonal_inv_sqrt_mulVec_perronSymmVec_pos hq hCirred i₀).ne' (congrFun h i₀))
      (susceptibilityNextGen_mulVec_sqrt_perronSymmVec hq hCirred)
      (vecMul_susceptibilityNextGen_inv_sqrt_perronSymmVec hq hCsymm hCirred)
    obtain ⟨c, _, hcw⟩ := (eigConditionNumber_eq_one_iff
      ((inv_sqrt_perronSymmVec_dot_sqrt hq hCirred).trans_ne one_ne_zero)).mp (heq.trans h1)
    have hq_eq : ∀ i : n, q i = c⁻¹ := fun i ↦ by
      have hi := congrFun hcw i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      have h2 : (√(q i))⁻¹ = c * √(q i) :=
        mul_right_cancel₀ (perronSymmVec_pos hq hCirred i).ne' (by linear_combination hi)
      have h3 : 1 = c * q i := by
        rw [← inv_mul_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne', h2, mul_assoc,
          Real.mul_self_sqrt (hq i).le]
      exact eq_inv_of_mul_eq_one_right h3.symm
    exact ⟨c⁻¹, by ext i j; by_cases hij : i = j <;> simp [hij, hq_eq]⟩
  · intro hscalar
    have hnorm := (isStarNormal_susceptibilityNextGen_iff_scalar hCsymm hCirred hq).mpr hscalar
    rw [← nextGenMatrix_one_right] at hnorm ⊢
    exact operatorConditionNumber_eq_one_of_isSymm
      ((isStarNormal_nextGenMatrix_iff_isSymm hq hCsymm (fun _ ↦ one_pos)).mp hnorm)
      (isIrreducible_nextGenMatrix hq (fun _ ↦ one_pos) hCirred)
/-- Lower-bound equality characterization for arbitrary nonzero right and left Perron eigenvectors
`v, w` of `susceptibilityNextGen q C`. -/
theorem eigConditionNumber_susceptibilityNextGen_eq_one_iff_scalar {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible)
    {v w : n → ℝ} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : susceptibilityNextGen q C *ᵥ v =
      basicReproductionNumber (susceptibilityNextGen q C) • v)
    (hw : w ᵥ* susceptibilityNextGen q C =
      basicReproductionNumber (susceptibilityNextGen q C) • w) :
    eigConditionNumber v w = 1 ↔ ∃ c : ℝ, Matrix.diagonal q = c • 1 := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv0; have : Nonempty n := ⟨i₀⟩
  rw [eigConditionNumber_eq_operatorConditionNumber_of_eigenvectors
    (isIrreducible_susceptibilityNextGen hq hCirred) hv0 hw0 hv hw]
  exact operatorConditionNumber_susceptibilityNextGen_eq_one_iff_scalar hq hCsymm hCirred

private lemma exists_isSymm_isIrreducible_perronMass_eq {q : n → ℝ} (hq : ∀ i, 0 < q i)
    {p : n → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : n, p i = 1) :
    ∃ C : Matrix n n ℝ, C.IsSymm ∧ C.IsIrreducible ∧ perronMass q C = p := by
  let φ : n → ℝ := fun i ↦ √(p i)
  let C : Matrix n n ℝ := Matrix.of fun i j ↦ φ i * φ j / (√(q i) * √(q j))
  have hCsymm : C.IsSymm := by
    rw [Matrix.IsSymm.ext_iff]; intro i j; simp only [C, Matrix.of_apply]; ring
  have hCirred : C.IsIrreducible := isIrreducible_of_forall_pos fun i j ↦
    div_pos (mul_pos (Real.sqrt_pos.mpr (hp_pos i)) (Real.sqrt_pos.mpr (hp_pos j)))
      (mul_pos (Real.sqrt_pos.mpr (hq i)) (Real.sqrt_pos.mpr (hq j)))
  have hS : symmetrizedNextGen q C = Matrix.vecMulVec φ φ := by
    ext i j; simp only [symmetrizedNextGen_apply, C, Matrix.of_apply, Matrix.vecMulVec_apply]
    field_simp [(Real.sqrt_pos.mpr (hq i)).ne', (Real.sqrt_pos.mpr (hq j)).ne']
  have hφ_norm : φ ⬝ᵥ φ = 1 := by
    rw [← hp_sum]; exact Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (hp_pos i).le
  have heig : symmetrizedNextGen q C *ᵥ φ = (1 : ℝ) • φ := by
    ext i
    simp only [hS, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, one_smul]
    rw [show (∑ j : n, φ i * φ j * φ j) = φ i * (φ ⬝ᵥ φ) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _,
      hφ_norm, mul_one]
  have hperron : perronSymmVec q C = φ := by
    rw [perronSymmVec_def]
    exact (Matrix.eq_perronVec_of_mulVec_eq_of_nonneg_norm
      (isIrreducible_symmetrizedNextGen hq hCirred) (fun _ ↦ Real.sqrt_nonneg _) hφ_norm heig).symm
  exact ⟨C, hCsymm, hCirred, funext fun i ↦ by rw [perronMass_def, hperron,
    Real.sq_sqrt (hp_pos i).le]⟩

/-- Exact characterization of equality in the Kantorovich upper bound for a given `(q, C)`. -/
theorem operatorConditionNumber_susceptibilityNextGen_eq_kantorovichCap_iff [Nonempty n]
    {q : n → ℝ} (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCsymm : C.IsSymm)
    (hCirred : C.IsIrreducible) :
    operatorConditionNumber (susceptibilityNextGen q C) =
        kantorovichCap (susceptibilityContrast q) ↔
      (∀ i, q i = minSusceptibility q ∨ q i = maxSusceptibility q) ∧
        (minSusceptibility q = maxSusceptibility q ∨
          (∑ i ∈ Finset.univ.filter (fun i ↦ q i = minSusceptibility q),
            perronMass q C i) = 1 / 2) := by
  set m := minSusceptibility q; set M := maxSusceptibility q; set p := perronMass q C
  set a := ∑ i : n, p i * q i; set E₂ := ∑ i : n, p i * (q i)⁻¹; set b := m * M * E₂
  set Δ := ∑ i : n, p i * ((M - q i) * (q i - m) / q i)
  have hm : 0 < m := minSusceptibility_pos hq; have hM : 0 < M := maxSusceptibility_pos hq
  have hp_sum := sum_perronMass_eq_one hq hCirred
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronMass_nonneg q C i) (hq i).le
  have hE₂_nn : 0 ≤ E₂ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronMass_nonneg q C i) (inv_nonneg.mpr (hq i).le)
  have hb_nn : 0 ≤ b := mul_nonneg (mul_pos hm hM).le hE₂_nn
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset n),
      0 ≤ p i * ((M - q i) * (q i - m) / q i) := fun i _ ↦
    mul_nonneg (perronMass_nonneg q C i) <| div_nonneg
      (mul_nonneg (sub_nonneg.mpr (le_maxSusceptibility q i))
        (sub_nonneg.mpr (minSusceptibility_le q i))) (hq i).le
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg hterm_nn
  obtain ⟨hsum_abΔ, hid⟩ := kantorovich_deficit_identity hq hp_sum
  have hκ_pos : 0 < operatorConditionNumber (susceptibilityNextGen q C) := one_pos.trans_le
    (one_le_operatorConditionNumber (isIrreducible_susceptibilityNextGen hq hCirred))
  have hK_pos := kantorovichCap_pos (susceptibilityContrast_pos hq)
  have hsq_iff : operatorConditionNumber (susceptibilityNextGen q C) =
      kantorovichCap (susceptibilityContrast q) ↔ 4 * a * b = (m + M) ^ 2 := by
    rw [← sq_eq_sq₀ hκ_pos.le hK_pos.le,
      operatorConditionNumber_susceptibilityNextGen_eq hq hCsymm hCirred, mul_pow,
      Real.sq_sqrt ha_nn, Real.sq_sqrt hE₂_nn, susceptibilityContrast_def,
      kantorovichCap_div_sq hm hM, eq_div_iff (by positivity)]
    dsimp only [b]; constructor <;> intro h <;> linarith
  have hΔ_zero_iff : Δ = 0 ↔ ∀ i, q i = m ∨ q i = M := by
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
    refine ⟨fun hall i ↦ ?_, fun hall i _ ↦ by rcases hall i with h | h <;> simp [h]⟩
    have hdiv0 := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left
      (perronMass_pos hq hCirred i).ne'
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right (hq i).ne') with hM0 | hm0
    · exact Or.inr (sub_eq_zero.mp hM0).symm
    · exact Or.inl (sub_eq_zero.mp hm0)
  have hsplit_sum (htwo : ∀ i, q i = m ∨ q i = M) :
      a = M - (M - m) * ∑ i ∈ Finset.univ.filter (fun i ↦ q i = m), p i := by
    set S_m := Finset.univ.filter (fun i ↦ q i = m)
    set S_M := Finset.univ.filter (fun i ↦ ¬ q i = m)
    have hp_split : ∑ i ∈ S_M, p i = 1 - ∑ i ∈ S_m, p i := by
      linarith [Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i = m) p]
    have hSm : ∑ i ∈ S_m, p i * q i = (∑ i ∈ S_m, p i) * m := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have hSM : ∑ i ∈ S_M, p i * q i = (∑ i ∈ S_M, p i) * M := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(htwo i).resolve_left (Finset.mem_filter.mp hi).2]
    rw [show a = (∑ i ∈ S_m, p i * q i) + ∑ i ∈ S_M, p i * q i from
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i = m) _).symm,
      hSm, hSM, hp_split]; ring
  rw [hsq_iff]; refine ⟨fun heq ↦ ?_, fun ⟨htwo, hmass⟩ ↦ ?_⟩
  · have hfac : 0 < m + M + a + b := by positivity
    have hΔ0 : Δ = 0 := by nlinarith [sq_nonneg (a - b), mul_nonneg hfac.le hΔ_nn]
    have hab : a = b := by nlinarith [mul_nonneg hfac.le hΔ_nn]
    have htwo := hΔ_zero_iff.mp hΔ0; have ha_expr := hsplit_sum htwo
    refine ⟨htwo, (em (m = M)).imp id fun hmM_eq ↦ ?_⟩
    have hlin : (M - m) * ((∑ i ∈ Finset.univ.filter (fun i ↦ q i = m), p i) - 1 / 2) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hlin).resolve_left (sub_ne_zero.mpr (Ne.symm hmM_eq))]
  · have hΔ0 : Δ = 0 := hΔ_zero_iff.mpr htwo; have ha_expr := hsplit_sum htwo
    have ha_half : 2 * a = m + M := by
      rcases hmass with hmM_eq | hhalf <;> [rw [hmM_eq] at ha_expr ⊢; rw [hhalf] at ha_expr] <;>
        linarith
    nlinarith [show a = b by linarith]
/-- Attainment of the Kantorovich condition-number and angle caps when `q > 0` takes only its
extreme values `{minSusceptibility q, maxSusceptibility q}` on `[Nonempty n]`. -/
theorem exists_contact_operatorConditionNumber_eq_kantorovichCap [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) (htwo : ∀ i, q i = minSusceptibility q ∨ q i = maxSusceptibility q) :
    ∃ C : Matrix n n ℝ, C.IsSymm ∧ C.IsIrreducible ∧
      operatorConditionNumber (susceptibilityNextGen q C) =
        kantorovichCap (susceptibilityContrast q) ∧
      operatorAngle (susceptibilityNextGen q C) =
        kantorovichAngleCap (susceptibilityContrast q) := by
  set m := minSusceptibility q; set M := maxSusceptibility q
  by_cases hmM : m = M
  · let C : Matrix n n ℝ := Matrix.of fun _ _ ↦ 1
    have hCsymm : C.IsSymm := by rw [Matrix.IsSymm.ext_iff]; intro _ _; rfl
    have hCirred : C.IsIrreducible := isIrreducible_of_forall_pos fun _ _ ↦ one_pos
    have hκ := (operatorConditionNumber_susceptibilityNextGen_eq_kantorovichCap_iff
      hq hCsymm hCirred).mpr ⟨htwo, Or.inl hmM⟩
    exact ⟨C, hCsymm, hCirred, hκ, operatorAngle_eq_kantorovichAngleCap_of_eq
      (isIrreducible_susceptibilityNextGen hq hCirred) (susceptibilityContrast_pos hq) hκ⟩
  · set S_m := Finset.univ.filter (fun i ↦ q i = m)
    set S_M := Finset.univ.filter (fun i ↦ ¬ q i = m)
    obtain ⟨i_min, hi_min⟩ := exists_eq_minSusceptibility q
    obtain ⟨i_max, hi_max⟩ := exists_eq_maxSusceptibility q
    have hSm_pos : 0 < (S_m.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨i_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_min⟩⟩)
    have hSM_pos : 0 < (S_M.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hmM (h.symm.trans hi_max)⟩⟩)
    let p : n → ℝ := fun i ↦
      if q i = m then 1 / (2 * (S_m.card : ℝ)) else 1 / (2 * (S_M.card : ℝ))
    have hp_pos : ∀ i, 0 < p i := fun i ↦ by dsimp only [p]; split_ifs <;> positivity
    have hSm_sum : ∑ i ∈ S_m, p i = 1 / 2 := by
      have hc : ∑ i ∈ S_m, p i = ∑ _i ∈ S_m, (1 / (2 * (S_m.card : ℝ))) := Finset.sum_congr rfl
        fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h
      rw [hc, Finset.sum_const, nsmul_eq_mul]; field_simp [hSm_pos.ne']
    have hSM_sum : ∑ i ∈ S_M, p i = 1 / 2 := by
      have hc : ∑ i ∈ S_M, p i = ∑ _i ∈ S_M, (1 / (2 * (S_M.card : ℝ))) := Finset.sum_congr rfl
        fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2
      rw [hc, Finset.sum_const, nsmul_eq_mul]; field_simp [hSM_pos.ne']
    have hp_sum : ∑ i : n, p i = 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i ↦ q i = m), hSm_sum, hSM_sum]; norm_num
    obtain ⟨C, hCsymm, hCirred, hmass⟩ := exists_isSymm_isIrreducible_perronMass_eq hq hp_pos hp_sum
    have hκ := (operatorConditionNumber_susceptibilityNextGen_eq_kantorovichCap_iff
      hq hCsymm hCirred).mpr ⟨htwo, Or.inr (hmass ▸ hSm_sum)⟩
    exact ⟨C, hCsymm, hCirred, hκ, operatorAngle_eq_kantorovichAngleCap_of_eq
      (isIrreducible_susceptibilityNextGen hq hCirred) (susceptibilityContrast_pos hq) hκ⟩
/-- Strict Kantorovich condition-number inequality when `q > 0` has an intermediate value. -/
theorem operatorConditionNumber_susceptibilityNextGen_lt_of_exists_between [Nonempty n]
    {q : n → ℝ} (hq : ∀ i, 0 < q i)
    (hinter : ∃ k : n, minSusceptibility q < q k ∧ q k < maxSusceptibility q)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    operatorConditionNumber (susceptibilityNextGen q C) <
      kantorovichCap (susceptibilityContrast q) := by
  refine lt_of_le_of_ne
    (operatorConditionNumber_susceptibilityNextGen_le_kantorovichCap hq hCsymm hCirred) fun heq ↦ ?_
  obtain ⟨k, hkm, hkM⟩ := hinter
  rcases ((operatorConditionNumber_susceptibilityNextGen_eq_kantorovichCap_iff hq hCsymm hCirred).mp
    heq).1 k with h | h <;> linarith
/-- Strict Kantorovich angle inequality when `q > 0` has an intermediate value. -/
theorem operatorAngle_susceptibilityNextGen_lt_of_exists_between [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) (hinter : ∃ k : n, minSusceptibility q < q k ∧ q k < maxSusceptibility q)
    {C : Matrix n n ℝ} (hCsymm : C.IsSymm) (hCirred : C.IsIrreducible) :
    operatorAngle (susceptibilityNextGen q C) < kantorovichAngleCap (susceptibilityContrast q) :=
  (operatorConditionNumber_lt_kantorovichCap_iff_operatorAngle_lt
      (isIrreducible_susceptibilityNextGen hq hCirred) (susceptibilityContrast_pos hq)).mp
    (operatorConditionNumber_susceptibilityNextGen_lt_of_exists_between hq hinter hCsymm hCirred)
/-- `kantorovichCap (susceptibilityContrast q)` is the exact `IsLUB` of
`operatorConditionNumber (susceptibilityNextGen q C)` over symmetric irreducible `C`. -/
theorem isLUB_operatorConditionNumber_susceptibilityNextGen [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) : IsLUB {κ : ℝ | ∃ C : Matrix n n ℝ, C.IsSymm ∧ C.IsIrreducible ∧
      operatorConditionNumber (susceptibilityNextGen q C) = κ}
      (kantorovichCap (susceptibilityContrast q)) := by
  set K := kantorovichCap (susceptibilityContrast q)
  refine ⟨fun _ ⟨C, hCsymm, hCirred, hC⟩ ↦
    hC ▸ operatorConditionNumber_susceptibilityNextGen_le_kantorovichCap hq hCsymm hCirred,
    fun b hb ↦ ?_⟩
  set m := minSusceptibility q; set M := maxSusceptibility q
  obtain ⟨i_min, hi_min⟩ := exists_eq_minSusceptibility q
  obtain ⟨i_max, hi_max⟩ := exists_eq_maxSusceptibility q
  have hm : 0 < m := minSusceptibility_pos hq; have hM : 0 < M := maxSusceptibility_pos hq
  have hK_pos : 0 < K := kantorovichCap_pos (susceptibilityContrast_pos hq)
  set N : ℝ := (Fintype.card n : ℝ); have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let δ : n → ℝ := fun i ↦
    (if i = i_min then (1 / 2 : ℝ) else 0) + (if i = i_max then (1 / 2 : ℝ) else 0)
  have hδ_nn (i : n) : 0 ≤ δ i := add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hδ_sum (g : n → ℝ) : ∑ i : n, δ i * g i = (g i_min + g i_max) / 2 := by
    simp only [δ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * K ≤ b := fun ε hε0 hε1 ↦ by
    let p : n → ℝ := fun i ↦ (1 - ε) * δ i + ε / N
    have hp_pos (i : n) : 0 < p i :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hδ_nn i)) (div_pos hε0 hN)
    have hp_sum : ∑ i : n, p i = 1 := by
      have hδ1 : ∑ i : n, δ i = 1 := by simpa using hδ_sum (fun _ ↦ 1)
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hδ1]; field_simp [hN.ne']; ring
    obtain ⟨C, hCsymm, hCirred, hmass⟩ := exists_isSymm_isIrreducible_perronMass_eq hq hp_pos hp_sum
    have hlow (g : n → ℝ) (hg : ∀ i, 0 ≤ g i) :
        (1 - ε) * ((g i_min + g i_max) / 2) ≤ ∑ i : n, perronMass q C i * g i := by
      simp only [hmass, p, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hδ_sum]
      exact le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hε0.le hN.le) (Finset.sum_nonneg fun i _ ↦ hg i))
    have hE₁ : (1 - ε) * ((m + M) / 2) ≤ ∑ i : n, perronMass q C i * q i := by
      have h := hlow q (fun i ↦ (hq i).le); rwa [hi_min, hi_max] at h
    have hE₂ : (1 - ε) * ((m + M) / (2 * m * M)) ≤ ∑ i : n, perronMass q C i * (q i)⁻¹ := by
      have h := hlow (fun i ↦ (q i)⁻¹) (fun i ↦ inv_nonneg.mpr (hq i).le)
      have hinv : (m⁻¹ + M⁻¹) / 2 = (m + M) / (2 * m * M) := by field_simp [hm.ne', hM.ne']; ring
      rwa [hi_min, hi_max, hinv] at h
    have hprod_le : ((1 - ε) * K) ^ 2 ≤
        (∑ i : n, perronMass q C i * q i) * (∑ i : n, perronMass q C i * (q i)⁻¹) := by
      have hK_sq : ((1 - ε) * K) ^ 2 =
          ((1 - ε) * ((m + M) / 2)) * ((1 - ε) * ((m + M) / (2 * m * M))) := by
        rw [mul_pow, show K = kantorovichCap (M / m) from rfl, kantorovichCap_div_sq hm hM]; ring
      rw [hK_sq]; exact mul_le_mul hE₁ hE₂ (by positivity) (le_trans (by positivity) hE₁)
    refine le_trans ?_ (hb ⟨C, hCsymm, hCirred, rfl⟩)
    rw [operatorConditionNumber_susceptibilityNextGen_eq hq hCsymm hCirred,
      ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (perronMass_nonneg q C i) (hq i).le),
      ← Real.sqrt_sq (mul_nonneg (by linarith) hK_pos.le)]
    exact Real.sqrt_le_sqrt hprod_le
  by_contra hlt; push Not at hlt
  set ε := min (1 / 2 : ℝ) ((K - b) / (2 * K))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεK : ε * K ≤ (K - b) / 2 := le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    hK_pos.le) (by field_simp [hK_pos.ne']; rfl)
  linarith [h_eps ε hε0 hε1]
end KantorovichBoundsAndSharpness

/-! ### 4. Proportional profiles, reciprocity symmetrization, and 16-band Davies profile -/

section ProportionalProfileAlignment
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- When `d = c • q` and `C` is symmetric, `nextGenMatrix q C (c • q)` is symmetric. -/
theorem isSymm_nextGenMatrix_smul_right (q : n → ℝ) (c : ℝ) {C : Matrix n n ℝ}
    (hCsymm : C.IsSymm) : (nextGenMatrix q C (c • q)).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  simp only [nextGenMatrix_apply, Pi.smul_apply, smul_eq_mul, hCsymm.apply j i]; ring
/-- When `d = c • q` (`0 < c`), `q > 0`, and `C` is symmetric and irreducible on `[Nonempty n]`,
`operatorConditionNumber (nextGenMatrix q C (c • q)) = 1`. -/
theorem operatorConditionNumber_nextGenMatrix_smul_eq_one [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {c : ℝ} (hc : 0 < c) {C : Matrix n n ℝ} (hCsymm : C.IsSymm)
    (hCirred : C.IsIrreducible) : operatorConditionNumber (nextGenMatrix q C (c • q)) = 1 :=
  operatorConditionNumber_eq_one_of_isSymm (isSymm_nextGenMatrix_smul_right q c hCsymm)
    (isIrreducible_nextGenMatrix hq (fun i ↦ mul_pos hc (hq i)) hCirred)
/-- When `d = c • q` (`0 < c`), `q > 0`, and `C` is symmetric and irreducible on `[Nonempty n]`,
`operatorAngle (nextGenMatrix q C (c • q)) = 0`. -/
theorem operatorAngle_nextGenMatrix_smul_eq_zero [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {c : ℝ} (hc : 0 < c) {C : Matrix n n ℝ} (hCsymm : C.IsSymm)
    (hCirred : C.IsIrreducible) : operatorAngle (nextGenMatrix q C (c • q)) = 0 :=
  operatorAngle_eq_zero_of_isSymm (isSymm_nextGenMatrix_smul_right q c hCsymm)
    (isIrreducible_nextGenMatrix hq (fun i ↦ mul_pos hc (hq i)) hCirred)
end ProportionalProfileAlignment

section ReciprocitySymmetrization
/-- Reciprocity-symmetrized contact matrix $\frac{1}{2}(C + C^{\top})$. -/
noncomputable def symmetrizeContact {n : Type*} (C : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (C + Cᵀ)
/-- Definitional unfolding of `symmetrizeContact`. -/
theorem symmetrizeContact_def {n : Type*} (C : Matrix n n ℝ) :
    symmetrizeContact C = (1 / 2 : ℝ) • (C + Cᵀ) := by rfl
@[simp, grind =] theorem symmetrizeContact_apply {n : Type*} (C : Matrix n n ℝ) (i j : n) :
    symmetrizeContact C i j = (1 / 2 : ℝ) * (C i j + C j i) := by
  rw [symmetrizeContact_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
/-- `symmetrizeContact C` is symmetric for every contact matrix `C`. -/
theorem isSymm_symmetrizeContact {n : Type*} (C : Matrix n n ℝ) : (symmetrizeContact C).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; simp only [symmetrizeContact_apply]; ring
/-- Reciprocity symmetrization preserves irreducibility of any irreducible contact matrix `C`. -/
theorem isIrreducible_symmetrizeContact {n : Type*} {C : Matrix n n ℝ} (hC : C.IsIrreducible) :
    (symmetrizeContact C).IsIrreducible := by
  refine isIrreducible_of_pos_imp (fun i j ↦ ?_) (fun i j hij ↦ ?_) hC
  · rw [symmetrizeContact_apply]; linarith [hC.nonneg i j, hC.nonneg j i]
  · rw [symmetrizeContact_apply]; linarith [hC.nonneg j i]
section AngleDecomposition
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Susceptibility component of misalignment: operator angle of `susceptibilityNextGen q` at
`symmetrizeContact C`. -/
noncomputable def susceptibilityAngleComponent (q : n → ℝ) (C : Matrix n n ℝ) : ℝ :=
  operatorAngle (susceptibilityNextGen q (symmetrizeContact C))
/-- Definitional unfolding of `susceptibilityAngleComponent`. -/
theorem susceptibilityAngleComponent_def (q : n → ℝ) (C : Matrix n n ℝ) :
    susceptibilityAngleComponent q C =
      operatorAngle (susceptibilityNextGen q (symmetrizeContact C)) := by rfl
/-- Contact-asymmetry remainder of misalignment. -/
noncomputable def contactAsymmetryRemainder (q : n → ℝ) (C : Matrix n n ℝ) : ℝ :=
  operatorAngle (susceptibilityNextGen q C) - susceptibilityAngleComponent q C
/-- Definitional unfolding of `contactAsymmetryRemainder`. -/
theorem contactAsymmetryRemainder_def (q : n → ℝ) (C : Matrix n n ℝ) :
    contactAsymmetryRemainder q C =
      operatorAngle (susceptibilityNextGen q C) - susceptibilityAngleComponent q C := by rfl
/-- Additive decomposition of `operatorAngle (susceptibilityNextGen q C)` into its susceptibility
component and contact-asymmetry remainder. -/
theorem operatorAngle_eq_add_contactAsymmetryRemainder (q : n → ℝ) (C : Matrix n n ℝ) :
    operatorAngle (susceptibilityNextGen q C) =
      susceptibilityAngleComponent q C + contactAsymmetryRemainder q C := by
  rw [contactAsymmetryRemainder_def]; ring
/-- For every irreducible contact matrix `C` and `q > 0` on `[Nonempty n]`,
`susceptibilityAngleComponent q C` is at most `kantorovichAngleCap (susceptibilityContrast q)`. -/
theorem susceptibilityAngleComponent_le_kantorovichAngleCap [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    susceptibilityAngleComponent q C ≤ kantorovichAngleCap (susceptibilityContrast q) :=
  operatorAngle_susceptibilityNextGen_le_kantorovichAngleCap hq
    (isSymm_symmetrizeContact C) (isIrreducible_symmetrizeContact hCirred)
private lemma susceptibilityAngleComponent_lt_of_exists_between [Nonempty n] {q : n → ℝ}
    (hq : ∀ i, 0 < q i) (hinter : ∃ k : n, minSusceptibility q < q k ∧ q k < maxSusceptibility q)
    {C : Matrix n n ℝ} (hCirred : C.IsIrreducible) :
    susceptibilityAngleComponent q C < kantorovichAngleCap (susceptibilityContrast q) :=
  operatorAngle_susceptibilityNextGen_lt_of_exists_between hq hinter
    (isSymm_symmetrizeContact C) (isIrreducible_symmetrizeContact hCirred)
end AngleDecomposition
end ReciprocitySymmetrization

section DaviesProfile
/-- 16-band five-year age-specific COVID-19 relative susceptibility profile of Davies et al. -/
noncomputable def daviesSusceptibility : Fin 16 → ℝ :=
  ![0.40, 0.40, 0.38, 0.38, 0.79, 0.79, 0.86, 0.86, 0.80, 0.80, 0.82, 0.82, 0.88, 0.88, 0.74, 0.74]
/-- Definitional unfolding of `daviesSusceptibility`. -/
theorem daviesSusceptibility_def : daviesSusceptibility =
    ![0.40, 0.40, 0.38, 0.38, 0.79, 0.79, 0.86, 0.86,
      0.80, 0.80, 0.82, 0.82, 0.88, 0.88, 0.74, 0.74] := by rfl
/-- Every coordinate of `daviesSusceptibility` is strictly positive. -/
theorem daviesSusceptibility_pos (i : Fin 16) : 0 < daviesSusceptibility i := by
  fin_cases i <;> norm_num [daviesSusceptibility_def]
private lemma minSusceptibility_daviesSusceptibility :
    minSusceptibility daviesSusceptibility = 19 / 50 :=
  le_antisymm ((minSusceptibility_le daviesSusceptibility 2).trans
      (by norm_num [daviesSusceptibility_def]))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [daviesSusceptibility_def])
private lemma maxSusceptibility_daviesSusceptibility :
    maxSusceptibility daviesSusceptibility = 22 / 25 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [daviesSusceptibility_def])
    (le_trans (by norm_num [daviesSusceptibility_def])
      (le_maxSusceptibility daviesSusceptibility 12))
/-- Exact susceptibility contrast `susceptibilityContrast daviesSusceptibility = 44 / 19`. -/
theorem susceptibilityContrast_daviesSusceptibility :
    susceptibilityContrast daviesSusceptibility = 44 / 19 := by
  rw [susceptibilityContrast_def, maxSusceptibility_daviesSusceptibility,
    minSusceptibility_daviesSusceptibility]; norm_num
/-- For every 16-band irreducible contact matrix `C : Matrix (Fin 16) (Fin 16) ℝ`, the
reciprocity-symmetrized susceptibility angle component under `daviesSusceptibility` lies strictly
below `kantorovichAngleCap (44 / 19)`. -/
theorem susceptibilityAngleComponent_daviesSusceptibility_lt {C : Matrix (Fin 16) (Fin 16) ℝ}
    (hCirred : C.IsIrreducible) :
    susceptibilityAngleComponent daviesSusceptibility C < kantorovichAngleCap (44 / 19) :=
  susceptibilityContrast_daviesSusceptibility ▸
    susceptibilityAngleComponent_lt_of_exists_between daviesSusceptibility_pos
      ⟨0, by rw [minSusceptibility_daviesSusceptibility]; norm_num [daviesSusceptibility_def],
        by rw [maxSusceptibility_daviesSusceptibility]; norm_num [daviesSusceptibility_def]⟩
      hCirred
end DaviesProfile

end Papers.arxiv_2607_03979.EpidemicEigenstructure
