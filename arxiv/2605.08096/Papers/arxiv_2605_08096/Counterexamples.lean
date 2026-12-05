module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Srdjan Stefanović, "Additive
   preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
   $C^\ast$-algebras", arXiv:2605.08096, https://arxiv.org/abs/2605.08096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma and Srdjan Stefanović,
"Additive preservers of mutual strong Birkhoff-James orthogonality on finite-dimensional
C*-algebras", arXiv:2605.08096 (v1), https://arxiv.org/abs/2605.08096.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_08096/README.md.
-/

public import Papers.arxiv_2605_08096.Defs

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2605_08096.SingularityPreservers
import Papers.arxiv_2605_08096.SingularityReduction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Low-Dimensional Exceptional Cases and Concluding Examples

This module formalizes the concluding low-dimensional exceptional classifications, counterexamples,
and hypothesis-sharpness witnesses for additive preservers of strong and mutual strong
Birkhoff--James orthogonality on finite-dimensional complex $C^*$-algebras (`arXiv:2605.08096v1`,
Section 4):

* **Scalar case $\mathfrak{A} = \mathbb{C}$**: strong Birkhoff--James orthogonality on $\mathbb{C}$
  holds if and only if at least one argument vanishes, coinciding with mutual strong
  Birkhoff--James orthogonality; consequently, every additive homomorphism $\Phi \colon \mathbb{C}
  \to \mathbb{C}$ preserves both strong and mutual strong Birkhoff--James orthogonality. The
  additive bijection $z \mapsto 2 z + \overline{z}$ demonstrates that surjective additive
  preservers on $\mathbb{C}$ need not be positive scalar multiples of unitary-multiplied linear or
  conjugate-linear maps.
* **Two-point abelian case $\mathfrak{A} = \mathbb{C} \times \mathbb{C}$**: the surjective
  $\mathbb{C}$-linear map $(\lambda, \mu) \mapsto (\lambda, 2 \mu)$ preserves mutual strong
  Birkhoff--James orthogonality while failing to preserve one-sided strong Birkhoff--James
  orthogonality and failing to have the uniform-norm standard block form on
  $\prod_{i : \mathrm{Fin}\,2} M_1(\mathbb{C})$.
* **Two-by-two matrix case $\mathfrak{A} = M_2(\mathbb{C})$**: complete bidirectional
  classification showing that a surjective additive homomorphism $\Phi \colon M_2(\mathbb{C}) \to
  M_2(\mathbb{C})$ preserves mutual strong Birkhoff--James orthogonality if and only if
  $\Phi(A) = \gamma U A Q$ or $\Phi(A) = \gamma U \overline{A} Q$ for some $\gamma > 0$, unitary
  $U \in M_2(\mathbb{C})$, and arbitrary invertible $Q \in M_2(\mathbb{C})$, together with the
  right-multiplier witness $A \mapsto A \mathrm{diag}(1, 2)$ showing failure of one-sided strong
  Birkhoff--James preservation and failure of right-unitary / standard block form.
* **Non-additive preservers**: on every nontrivial complex $C^*$-algebra, the radial bijection
  $a \mapsto \|a\| a$ preserves both strong and mutual strong Birkhoff--James orthogonality while
  failing to be additive.

## Main declarations

* `isStrongBirkhoffOrthogonal_complex_iff_isMutualStrongBirkhoffOrthogonal`,
  `preservesStrongBJ_addMonoidHom_complex`,
  `preservesMutualStrongBJ_addMonoidHom_complex`,
  `exists_addEquiv_complex_preservesStrongBJ_not_smul_unitary`: characterization and
  universal additive preservation on $\mathbb{C}$, plus an explicit non-isometric additive
  bijection witness.
* `surjective_prod_complex_scale_snd`,
  `preservesMutualStrongBJ_prod_complex_scale_snd`,
  `not_preservesStrongBJ_prod_complex_scale_snd`,
  `exists_addEquiv_prod_complex_preservesMutualStrongBJ_not_standard`,
  `exists_addEquiv_pi_fin_two_matrix_one_preservesMutualStrongBJ_not_standard`: the
  $(\lambda, \mu) \mapsto (\lambda, 2 \mu)$ counterexample on $\mathbb{C} \times \mathbb{C}$ and
  on $\prod_{i : \mathrm{Fin}\,2} M_1(\mathbb{C})$.
* `preservesMutualStrongBJ_iff_exists_smul_unitary_mul_map_mul_fin_two`,
  `exists_addEquiv_fin_two_preservesMutualStrongBJ_not_unitary_right`: complete
  classification of surjective additive mutual strong Birkhoff--James preservers on
  $M_2(\mathbb{C})$ and the $Q = \mathrm{diag}(1, 2)$ sharpness witness.
* `exists_bijective_preservesStrongBJ_not_add`: non-additive bijective strong
  Birkhoff--James preserver on any nontrivial complex $C^*$-algebra.

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^*$-algebras*, `arXiv:2605.08096v1`.
* Section 4, Example 4.1 (lines 497--499):
  `isStrongBirkhoffOrthogonal_complex_iff_isMutualStrongBirkhoffOrthogonal`,
  `preservesStrongBJ_addMonoidHom_complex`,
  `preservesMutualStrongBJ_addMonoidHom_complex`,
  `exists_addEquiv_complex_preservesStrongBJ_not_smul_unitary`.
* Section 4, Example 4.2 (lines 501--503):
  `surjective_prod_complex_scale_snd`,
  `preservesMutualStrongBJ_prod_complex_scale_snd`,
  `not_preservesStrongBJ_prod_complex_scale_snd`,
  `exists_addEquiv_prod_complex_preservesMutualStrongBJ_not_standard`,
  `exists_addEquiv_pi_fin_two_matrix_one_preservesMutualStrongBJ_not_standard`.
* Section 4, Example 4.3 (lines 506--508):
  `preservesMutualStrongBJ_iff_exists_smul_unitary_mul_map_mul_fin_two`,
  `exists_addEquiv_fin_two_preservesMutualStrongBJ_not_unitary_right`.
* Section 4, Remark 4.4 (lines 514--516):
  `exists_bijective_preservesStrongBJ_not_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

open scoped Matrix.Norms.L2Operator

private lemma norm_smul_unitary_blockDagger_blockPerm_mul {k : ℕ} {n : Fin k → ℕ}
    {γ : ℝ} (hγ : 0 < γ)
    (u v : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ))
    (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (J : Set (Fin k))
    (a : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    ‖γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ a) * (v : _))‖ = γ * ‖a‖ := by
  have hagger : ∀ x : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ,
      ‖blockDagger J x‖ = ‖x‖ := fun x ↦ by
    simpa only [dist_zero_right, map_zero] using (isometry_blockDagger (n := n) J).dist_eq x 0
  have hperm : ‖blockPermStarAlgEquiv π hπ a‖ = ‖a‖ := by
    have hiso := NonUnitalStarAlgHom.isometry
      (blockPermStarAlgEquiv π hπ) (blockPermStarAlgEquiv π hπ).injective
    simpa only [dist_zero_right, map_zero] using hiso.dist_eq a 0
  rw [norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, hagger, hperm]

private lemma not_exists_standardForm_of_norm_eq_and_norm_map_ne {k : ℕ} {n : Fin k → ℕ}
    {Ψ : (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) →
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    {a b : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ}
    (hab : ‖a‖ = ‖b‖) (hΨab : ‖Ψ a‖ ≠ ‖Ψ b‖) :
    ¬ ∃ (γ : ℝ) (u v : unitary (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ))
        (π : Equiv.Perm (Fin k)) (hπ : ∀ i : Fin k, n (π i) = n i) (J : Set (Fin k)),
      0 < γ ∧
        ∀ x, Ψ x = γ • ((u : _) * blockDagger J (blockPermStarAlgEquiv π hπ x) * (v : _)) := by
  rintro ⟨γ, u, v, π, hπ, J, hγ, hΨ⟩
  apply hΨab
  rw [hΨ a, hΨ b, norm_smul_unitary_blockDagger_blockPerm_mul hγ u v π hπ J a,
    norm_smul_unitary_blockDagger_blockPerm_mul hγ u v π hπ J b, hab]

open scoped Matrix.Norms.L2Operator

private lemma norm_starAlgEquiv_apply {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (x : A) :
    ‖e x‖ = ‖x‖ := by
  simpa only [dist_zero_right, map_zero] using
    (NonUnitalStarAlgHom.isometry e e.injective).dist_eq x 0

/-! ### Scalar Algebra $\mathbb{C}$ -/

section ComplexScalar

/-- On `ℂ`, strong Birkhoff--James orthogonality holds if and only if one of the elements is zero,
and is therefore equivalent to mutual strong Birkhoff--James orthogonality. -/
theorem isStrongBirkhoffOrthogonal_complex_iff_isMutualStrongBirkhoffOrthogonal (a b : ℂ) :
    (IsStrongBirkhoffOrthogonal a b ↔ a = 0 ∨ b = 0) ∧
      (IsStrongBirkhoffOrthogonal a b ↔ IsMutualStrongBirkhoffOrthogonal a b) :=
  ⟨isStrongBirkhoffOrthogonal_complex_iff,
    isStrongBirkhoffOrthogonal_complex_iff.trans isMutualStrongBirkhoffOrthogonal_complex_iff.symm⟩

/-- Every additive homomorphism `Φ : ℂ →+ ℂ` preserves strong Birkhoff--James orthogonality. -/
theorem preservesStrongBJ_addMonoidHom_complex (Φ : ℂ →+ ℂ) : PreservesStrongBJ Φ := by
  rw [preservesStrongBJ_iff]
  intro a b hab
  rw [isStrongBirkhoffOrthogonal_complex_iff] at hab ⊢
  rcases hab with rfl | rfl
  · exact Or.inl (map_zero Φ)
  · exact Or.inr (map_zero Φ)

/-- Every additive homomorphism `Φ : ℂ →+ ℂ` preserves mutual strong Birkhoff--James
orthogonality. -/
theorem preservesMutualStrongBJ_addMonoidHom_complex (Φ : ℂ →+ ℂ) :
    PreservesMutualStrongBJ Φ :=
  (preservesStrongBJ_addMonoidHom_complex Φ).preservesMutualStrongBJ

/-- There exists an additive equivalence `Φ : ℂ ≃+ ℂ` (specifically `z ↦ 2 * z + star z`) that
preserves both strong and mutual strong Birkhoff--James orthogonality, yet is neither of the form
`z ↦ γ • (u * z * v)` or `z ↦ γ • (u * star z * v)` for `γ > 0` and `u, v : unitary ℂ` nor induced
by a standard block preserver on `∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ`. -/
theorem exists_addEquiv_complex_preservesStrongBJ_not_smul_unitary :
    ∃ Φ : ℂ ≃+ ℂ,
      (∀ z : ℂ, Φ z = 2 * z + star z) ∧
        PreservesStrongBJ Φ ∧
        PreservesMutualStrongBJ Φ ∧
        (¬ ∃ (γ : ℝ) (u v : unitary ℂ),
            0 < γ ∧
              ((∀ z : ℂ, Φ z = γ • ((u : ℂ) * z * (v : ℂ))) ∨
               (∀ z : ℂ, Φ z = γ • ((u : ℂ) * star z * (v : ℂ))))) ∧
        ¬ ∃ (γ : ℝ) (u v : unitary (∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ))
            (π : Equiv.Perm (Fin 1))
            (hπ : ∀ i : Fin 1, (fun _ : Fin 1 ↦ 1) (π i) = (fun _ : Fin 1 ↦ 1) i)
            (J : Set (Fin 1)),
          0 < γ ∧
            ∀ a : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ,
              (piFinOneMatrixOneStarAlgEquiv.symm ∘ Φ ∘ piFinOneMatrixOneStarAlgEquiv) a =
                γ • ((u : _) *
                  blockDagger J (blockPermStarAlgEquiv (n := fun _ ↦ 1) π hπ a) *
                  (v : _)) := by
  let Φ : ℂ ≃+ ℂ :=
    { toFun := fun z ↦ 2 * z + star z
      invFun := fun w ↦ (2 / 3 : ℂ) * w - (1 / 3 : ℂ) * star w
      left_inv := fun z ↦ by
        dsimp only
        have hst : star (2 * z + star z) = 2 * star z + z := by
          rw [star_add, star_mul, star_star, star_ofNat, mul_comm]
        rw [hst]
        ring
      right_inv := fun w ↦ by
        dsimp only
        have hst : star ((2 / 3 : ℂ) * w - (1 / 3 : ℂ) * star w) =
            (2 / 3 : ℂ) * star w - (1 / 3 : ℂ) * w := by
          have h23 : star (2 / 3 : ℂ) = (2 / 3 : ℂ) := by norm_num
          have h13 : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num
          rw [star_sub, star_mul, star_mul, star_star, h23, h13]
          ring
        rw [hst]
        ring
      map_add' := fun x y ↦ by
        rw [star_add]
        ring }
  have hΦ1 : ‖Φ 1‖ = 3 := by
    change ‖(2 : ℂ) * 1 + star (1 : ℂ)‖ = 3
    norm_num
  have hΦI : ‖Φ Complex.I‖ = 1 := by
    have hval : Φ Complex.I = Complex.I := by
      change 2 * Complex.I + star Complex.I = Complex.I
      rw [Complex.star_def, Complex.conj_I]
      ring
    rw [hval, Complex.norm_I]
  have hstrong : PreservesStrongBJ Φ := preservesStrongBJ_addMonoidHom_complex Φ.toAddMonoidHom
  refine ⟨Φ, fun _ ↦ rfl, hstrong, hstrong.preservesMutualStrongBJ, ?_, ?_⟩
  · rintro ⟨γ, u, v, hγ, hlin | hconj⟩
    · have hn1 : ‖Φ 1‖ = γ := by
        rw [hlin 1, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, norm_one, mul_one]
      have hnI : ‖Φ Complex.I‖ = γ := by
        rw [hlin Complex.I, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, Complex.norm_I, mul_one]
      linarith [hΦ1, hΦI, hn1, hnI]
    · have hn1 : ‖Φ 1‖ = γ := by
        rw [hconj 1, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, norm_star, norm_one, mul_one]
      have hnI : ‖Φ Complex.I‖ = γ := by
        rw [hconj Complex.I, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, norm_star, Complex.norm_I, mul_one]
      linarith [hΦ1, hΦI, hn1, hnI]
  · refine not_exists_standardForm_of_norm_eq_and_norm_map_ne
      (a := piFinOneMatrixOneStarAlgEquiv.symm 1)
      (b := piFinOneMatrixOneStarAlgEquiv.symm Complex.I) ?_ ?_
    · rw [norm_starAlgEquiv_apply piFinOneMatrixOneStarAlgEquiv.symm 1,
        norm_starAlgEquiv_apply piFinOneMatrixOneStarAlgEquiv.symm Complex.I,
        norm_one, Complex.norm_I]
    · simp only [Function.comp_apply, piFinOneMatrixOneStarAlgEquiv.apply_symm_apply,
        norm_starAlgEquiv_apply piFinOneMatrixOneStarAlgEquiv.symm, hΦ1, hΦI]
      norm_num

end ComplexScalar

/-! ### Two-Point Abelian Algebra $\mathbb{C} \times \mathbb{C}$ -/

section ProdComplex

private lemma isMutualStrongBirkhoffOrthogonal_prod_complex_iff {x y : ℂ × ℂ} :
    IsMutualStrongBirkhoffOrthogonal x y ↔
      (x.1 = 0 ∧ x.2 = 0) ∨ (y.1 = 0 ∧ y.2 = 0) ∨
        (x.1 = 0 ∧ y.2 = 0) ∨ (x.2 = 0 ∧ y.1 = 0) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  constructor
  · intro hxy
    by_cases hx₁ : x₁ = 0
    · by_cases hx₂ : x₂ = 0
      · exact Or.inl ⟨hx₁, hx₂⟩
      · have h1 := hxy.1
        rw [isStrongBirkhoffOrthogonal_prod_mk_iff, isStrongBirkhoffOrthogonal_complex_iff,
          isStrongBirkhoffOrthogonal_complex_iff] at h1
        rcases h1 with ⟨hle, _⟩ | ⟨_, h2⟩
        · exfalso
          exact hx₂ (norm_le_zero_iff.mp (by simpa only [hx₁, norm_zero] using hle))
        · exact Or.inr (Or.inr (Or.inl ⟨hx₁, h2.resolve_left hx₂⟩))
    · by_cases hx₂ : x₂ = 0
      · have h1 := hxy.1
        rw [isStrongBirkhoffOrthogonal_prod_mk_iff, isStrongBirkhoffOrthogonal_complex_iff,
          isStrongBirkhoffOrthogonal_complex_iff] at h1
        rcases h1 with ⟨_, h2⟩ | ⟨hle, _⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hx₂, h2.resolve_left hx₁⟩))
        · exfalso
          exact hx₁ (norm_le_zero_iff.mp (by simpa only [hx₂, norm_zero] using hle))
      · have hunit : IsUnit (x₁, x₂) :=
          Prod.isUnit_iff.mpr ⟨IsUnit.mk0 x₁ hx₁, IsUnit.mk0 x₂ hx₂⟩
        have hy0 : (y₁, y₂) = 0 := hxy.eq_zero_of_isUnit_left hunit
        exact Or.inr (Or.inl ⟨congrArg Prod.fst hy0, congrArg Prod.snd hy0⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isMutualStrongBirkhoffOrthogonal_zero_left (y₁, y₂)
    · exact isMutualStrongBirkhoffOrthogonal_zero_right (x₁, x₂)
    · rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_prod_mk_iff,
        isStrongBirkhoffOrthogonal_prod_mk_iff]
      exact ⟨Or.inr ⟨by simp, isStrongBirkhoffOrthogonal_zero_right x₂⟩,
        Or.inl ⟨by simp, isStrongBirkhoffOrthogonal_zero_right y₁⟩⟩
    · rw [isMutualStrongBirkhoffOrthogonal_def, isStrongBirkhoffOrthogonal_prod_mk_iff,
        isStrongBirkhoffOrthogonal_prod_mk_iff]
      exact ⟨Or.inl ⟨by simp, isStrongBirkhoffOrthogonal_zero_right x₁⟩,
        Or.inr ⟨by simp, isStrongBirkhoffOrthogonal_zero_right y₂⟩⟩

/-- The coordinatewise scaling map `p ↦ (p.1, 2 * p.2)` on `ℂ × ℂ` is surjective. -/
theorem surjective_prod_complex_scale_snd :
    Function.Surjective (fun p : ℂ × ℂ ↦ (p.1, 2 * p.2)) := fun q ↦
  ⟨(q.1, q.2 / 2), Prod.ext rfl (mul_div_cancel₀ q.2 two_ne_zero)⟩

/-- The coordinatewise scaling map `p ↦ (p.1, 2 * p.2)` on `ℂ × ℂ` preserves mutual strong
Birkhoff--James orthogonality. -/
theorem preservesMutualStrongBJ_prod_complex_scale_snd :
    PreservesMutualStrongBJ (fun p : ℂ × ℂ ↦ (p.1, 2 * p.2)) := by
  rw [preservesMutualStrongBJ_iff]
  intro x y hxy
  rw [isMutualStrongBirkhoffOrthogonal_prod_complex_iff] at hxy ⊢
  rcases hxy with ⟨hx₁, hx₂⟩ | ⟨hy₁, hy₂⟩ | ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
  · exact Or.inl ⟨hx₁, by simp [hx₂]⟩
  · exact Or.inr (Or.inl ⟨hy₁, by simp [hy₂]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx₁, by simp [hy₂]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [hx₂], hy₁⟩))

/-- The coordinatewise scaling map `p ↦ (p.1, 2 * p.2)` on `ℂ × ℂ` does not preserve one-sided
strong Birkhoff--James orthogonality. -/
theorem not_preservesStrongBJ_prod_complex_scale_snd :
    ¬ PreservesStrongBJ (fun p : ℂ × ℂ ↦ (p.1, 2 * p.2)) := by
  intro hΦ
  have horth : IsStrongBirkhoffOrthogonal ((1 : ℂ), (2 / 3 : ℂ)) ((0 : ℂ), (1 : ℂ)) := by
    rw [isStrongBirkhoffOrthogonal_prod_mk_iff]
    exact Or.inl ⟨by norm_num, isStrongBirkhoffOrthogonal_zero_right 1⟩
  have himg := preservesStrongBJ_iff.mp hΦ horth
  rw [isStrongBirkhoffOrthogonal_prod_mk_iff, isStrongBirkhoffOrthogonal_complex_iff,
    isStrongBirkhoffOrthogonal_complex_iff] at himg
  rcases himg with ⟨hle, _⟩ | ⟨_, hzero⟩
  · norm_num at hle
  · norm_num at hzero

private noncomputable def prodComplexScaleSndAddEquiv : (ℂ × ℂ) ≃+ (ℂ × ℂ) where
  toFun p := (p.1, 2 * p.2)
  invFun q := (q.1, q.2 / 2)
  left_inv p := Prod.ext rfl (mul_div_cancel_left₀ p.2 two_ne_zero)
  right_inv q := Prod.ext rfl (mul_div_cancel₀ q.2 two_ne_zero)
  map_add' p q := Prod.ext rfl (mul_add 2 p.2 q.2)

/-- There exists an additive equivalence `Φ : (ℂ × ℂ) ≃+ (ℂ × ℂ)` (namely `p ↦ (p.1, 2 * p.2)`)
that preserves mutual strong Birkhoff--James orthogonality while failing to preserve one-sided
strong Birkhoff--James orthogonality and failing to transfer via `piFinTwoMatrixOneStarAlgEquiv`
to a standard block preserver on `∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ`. -/
theorem exists_addEquiv_prod_complex_preservesMutualStrongBJ_not_standard :
    ∃ Φ : (ℂ × ℂ) ≃+ (ℂ × ℂ),
      (∀ p : ℂ × ℂ, Φ p = (p.1, 2 * p.2)) ∧
        PreservesMutualStrongBJ Φ ∧
        ¬ PreservesStrongBJ Φ ∧
        ¬ ∃ (γ : ℝ) (u v : unitary (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ))
            (π : Equiv.Perm (Fin 2))
            (hπ : ∀ i : Fin 2, (fun _ : Fin 2 ↦ 1) (π i) = (fun _ : Fin 2 ↦ 1) i)
            (J : Set (Fin 2)),
          0 < γ ∧
            ∀ a : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ,
              (piFinTwoMatrixOneStarAlgEquiv.symm ∘ Φ ∘ piFinTwoMatrixOneStarAlgEquiv) a =
                γ • ((u : _) *
                  blockDagger J (blockPermStarAlgEquiv (n := fun _ ↦ 1) π hπ a) *
                  (v : _)) := by
  refine ⟨prodComplexScaleSndAddEquiv, fun _ ↦ rfl, preservesMutualStrongBJ_prod_complex_scale_snd,
    not_preservesStrongBJ_prod_complex_scale_snd, ?_⟩
  refine not_exists_standardForm_of_norm_eq_and_norm_map_ne
    (a := piFinTwoMatrixOneStarAlgEquiv.symm (1, 0))
    (b := piFinTwoMatrixOneStarAlgEquiv.symm (0, 1)) ?_ ?_
  · rw [norm_starAlgEquiv_apply piFinTwoMatrixOneStarAlgEquiv.symm (1, 0),
      norm_starAlgEquiv_apply piFinTwoMatrixOneStarAlgEquiv.symm (0, 1),
      Prod.norm_def, Prod.norm_def]
    norm_num
  · simp only [Function.comp_apply, piFinTwoMatrixOneStarAlgEquiv.apply_symm_apply,
      norm_starAlgEquiv_apply piFinTwoMatrixOneStarAlgEquiv.symm]
    have h1 : prodComplexScaleSndAddEquiv (1, 0) = (1, 0) := by
      ext <;> simp [prodComplexScaleSndAddEquiv]
    have h2 : prodComplexScaleSndAddEquiv (0, 1) = (0, 2) := by
      ext <;> simp [prodComplexScaleSndAddEquiv]
    rw [h1, h2, Prod.norm_def, Prod.norm_def]
    norm_num

end ProdComplex

/-! ### Non-Additive Bijective Strong Birkhoff--James Preservers -/

section NonAdditivePreserver

/-- On every nontrivial complex $C^*$-algebra `A`, the radial map `a ↦ ‖a‖ • a` is a bijection that
preserves both strong and mutual strong Birkhoff--James orthogonality, yet is not additive. -/
theorem exists_bijective_preservesStrongBJ_not_add (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    ∃ Φ : A → A,
      (∀ a : A, Φ a = ‖a‖ • a) ∧
        Function.Bijective Φ ∧
        PreservesStrongBJ Φ ∧
        PreservesMutualStrongBJ Φ ∧
        ∃ a b : A, Φ (a + b) ≠ Φ a + Φ b := by
  let Φ : A → A := fun a ↦ ‖a‖ • a
  let Ψ : A → A := fun y ↦ (Real.sqrt ‖y‖)⁻¹ • y
  have hbij : Function.Bijective Φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨Ψ, fun a ↦ ?_, fun y ↦ ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha
      · simp [Φ, Ψ]
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hnorm : ‖Φ a‖ = ‖a‖ * ‖a‖ := by
          dsimp [Φ]
          rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
        dsimp [Ψ]
        rw [hnorm, Real.sqrt_mul_self ha_pos.le]
        dsimp [Φ]
        rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [Φ, Ψ]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hsq_pos : 0 < Real.sqrt ‖y‖ := Real.sqrt_pos.mpr hy_pos
        have hnorm : ‖Ψ y‖ = Real.sqrt ‖y‖ := by
          dsimp [Ψ]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
          nth_rw 2 [← Real.mul_self_sqrt hy_pos.le]
          exact inv_mul_cancel_left₀ hsq_pos.ne' (Real.sqrt ‖y‖)
        dsimp [Φ]
        rw [hnorm]
        dsimp [Ψ]
        rw [smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
  have hstrong : PreservesStrongBJ Φ := by
    rw [preservesStrongBJ_iff]
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Φ]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp [Φ]
      · exact (isStrongBirkhoffOrthogonal_smul_pos_iff
          (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)).mpr hab
  refine ⟨Φ, fun _ ↦ rfl, hbij, hstrong, hstrong.preservesMutualStrongBJ, 1, 1, ?_⟩
  intro heq
  have h11 : (1 : A) + 1 = (2 : ℝ) • (1 : A) := by
    calc
      (1 : A) + 1 = (1 : ℝ) • (1 : A) + (1 : ℝ) • (1 : A) := by simp
      _ = (2 : ℝ) • (1 : A) := by rw [← add_smul]; norm_num
  have hΦ2 : Φ ((1 : A) + 1) = (4 : ℝ) • (1 : A) := by
    dsimp [Φ]
    rw [h11, norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two, smul_smul]
    norm_num
  have hΦ1 : Φ (1 : A) + Φ 1 = (2 : ℝ) • (1 : A) := by
    dsimp [Φ]
    rw [norm_one, one_smul, h11]
  rw [hΦ2, hΦ1] at heq
  have hsub : ((4 : ℝ) - 2) • (1 : A) = 0 := by
    rw [sub_smul, heq, sub_self]
  norm_num at hsub

end NonAdditivePreserver

open scoped ComplexConjugate Matrix.Norms.L2Operator

/-! ### Block Form of the $\mathbb{C} \times \mathbb{C}$ Counterexample -/

section PiFinTwoMatrixOne

/-- On `∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ`, there exists an additive equivalence preserving
mutual strong Birkhoff--James orthogonality while failing to preserve one-sided strong
Birkhoff--James orthogonality and failing to have the standard block preserver form. -/
theorem exists_addEquiv_pi_fin_two_matrix_one_preservesMutualStrongBJ_not_standard :
    ∃ Ψ : (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) ≃+
        (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ),
      PreservesMutualStrongBJ Ψ ∧
        ¬ PreservesStrongBJ Ψ ∧
        ¬ ∃ (γ : ℝ) (u v : unitary (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ))
            (π : Equiv.Perm (Fin 2))
            (hπ : ∀ i : Fin 2, (fun _ : Fin 2 ↦ 1) (π i) = (fun _ : Fin 2 ↦ 1) i)
            (J : Set (Fin 2)),
          0 < γ ∧
            ∀ a : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ,
              Ψ a = γ • ((u : _) *
                blockDagger J (blockPermStarAlgEquiv (n := fun _ ↦ 1) π hπ a) * (v : _)) := by
  obtain ⟨Φ, -, hmut, hnstrong, hnstd⟩ :=
    exists_addEquiv_prod_complex_preservesMutualStrongBJ_not_standard
  let e := CStarAlgebra.piFinTwoMatrixOneStarAlgEquiv
  let Ψ : (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) ≃+
      (∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ) :=
    e.toAddEquiv.trans (Φ.trans e.symm.toAddEquiv)
  have hΨ_fn : (Ψ : _ → _) = e.symm ∘ Φ ∘ e := rfl
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rw [hΨ_fn]
    exact (preservesMutualStrongBJ_starAlgEquiv_conj_iff e).mpr hmut
  · rw [hΨ_fn]
    exact mt (preservesStrongBJ_starAlgEquiv_conj_iff e).mp hnstrong
  · simpa only [hΨ_fn] using hnstd

end PiFinTwoMatrixOne

/-! ### Complete Classification and Sharpness Witness on $M_2(\mathbb{C})$ -/

section MatrixFinTwo

/-- **Classification of surjective additive preservers of mutual strong Birkhoff--James
orthogonality on `Matrix (Fin 2) (Fin 2) ℂ`**: for a surjective additive homomorphism
`Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ`, `Φ` preserves mutual strong
Birkhoff--James orthogonality if and only if there exist `γ > 0`, a unitary matrix
`U : unitary (Matrix (Fin 2) (Fin 2) ℂ)`, and an invertible matrix
`Q : Matrix (Fin 2) (Fin 2) ℂ` such that either `Φ A = γ • ((U : _) * A * Q)` for all `A` or
`Φ A = γ • ((U : _) * A.map (starRingEnd ℂ) * Q)` for all `A`. -/
theorem preservesMutualStrongBJ_iff_exists_smul_unitary_mul_map_mul_fin_two
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ}
    (hsurj : Function.Surjective Φ) :
    PreservesMutualStrongBJ Φ ↔
      ∃ (γ : ℝ) (U : unitary (Matrix (Fin 2) (Fin 2) ℂ)) (Q : Matrix (Fin 2) (Fin 2) ℂ),
        0 < γ ∧ IsUnit Q ∧
          ((∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = γ • ((U : _) * A * Q)) ∨
           (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
             Φ A = γ • ((U : _) * A.map (starRingEnd ℂ) * Q))) := by
  constructor
  · intro hΦ
    let e := CStarAlgebra.piFinOneMatrixStarAlgEquiv 2
    let n : Fin 1 → ℕ := fun _ ↦ 2
    let Φ_pi : (∀ i : Fin 1, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+
        (∀ i : Fin 1, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
      e.symm.toAddMonoidHom.comp (Φ.comp e.toAddMonoidHom)
    have hΦ_pi_surj : Function.Surjective Φ_pi :=
      e.symm.surjective.comp (hsurj.comp e.surjective)
    have hΦ_pi_eq : (Φ_pi : _ → _) = e.symm ∘ Φ ∘ e := rfl
    have hΦ_pi_pres : PreservesMutualStrongBJ Φ_pi := by
      rw [hΦ_pi_eq]
      exact (preservesMutualStrongBJ_starAlgEquiv_conj_iff e).mpr hΦ
    have hsing : ∀ x, ¬ IsUnit x → ¬ IsUnit (Φ_pi x) := fun x hx ↦
      not_isUnit_of_preservesMutualStrongBJ_pi_matrix (by simp [n]) hΦ_pi_pres hx
    obtain ⟨π, hπ, Ψ, hΦΨ, -, hΨ_std⟩ :=
      exists_blockPerm_and_coord_surjective_of_mapsTo_not_isUnit hΦ_pi_surj hsing
    have hΦ_eq_Ψ : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = Ψ 0 A := by
      intro A
      have h0 := hΦΨ (e.symm A) 0
      have hLHS : Φ_pi (e.symm A) 0 = Φ A := by
        change (e.symm (Φ (e (e.symm A)))) 0 = Φ A
        rw [e.apply_symm_apply, CStarAlgebra.piFinOneMatrixStarAlgEquiv_symm_apply]
      have hRHS : blockPermRingEquiv ℂ π hπ (e.symm A) 0 = A := by
        rw [blockPermRingEquiv_apply, CStarAlgebra.piFinOneMatrixStarAlgEquiv_symm_apply]
        have hcong : finCongr (hπ 0) = Equiv.refl (Fin 2) := by
          have hp : hπ 0 = rfl := Subsingleton.elim _ _
          rw [hp]
          rfl
        rw [hcong]
        ext r s
        rfl
      rw [hLHS, hRHS] at h0
      exact h0
    obtain ⟨σ, P, Q, hP, hQ, hstd | htr⟩ := hΨ_std 0 (by decide)
    · have hΦ_fun : (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
          fun A ↦ P * A.map (σ : ℂ →+* ℂ) * Q :=
        funext fun A ↦ (hΦ_eq_Ψ A).trans (hstd A)
      have hpres_std : PreservesMutualStrongBJ
          (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ P * A.map (σ : ℂ →+* ℂ) * Q) := by
        rwa [← hΦ_fun]
      obtain ⟨hσ, γ, U, hγ, hP_eq⟩ :=
        eq_id_or_starRingEnd_and_exists_smul_unitary_of_preservesMutualStrongBJ
          (by decide) hP hQ hpres_std
      refine ⟨γ, U, Q, hγ, hQ, ?_⟩
      rcases hσ with hσ_id | hσ_star
      · left
        intro A
        rw [hΦ_eq_Ψ A, hstd A, hP_eq, smul_mul_assoc, smul_mul_assoc]
        have hmap_id : A.map σ = A := by
          ext r s
          simpa using RingHom.congr_fun hσ_id (A r s)
        rw [hmap_id]
      · right
        intro A
        rw [hΦ_eq_Ψ A, hstd A, hP_eq, smul_mul_assoc, smul_mul_assoc]
        have hmap_star : A.map σ = A.map (starRingEnd ℂ) := by
          ext r s
          exact RingHom.congr_fun hσ_star (A r s)
        rw [hmap_star]
    · exfalso
      have hΦ_fun : (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
          fun A ↦ P * Aᵀ.map (σ : ℂ →+* ℂ) * Q :=
        funext fun A ↦ (hΦ_eq_Ψ A).trans (htr A)
      have hpres_tr : PreservesMutualStrongBJ
          (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ P * Aᵀ.map (σ : ℂ →+* ℂ) * Q) := by
        rwa [← hΦ_fun]
      exact not_preservesMutualStrongBJ_mul_transpose_map_mul (by decide) (σ : ℂ →+* ℂ) hP hQ
        hpres_tr
  · rintro ⟨γ, U, Q, hγ, -, hlin | hconj⟩
    · rw [preservesMutualStrongBJ_iff]
      intro A B hAB
      rw [hlin A, hlin B, Matrix.mul_assoc, Matrix.mul_assoc]
      refine preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_smul_pos hγ) ?_
      refine preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_unitary_mul_left U) ?_
      exact preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_mul_right_fin_two Q) hAB
    · rw [preservesMutualStrongBJ_iff]
      intro A B hAB
      rw [hconj A, hconj B, Matrix.mul_assoc, Matrix.mul_assoc]
      refine preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_smul_pos hγ) ?_
      refine preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_unitary_mul_left U) ?_
      refine preservesMutualStrongBJ_iff.mp
        (preservesMutualStrongBJ_mul_right_fin_two Q) ?_
      exact isMutualStrongBirkhoffOrthogonal_map_star_iff.mpr hAB

private lemma l2_opNorm_diagonal_fin_two (a b : ℂ) :
    ‖diagonal ![a, b]‖ = max ‖a‖ ‖b‖ := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg a))).mpr fun i ↦ ?_
    fin_cases i
    · exact le_max_left ‖a‖ ‖b‖
    · exact le_max_right ‖a‖ ‖b‖
  · exact max_le (norm_le_pi_norm (![a, b] : Fin 2 → ℂ) 0)
      (norm_le_pi_norm (![a, b] : Fin 2 → ℂ) 1)

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, right multiplication by `diagonal ![1, 2]` defines an additive
equivalence `Φ` that preserves mutual strong Birkhoff--James orthogonality, yet fails to preserve
one-sided strong Birkhoff--James orthogonality, is not of the unitary-right-multiplier form
`A ↦ γ • (U * A * V)` or `A ↦ γ • (U * A.map (starRingEnd ℂ) * V)`, and does not transfer via
`piFinOneMatrixStarAlgEquiv 2` to a standard block preserver on
`∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_addEquiv_fin_two_preservesMutualStrongBJ_not_unitary_right :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ ≃+ Matrix (Fin 2) (Fin 2) ℂ,
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = A * diagonal ![1, 2]) ∧
        PreservesMutualStrongBJ Φ ∧
        ¬ PreservesStrongBJ Φ ∧
        (¬ ∃ (γ : ℝ) (U V : unitary (Matrix (Fin 2) (Fin 2) ℂ)),
            0 < γ ∧
              ((∀ A : Matrix (Fin 2) (Fin 2) ℂ, Φ A = γ • ((U : _) * A * (V : _))) ∨
               (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
                 Φ A = γ • ((U : _) * A.map (starRingEnd ℂ) * (V : _))))) ∧
        ¬ ∃ (γ : ℝ) (u v : unitary (∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ))
            (π : Equiv.Perm (Fin 1))
            (hπ : ∀ i : Fin 1, (fun _ : Fin 1 ↦ 2) (π i) = (fun _ : Fin 1 ↦ 2) i)
            (J : Set (Fin 1)),
          0 < γ ∧
            ∀ a : ∀ _ : Fin 1, Matrix (Fin 2) (Fin 2) ℂ,
              ((CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm ∘ Φ ∘
                  CStarAlgebra.piFinOneMatrixStarAlgEquiv 2) a =
                γ • ((u : _) *
                  blockDagger J (blockPermStarAlgEquiv (n := fun _ ↦ 2) π hπ a) * (v : _)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2]
  let Q_inv : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 2⁻¹]
  have hQQ_inv : Q * Q_inv = 1 := by
    dsimp only [Q, Q_inv]
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ (![1, 2] : Fin 2 → ℂ) i * (![1, 2⁻¹] : Fin 2 → ℂ) i) =
        fun _ ↦ 1 := by
      ext i
      fin_cases i <;> norm_num
    rw [h1, diagonal_one]
  have hQ_invQ : Q_inv * Q = 1 := by
    dsimp only [Q, Q_inv]
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin 2 ↦ (![1, 2⁻¹] : Fin 2 → ℂ) i * (![1, 2] : Fin 2 → ℂ) i) =
        fun _ ↦ 1 := by
      ext i
      fin_cases i <;> norm_num
    rw [h1, diagonal_one]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ ≃+ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A ↦ A * Q
      invFun := fun B ↦ B * Q_inv
      left_inv := fun A ↦ by
        dsimp only
        rw [Matrix.mul_assoc, hQQ_inv, Matrix.mul_one]
      right_inv := fun B ↦ by
        dsimp only
        rw [Matrix.mul_assoc, hQ_invQ, Matrix.mul_one]
      map_add' := fun A B ↦ add_mul A B Q }
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
  have hE₀_norm : ‖E₀‖ = 1 := by
    dsimp only [E₀]
    rw [l2_opNorm_diagonal_fin_two]
    norm_num
  have hE₁_norm : ‖E₁‖ = 1 := by
    dsimp only [E₁]
    rw [l2_opNorm_diagonal_fin_two]
    norm_num
  have hΦE₀_norm : ‖Φ E₀‖ = 1 := by
    have hmul : Φ E₀ = diagonal ![1, 0] := by
      change E₀ * Q = diagonal ![1, 0]
      dsimp only [E₀, Q]
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    rw [hmul, l2_opNorm_diagonal_fin_two]
    norm_num
  have hΦE₁_norm : ‖Φ E₁‖ = 2 := by
    have hmul : Φ E₁ = diagonal ![0, 2] := by
      change E₁ * Q = diagonal ![0, 2]
      dsimp only [E₁, Q]
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    rw [hmul, l2_opNorm_diagonal_fin_two]
    norm_num
  refine ⟨Φ, fun _ ↦ rfl, preservesMutualStrongBJ_mul_right_fin_two Q, ?_, ?_, ?_⟩
  · intro hstrong
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 3 / 4]
    have hA_norm : ‖A‖ = 1 := by
      dsimp only [A]
      rw [l2_opNorm_diagonal_fin_two]
      norm_num
    have hAB_orth : CStarAlgebra.IsStrongBirkhoffOrthogonal A E₁ := by
      rw [CStarAlgebra.isStrongBirkhoffOrthogonal_def]
      intro C
      have hentry : (A + E₁ * C) 0 0 = 1 := by
        rw [Matrix.add_apply]
        dsimp only [A, E₁]
        rw [diagonal_apply_eq, diagonal_mul]
        norm_num
      calc
        ‖A‖ = 1 := hA_norm
        _ = ‖(A + E₁ * C) 0 0‖ := by rw [hentry, norm_one]
        _ ≤ ‖A + E₁ * C‖ := norm_apply_le_l2_opNorm (A + E₁ * C) 0 0
    have hΦ_orth := preservesStrongBJ_iff.mp hstrong hAB_orth
    have hΦA_eq : Φ A = diagonal ![1, 3 / 2] := by
      change A * Q = diagonal ![1, 3 / 2]
      dsimp only [A, Q]
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    have hΦE₁_eq : Φ E₁ = diagonal ![0, 2] := by
      change E₁ * Q = diagonal ![0, 2]
      dsimp only [E₁, Q]
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i <;> norm_num
    have hle := CStarAlgebra.isStrongBirkhoffOrthogonal_def.mp hΦ_orth (diagonal ![0, -(3 / 4)])
    rw [hΦA_eq, hΦE₁_eq] at hle
    have hcancel :
        diagonal (![1, 3 / 2] : Fin 2 → ℂ) +
            diagonal (![0, 2] : Fin 2 → ℂ) * diagonal (![0, -(3 / 4)] : Fin 2 → ℂ) =
          diagonal ![1, 0] := by
      rw [diagonal_mul_diagonal, diagonal_add]
      congr 1
      ext i
      fin_cases i <;> norm_num
    rw [hcancel, l2_opNorm_diagonal_fin_two, l2_opNorm_diagonal_fin_two] at hle
    norm_num at hle
  · rintro ⟨γ, U, V, hγ, hlin | hconj⟩
    · have hn₀ : ‖Φ E₀‖ = γ := by
        rw [hlin E₀, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, hE₀_norm, mul_one]
      have hn₁ : ‖Φ E₁‖ = γ := by
        rw [hlin E₁, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, hE₁_norm, mul_one]
      linarith [hΦE₀_norm, hΦE₁_norm, hn₀, hn₁]
    · have hn₀ : ‖Φ E₀‖ = γ := by
        rw [hconj E₀, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, l2_opNorm_map_star, hE₀_norm, mul_one]
      have hn₁ : ‖Φ E₁‖ = γ := by
        rw [hconj E₁, norm_smul, Real.norm_of_nonneg hγ.le, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, l2_opNorm_map_star, hE₁_norm, mul_one]
      linarith [hΦE₀_norm, hΦE₁_norm, hn₀, hn₁]
  · refine not_exists_standardForm_of_norm_eq_and_norm_map_ne
      (a := (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm E₀)
      (b := (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm E₁) ?_ ?_
    · rw [norm_starAlgEquiv_apply
        (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm E₀,
        norm_starAlgEquiv_apply
        (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm E₁,
        hE₀_norm, hE₁_norm]
    · simp only [Function.comp_apply,
        (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).apply_symm_apply,
        norm_starAlgEquiv_apply (CStarAlgebra.piFinOneMatrixStarAlgEquiv 2).symm,
        hΦE₀_norm, hΦE₁_norm]
      norm_num

end MatrixFinTwo

end Papers.arxiv_2605_08096
