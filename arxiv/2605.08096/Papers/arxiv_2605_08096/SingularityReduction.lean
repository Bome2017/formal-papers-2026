module

/- Source paper attribution (adapted work):
   Adapted from Bojan Kuzma, Srdjan Stefanović (https://arxiv.org/abs/2605.08096); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2605_08096/README.md.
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

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Singularity Reduction and Single-Block Analysis for Strong Birkhoff--James Preservers

This module formalizes the singularity-preservation reduction, the $\mathbb{C} \times \mathbb{C}$
counterexample, the single-block elimination of transposition, the characterization of left
multipliers and field automorphisms, the isometric block-conjugation preserver lemma, and the
single-block right-multiplier structure for additive preservers of mutual strong Birkhoff--James
orthogonality on finite-dimensional complex $C^*$-algebras (`arXiv:2605.08096v1`):

* Every additive map preserving mutual strong Birkhoff--James orthogonality on a finite-dimensional
  complex $C^*$-algebra not $*$-isomorphic to $\mathbb{C} \times \mathbb{C}$ maps singular
  (non-unit) elements to singular elements, both on explicit Artin--Wedderburn block matrix products
  and on abstract finite-dimensional $C^*$-algebras.
* On $\mathbb{C} \times \mathbb{C}$, the $\mathbb{C}$-linear diagonal map
  $(\lambda, \mu) \mapsto (\lambda, \lambda)$ preserves mutual strong Birkhoff--James orthogonality
  while sending the singular element $(1, 0)$ to the unit $(1, 1)$.
* On $M_m(\mathbb{C})$ with $m \ge 2$ and invertible $P, Q$, no map of the transposed form
  $A \mapsto P (A^{\mathsf{T}})^\sigma Q$ preserves mutual strong Birkhoff--James orthogonality,
  whereas $A \mapsto P A^\sigma Q$ preserves mutual strong Birkhoff--James orthogonality only when
  $\sigma \in \{\mathrm{id}, \overline{\,\cdot\,}\}$ and $P$ is a positive scalar multiple of a
  unitary matrix.
* Coordinatewise block conjugation `blockDagger` preserves strong and mutual strong
  Birkhoff--James orthogonality on $\prod_{i=1}^k M_{n_i}(\mathbb{C})$.
* For single-block right multipliers $A \mapsto A Q$ with invertible $Q \in M_m(\mathbb{C})$:
  when $m \ge 3$, preservation of mutual strong Birkhoff--James orthogonality forces $Q$ to be a
  positive scalar multiple of a unitary matrix; when $m = 2$, $A \mapsto A Q$ preserves mutual
  strong Birkhoff--James orthogonality for every $Q \in M_2(\mathbb{C})$ (and reflects it when $Q$
  is invertible).

## Main declarations

* `isEmpty_pi_matrix_starAlgEquiv_prod_complex_iff`,
  `not_isUnit_of_preservesMutualStrongBJ_pi_matrix`,
  `not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_isEmpty`: singularity preservation for
  additive mutual strong Birkhoff--James preservers on $\prod_{i=1}^k M_{n_i}(\mathbb{C})$ when not
  isomorphic to $\mathbb{C} \times \mathbb{C}$.
* `not_isUnit_of_preservesMutualStrongBJ`: singularity preservation for additive
  mutual strong Birkhoff--James preservers on any finite-dimensional complex $C^*$-algebra not
  $*$-isomorphic to $\mathbb{C} \times \mathbb{C}$.
* `preservesMutualStrongBJ_fst_diag_prod_complex`,
  `exists_linearMap_prod_complex_preservesMutualStrongBJ_not_mapsTo_singular`:
  the $\mathbb{C} \times \mathbb{C}$ counterexample $(\lambda, \mu) \mapsto (\lambda, \lambda)$.
* `not_preservesMutualStrongBJ_mul_transpose_map_mul`: impossibility of the transposed form
  $A \mapsto P (A^{\mathsf{T}})^\sigma Q$ on $M_m(\mathbb{C})$ for $m \ge 2$.
* `eq_id_or_starRingEnd_and_exists_smul_unitary_of_preservesMutualStrongBJ`: for $m \ge 2$,
  if $A \mapsto P A^\sigma Q$ preserves mutual strong Birkhoff--James orthogonality with invertible
  $P, Q$, then $\sigma = \mathrm{id}$ or $\sigma = \mathrm{conj}$ and $P = c U$ with $c > 0$ and
  unitary $U$.
* `isStrongBirkhoffOrthogonal_blockDagger_iff`,
  `isMutualStrongBirkhoffOrthogonal_blockDagger_iff`,
  `preservesStrongBJ_blockDagger`,
  `preservesMutualStrongBJ_blockDagger`: preservation and reflection of strong and mutual
  strong Birkhoff--James orthogonality by `blockDagger`.
* `exists_smul_unitary_of_preservesMutualStrongBJ_mul_right`: for $m \ge 3$ and invertible
  $Q \in M_m(\mathbb{C})$, if $A \mapsto A Q$ preserves mutual strong Birkhoff--James
  orthogonality, then $Q = \mu V$ for some $\mu > 0$ and unitary $V$.
* `preservesMutualStrongBJ_mul_right_fin_two`,
  `isMutualStrongBirkhoffOrthogonal_mul_right_fin_two_iff`: on $M_2(\mathbb{C})$, right
  multiplication $A \mapsto A Q$ preserves mutual strong Birkhoff--James orthogonality (and
  reflects it when $Q$ is invertible).

## Source correspondence

* Source: Bojan Kuzma and Srdjan Stefanović, *Additive preservers of mutual strong Birkhoff-James
  orthogonality on finite-dimensional $C^*$-algebras*, `arXiv:2605.08096v1`.
* Section 3, Lemma 3.1:
  `isEmpty_pi_matrix_starAlgEquiv_prod_complex_iff`,
  `not_isUnit_of_preservesMutualStrongBJ_pi_matrix`,
  `not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_isEmpty`,
  `not_isUnit_of_preservesMutualStrongBJ`.
* Section 3, Example 3.2:
  `preservesMutualStrongBJ_fst_diag_prod_complex`,
  `exists_linearMap_prod_complex_preservesMutualStrongBJ_not_mapsTo_singular`.
* Section 3, Lemma 3.3:
  `not_preservesMutualStrongBJ_mul_transpose_map_mul`.
* Section 3, Lemma 3.4:
  `eq_id_or_starRingEnd_and_exists_smul_unitary_of_preservesMutualStrongBJ`.
* Section 3, Lemma 3.5:
  `isStrongBirkhoffOrthogonal_blockDagger_iff`,
  `isMutualStrongBirkhoffOrthogonal_blockDagger_iff`,
  `preservesStrongBJ_blockDagger`,
  `preservesMutualStrongBJ_blockDagger`.
* Section 3 (Proof of Theorem 1.2, single-block right multiplier step) and Section 4, Example 4.3:
  `exists_smul_unitary_of_preservesMutualStrongBJ_mul_right`,
  `preservesMutualStrongBJ_mul_right_fin_two`,
  `isMutualStrongBirkhoffOrthogonal_mul_right_fin_two_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08096

open CStarAlgebra Matrix

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-! ### Singularity Preservation on Block Matrix Algebras -/

section SingularityReduction

private lemma unitary_of_unitaryGroup {m : ℕ} (U : unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ) ∈ unitary (Matrix (Fin m) (Fin m) ℂ) :=
  Unitary.mem_iff.mpr
    ⟨Unitary.star_mul_self_of_mem U.2, Unitary.mul_star_self_of_mem U.2⟩

private lemma isUnit_coe_unitary {R : Type*} [Monoid R] [StarMul R] (U : unitary R) :
    IsUnit (U : R) :=
  ⟨⟨(U : R), star (U : R), Unitary.mul_star_self_of_mem U.2,
    Unitary.star_mul_self_of_mem U.2⟩, rfl⟩

private lemma not_isUnit_of_preservesMutualStrongBJ_matrix_fin_two
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : PreservesMutualStrongBJ Φ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : ¬ IsUnit M) :
    ¬ IsUnit (Φ M) := by
  intro hUnit
  obtain ⟨U₀, V₀, hSVD⟩ := exists_unitary_mul_diagonal_mul_unitary M
  let U : unitary (Matrix (Fin 2) (Fin 2) ℂ) := ⟨U₀, unitary_of_unitaryGroup U₀⟩
  let V : unitary (Matrix (Fin 2) (Fin 2) ℂ) := ⟨V₀, unitary_of_unitaryGroup V₀⟩
  let d : Fin 2 → ℂ := fun i ↦ ((toEuclideanLin M).singularValues i : ℂ)
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  have hM_eq : M = (U : Matrix (Fin 2) (Fin 2) ℂ) * D * (V : Matrix (Fin 2) (Fin 2) ℂ) := hSVD
  have hD_not_unit : ¬ IsUnit D := fun hD ↦
    hM (hM_eq ▸ ((isUnit_coe_unitary U).mul hD).mul (isUnit_coe_unitary V))
  have hdet0 : D.det = 0 := by
    by_contra hne
    exact hD_not_unit ((isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hne))
  have hd_zero : d 0 = 0 ∨ d 1 = 0 := by
    rw [det_diagonal, Fin.prod_univ_two, mul_eq_zero] at hdet0
    exact hdet0
  let ψ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ Φ ((U : Matrix (Fin 2) (Fin 2) ℂ) * X * (V : Matrix (Fin 2) (Fin 2) ℂ))
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [mul_add, add_mul] }
  have hψ_pres : PreservesMutualStrongBJ ψ := by
    rw [preservesMutualStrongBJ_iff]; intro X Y hXY
    exact preservesMutualStrongBJ_iff.mp hΦ
      ((CStarAlgebra.isMutualStrongBirkhoffOrthogonal_unitary_mul_iff U V).mpr hXY)
  have hψD_unit : IsUnit (ψ D) := by
    change IsUnit (Φ ((U : Matrix (Fin 2) (Fin 2) ℂ) * D * (V : Matrix (Fin 2) (Fin 2) ℂ)))
    rwa [← hM_eq]
  by_cases hD0 : D = 0
  · rw [hD0, map_zero] at hψD_unit; exact not_isUnit_zero hψD_unit
  · obtain ⟨i₀, i₁, hi₀₁, hdi₁⟩ : ∃ i₀ i₁ : Fin 2, i₀ ≠ i₁ ∧ d i₁ = 0 := by
      rcases hd_zero with h0 | h1
      · exact ⟨1, 0, by decide, h0⟩
      · exact ⟨0, 1, by decide, h1⟩
    let c : ℂ := d i₀
    let e₀ : Fin 2 → ℂ := Pi.single i₀ 1
    let e₁ : Fin 2 → ℂ := Pi.single i₁ 1
    have hD_ket : D = ketBra (c • e₀) e₀ := by
      ext r s
      have hr : r = i₀ ∨ r = i₁ := by fin_cases r <;> fin_cases i₀ <;> fin_cases i₁ <;> omega
      have hs : s = i₀ ∨ s = i₁ := by fin_cases s <;> fin_cases i₀ <;> fin_cases i₁ <;> omega
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
        simp [D, c, e₀, hi₀₁, hi₀₁.symm, hdi₁]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ketBra (c • e₁) e₀
    have he₀₁ : star e₀ ⬝ᵥ e₁ = 0 := by simp [e₀, e₁, hi₀₁.symm]
    have he₁₀ : star e₁ ⬝ᵥ e₀ = 0 := by simp [e₀, e₁, hi₀₁]
    have hDB_orth : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal D B :=
      isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero (by rw [hD_ket]; simp [B, he₀₁])
    have hψB_zero : ψ B = 0 :=
      (preservesMutualStrongBJ_iff.mp hψ_pres hDB_orth).eq_zero_of_isUnit_left
        hψD_unit
    have hpm_orth : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (D + B) (D - B) := by
      refine isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero ?_
      have hsum : D + B = ketBra (c • e₀ + c • e₁) e₀ := by rw [hD_ket, ← ketBra_add_left]
      have hdiff : D - B = ketBra (c • e₀ - c • e₁) e₀ := by rw [hD_ket, ← ketBra_sub_left]
      rw [hsum, hdiff, ketBra_conjTranspose, ketBra_mul_ketBra]
      have he₀₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      have he₁₁ : star e₁ ⬝ᵥ e₁ = 1 := by simp [e₁]
      have hdot : star (c • e₀ + c • e₁) ⬝ᵥ (c • e₀ - c • e₁) = 0 := by
        simp [add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          he₀₀, he₁₁, he₀₁, he₁₀]
      rw [hdot, zero_smul]
    have hself := preservesMutualStrongBJ_iff.mp hψ_pres hpm_orth
    rw [map_add, map_sub, hψB_zero, add_zero, sub_zero,
      CStarAlgebra.isMutualStrongBirkhoffOrthogonal_self_iff] at hself
    exact not_isUnit_zero (hself ▸ hψD_unit)

private def blockDiagHom {k : ℕ} {n : Fin k → ℕ} :
    ((Σ j : Fin k, Fin (n j)) → ℂ) →+ ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ where
  toFun a j := diagonal fun r ↦ a ⟨j, r⟩
  map_zero' := funext fun _ ↦ diagonal_zero
  map_add' a b := funext fun j ↦ (diagonal_add (fun r ↦ a ⟨j, r⟩) (fun r ↦ b ⟨j, r⟩)).symm

private lemma norm_blockDiagHom {k : ℕ} {n : Fin k → ℕ}
    (a : (Σ j : Fin k, Fin (n j)) → ℂ) :
    ‖blockDiagHom a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun j ↦ ?_
    change ‖diagonal (fun r ↦ a ⟨j, r⟩)‖ ≤ ‖a‖
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun r ↦ norm_le_pi_norm a ⟨j, r⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (blockDiagHom a))).mpr fun ⟨j, r⟩ ↦ ?_
    calc
      ‖a ⟨j, r⟩‖ ≤ ‖fun r' : Fin (n j) ↦ a ⟨j, r'⟩‖ :=
        norm_le_pi_norm (fun r' : Fin (n j) ↦ a ⟨j, r'⟩) r
      _ = ‖blockDiagHom a j‖ := (l2_opNorm_diagonal _).symm
      _ ≤ ‖blockDiagHom a‖ := norm_le_pi_norm (blockDiagHom a) j

private lemma isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le {k : ℕ} {n : Fin k → ℕ}
    {a b : (Σ j : Fin k, Fin (n j)) → ℂ} {α₀ : Σ j : Fin k, Fin (n j)}
    (hmax : ‖a‖ ≤ ‖a α₀‖) (hb : b α₀ = 0) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal (blockDiagHom a) (blockDiagHom b) := by
  rcases α₀ with ⟨j₀, r₀⟩
  rw [CStarAlgebra.isStrongBirkhoffOrthogonal_def]
  intro C
  have hentry : ((blockDiagHom a + blockDiagHom b * C) j₀) r₀ r₀ = a ⟨j₀, r₀⟩ := by
    change diagonal (fun r ↦ a ⟨j₀, r⟩) r₀ r₀ +
      (diagonal (fun r ↦ b ⟨j₀, r⟩) * C j₀) r₀ r₀ = a ⟨j₀, r₀⟩
    rw [diagonal_apply_eq, diagonal_mul, hb, zero_mul, add_zero]
  calc
    ‖blockDiagHom a‖ = ‖a‖ := norm_blockDiagHom a
    _ ≤ ‖a ⟨j₀, r₀⟩‖ := hmax
    _ = ‖((blockDiagHom a + blockDiagHom b * C) j₀) r₀ r₀‖ := by rw [hentry]
    _ ≤ ‖(blockDiagHom a + blockDiagHom b * C) j₀‖ :=
      norm_apply_le_l2_opNorm _ r₀ r₀
    _ ≤ ‖blockDiagHom a + blockDiagHom b * C‖ :=
      norm_le_pi_norm (blockDiagHom a + blockDiagHom b * C) j₀

private lemma not_isUnit_diagPreserver_of_two_zeros {k : ℕ} {n : Fin k → ℕ}
    [Nontrivial (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ)]
    {ψ : ((Σ j : Fin k, Fin (n j)) → ℂ) →+ ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ}
    (hψ : ∀ ⦃a b : (Σ j : Fin k, Fin (n j)) → ℂ⦄,
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (blockDiagHom a) (blockDiagHom b) →
        CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (ψ a) (ψ b))
    {a : (Σ j : Fin k, Fin (n j)) → ℂ} {α₁ α₂ : Σ j : Fin k, Fin (n j)}
    (h₁₂ : α₁ ≠ α₂) (ha₁ : a α₁ = 0) (ha₂ : a α₂ = 0) :
    ¬ IsUnit (ψ a) := by
  classical
  intro hUnit
  by_cases ha0 : a = 0
  · rw [ha0, map_zero] at hUnit
    exact not_isUnit_zero hUnit
  · have huniv : (Finset.univ : Finset (Σ j : Fin k, Fin (n j))).Nonempty := ⟨α₁, Finset.mem_univ _⟩
    obtain ⟨α_max, -, hα_max⟩ :=
      Finset.exists_mem_eq_sup' huniv (fun α ↦ ‖a α‖)
    have ha_le : ‖a‖ ≤ ‖a α_max‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun β ↦ ?_
      rw [← hα_max]
      exact Finset.le_sup' (fun α ↦ ‖a α‖) (Finset.mem_univ β)
    have ha_max_ne : a α_max ≠ 0 := by
      intro h0
      have h0' : ‖a‖ ≤ 0 := by simpa [h0] using ha_le
      exact ha0 (norm_le_zero_iff.mp h0')
    have hsingle_zero : ∀ {α : Σ j : Fin k, Fin (n j)}, a α = 0 → ψ (Pi.single α 1) = 0 := by
      intro α hα0
      have hα_ne : α_max ≠ α := fun h ↦ ha_max_ne (h ▸ hα0)
      have horth₁ : CStarAlgebra.IsStrongBirkhoffOrthogonal
          (blockDiagHom a) (blockDiagHom (Pi.single α 1)) :=
        isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le ha_le (Pi.single_eq_of_ne hα_ne 1)
      have hs_le : ‖(Pi.single α (1 : ℂ) : (Σ j : Fin k, Fin (n j)) → ℂ)‖ ≤
          ‖(Pi.single α (1 : ℂ) : (Σ j : Fin k, Fin (n j)) → ℂ) α‖ := by
        rw [Pi.single_eq_same, norm_one]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun β ↦ ?_
        by_cases hβ : β = α <;> simp [hβ]
      have horth₂ : CStarAlgebra.IsStrongBirkhoffOrthogonal
          (blockDiagHom (Pi.single α 1)) (blockDiagHom a) :=
        isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le hs_le hα0
      exact (hψ ⟨horth₁, horth₂⟩).eq_zero_of_isUnit_left hUnit
    have hψ₁ : ψ (Pi.single α₁ 1) = 0 := hsingle_zero ha₁
    have hψ₂ : ψ (Pi.single α₂ 1) = 0 := hsingle_zero ha₂
    obtain ⟨p, hp⟩ := exists_nat_gt ‖a‖
    have hp_nonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    let f₁ : (Σ j : Fin k, Fin (n j)) → ℂ := a + p • Pi.single α₁ 1
    let f₂ : (Σ j : Fin k, Fin (n j)) → ℂ := a + p • Pi.single α₂ 1
    have hf₁_max : ‖f₁‖ ≤ ‖f₁ α₁‖ := by
      have hf₁_val : ‖f₁ α₁‖ = (p : ℝ) := by simp [f₁, ha₁]
      rw [hf₁_val]
      refine (pi_norm_le_iff_of_nonneg hp_nonneg).mpr fun β ↦ ?_
      by_cases hβ : β = α₁
      · subst hβ; rw [hf₁_val]
      · simp only [f₁, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hβ, smul_zero, add_zero]
        exact (norm_le_pi_norm a β).trans hp.le
    have hf₂_max : ‖f₂‖ ≤ ‖f₂ α₂‖ := by
      have hf₂_val : ‖f₂ α₂‖ = (p : ℝ) := by simp [f₂, ha₂]
      rw [hf₂_val]
      refine (pi_norm_le_iff_of_nonneg hp_nonneg).mpr fun β ↦ ?_
      by_cases hβ : β = α₂
      · subst hβ; rw [hf₂_val]
      · simp only [f₂, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hβ, smul_zero, add_zero]
        exact (norm_le_pi_norm a β).trans hp.le
    have hf₂_α₁ : f₂ α₁ = 0 := by simp [f₂, ha₁, Pi.single_eq_of_ne h₁₂]
    have hf₁_α₂ : f₁ α₂ = 0 := by simp [f₁, ha₂, Pi.single_eq_of_ne h₁₂.symm]
    have hmut : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
        (blockDiagHom f₁) (blockDiagHom f₂) :=
      ⟨isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le hf₁_max hf₂_α₁,
        isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le hf₂_max hf₁_α₂⟩
    have hψ_mut := hψ hmut
    have hψf₁ : ψ f₁ = ψ a := by dsimp [f₁]; rw [map_add, map_nsmul, hψ₁, smul_zero, add_zero]
    have hψf₂ : ψ f₂ = ψ a := by dsimp [f₂]; rw [map_add, map_nsmul, hψ₂, smul_zero, add_zero]
    rw [hψf₁, hψf₂, CStarAlgebra.isMutualStrongBirkhoffOrthogonal_self_iff] at hψ_mut
    exact not_isUnit_zero (hψ_mut ▸ hUnit)

private lemma diagPreserver_apply_nsmul_add_single_eq_zero {k : ℕ} {n : Fin k → ℕ}
    {ψ : ((Σ j : Fin k, Fin (n j)) → ℂ) →+ ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ}
    (hψ : ∀ ⦃a b : (Σ j : Fin k, Fin (n j)) → ℂ⦄,
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (blockDiagHom a) (blockDiagHom b) →
        CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (ψ a) (ψ b))
    {z : (Σ j : Fin k, Fin (n j)) → ℂ} (hUnit : IsUnit (ψ z))
    {α₀ α₁ β : Σ j : Fin k, Fin (n j)} (hz₀ : z α₀ = 0) (hz_le : ‖z‖ ≤ ‖z α₁‖)
    (h₁₀ : α₁ ≠ α₀) (h₁β : α₁ ≠ β) (hβ₀ : β ≠ α₀)
    {p : ℕ} {w : ℂ} (hw : ‖w‖ ≤ (p : ℝ)) :
    ψ (p • Pi.single α₀ 1 + Pi.single β w) = 0 := by
  classical
  let b : (Σ j : Fin k, Fin (n j)) → ℂ := p • Pi.single α₀ 1 + Pi.single β w
  have hb_α₁ : b α₁ = 0 := by
    simp [b, Pi.single_eq_of_ne h₁₀, Pi.single_eq_of_ne h₁β]
  have hb_max : ‖b‖ ≤ ‖b α₀‖ := by
    have hp_nonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hb_α₀ : ‖b α₀‖ = (p : ℝ) := by simp [b, Pi.single_eq_of_ne hβ₀.symm]
    rw [hb_α₀]
    refine (pi_norm_le_iff_of_nonneg hp_nonneg).mpr fun γ ↦ ?_
    by_cases hγ₀ : γ = α₀
    · subst hγ₀; rw [hb_α₀]
    · by_cases hγβ : γ = β
      · subst hγβ
        simpa [b, Pi.single_eq_of_ne hβ₀] using hw
      · simp [b, Pi.single_eq_of_ne hγ₀, Pi.single_eq_of_ne hγβ, hp_nonneg]
  have horth : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
      (blockDiagHom z) (blockDiagHom b) :=
    ⟨isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le hz_le hb_α₁,
      isStrongBirkhoffOrthogonal_blockDiagHom_of_norm_le hb_max hz₀⟩
  exact (hψ horth).eq_zero_of_isUnit_left hUnit

private lemma not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_three_le {k : ℕ}
    {n : Fin k → ℕ} [∀ i, NeZero (n i)] (hN : 3 ≤ ∑ i : Fin k, n i)
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hΦ : PreservesMutualStrongBJ Φ)
    {T : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ} (hT : ¬ IsUnit T) :
    ¬ IsUnit (Φ T) := by
  classical
  intro hUnit
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp at hN
  let i_first : Fin k := ⟨0, hk_pos⟩
  have : Nontrivial (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    let r₀ : Fin (n i_first) := ⟨0, NeZero.pos (n i_first)⟩
    have h := congrFun (congrFun (congrFun h01 i_first) r₀) r₀
    simp at h
  have hSVD_all : ∀ j : Fin k, ∃ U V : unitaryGroup (Fin (n j)) ℂ,
      T j = (U : Matrix (Fin (n j)) (Fin (n j)) ℂ) *
        diagonal (fun r : Fin (n j) ↦ ((toEuclideanLin (T j)).singularValues r : ℂ)) * V :=
    fun j ↦ exists_unitary_mul_diagonal_mul_unitary (T j)
  choose U_blk V_blk hSVD using hSVD_all
  let U_pi : unitary (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
    ⟨fun j ↦ U_blk j, Unitary.mem_iff.mpr
      ⟨funext fun j ↦ Unitary.star_mul_self_of_mem (U_blk j).2,
        funext fun j ↦ Unitary.mul_star_self_of_mem (U_blk j).2⟩⟩
  let V_pi : unitary (∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
    ⟨fun j ↦ V_blk j, Unitary.mem_iff.mpr
      ⟨funext fun j ↦ Unitary.star_mul_self_of_mem (V_blk j).2,
        funext fun j ↦ Unitary.mul_star_self_of_mem (V_blk j).2⟩⟩
  let z : (Σ j : Fin k, Fin (n j)) → ℂ :=
    fun p ↦ ((toEuclideanLin (T p.1)).singularValues p.2 : ℂ)
  have hT_eq : (U_pi : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) * blockDiagHom z *
      (V_pi : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ) = T :=
    funext fun j ↦ (hSVD j).symm
  have hz_not_unit : ¬ IsUnit (blockDiagHom z) := fun hz ↦
    hT (hT_eq ▸ ((isUnit_coe_unitary U_pi).mul hz).mul (isUnit_coe_unitary V_pi))
  obtain ⟨α₀, hz₀⟩ : ∃ α₀ : (Σ j : Fin k, Fin (n j)), z α₀ = 0 := by
    rw [not_isUnit_pi_matrix_iff_exists_det_eq_zero] at hz_not_unit
    obtain ⟨j, hj⟩ := hz_not_unit
    change (diagonal fun r : Fin (n j) ↦ z ⟨j, r⟩).det = 0 at hj
    rw [det_diagonal, Finset.prod_eq_zero_iff] at hj
    obtain ⟨r, -, hr⟩ := hj
    exact ⟨⟨j, r⟩, hr⟩
  let ψ : ((Σ j : Fin k, Fin (n j)) → ℂ) →+ ∀ j : Fin k, Matrix (Fin (n j)) (Fin (n j)) ℂ :=
    { toFun := fun a ↦ Φ ((U_pi : _) * blockDiagHom a * (V_pi : _))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [map_add, mul_add, add_mul] }
  have hψ_pres : ∀ ⦃a b : (Σ j : Fin k, Fin (n j)) → ℂ⦄,
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (blockDiagHom a) (blockDiagHom b) →
        CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (ψ a) (ψ b) := by
    intro a b hab
    exact preservesMutualStrongBJ_iff.mp hΦ
      ((CStarAlgebra.isMutualStrongBirkhoffOrthogonal_unitary_mul_iff U_pi V_pi).mpr hab)
  have hψz_unit : IsUnit (ψ z) := by
    change IsUnit (Φ ((U_pi : _) * blockDiagHom z * (V_pi : _)))
    rwa [hT_eq]
  have hcard : Fintype.card (Σ j : Fin k, Fin (n j)) = ∑ j : Fin k, n j := by
    simp [Fintype.card_sigma]
  by_cases htwo : ∃ α' : (Σ j : Fin k, Fin (n j)), α' ≠ α₀ ∧ z α' = 0
  · obtain ⟨α', hα', hzα'⟩ := htwo
    exact not_isUnit_diagPreserver_of_two_zeros hψ_pres hα'.symm hz₀ hzα' hψz_unit
  · push Not at htwo
    have herase_card : 2 ≤ (Finset.univ.erase α₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ, hcard]
      omega
    have herase_ne : (Finset.univ.erase α₀).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨α₁, hα₁_mem, hα₁_sup⟩ :=
      Finset.exists_mem_eq_sup' herase_ne (fun α ↦ ‖z α‖)
    have h₁₀ : α₁ ≠ α₀ := Finset.ne_of_mem_erase hα₁_mem
    have hz_le : ‖z‖ ≤ ‖z α₁‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun β ↦ ?_
      by_cases hβ₀ : β = α₀
      · subst hβ₀; simp [hz₀]
      · rw [← hα₁_sup]
        exact Finset.le_sup' (fun α ↦ ‖z α‖) (Finset.mem_erase.mpr ⟨hβ₀, Finset.mem_univ β⟩)
    have hβ_vanish : ∀ β : (Σ j : Fin k, Fin (n j)),
        β ≠ α₀ → β ≠ α₁ → ψ (Pi.single β (z β)) = 0 := by
      intro β hβ₀ hβ₁
      obtain ⟨p, hp⟩ := exists_nat_gt ‖z β‖
      have hw_le : ‖z β / 2‖ ≤ (p : ℝ) := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [norm_nonneg (z β)]
      have h_plus := diagPreserver_apply_nsmul_add_single_eq_zero hψ_pres hψz_unit
        hz₀ hz_le h₁₀ hβ₁.symm hβ₀ hw_le
      have h_minus := diagPreserver_apply_nsmul_add_single_eq_zero hψ_pres hψz_unit
        hz₀ hz_le h₁₀ hβ₁.symm hβ₀ (w := -(z β / 2)) (by simpa only [norm_neg] using hw_le)
      have hdiff : ((p • Pi.single α₀ (1 : ℂ) + Pi.single β (z β / 2)) -
          (p • Pi.single α₀ (1 : ℂ) + Pi.single β (-(z β / 2))) :
            (Σ j : Fin k, Fin (n j)) → ℂ) = Pi.single β (z β) := by
        ext γ
        by_cases hγ : γ = β
        · subst hγ; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]; ring
        · simp [Pi.single_eq_of_ne hγ]
      rw [← hdiff, map_sub, h_plus, h_minus, sub_zero]
    have hz_sum : z = ∑ γ : (Σ j : Fin k, Fin (n j)), Pi.single γ (z γ) := by
      ext δ; simp [Pi.single_apply]
    have hψz_eq : ψ z = ψ (Pi.single α₁ (z α₁)) := by
      conv_lhs => rw [hz_sum]
      rw [map_sum, Finset.sum_eq_single α₁]
      · intro γ _ hγ₁
        by_cases hγ₀ : γ = α₀
        · subst hγ₀; simp [hz₀]
        · exact hβ_vanish γ hγ₀ hγ₁
      · intro hnot; exact absurd (Finset.mem_univ α₁) hnot
    have herase₂_pos : 0 < ((Finset.univ.erase α₀).erase α₁).card := by
      rw [Finset.card_erase_of_mem hα₁_mem]; omega
    obtain ⟨α₂, hα₂_mem⟩ := Finset.card_pos.mp herase₂_pos
    have h₂₁ : α₂ ≠ α₁ := Finset.ne_of_mem_erase hα₂_mem
    have h₂₀ : α₂ ≠ α₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα₂_mem)
    have hs₂ : (Pi.single α₁ (z α₁) : (Σ j : Fin k, Fin (n j)) → ℂ) α₂ = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ℂ) h₂₁ (z α₁)
    have hs₀ : (Pi.single α₁ (z α₁) : (Σ j : Fin k, Fin (n j)) → ℂ) α₀ = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ℂ) h₁₀.symm (z α₁)
    exact not_isUnit_diagPreserver_of_two_zeros hψ_pres h₂₀ hs₂ hs₀ (hψz_eq ▸ hψz_unit)

/-- An Artin--Wedderburn matrix product `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` with
each `n i ≠ 0` fails to be $*$-isomorphic to `ℂ × ℂ` if and only if `¬ (k = 2 ∧ ∀ i, n i = 1)`. -/
theorem isEmpty_pi_matrix_starAlgEquiv_prod_complex_iff {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] :
    IsEmpty ((∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ)) ↔
      ¬ (k = 2 ∧ ∀ i : Fin k, n i = 1) := by
  constructor
  · rintro hemp ⟨rfl, hn⟩
    have hn_eq : n = fun _ : Fin 2 ↦ 1 := funext hn
    subst hn_eq
    exact hemp.false CStarAlgebra.piFinTwoMatrixOneStarAlgEquiv
  · intro hnot
    refine ⟨fun e ↦ hnot ?_⟩
    have hdim : Module.finrank ℂ (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) =
        Module.finrank ℂ (ℂ × ℂ) :=
      LinearEquiv.finrank_eq e.toAlgEquiv.toLinearEquiv
    have hdim' : ∑ i : Fin k, n i * n i = 2 := by
      simpa [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_prod,
        Module.finrank_self] using hdim
    have hpos : ∀ i : Fin k, 1 ≤ n i := fun i ↦ NeZero.pos (n i)
    have hsq_ge : ∀ i : Fin k, n i ≤ n i * n i :=
      fun i ↦ Nat.le_mul_of_pos_right (n i) (hpos i)
    have hsum_le : ∑ i : Fin k, n i ≤ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hsq_ge i).trans_eq hdim'
    have hk_le : k ≤ 2 := by
      calc
        k = ∑ _ : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, n i := Finset.sum_le_sum fun i _ ↦ hpos i
        _ ≤ 2 := hsum_le
    rcases eq_or_ne k 2 with rfl | hk_ne
    · refine ⟨rfl, fun i ↦ ?_⟩
      rw [Fin.sum_univ_two] at hsum_le
      have h0 : 1 ≤ n 0 := hpos 0
      have h1 : 1 ≤ n 1 := hpos 1
      fin_cases i <;> dsimp <;> omega
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp at hdim'
      · rw [Fin.sum_univ_one] at hdim' hsum_le
        have h0 : 1 ≤ n 0 := hpos 0
        have hn0_cases : n 0 = 1 ∨ n 0 = 2 := by omega
        rcases hn0_cases with h1 | h2
        · simp [h1] at hdim'
        · simp [h2] at hdim'

/-- Any additive map preserving mutual strong Birkhoff--James orthogonality on a finite block
matrix product `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ` with `n i ≥ 1` and
`¬ (k = 2 ∧ ∀ i, n i = 1)` maps singular elements to singular elements. -/
theorem not_isUnit_of_preservesMutualStrongBJ_pi_matrix {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)] (hnotCC : ¬ (k = 2 ∧ ∀ i, n i = 1))
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hΦ : PreservesMutualStrongBJ Φ)
    {T : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ} (hT : ¬ IsUnit T) :
    ¬ IsUnit (Φ T) := by
  let N : ℕ := ∑ i : Fin k, n i
  have hpos : ∀ i : Fin k, 1 ≤ n i := fun i ↦ NeZero.pos (n i)
  have hk_le_N : k ≤ N := by
    calc
      k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, n i := Finset.sum_le_sum fun i _ ↦ hpos i
  rcases le_or_gt 3 N with hN3 | hN_lt
  · exact not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_three_le hN3 hΦ hT
  · have hN_cases : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN_cases with hN0 | hN1 | hN2
    · have hk0 : k = 0 := by omega
      subst hk0
      exact False.elim (hT (isUnit_pi_matrix_iff.mpr fun i ↦ i.elim0))
    · have hk1 : k = 1 := by
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp [N] at hN1
        · omega
      subst hk1
      have hn0 : n 0 = 1 := by simpa [N] using hN1
      have hn_eq : n = fun _ : Fin 1 ↦ 1 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hn0
      subst hn_eq
      obtain ⟨i, hdet⟩ := not_isUnit_pi_matrix_iff_exists_det_eq_zero.mp hT
      have hT0 : T = 0 := by
        funext j
        ext r s
        rw [Fin.eq_zero j, Fin.eq_zero r, Fin.eq_zero s]
        rw [Fin.eq_zero i, det_fin_one] at hdet
        exact hdet
      rw [hT0, map_zero]
      exact not_isUnit_pi_matrix_iff_exists_det_eq_zero.mpr ⟨0, by simp⟩
    · have hk12 : k = 1 ∨ k = 2 := by
        rcases eq_or_ne k 0 with rfl | hk_ne
        · simp [N] at hN2
        · omega
      rcases hk12 with rfl | rfl
      · have hn0 : n 0 = 2 := by simpa [N] using hN2
        have hn_eq : n = fun _ : Fin 1 ↦ 2 := funext fun i ↦ by rw [Fin.eq_zero i]; exact hn0
        subst hn_eq
        let e := CStarAlgebra.piFinOneMatrixStarAlgEquiv 2
        let Φ' : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ :=
          e.toAddMonoidHom.comp (Φ.comp e.symm.toAddMonoidHom)
        have hΦ'_eq : (Φ' : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
            e.symm.symm ∘ Φ ∘ e.symm := rfl
        have hΦ'_pres : PreservesMutualStrongBJ Φ' := by
          rw [hΦ'_eq]
          exact (preservesMutualStrongBJ_starAlgEquiv_conj_iff e.symm).mpr hΦ
        have heT : ¬ IsUnit (e T) := fun hu ↦ hT (by simpa using hu.map e.symm)
        have hnot_unit := not_isUnit_of_preservesMutualStrongBJ_matrix_fin_two hΦ'_pres heT
        intro hΦT
        have hΦ'_unit : IsUnit (Φ' (e T)) := by
          change IsUnit (e (Φ (e.symm (e T))))
          rw [e.symm_apply_apply]
          exact hΦT.map e
        exact hnot_unit hΦ'_unit
      · exfalso
        apply hnotCC
        have hsum2 : n 0 + n 1 = 2 := by simpa [N, Fin.sum_univ_two] using hN2
        have h0 : 1 ≤ n 0 := hpos 0
        have h1 : 1 ≤ n 1 := hpos 1
        refine ⟨rfl, fun i ↦ ?_⟩
        fin_cases i <;> dsimp at * <;> omega

/-- Equivalent formulation of `not_isUnit_of_preservesMutualStrongBJ_pi_matrix` assuming
that the block matrix product is not $*$-isomorphic to `ℂ × ℂ`. -/
theorem not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_isEmpty {k : ℕ} {n : Fin k → ℕ}
    [∀ i, NeZero (n i)]
    (hCC : IsEmpty ((∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ)))
    {Φ : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)}
    (hΦ : PreservesMutualStrongBJ Φ)
    {T : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ} (hT : ¬ IsUnit T) :
    ¬ IsUnit (Φ T) :=
  not_isUnit_of_preservesMutualStrongBJ_pi_matrix
    (isEmpty_pi_matrix_starAlgEquiv_prod_complex_iff.mp hCC) hΦ hT

end SingularityReduction

open scoped Matrix.Norms.L2Operator

/-! ### Abstract $C^*$-Algebra Reduction and $\mathbb{C} \times \mathbb{C}$ Counterexample -/

section SingularityAndCounterexample

/-- On any finite-dimensional complex $C^*$-algebra `A` not $*$-isomorphic to `ℂ × ℂ`, every
additive map preserving mutual strong Birkhoff--James orthogonality sends singular elements to
singular elements. -/
theorem not_isUnit_of_preservesMutualStrongBJ {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (hCC : IsEmpty (A ≃⋆ₐ[ℂ] (ℂ × ℂ))) {Φ : A →+ A}
    (hΦ : PreservesMutualStrongBJ Φ) {a : A} (ha : ¬ IsUnit a) :
    ¬ IsUnit (Φ a) := by
  obtain ⟨k, n, hn, ⟨ψ⟩⟩ := exists_starAlgEquiv_pi_matrix (A := A)
  have hCC_pi : IsEmpty ((∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃⋆ₐ[ℂ] (ℂ × ℂ)) :=
    ⟨fun e ↦ hCC.false (ψ.trans e)⟩
  let Φ' : (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) →+
      (∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ) :=
    ψ.toAddMonoidHom.comp (Φ.comp ψ.symm.toAddMonoidHom)
  have hΦ'_eq : (Φ' : (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) →
      (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) = ψ.symm.symm ∘ Φ ∘ ψ.symm := rfl
  have hΦ'_pres : PreservesMutualStrongBJ Φ' := by
    rw [hΦ'_eq]
    exact (preservesMutualStrongBJ_starAlgEquiv_conj_iff ψ.symm).mpr hΦ
  have hψa : ¬ IsUnit (ψ a) := fun hu ↦ ha (by simpa using hu.map ψ.symm)
  have hnot := not_isUnit_of_preservesMutualStrongBJ_pi_matrix_of_isEmpty
    hCC_pi hΦ'_pres hψa
  intro hΦa
  have hΦ'_unit : IsUnit (Φ' (ψ a)) := by
    change IsUnit (ψ (Φ (ψ.symm (ψ a))))
    rw [ψ.symm_apply_apply]
    exact hΦa.map ψ
  exact hnot hΦ'_unit

/-- The diagonal projection `p ↦ (p.1, p.1)` on `ℂ × ℂ` preserves mutual strong Birkhoff--James
orthogonality. -/
theorem preservesMutualStrongBJ_fst_diag_prod_complex :
    PreservesMutualStrongBJ (fun p : ℂ × ℂ ↦ (p.1, p.1)) := by
  rw [preservesMutualStrongBJ_iff]
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  by_cases hx₁ : x₁ = 0
  · subst hx₁
    exact isMutualStrongBirkhoffOrthogonal_zero_left (y₁, y₁)
  · by_cases hy₁ : y₁ = 0
    · subst hy₁
      exact isMutualStrongBirkhoffOrthogonal_zero_right (x₁, x₁)
    · exfalso
      rw [isMutualStrongBirkhoffOrthogonal_prod_iff] at hxy
      simp only [isStrongBirkhoffOrthogonal_complex_iff, hx₁, hy₁, false_or, and_false,
        false_or] at hxy
      rcases hxy with ⟨⟨hx_le, hx₂_or⟩, ⟨hy_le, _⟩⟩
      rcases hx₂_or with hx₂0 | hy₂0
      · have : ‖x₁‖ ≤ 0 := by simpa [hx₂0] using hx_le
        exact hx₁ (norm_le_zero_iff.mp this)
      · have : ‖y₁‖ ≤ 0 := by simpa [hy₂0] using hy_le
        exact hy₁ (norm_le_zero_iff.mp this)

/-- There exists a `ℂ`-linear map `Φ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ` (namely `p ↦ (p.1, p.1)`) that
preserves mutual strong Birkhoff--James orthogonality while mapping the singular element `(1, 0)`
to a unit. -/
theorem exists_linearMap_prod_complex_preservesMutualStrongBJ_not_mapsTo_singular :
    ∃ Φ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ,
      PreservesMutualStrongBJ Φ ∧
        ¬ IsUnit ((1 : ℂ), (0 : ℂ)) ∧
        IsUnit (Φ (1, 0)) := by
  refine ⟨(LinearMap.fst ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ),
    preservesMutualStrongBJ_fst_diag_prod_complex, ?_, ?_⟩
  · rw [Prod.isUnit_iff]
    rintro ⟨_, h0⟩
    exact not_isUnit_zero h0
  · change IsUnit ((1 : ℂ), (1 : ℂ))
    exact isUnit_one

end SingularityAndCounterexample

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

/-! ### Elimination of Transposition and Left-Multiplier / Automorphism Structure -/

section SingleBlockLeftAndSigma

private lemma mulVec_ne_zero_of_isUnit {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : IsUnit P) {x : Fin m → ℂ} (hx : x ≠ 0) :
    P *ᵥ x ≠ 0 := by
  obtain ⟨u, rfl⟩ := hP
  intro h0
  apply hx
  have hinv := congrArg ((↑u⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ ·) h0
  simpa [mulVec_mulVec] using hinv

private lemma exists_pos_smul_unitary_of_conjTranspose_mul_self_eq_smul_one {m : ℕ} [NeZero m]
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) {c : ℂ} (h : Pᴴ * P = c • 1) :
    ∃ (μ : ℝ) (U : unitary (Matrix (Fin m) (Fin m) ℂ)),
      0 < μ ∧ P = μ • (U : Matrix (Fin m) (Fin m) ℂ) := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have h00 : (Pᴴ * P) i₀ i₀ = c := by
    simpa using congrFun (congrFun h i₀) i₀
  let s : ℝ := ∑ k : Fin m, ‖P k i₀‖ ^ 2
  have hc_eq : c = (s : ℂ) := by
    rw [← h00, Matrix.mul_apply]
    simp only [conjTranspose_apply, s, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hc0 : c = 0 := by simp [hc_eq, hs0]
    have hPP0 : Pᴴ * P = 0 := by simpa [hc0] using h
    have : Nonempty (Fin m) := ⟨i₀⟩
    have hdet : (Pᴴ * P).det = 0 := by rw [hPP0, det_zero]
    rw [det_mul, det_conjTranspose, mul_eq_zero, star_eq_zero] at hdet
    have hdet_ne : P.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det P).mp hP)
    exact hdet.elim hdet_ne hdet_ne
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg hs_ne.symm
  let μ : ℝ := Real.sqrt s
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hs_pos
  have hμ_sq : μ * μ = s := Real.mul_self_sqrt hs_pos.le
  let U₀ : Matrix (Fin m) (Fin m) ℂ := μ⁻¹ • P
  have hU₀_coe : U₀ = ((μ⁻¹ : ℝ) : ℂ) • P := by
    ext r t
    simp [U₀, Complex.real_smul]
  have hU₀_mul : U₀ᴴ * U₀ = 1 := by
    rw [hU₀_coe, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, hc_eq]
    have hscalar : ((μ⁻¹ : ℝ) : ℂ) * ((μ⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
      rw [← hμ_sq]
      push_cast
      have hμ_c : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      field_simp [hμ_c]
    rw [hscalar, one_smul]
  have hU₀_mem : U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) :=
    Unitary.mem_iff.mpr ⟨hU₀_mul, mul_eq_one_comm.mp hU₀_mul⟩
  refine ⟨μ, ⟨U₀, hU₀_mem⟩, hμ_pos, ?_⟩
  dsimp [U₀]
  rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]

private lemma map_ketBra {n : Type*} (σ : ℂ →+* ℂ) (x y : n → ℂ) :
    (ketBra x y).map σ = ketBra (σ ∘ x) (star ∘ σ ∘ star ∘ y) := by
  ext i j
  simp

private lemma transpose_map_ketBra {n : Type*} (σ : ℂ →+* ℂ) (x y : n → ℂ) :
    ((ketBra x y)ᵀ).map σ = ketBra (σ ∘ star ∘ y) (star ∘ σ ∘ x) := by
  ext i j
  simp [mul_comm]

private lemma conj_dotProduct_mulVec {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ)
    (u v : Fin m → ℂ) :
    star (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = star u ⬝ᵥ ((Pᴴ * P) *ᵥ v) := by
  have hLHS : star (P *ᵥ u) ⬝ᵥ (P *ᵥ v) =
      ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin m, star (u k) * star (P j k) * P j i * v i := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hRHS : star u ⬝ᵥ ((Pᴴ * P) *ᵥ v) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, star (u k) * star (P j k) * P j i * v i := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS, hRHS, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

private lemma proj_comm_conjTranspose_mul_self_of_transpose_preserver {m : ℕ}
    {σ : ℂ →+* ℂ} {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦ P * Aᵀ.map σ * Q))
    {x y : Fin m → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy_dot : star y ⬝ᵥ x = 1)
    (hET : (ketBra x y)ᵀ.map σ = ketBra x y) (hE_sa : (ketBra x y)ᴴ = ketBra x y) :
    ketBra x y * (Pᴴ * P) = ketBra x y * (Pᴴ * P) * ketBra x y := by
  let E : Matrix (Fin m) (Fin m) ℂ := ketBra x y
  have hE_sa' : Eᴴ = E := hE_sa
  have hE_idem : E * E = E := by
    dsimp [E]
    rw [ketBra_mul_ketBra, hxy_dot, one_smul]
  have hE_orth : Eᴴ * (1 - E) = 0 := by
    rw [hE_sa', mul_sub, mul_one, hE_idem, sub_self]
  have hmut : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal E (1 - E) :=
    isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero hE_orth
  have himg := preservesMutualStrongBJ_iff.mp hΦ hmut
  have h1ET : (1 - E)ᵀ.map σ = 1 - E := by
    rw [transpose_sub, transpose_one, Matrix.map_sub _ (map_sub σ),
      Matrix.map_one σ (map_zero σ) (map_one σ), hET]
  rw [hET, h1ET] at himg
  have hPEQ_ket : P * E * Q = ketBra (P *ᵥ x) (Qᴴ *ᵥ y) := by
    dsimp [E]
    rw [mul_ketBra, ketBra_mul]
  have hQ_star : IsUnit Qᴴ := by
    rw [← star_eq_conjTranspose]
    exact hQ.star
  have hPx_ne : P *ᵥ x ≠ 0 := mulVec_ne_zero_of_isUnit hP hx
  have hQy_ne : Qᴴ *ᵥ y ≠ 0 := mulVec_ne_zero_of_isUnit hQ_star hy
  have hPEQ_rk : (P * E * Q).rank = 1 := by
    rw [hPEQ_ket]
    exact rank_ketBra_eq_one hPx_ne hQy_ne
  have hzero : (P * E * Q)ᴴ * (P * (1 - E) * Q) = 0 :=
    (isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one hPEQ_rk).mp
      himg
  have hsimp : Qᴴ * (E * (Pᴴ * P) * (1 - E)) * Q = 0 := by
    simpa only [conjTranspose_mul, hE_sa', Matrix.mul_assoc] using hzero
  obtain ⟨uQ, rfl⟩ := hQ
  obtain ⟨uQs, huQs⟩ := hQ_star
  have hmid : E * (Pᴴ * P) * (1 - E) = 0 := by
    have h1 := congrArg
      (fun M ↦ (↑uQs⁻¹ : Matrix (Fin m) (Fin m) ℂ) * M * (↑uQ⁻¹ : Matrix (Fin m) (Fin m) ℂ))
      hsimp
    rw [← huQs] at h1
    simpa [Matrix.mul_assoc] using h1
  have hsub : E * (Pᴴ * P) - E * (Pᴴ * P) * E = 0 := by
    simpa [mul_sub, mul_one, Matrix.mul_assoc] using hmid
  exact sub_eq_zero.mp hsub

private lemma conjTranspose_mul_self_eq_smul_one_of_transpose_preserver {m : ℕ} (hm : 2 ≤ m)
    {σ : ℂ →+* ℂ} {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦ P * Aᵀ.map σ * Q)) :
    ∃ (μ : ℝ) (U : unitary (Matrix (Fin m) (Fin m) ℂ)),
      0 < μ ∧ P = μ • (U : Matrix (Fin m) (Fin m) ℂ) := by
  have : NeZero m := ⟨by omega⟩
  let H : Matrix (Fin m) (Fin m) ℂ := Pᴴ * P
  have hcomm_single : ∀ i : Fin m,
      ketBra (Pi.single i 1) (Pi.single i 1) * H =
        ketBra (Pi.single i 1) (Pi.single i 1) * H *
          ketBra (Pi.single i 1) (Pi.single i 1) := by
    intro i
    let e : Fin m → ℂ := Pi.single i 1
    have he_ne : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h i
    have he_star : star e = e := by ext r; simp [e, Pi.single_apply]
    have he_σ : σ ∘ e = e := by ext r; simp [e, Pi.single_apply]
    have hET : (ketBra e e)ᵀ.map σ = ketBra e e := by
      rw [transpose_map_ketBra]
      have h1 : σ ∘ star ∘ e = e := by change σ ∘ (star e) = e; rw [he_star, he_σ]
      have h2 : star ∘ σ ∘ e = e := by change star (σ ∘ e) = e; rw [he_σ, he_star]
      rw [h1, h2]
    exact proj_comm_conjTranspose_mul_self_of_transpose_preserver hP hQ hΦ he_ne he_ne
      (by simp) hET (ketBra_conjTranspose e e)
  have hH_diag : ∀ i j : Fin m, i ≠ j → H i j = 0 := by
    intro i j hij
    have hmat := congrFun (congrFun (hcomm_single i) i) j
    have hL : (ketBra (Pi.single i (1 : ℂ)) (Pi.single i 1) * H) i j = H i j := by
      simp [Matrix.mul_apply, Pi.single_apply]
    have hR : (ketBra (Pi.single i (1 : ℂ)) (Pi.single i 1) * H *
        ketBra (Pi.single i 1) (Pi.single i 1)) i j = 0 := by
      simp [Matrix.mul_apply, Pi.single_apply, hij.symm]
    exact hL.symm.trans (hmat.trans hR)
  let i₀ : Fin m := ⟨0, by omega⟩
  have hH_eq_diag : ∀ k : Fin m, H k k = H i₀ i₀ := by
    intro k
    rcases eq_or_ne k i₀ with rfl | hk
    · rfl
    · let u : Fin m → ℂ := Pi.single i₀ 1 + Pi.single k 1
      let v : Fin m → ℂ := (2⁻¹ : ℂ) • u
      have hu_i₀ : u i₀ = 1 := by simp [u, Pi.single_eq_of_ne hk.symm]
      have hu_k : u k = 1 := by simp [u, Pi.single_eq_of_ne hk]
      have hv_i₀ : v i₀ = 2⁻¹ := by simp [v, hu_i₀]
      have hv_k : v k = 2⁻¹ := by simp [v, hu_k]
      have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (hu_i₀.symm.trans (congrFun h0 i₀))
      have hv_ne : v ≠ 0 := smul_ne_zero (inv_ne_zero two_ne_zero) hu_ne
      have hu_star : ∀ r : Fin m, star (u r) = u r := fun r ↦ by simp [u, Pi.single_apply]
      have hv_star : ∀ r : Fin m, star (v r) = v r := fun r ↦ by
        change star ((2⁻¹ : ℂ) * u r) = (2⁻¹ : ℂ) * u r
        have h2s : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
        rw [star_mul, h2s, hu_star r, mul_comm]
      have hu_σ : ∀ r : Fin m, σ (u r) = u r := fun r ↦ by
        simp only [u, Pi.add_apply, map_add, Pi.single_apply]; split_ifs <;> simp
      have hv_σ : ∀ r : Fin m, σ (v r) = v r := fun r ↦ by
        change σ ((2⁻¹ : ℂ) * u r) = (2⁻¹ : ℂ) * u r
        have h2 : σ (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by rw [map_inv₀]; simpa using map_natCast σ 2
        rw [map_mul, h2, hu_σ r]
      have hv_dot : star v ⬝ᵥ u = 1 := by
        simp only [dotProduct]
        rw [Finset.sum_eq_add i₀ k hk.symm]
        · rw [Pi.star_apply, hv_star i₀, Pi.star_apply, hv_star k, hv_i₀, hu_i₀, hv_k, hu_k]
          norm_num
        · intro r _ ⟨hr₀, hrk⟩
          have hur : u r = 0 := by simp [u, Pi.single_eq_of_ne hr₀, Pi.single_eq_of_ne hrk]
          simp [hur]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hET : (ketBra u v)ᵀ.map σ = ketBra u v := by
        rw [transpose_map_ketBra]; ext r s
        simp only [ketBra_apply, Function.comp_apply, hv_star r, hv_σ r, hu_σ s, hu_star s,
          hv_star s]
        change ((2⁻¹ : ℂ) * u r) * u s = u r * ((2⁻¹ : ℂ) * u s); ring
      have hE_sa : (ketBra u v)ᴴ = ketBra u v := by
        ext r s; simp only [ketBra_conjTranspose, ketBra_apply, hu_star s, hv_star s]
        change ((2⁻¹ : ℂ) * u r) * u s = u r * ((2⁻¹ : ℂ) * u s); ring
      have h0k := congrFun (congrFun
        (proj_comm_conjTranspose_mul_self_of_transpose_preserver hP hQ hΦ
          hu_ne hv_ne hv_dot hET hE_sa) i₀) k
      have hL : (ketBra u v * H) i₀ k = (2⁻¹ : ℂ) * H k k := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · rw [ketBra_apply, hu_i₀, hv_star k, hv_k, one_mul]
        · intro r _ hrk; rw [hH_diag r k hrk, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hHu_sum : ∑ r : Fin m, ∑ s : Fin m, v r * H r s * u s =
          (2⁻¹ : ℂ) * (H i₀ i₀ + H k k) := by
        have hinner : ∀ r : Fin m, ∑ s : Fin m, v r * H r s * u s = v r * (H r i₀ + H r k) := by
          intro r
          have hmul : ∀ s : Fin m, v r * H r s * u s = v r * (H r s * u s) :=
            fun _ ↦ mul_assoc _ _ _
          simp_rw [hmul, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_eq_add i₀ k hk.symm]
          · rw [hu_i₀, hu_k, mul_one, mul_one]
          · intro s _ ⟨hs₀, hsk⟩
            have hus : u s = 0 := by simp [u, Pi.single_eq_of_ne hs₀, Pi.single_eq_of_ne hsk]
            rw [hus, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        simp_rw [hinner]; rw [Finset.sum_eq_add i₀ k hk.symm]
        · rw [hv_i₀, hv_k, hH_diag i₀ k hk.symm, hH_diag k i₀ hk, add_zero, zero_add, ← mul_add]
        · intro r _ ⟨hr₀, hrk⟩
          have hvr0 : v r = 0 := by simp [v, u, Pi.single_eq_of_ne hr₀, Pi.single_eq_of_ne hrk]
          rw [hvr0, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hR : (ketBra u v * H * ketBra u v) i₀ k = (4⁻¹ : ℂ) * (H i₀ i₀ + H k k) := by
        simp only [Matrix.mul_apply, ketBra_apply, Finset.sum_mul]
        have hrew : ∑ x : Fin m, ∑ x_1 : Fin m,
            u i₀ * star (v x_1) * H x_1 x * (u x * star (v k)) =
            (u i₀ * star (v k)) * ∑ r : Fin m, ∑ s : Fin m, v r * H r s * u s := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by rw [hv_star r]; ring
        rw [hrew, hu_i₀, hv_star k, hv_k, hHu_sum]; ring
      have heq := hL.symm.trans (h0k.trans hR)
      linear_combination (4 : ℂ) * heq
  have hH_smul : Pᴴ * P = H i₀ i₀ • 1 := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp [H, hH_eq_diag r]
    · simp [H, hrs, hH_diag r s hrs]
  exact exists_pos_smul_unitary_of_conjTranspose_mul_self_eq_smul_one hP hH_smul

/-- On `Matrix (Fin m) (Fin m) ℂ` with `2 ≤ m`, no map of the transposed form
`A ↦ P * Aᵀ.map σ * Q` with invertible `P, Q` and ring endomorphism `σ : ℂ →+* ℂ` preserves
mutual strong Birkhoff--James orthogonality. -/
theorem not_preservesMutualStrongBJ_mul_transpose_map_mul {m : ℕ} (hm : 2 ≤ m) (σ : ℂ →+* ℂ)
    {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P) (hQ : IsUnit Q) :
    ¬ PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦ P * Aᵀ.map σ * Q) := by
  intro hΦ
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨μ, U, hμ, hP_eq⟩ :=
    conjTranspose_mul_self_eq_smul_one_of_transpose_preserver hm hP hQ hΦ
  have hΦ₁ : PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦
        μ • ((U : Matrix (Fin m) (Fin m) ℂ) * (Aᵀ.map σ * Q))) := by
    have hfun : (fun A : Matrix (Fin m) (Fin m) ℂ ↦
        μ • ((U : Matrix (Fin m) (Fin m) ℂ) * (Aᵀ.map σ * Q))) =
        (fun A : Matrix (Fin m) (Fin m) ℂ ↦ P * Aᵀ.map σ * Q) := by
      funext A
      rw [hP_eq, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc]
    rwa [hfun]
  have hΨ : PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦ Aᵀ.map σ * Q) :=
    (preservesMutualStrongBJ_unitary_mul_left_iff U).mp
      ((preservesMutualStrongBJ_smul_pos_iff hμ).mp hΦ₁)
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let e₀ : Fin m → ℂ := Pi.single i₀ 1
  let e₁ : Fin m → ℂ := Pi.single i₁ 1
  let A₀ : Matrix (Fin m) (Fin m) ℂ := ketBra e₀ e₀
  let B₀ : Matrix (Fin m) (Fin m) ℂ := ketBra e₁ (e₀ + e₁)
  have hAB_orth : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A₀ B₀ := by
    refine isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero ?_
    have hdot : star e₀ ⬝ᵥ e₁ = 0 := by simp [e₀, e₁, hi₀₁.symm]
    simp [A₀, B₀, hdot]
  have hΨ_orth := preservesMutualStrongBJ_iff.mp hΨ hAB_orth
  have hA₀T : A₀ᵀ.map σ = ketBra e₀ e₀ := by
    dsimp [A₀]; rw [transpose_map_ketBra]
    congr 1 <;> (ext r; simp only [e₀, Function.comp_apply, Pi.single_apply]; split_ifs <;> simp)
  have hB₀T : B₀ᵀ.map σ = ketBra (e₀ + e₁) e₁ := by
    dsimp [B₀]; rw [transpose_map_ketBra]; congr 1
    · ext r
      simp only [e₀, e₁, Function.comp_apply, Pi.add_apply, star_add, map_add, Pi.single_apply]
      split_ifs <;> simp
    · ext r; simp only [e₁, Function.comp_apply, Pi.single_apply]; split_ifs <;> simp
  rw [hA₀T, hB₀T] at hΨ_orth
  have hQ_star : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h i₀
  have hA₀Q_rk : (ketBra e₀ e₀ * Q).rank = 1 := by
    rw [ketBra_mul]; exact rank_ketBra_eq_one he₀_ne (mulVec_ne_zero_of_isUnit hQ_star he₀_ne)
  have hprod0 : (ketBra e₀ e₀ * Q)ᴴ * (ketBra (e₀ + e₁) e₁ * Q) = 0 :=
    (isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one hA₀Q_rk).mp
      hΨ_orth
  rw [ketBra_mul, ketBra_mul, ketBra_conjTranspose, ketBra_mul_ketBra] at hprod0
  have hdot1 : star e₀ ⬝ᵥ (e₀ + e₁) = 1 := by simp [e₀, e₁, dotProduct_add, hi₀₁.symm]
  rw [hdot1, one_smul] at hprod0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h i₁
  rcases ketBra_eq_zero_iff _ _ |>.mp hprod0 with hQe₀ | hQe₁
  · exact mulVec_ne_zero_of_isUnit hQ_star he₀_ne hQe₀
  · exact mulVec_ne_zero_of_isUnit hQ_star he₁_ne hQe₁

private lemma ringHom_complex_eq_id_or_starRingEnd {σ : ℂ →+* ℂ}
    (hconj : ∀ z : ℂ, σ (star z) = star (σ z)) :
    σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ := by
  have hreal_im : ∀ r : ℝ, (σ (r : ℂ)).im = 0 := by
    intro r
    have hst : star (σ (r : ℂ)) = σ (r : ℂ) := by
      rw [← hconj (r : ℂ), Complex.star_def, Complex.conj_ofReal]
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hreal_coe : ∀ r : ℝ, (((σ (r : ℂ)).re : ℝ) : ℂ) = σ (r : ℂ) := fun r ↦
    Complex.ext rfl (by simp [hreal_im r])
  let f : ℝ →+* ℝ :=
    { toFun := fun r ↦ (σ (r : ℂ)).re
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun r s ↦ by push_cast; rw [map_add]; rfl
      map_mul' := fun r s ↦ by
        push_cast
        rw [map_mul, ← hreal_coe r, ← hreal_coe s]
        norm_cast }
  have hσ_real : ∀ r : ℝ, σ (r : ℂ) = (r : ℂ) := fun r ↦ by
    rw [← hreal_coe r]
    congr 1
    exact Real.ringHom_apply f r
  have hI_sq : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
    calc
      (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I)
          = σ Complex.I ^ 2 - Complex.I ^ 2 := by ring
      _ = σ (Complex.I ^ 2) - Complex.I ^ 2 := by rw [map_pow]
      _ = 0 := by simp [Complex.I_sq]
  rcases mul_eq_zero.mp hI_sq with hI_pos | hI_neg
  · left
    have hI : σ Complex.I = Complex.I := sub_eq_zero.mp hI_pos
    ext z
    rw [← Complex.re_add_im z, map_add, map_mul, hσ_real z.re, hσ_real z.im, hI,
      RingHom.id_apply, Complex.re_add_im]
  · right
    have hI : σ Complex.I = -Complex.I := add_eq_zero_iff_eq_neg.mp hI_neg
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hσ_real z.re, hσ_real z.im, hI]
    apply Complex.ext <;> simp

/-- For `2 ≤ m`, invertible `P, Q : Matrix (Fin m) (Fin m) ℂ`, and a ring endomorphism
`σ : ℂ →+* ℂ`, if `A ↦ P * A.map σ * Q` preserves mutual strong Birkhoff--James orthogonality,
then `σ` is either the identity or complex conjugation and `P` is a positive real multiple of a
unitary matrix. -/
theorem eq_id_or_starRingEnd_and_exists_smul_unitary_of_preservesMutualStrongBJ {m : ℕ}
    (hm : 2 ≤ m) {σ : ℂ →+* ℂ} {P Q : Matrix (Fin m) (Fin m) ℂ} (hP : IsUnit P)
    (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ
      (fun A : Matrix (Fin m) (Fin m) ℂ ↦ P * A.map σ * Q)) :
    (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧
      ∃ (c : ℝ) (U : unitary (Matrix (Fin m) (Fin m) ℂ)),
        0 < c ∧ P = c • (U : Matrix (Fin m) (Fin m) ℂ) := by
  have : NeZero m := ⟨by omega⟩
  let H : Matrix (Fin m) (Fin m) ℂ := Pᴴ * P
  have hquad : ∀ (l j : Fin m), l ≠ j → ∀ z : ℂ,
      σ (star z) * H l l - H l j + star (σ z) * σ (star z) * H j l -
        star (σ z) * H j j = 0 := by
    intro l j hlj z
    let el : Fin m → ℂ := Pi.single l 1
    let ej : Fin m → ℂ := Pi.single j 1
    let x₁ : Fin m → ℂ := el + z • ej
    let x₂ : Fin m → ℂ := star z • el - ej
    have hel_ne : el ≠ 0 := fun h ↦ by simpa [el] using congrFun h l
    have horth : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal
        (ketBra x₁ el) (ketBra x₂ el) := by
      refine isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero ?_
      rw [ketBra_conjTranspose, ketBra_mul_ketBra]
      have hdot : star x₁ ⬝ᵥ x₂ = 0 := by
        have hlj' : star el ⬝ᵥ ej = 0 := by simp [el, ej, hlj.symm]
        have hjl' : star ej ⬝ᵥ el = 0 := by simp [el, ej, hlj]
        have hll : star el ⬝ᵥ el = 1 := by simp [el]
        have hjj : star ej ⬝ᵥ ej = 1 := by simp [ej]
        simp [x₁, x₂, star_add, star_smul, add_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, hll, hjj, hlj', hjl']
      rw [hdot, zero_smul]
    have himg := preservesMutualStrongBJ_iff.mp hΦ horth
    let u₁ : Fin m → ℂ := el + σ z • ej
    let u₂ : Fin m → ℂ := σ (star z) • el - ej
    have hmap₁ : (ketBra x₁ el).map σ = ketBra u₁ el := by
      rw [map_ketBra]; congr 1
      · ext r
        simp only [x₁, u₁, el, ej, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          map_add, map_mul, Pi.single_apply]; split_ifs <;> simp
      · ext r; simp only [el, Function.comp_apply, Pi.single_apply]; split_ifs <;> simp
    have hmap₂ : (ketBra x₂ el).map σ = ketBra u₂ el := by
      rw [map_ketBra]; congr 1
      · ext r
        simp only [x₂, u₂, el, ej, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          map_sub, map_mul, Pi.single_apply]; split_ifs <;> simp
      · ext r; simp only [el, Function.comp_apply, Pi.single_apply]; split_ifs <;> simp
    rw [hmap₁, hmap₂, mul_ketBra, ketBra_mul, mul_ketBra, ketBra_mul] at himg
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0
      have hl1 : u₁ l = 1 := by simp [u₁, el, ej, Pi.single_eq_of_ne hlj]
      exact one_ne_zero (hl1.symm.trans (congrFun h0 l))
    have hQ_star : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
    have hQel_ne : Qᴴ *ᵥ el ≠ 0 := mulVec_ne_zero_of_isUnit hQ_star hel_ne
    have hrk : (ketBra (P *ᵥ u₁) (Qᴴ *ᵥ el)).rank = 1 :=
      rank_ketBra_eq_one (mulVec_ne_zero_of_isUnit hP hu₁_ne) hQel_ne
    have hzero :=
      (isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one hrk).mp himg
    rw [ketBra_conjTranspose, ketBra_mul_ketBra] at hzero
    have hQket_ne : ketBra (Qᴴ *ᵥ el) (Qᴴ *ᵥ el) ≠ 0 := by simp [ketBra_eq_zero_iff, hQel_ne]
    have hdot0 : star (P *ᵥ u₁) ⬝ᵥ (P *ᵥ u₂) = 0 :=
      (smul_eq_zero.mp hzero).resolve_right hQket_ne
    rw [conj_dotProduct_mulVec] at hdot0
    have hel_Hv : ∀ w : Fin m → ℂ, star el ⬝ᵥ w = w l := fun w ↦ by simp [el]
    have hej_Hv : ∀ w : Fin m → ℂ, star ej ⬝ᵥ w = w j := fun w ↦ by simp [ej]
    have hH_el : ∀ r : Fin m, (H *ᵥ el) r = H r l := fun r ↦ by simp [el, mulVec_single]
    have hH_ej : ∀ r : Fin m, (H *ᵥ ej) r = H r j := fun r ↦ by simp [ej, mulVec_single]
    have hexp : star u₁ ⬝ᵥ (H *ᵥ u₂) =
        σ (star z) * H l l - H l j + star (σ z) * σ (star z) * H j l - star (σ z) * H j j := by
      simp only [u₁, u₂, star_add, star_smul, mulVec_sub, mulVec_smul, add_dotProduct,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, hel_Hv, hej_Hv, hH_el, hH_ej, smul_eq_mul]
      ring
    exact hexp.symm.trans hdot0
  have hH_off : ∀ l j : Fin m, l ≠ j → H l j = 0 := fun l j hlj ↦ by
    simpa using hquad l j hlj 0
  let i₀ : Fin m := ⟨0, by omega⟩
  have hH_diag : ∀ k : Fin m, H k k = H i₀ i₀ := fun k ↦ by
    rcases eq_or_ne k i₀ with rfl | hk
    · rfl
    · have h1 := hquad k i₀ hk 1
      simpa [hH_off k i₀ hk, hH_off i₀ k hk.symm, sub_eq_zero] using h1
  have hH_smul : Pᴴ * P = H i₀ i₀ • 1 := by
    ext r s; by_cases hrs : r = s
    · subst hrs; simp [H, hH_diag r]
    · simp [H, hrs, hH_off r s hrs]
  obtain ⟨c, U, hc_pos, hP_eq⟩ :=
    exists_pos_smul_unitary_of_conjTranspose_mul_self_eq_smul_one hP hH_smul
  have hH00_ne : H i₀ i₀ ≠ 0 := by
    have : Nonempty (Fin m) := ⟨i₀⟩
    have hdet : (Pᴴ * P).det ≠ 0 := by
      rw [det_mul, det_conjTranspose]
      have hp_ne : P.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det P).mp hP)
      exact mul_ne_zero (star_ne_zero.mpr hp_ne) hp_ne
    intro h0; rw [hH_smul, h0, zero_smul, det_zero] at hdet; exact hdet rfl
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hconj : ∀ z : ℂ, σ (star z) = star (σ z) := fun z ↦ by
    have hz := hquad i₀ i₁ hi₀₁ z
    rw [hH_off i₀ i₁ hi₀₁, hH_off i₁ i₀ hi₀₁.symm, hH_diag i₁] at hz
    have hsub : (σ (star z) - star (σ z)) * H i₀ i₀ = 0 := by linear_combination hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hH00_ne)
  exact ⟨ringHom_complex_eq_id_or_starRingEnd hconj, c, U, hc_pos, hP_eq⟩

end SingleBlockLeftAndSigma

/-! ### Preservation of Strong Birkhoff--James Orthogonality by `blockDagger` -/

section BlockDaggerPreserver

@[simp]
theorem isStrongBirkhoffOrthogonal_blockDagger_iff {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k))
    {A B : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ} :
    CStarAlgebra.IsStrongBirkhoffOrthogonal (blockDagger J A) (blockDagger J B) ↔
      CStarAlgebra.IsStrongBirkhoffOrthogonal A B :=
  CStarAlgebra.isStrongBirkhoffOrthogonal_ringEquiv_iff (blockDagger J) (isometry_blockDagger J)

@[simp]
theorem isMutualStrongBirkhoffOrthogonal_blockDagger_iff {k : ℕ} {n : Fin k → ℕ}
    (J : Set (Fin k)) {A B : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ} :
    CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (blockDagger J A) (blockDagger J B) ↔
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B :=
  CStarAlgebra.isMutualStrongBirkhoffOrthogonal_ringEquiv_iff
    (blockDagger J) (isometry_blockDagger J)

/-- Coordinatewise block conjugation `blockDagger J` preserves strong Birkhoff--James
orthogonality on `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ`. -/
theorem preservesStrongBJ_blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    PreservesStrongBJ (blockDagger (n := n) J) :=
  preservesStrongBJ_ringEquiv (blockDagger J) (isometry_blockDagger J)

/-- Coordinatewise block conjugation `blockDagger J` preserves mutual strong
Birkhoff--James orthogonality on `∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ℂ`. -/
theorem preservesMutualStrongBJ_blockDagger {k : ℕ} {n : Fin k → ℕ} (J : Set (Fin k)) :
    PreservesMutualStrongBJ (blockDagger (n := n) J) :=
  preservesMutualStrongBJ_ringEquiv (blockDagger J) (isometry_blockDagger J)

end BlockDaggerPreserver

/-! ### Single-Block Right Multipliers (`m ≥ 3` and `m = 2`) -/

section SingleBlockRightMultiplier

private lemma norm_sq_two_ortho_le {m : ℕ} {u w : EuclideanSpace ℂ (Fin m)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℂ = 0) (x : EuclideanSpace ℂ (Fin m)) :
    ‖⟪u, x⟫_ℂ‖ ^ 2 + ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let a : ℂ := ⟪u, x⟫_ℂ
  let b : ℂ := ⟪w, x⟫_ℂ
  let y : EuclideanSpace ℂ (Fin m) := x - (a • u + b • w)
  have huu : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hww : ⟪w, w⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hw]
  have hwu : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huw, map_zero]
  have huy : ⟪u, y⟫_ℂ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, huu, huw]
    simp [a]
  have hwy : ⟪w, y⟫_ℂ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hwu, hww]
    simp [b]
  have hp_orth : ⟪a • u + b • w, y⟫_ℂ = 0 := by
    simp [inner_add_left, inner_smul_left, huy, hwy]
  have huw_smul : ⟪a • u, b • w⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, huw]
  have hx_decomp : x = (a • u + b • w) + y := by simp [y]
  have hpyth₁ : ‖x‖ ^ 2 = ‖a • u + b • w‖ ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [hx_decomp]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • u + b • w) y hp_orth
  have hpyth₂ : ‖a • u + b • w‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • u) (b • w) huw_smul
    simpa [sq, norm_smul, hu, hw] using h
  linarith [sq_nonneg ‖y‖]

private lemma isStrongBirkhoffOrthogonal_two_ketBra {m : ℕ} {j₀ j₁ j₂ : Fin m}
    (hj₀₁ : j₀ ≠ j₁) (hj₀₂ : j₀ ≠ j₂) {u w : EuclideanSpace ℂ (Fin m)}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℂ = 0) :
    CStarAlgebra.IsStrongBirkhoffOrthogonal
      (ketBra (Pi.single j₀ 1) u.ofLp + ketBra (Pi.single j₂ 1) w.ofLp)
      (ketBra (Pi.single j₁ 1) u.ofLp + ketBra (Pi.single j₂ 1) w.ofLp) := by
  let M : Matrix (Fin m) (Fin m) ℂ :=
    ketBra (Pi.single j₀ 1) u.ofLp + ketBra (Pi.single j₂ 1) w.ofLp
  let N : Matrix (Fin m) (Fin m) ℂ :=
    ketBra (Pi.single j₁ 1) u.ofLp + ketBra (Pi.single j₂ 1) w.ofLp
  have hM_le : ‖M‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) M).opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hMx : ∀ r : Fin m, ((toEuclideanCLM (n := Fin m) (𝕜 := ℂ) M x).ofLp) r =
        (if r = j₀ then ⟪u, x⟫_ℂ else 0) + (if r = j₂ then ⟪w, x⟫_ℂ else 0) := by
      intro r
      rw [ofLp_toEuclideanCLM]
      simp only [M, add_mulVec, ketBra_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [dotProduct_comm _ x.ofLp, dotProduct_comm _ x.ofLp,
        ← EuclideanSpace.inner_eq_star_dotProduct, ← EuclideanSpace.inner_eq_star_dotProduct]
    have hsum : ∑ r : Fin m, ‖((toEuclideanCLM (n := Fin m) (𝕜 := ℂ) M x).ofLp) r‖ ^ 2 =
        ‖⟪u, x⟫_ℂ‖ ^ 2 + ‖⟪w, x⟫_ℂ‖ ^ 2 := by
      simp_rw [hMx]
      rw [Finset.sum_eq_add j₀ j₂ hj₀₂]
      · simp [hj₀₂, hj₀₂.symm]
      · intro r _ ⟨hr₀, hr₂⟩
        simp [hr₀, hr₂]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      · intro hnot; exact absurd (Finset.mem_univ j₂) hnot
    rw [hsum]
    exact norm_sq_two_ortho_le hu hw huw x
  rw [CStarAlgebra.isStrongBirkhoffOrthogonal_def]
  intro C
  have hu_dot : star u.ofLp ⬝ᵥ u.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have hwu_dot : star w.ofLp ⬝ᵥ u.ofLp = 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      ← inner_conj_symm, huw, map_zero]
  have hcoord : ((toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (M + N * C) u).ofLp) j₀ = 1 := by
    rw [ofLp_toEuclideanCLM, add_mulVec, ← mulVec_mulVec]
    have hM_u : (M *ᵥ u.ofLp) j₀ = 1 := by
      simp [M, add_mulVec, ketBra_mulVec, hu_dot, hwu_dot]
    have hNC_u : (N *ᵥ (C *ᵥ u.ofLp)) j₀ = 0 := by
      dsimp [N]
      rw [add_mulVec, ketBra_mulVec, ketBra_mulVec]
      simp [Pi.single_eq_of_ne hj₀₁, Pi.single_eq_of_ne hj₀₂]
    rw [Pi.add_apply, hM_u, hNC_u, add_zero]
  have h1_le : 1 ≤ ‖M + N * C‖ := by
    calc
      (1 : ℝ) = ‖((toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (M + N * C) u).ofLp) j₀‖ := by
        rw [hcoord, norm_one]
      _ ≤ ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (M + N * C) u‖ :=
        PiLp.norm_apply_le _ j₀
      _ ≤ ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (M + N * C)‖ * ‖u‖ :=
        (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (M + N * C)).le_opNorm u
      _ = ‖M + N * C‖ := by rw [hu, mul_one, l2_opNorm_toEuclideanCLM]
  exact hM_le.trans h1_le

private lemma norm_toEuclideanLin_conjTranspose_le_of_ortho {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A * Q))
    {u w : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℂ = 0) :
    ‖toEuclideanLin Qᴴ w‖ ≤ ‖toEuclideanLin Qᴴ u‖ := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg Fin.val h
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg Fin.val h
  let e₀ : Fin m → ℂ := Pi.single i₀ 1
  let e₁ : Fin m → ℂ := Pi.single i₁ 1
  let e₂ : Fin m → ℂ := Pi.single i₂ 1
  let A : Matrix (Fin m) (Fin m) ℂ := ketBra e₀ u.ofLp + ketBra e₂ w.ofLp
  let B : Matrix (Fin m) (Fin m) ℂ := ketBra e₁ u.ofLp + ketBra e₂ w.ofLp
  have hAB : CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B :=
    ⟨isStrongBirkhoffOrthogonal_two_ketBra hi₀₁ hi₀₂ hu hw huw,
      isStrongBirkhoffOrthogonal_two_ketBra hi₀₁.symm hi₁₂ hu hw huw⟩
  have hAQ_BQ : CStarAlgebra.IsStrongBirkhoffOrthogonal (A * Q) (B * Q) :=
    (preservesMutualStrongBJ_iff.mp hΦ hAB).1
  have : Nonempty (Fin m) := ⟨i₀⟩
  obtain ⟨z, hz_norm, hAQz_norm, hBQ_AQz⟩ :=
    (isStrongBirkhoffOrthogonal_iff_exists_unit_mulVec (A * Q) (B * Q)).mp hAQ_BQ
  let u' : Fin m → ℂ := Qᴴ *ᵥ u.ofLp
  let w' : Fin m → ℂ := Qᴴ *ᵥ w.ofLp
  have hAQ_eq : A * Q = ketBra e₀ u' + ketBra e₂ w' := by simp [A, u', w', add_mul, ketBra_mul]
  have hBQ_eq : B * Q = ketBra e₁ u' + ketBra e₂ w' := by simp [B, u', w', add_mul, ketBra_mul]
  have hw_ne : w.ofLp ≠ 0 := fun h0 ↦ by
    have hw0 : w = 0 := WithLp.ofLp_injective (p := 2) h0
    rw [hw0, norm_zero] at hw; norm_num at hw
  have hQ_star : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
  have hw'_ne : w' ≠ 0 := mulVec_ne_zero_of_isUnit hQ_star hw_ne
  have hzw'_zero : star w' ⬝ᵥ z.ofLp = 0 := by
    have hd₁₀ : star e₁ ⬝ᵥ e₀ = 0 := by simp [e₁, e₀, hi₀₁]
    have hd₁₂ : star e₁ ⬝ᵥ e₂ = 0 := by simp [e₁, e₂, hi₁₂.symm]
    have hd₂₀ : star e₂ ⬝ᵥ e₀ = 0 := by simp [e₂, e₀, hi₀₂]
    have hd₂₂ : star e₂ ⬝ᵥ e₂ = 1 := by simp [e₂]
    rw [hAQ_eq, hBQ_eq, conjTranspose_add, ketBra_conjTranspose, ketBra_conjTranspose,
      add_mulVec, ketBra_mulVec, ketBra_mulVec] at hBQ_AQz
    simp only [add_mulVec, ketBra_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hd₁₀, hd₁₂, hd₂₀, hd₂₂, mul_zero, mul_one, add_zero, zero_add, zero_smul] at hBQ_AQz
    exact (smul_eq_zero.mp hBQ_AQz).resolve_right hw'_ne
  have hAQz_single : toEuclideanLin (A * Q) z =
      (star u' ⬝ᵥ z.ofLp) • EuclideanSpace.single i₀ 1 := by
    apply WithLp.ofLp_injective
    change ((toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A * Q) z).ofLp) = _
    rw [ofLp_toEuclideanCLM, hAQ_eq, add_mulVec, ketBra_mulVec, ketBra_mulVec, hzw'_zero,
      zero_smul, add_zero]; rfl
  have hAQ_upper : ‖A * Q‖ ≤ ‖toEuclideanLin Qᴴ u‖ := by
    have he₀_unit : ‖(EuclideanSpace.single i₀ (1 : ℂ) : EuclideanSpace ℂ (Fin m))‖ = 1 := by simp
    rw [← hAQz_norm, hAQz_single, norm_smul, he₀_unit, mul_one, dotProduct_comm]
    have hu'_lp : u' = (toEuclideanLin Qᴴ u).ofLp := rfl
    rw [hu'_lp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hz_norm, mul_one])
  let f₂ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single i₂ 1
  have hf₂_norm : ‖f₂‖ = 1 := by simp [f₂]
  have hAQH_f₂ : toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A * Q)ᴴ f₂ = toEuclideanLin Qᴴ w := by
    apply WithLp.ofLp_injective
    rw [ofLp_toEuclideanCLM, hAQ_eq, conjTranspose_add, ketBra_conjTranspose,
      ketBra_conjTranspose, add_mulVec, ketBra_mulVec, ketBra_mulVec]
    have hd₀₂ : star e₀ ⬝ᵥ f₂.ofLp = 0 := by simp [e₀, f₂, hi₀₂.symm]
    have hd₂₂ : star e₂ ⬝ᵥ f₂.ofLp = 1 := by simp [e₂, f₂]
    rw [hd₀₂, hd₂₂, zero_smul, one_smul, zero_add]; rfl
  have hAQ_lower : ‖toEuclideanLin Qᴴ w‖ ≤ ‖A * Q‖ := by
    calc
      ‖toEuclideanLin Qᴴ w‖ = ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A * Q)ᴴ f₂‖ := by rw [hAQH_f₂]
      _ ≤ ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A * Q)ᴴ‖ * ‖f₂‖ :=
        (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A * Q)ᴴ).le_opNorm f₂
      _ = ‖A * Q‖ := by rw [hf₂_norm, mul_one, l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose]
  exact hAQ_lower.trans hAQ_upper

/-- For `3 ≤ m` and an invertible matrix `Q : Matrix (Fin m) (Fin m) ℂ`, if right multiplication
`A ↦ A * Q` preserves mutual strong Birkhoff--James orthogonality, then `Q` is a positive real
scalar multiple of a unitary matrix. -/
theorem exists_smul_unitary_of_preservesMutualStrongBJ_mul_right {m : ℕ} (hm : 3 ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : IsUnit Q)
    (hΦ : PreservesMutualStrongBJ (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A * Q)) :
    ∃ (μ : ℝ) (V : unitary (Matrix (Fin m) (Fin m) ℂ)),
      0 < μ ∧ Q = μ • (V : Matrix (Fin m) (Fin m) ℂ) := by
  classical
  have hortho_eq : ∀ {u w : EuclideanSpace ℂ (Fin m)},
      ‖u‖ = 1 → ‖w‖ = 1 → ⟪u, w⟫_ℂ = 0 →
        ‖toEuclideanLin Qᴴ u‖ = ‖toEuclideanLin Qᴴ w‖ := by
    intro u w hu hw huw
    have hwu : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huw, map_zero]
    exact le_antisymm
      (norm_toEuclideanLin_conjTranspose_le_of_ortho hm hQ hΦ hw hu hwu)
      (norm_toEuclideanLin_conjTranspose_le_of_ortho hm hQ hΦ hu hw huw)
  have hunit_const : ∀ {x y : EuclideanSpace ℂ (Fin m)},
      ‖x‖ = 1 → ‖y‖ = 1 → ‖toEuclideanLin Qᴴ x‖ = ‖toEuclideanLin Qᴴ y‖ := by
    intro x y hx hy
    let s : Finset (EuclideanSpace ℂ (Fin m)) := {x, y}
    let S : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := Submodule.span ℂ (s : Set _)
    have hS_le : Module.finrank ℂ S ≤ 2 := by
      calc
        Module.finrank ℂ S ≤ s.card := by
          simpa [S] using finrank_span_le_card (R := ℂ) (s : Set (EuclideanSpace ℂ (Fin m)))
        _ ≤ ({y} : Finset (EuclideanSpace ℂ (Fin m))).card + 1 := Finset.card_insert_le x {y}
        _ = 2 := by simp
    have hsum_dim : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = m := by
      simpa using S.finrank_add_finrank_orthogonal
    have hS_orth_ne : Sᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hsum_dim
      omega
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth_ne
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w : EuclideanSpace ℂ (Fin m) := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hw₀_pos.ne']
    have hw_mem : w ∈ Sᗮ := Sᗮ.smul_mem _ hw₀_mem
    have hxS : x ∈ S := Submodule.subset_span (by simp [s])
    have hyS : y ∈ S := Submodule.subset_span (by simp [s])
    have hxw : ⟪x, w⟫_ℂ = 0 := (Submodule.mem_orthogonal S w).mp hw_mem x hxS
    have hyw : ⟪y, w⟫_ℂ = 0 := (Submodule.mem_orthogonal S w).mp hw_mem y hyS
    exact (hortho_eq hx hw_norm hxw).trans (hortho_eq hy hw_norm hyw).symm
  let u₀ : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  let μ : ℝ := ‖toEuclideanLin Qᴴ u₀‖
  have hQ_star : IsUnit Qᴴ := by rw [← star_eq_conjTranspose]; exact hQ.star
  have hμ_pos : 0 < μ := by
    rw [norm_pos_iff]; intro h0
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by simpa [u₀] using congrFun h ⟨0, by omega⟩
    exact mulVec_ne_zero_of_isUnit hQ_star hu₀_ne (by simpa using congrArg WithLp.ofLp h0)
  let R : Matrix (Fin m) (Fin m) ℂ := ((μ⁻¹ : ℝ) : ℂ) • Qᴴ
  have hR_norm : ∀ x : EuclideanSpace ℂ (Fin m),
      ‖toEuclideanCLM (n := Fin m) (𝕜 := ℂ) R x‖ = ‖x‖ := fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let x' : EuclideanSpace ℂ (Fin m) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hx'_norm : ‖x'‖ = 1 := by simp [x', norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hQx' : ‖toEuclideanLin Qᴴ x'‖ = μ := hunit_const hx'_norm hu₀_norm
      have hQx : ‖toEuclideanLin Qᴴ x‖ = μ * ‖x‖ := by
        have hsmul_lin : toEuclideanLin Qᴴ x' = ((‖x‖⁻¹ : ℝ) : ℂ) • toEuclideanLin Qᴴ x :=
          LinearMap.map_smul (toEuclideanLin Qᴴ) ((‖x‖⁻¹ : ℝ) : ℂ) x
        rw [hsmul_lin, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_eq_iff_eq_mul₀ hx_pos.ne'] at hQx'
        linarith
      have hR_apply : toEuclideanCLM (n := Fin m) (𝕜 := ℂ) R x =
          ((μ⁻¹ : ℝ) : ℂ) • toEuclideanLin Qᴴ x := by
        apply WithLp.ofLp_injective; rw [ofLp_toEuclideanCLM]; dsimp [R]; rw [smul_mulVec]
      rw [hR_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), hQx, inv_mul_cancel_left₀ hμ_pos.ne']
  have hadj : ContinuousLinearMap.adjoint (toEuclideanCLM (n := Fin m) (𝕜 := ℂ) R) ∘L
      toEuclideanCLM (n := Fin m) (𝕜 := ℂ) R = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp hR_norm
  have hR_star_mul : star R * R = 1 := by
    let φ := toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
    have hmap : φ (star R * R) = φ 1 := by rw [map_mul, map_star, map_one]; exact hadj
    exact φ.injective hmap
  have hR_mul_star : R * star R = 1 := by
    rw [star_eq_conjTranspose] at hR_star_mul ⊢; exact mul_eq_one_comm.mp hR_star_mul
  let V₀ : Matrix (Fin m) (Fin m) ℂ := μ⁻¹ • Q
  have hV₀_eq_star : V₀ = star R := by ext r s; simp [V₀, R, Complex.real_smul]
  have hV₀_mem : V₀ ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := by
    rw [hV₀_eq_star]
    exact Unitary.mem_iff.mpr ⟨by simpa using hR_mul_star, by simpa using hR_star_mul⟩
  refine ⟨μ, ⟨V₀, hV₀_mem⟩, hμ_pos, ?_⟩
  dsimp [V₀]; rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, right multiplication `A ↦ A * Q` preserves mutual strong
Birkhoff--James orthogonality for every matrix `Q`. -/
theorem preservesMutualStrongBJ_mul_right_fin_two (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    PreservesMutualStrongBJ (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A * Q) := by
  rw [preservesMutualStrongBJ_iff]; intro A B hAB
  by_cases hA0 : A = 0
  · simp [hA0]
  · by_cases hAu : IsUnit A
    · simp [hAB.eq_zero_of_isUnit_left hAu]
    · have hA_lt2 : A.rank < 2 := by
        have hle : A.rank ≤ 2 := by simpa using A.rank_le_width
        have hne : A.rank ≠ 2 := fun hrk2 ↦ hAu <| by
          rwa [← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
        omega
      have hA_pos : 0 < A.rank := by
        by_contra hle0
        have hbot : LinearMap.range A.mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle0)
        apply hA0; ext i j
        have hmem : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        simpa [mulVec_single] using congrFun hmem i
      have hprod0 : Aᴴ * B = 0 :=
        (isMutualStrongBirkhoffOrthogonal_iff_conjTranspose_mul_eq_zero_of_rank_eq_one
          (by omega)).mp hAB
      refine isMutualStrongBirkhoffOrthogonal_of_conjTranspose_mul_eq_zero ?_
      calc
        (A * Q)ᴴ * (B * Q) = Qᴴ * (Aᴴ * B) * Q := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hprod0, mul_zero, zero_mul]

/-- On `Matrix (Fin 2) (Fin 2) ℂ`, right multiplication by an invertible matrix `Q` preserves and
reflects mutual strong Birkhoff--James orthogonality. -/
theorem isMutualStrongBirkhoffOrthogonal_mul_right_fin_two_iff
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : IsUnit Q) {A B : Matrix (Fin 2) (Fin 2) ℂ} :
    CStarAlgebra.IsMutualStrongBirkhoffOrthogonal (A * Q) (B * Q) ↔
      CStarAlgebra.IsMutualStrongBirkhoffOrthogonal A B := by
  refine ⟨fun h ↦ ?_, fun h ↦
    preservesMutualStrongBJ_iff.mp (preservesMutualStrongBJ_mul_right_fin_two Q) h⟩
  obtain ⟨u, rfl⟩ := hQ
  have hinv := preservesMutualStrongBJ_iff.mp
    (preservesMutualStrongBJ_mul_right_fin_two (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) h
  simpa [Matrix.mul_assoc] using hinv

end SingleBlockRightMultiplier

end Papers.arxiv_2605_08096
