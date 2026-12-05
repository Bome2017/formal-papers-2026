module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.PenaltyWellPosed

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Refined Generalized-Eigenfunction Analysis of Iterated Penalty Methods under `(A3)`

This module formalizes the refined spectral analysis of the two-parameter iterated penalty method
on finite-dimensional real Hilbert spaces `V` and `Q` when `a` is symmetric and coercive on all of
`V` (`SatisfiesA3`). Using the generalized eigenvalue problem of `⟪D ·, D ·⟫_ℝ` with respect to
`a(·, ·)` on `leftAOrth a D`, we establish variational characterizations of `β_{X, a}`, `M_{D, a}`,
and `β_X`, exact modal expansions of the saddle-point solution and iterated penalty errors, modal
error splitting, and sharp geometric convergence for every `λ > 0` and `ρ ∈ (0, 2λ)`.

## Main declarations

- **Generalized SPD eigenbasis**: `finrank_leftAOrth_eq_finrank_Q`, `finrank_kerD_add_finrank_Q`,
  `GeneralizedSPDEigenbasis`, `GeneralizedSPDEigenbasis.generalized_eigenvalue_eq`,
  `GeneralizedSPDEigenbasis.psi`, `GeneralizedSPDEigenbasis.combinedBasis`,
  `GeneralizedSPDEigenbasis.combinedBasis_a_orthonormal`,
  `GeneralizedSPDEigenbasis.combinedBasis_inner_D_orth`,
  `GeneralizedSPDEigenbasis.span_combinedBasis`, `canonicalSPDEigenbasis`,
  `exists_generalizedSPDEigenbasis`.
- **Variational characterizations**: `energyInfSupConstant`, `energyOpNorm`,
  `sigma_min_attained_bound`, `le_sigma_min_of_forall_exists`, `energyInfSupConstant_eq_sigma_min`,
  `infSupConstant_DStar_eq_sigma_min`, `norm_D_le_sigma_max_mul_energyNorm`, `norm_D_zt_max_eq`,
  `energyOpNorm_eq_sigma_max`.
- **Modal expansions and split**: `saddleSolution_eq_eigenexpansion`,
  `iterPenalty_spd_modal_coeffs`, `iterPenalty_spd_error_equalities`,
  `iterPenalty_oneParam_zeroG_modal_split`.
- **Spectral rate and convergence**: `spdSpectralRate`, `max_modal_rate_eq_spdSpectralRate`,
  `spdSpectralRate_nonneg`, `spdSpectralRate_lt_one`, `iterPenalty_spd_geometric_bounds`,
  `iterPenalty_tendsto_spd`.
- **Intended-domain witness**: `spdWitnessA`, `spdWitnessD`, `spdWitnessEigenbasis`,
  `spdWitness_canonical_singularValues`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - Section 5.3 (lines 2613–2624, `β_X = σ_min` when `a = ⟪·, ·⟫_V`):
    `infSupConstant_DStar_eq_sigma_min`.
  - `\label{sec:refined-analysis-aspd}`, `\label{eqn:generalized-eigenvalue-problem}`
    (lines 2726–2766): `finrank_leftAOrth_eq_finrank_Q`, `finrank_kerD_add_finrank_Q`,
    `GeneralizedSPDEigenbasis`, `canonicalSPDEigenbasis`, `exists_generalizedSPDEigenbasis`,
    `energyInfSupConstant_eq_sigma_min`, `norm_D_le_sigma_max_mul_energyNorm`,
    `energyOpNorm_eq_sigma_max`.
  - `\label{lem:a-coercive-saddle-soln-eigen}` (lines 2773–2784):
    `saddleSolution_eq_eigenexpansion`.
  - `\label{lem:iter-penalty-2param-spd-error-equality}`,
    `\label{eqn:iter-penalty-2param-spd-error-equality-u}`–
    `\label{eqn:iter-penalty-2param-spd-error-equality-d}` (lines 2787–2851):
    `iterPenalty_spd_modal_coeffs`, `iterPenalty_spd_error_equalities`.
  - `\label{eqn:iter-penalty-2param-spd-error-rate}` (lines 2853–2865): `spdSpectralRate`,
    `max_modal_rate_eq_spdSpectralRate`, `spdSpectralRate_nonneg`, `spdSpectralRate_lt_one`,
    `iterPenalty_spd_geometric_bounds`, `iterPenalty_tendsto_spd`.
  - `\label{eqn:eigen-mode-error-split}` (lines 2885–2894):
    `iterPenalty_oneParam_zeroG_modal_split`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2605_27069

private lemma le_of_sq_le_sq_of_nonneg {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2) :
    x ≤ b := by rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt h

/-! ### 1. Dimension Identities and Generalized SPD Eigenbasis Structure -/

section DimensionIdentities

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Under `IsSaddleWellPosed a D α β`, `leftAOrth a D` and `Q` have equal finite dimension. -/
theorem finrank_leftAOrth_eq_finrank_Q {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) :
    Module.finrank ℝ (leftAOrth a D) = Module.finrank ℝ Q :=
  LinearEquiv.finrank_eq (LinearEquiv.ofBijective (D.comp (leftAOrth a D).subtypeL).toLinearMap
    (D_bijective_leftAOrth hwp))

/-- Under `IsSaddleWellPosed a D α β`, `dim (kerD D) + dim Q = dim V`. -/
theorem finrank_kerD_add_finrank_Q {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {α β : ℝ}
    (hwp : IsSaddleWellPosed a D α β) :
    Module.finrank ℝ (kerD D) + Module.finrank ℝ Q = Module.finrank ℝ V := by
  have hsup : kerD D ⊔ leftAOrth a D = ⊤ := Submodule.eq_top_iff'.mpr fun u ↦ by
    obtain ⟨⟨z, zt⟩, rfl, -⟩ := existsUnique_decomp_leftAOrth hwp u
    exact Submodule.add_mem_sup z.2 zt.2
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (kerD D) (leftAOrth a D)
  rw [hsup, kerD_inf_leftAOrth_eq_bot hwp.aOnKer_infSup, finrank_top, finrank_bot, add_zero,
    finrank_leftAOrth_eq_finrank_Q hwp] at hdim
  exact hdim.symm

end DimensionIdentities

section EigenbasisStructure

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private lemma IsSymmForm.apply_comm {a : V →L[ℝ] V →L[ℝ] ℝ} (h : IsSymmForm a) (u v : V) :
    a u v = a v u := (isSymmForm_def a ▸ h) u v

/-- Generalized eigenbasis `(z, zt, σ)` of a symmetric positive-definite bilinear form `a` and
constraint operator `D` on `(V, Q)`. -/
@[ext]
structure GeneralizedSPDEigenbasis (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) where
  /-- `a`-orthonormal basis vectors of `kerD D`. -/
  z : Fin (Module.finrank ℝ (kerD D)) → V
  /-- `a`-orthonormal generalized eigenvectors in `leftAOrth a D`. -/
  zt : Fin (Module.finrank ℝ Q) → V
  /-- Strictly positive generalized singular values sorted in ascending order. -/
  σ : Fin (Module.finrank ℝ Q) → ℝ
  /-- Symmetry of `a`. -/
  symm : IsSymmForm a
  /-- Membership of `z i` in `kerD D`. -/
  z_mem : ∀ i, z i ∈ kerD D
  /-- `a`-orthonormality of `z`. -/
  z_a_orthonormal : ∀ i j, a (z i) (z j) = if i = j then 1 else 0
  /-- Spanning of `kerD D` by `z`. -/
  span_z : Submodule.span ℝ (Set.range z) = kerD D
  /-- Membership of `zt j` in `leftAOrth a D`. -/
  zt_mem : ∀ j, zt j ∈ leftAOrth a D
  /-- `a`-orthonormality of `zt`. -/
  zt_a_orthonormal : ∀ i j, a (zt i) (zt j) = if i = j then 1 else 0
  /-- Spanning of `leftAOrth a D` by `zt`. -/
  span_zt : Submodule.span ℝ (Set.range zt) = leftAOrth a D
  /-- Strict positivity of `σ j`. -/
  σ_pos : ∀ j, 0 < σ j
  /-- Ascending ordering of `σ`. -/
  σ_monotone : Monotone σ
  /-- Generalized eigenvalue orthogonality `⟪D (zt i), D (zt j)⟫_ℝ = δ_{i j} (σ i)^2`. -/
  inner_D_zt : ∀ i j, ⟪D (zt i), D (zt j)⟫_ℝ = if i = j then (σ i) ^ 2 else 0

namespace GeneralizedSPDEigenbasis

variable {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} (E : GeneralizedSPDEigenbasis a D)

/-- Generalized eigenvalue relation `⟪D (zt i), D (zt j)⟫_ℝ = δ_{i j} σ_i^2 a(zt i, zt j)`. -/
theorem generalized_eigenvalue_eq (i j : Fin (Module.finrank ℝ Q)) :
    ⟪D (E.zt i), D (E.zt j)⟫_ℝ = (if i = j then 1 else 0) * (E.σ i) ^ 2 * a (E.zt i) (E.zt j) := by
  rw [E.inner_D_zt, E.zt_a_orthonormal]; split_ifs <;> ring

private lemma orthonormal_inv_sigma_smul_D_zt :
    Orthonormal ℝ (fun j : Fin (Module.finrank ℝ Q) ↦ (E.σ j)⁻¹ • D (E.zt j)) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [real_inner_smul_left, real_inner_smul_right, E.inner_D_zt]
  split_ifs with h
  · subst h; have hne := (E.σ_pos i).ne'; field_simp [hne]
  · simp

/-- Combined family `{z_i} ∪ {zt_j}` indexed by `Fin (finrank (kerD D)) ⊕ Fin (finrank Q)`. -/
def combinedBasis : Fin (Module.finrank ℝ (kerD D)) ⊕ Fin (Module.finrank ℝ Q) → V :=
  Sum.elim E.z E.zt
/-- Definitional unfolding of `combinedBasis`. -/
lemma combinedBasis_def : E.combinedBasis = Sum.elim E.z E.zt := by rfl
@[simp] lemma combinedBasis_inl (i : Fin (Module.finrank ℝ (kerD D))) :
    E.combinedBasis (Sum.inl i) = E.z i := by rfl
@[simp] lemma combinedBasis_inr (j : Fin (Module.finrank ℝ Q)) :
    E.combinedBasis (Sum.inr j) = E.zt j := by rfl

/-- Mutual `a`-orthogonality `a (z i) (zt j) = 0` and `a (zt j) (z i) = 0`. -/
lemma a_z_zt_eq_zero (i : Fin (Module.finrank ℝ (kerD D))) (j : Fin (Module.finrank ℝ Q)) :
    a (E.z i) (E.zt j) = 0 ∧ a (E.zt j) (E.z i) = 0 := by
  have h2 : a (E.zt j) (E.z i) = 0 := (mem_leftAOrth_iff.mp (E.zt_mem j)) (E.z i) (E.z_mem i)
  exact ⟨(E.symm.apply_comm (E.z i) (E.zt j)).trans h2, h2⟩

/-- The combined basis `{z_i} ∪ {zt_j}` is `a`-orthonormal on `V`. -/
theorem combinedBasis_a_orthonormal
    (x y : Fin (Module.finrank ℝ (kerD D)) ⊕ Fin (Module.finrank ℝ Q)) :
    a (E.combinedBasis x) (E.combinedBasis y) = if x = y then 1 else 0 := by
  cases x <;> cases y <;>
    simp [E.z_a_orthonormal, E.zt_a_orthonormal, (E.a_z_zt_eq_zero _ _).1, (E.a_z_zt_eq_zero _ _).2]

/-- The combined basis `{z_i} ∪ {zt_j}` is mutually `⟪D ·, D ·⟫_ℝ`-orthogonal. -/
theorem combinedBasis_inner_D_orth
    {x y : Fin (Module.finrank ℝ (kerD D)) ⊕ Fin (Module.finrank ℝ Q)} (hxy : x ≠ y) :
    ⟪D (E.combinedBasis x), D (E.combinedBasis y)⟫_ℝ = 0 := by
  cases x with
  | inl i => simp [mem_kerD_iff.mp (E.z_mem i)]
  | inr j =>
    cases y with
    | inl i => simp [mem_kerD_iff.mp (E.z_mem i)]
    | inr j' => simp [E.inner_D_zt, show j ≠ j' from fun h ↦ hxy (congrArg Sum.inr h)]

private lemma mem_leftAOrth_sub_sum_z (v : V) : v - ∑ i, a v (E.z i) • E.z i ∈ leftAOrth a D := by
  rw [mem_leftAOrth_iff]; intro w hw; rw [← E.span_z] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨k, rfl⟩ := hx
    simp [map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply, E.z_a_orthonormal]
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | smul _ _ _ ihx => rw [map_smul, ihx, smul_zero]

private lemma eq_sum_zt_of_mem_leftAOrth {w : V} (hw : w ∈ leftAOrth a D) :
    w = ∑ j, a w (E.zt j) • E.zt j := by
  rw [← E.span_zt] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx => obtain ⟨k, rfl⟩ := hx; simp [E.zt_a_orthonormal]
  | zero => simp
  | add _ _ _ _ ihx ihy =>
    simp only [map_add, add_apply, add_smul, Finset.sum_add_distrib, ← ihx, ← ihy]
  | smul _ _ _ ihx =>
    simp only [map_smul, smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← ihx]

/-- Every vector `v : V` expands in `{z_i} ∪ {zt_j}` with `a`-inner-product coefficients. -/
theorem eq_sum_z_add_sum_zt (v : V) :
    v = ∑ i, a v (E.z i) • E.z i + ∑ j, a v (E.zt j) • E.zt j := by
  let zPart : V := ∑ i, a v (E.z i) • E.z i
  have hw := eq_sum_zt_of_mem_leftAOrth E (mem_leftAOrth_sub_sum_z E v)
  have hcoeff (j : Fin (Module.finrank ℝ Q)) : a (v - zPart) (E.zt j) = a v (E.zt j) := by
    simp [zPart, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply,
      (E.a_z_zt_eq_zero _ j).1]
  calc v = zPart + (v - zPart) := (add_sub_cancel zPart v).symm
    _ = zPart + ∑ j, a (v - zPart) (E.zt j) • E.zt j := by rw [← hw]
    _ = ∑ i, a v (E.z i) • E.z i + ∑ j, a v (E.zt j) • E.zt j := by simp_rw [hcoeff]; rfl

/-- The combined basis `{z_i} ∪ {zt_j}` spans all of `V`. -/
theorem span_combinedBasis : Submodule.span ℝ (Set.range E.combinedBasis) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro v; rw [E.eq_sum_z_add_sum_zt v]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))

/-- The combined basis `{z_i} ∪ {zt_j}` is linearly independent over `ℝ`. -/
theorem linearIndependent_combinedBasis : LinearIndependent ℝ E.combinedBasis := by
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have hk := congrArg (fun u ↦ a u (E.combinedBasis k)) hg
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, E.combinedBasis_a_orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero,
    zero_apply] at hk
  exact hk

/-- Parseval identity for the bilinear form `a` in the generalized eigenbasis `E`. -/
theorem apply_eq_sum_z_add_sum_zt (u v : V) :
    a u v = ∑ i, a u (E.z i) * a v (E.z i) + ∑ j, a u (E.zt j) * a v (E.zt j) := by
  conv_lhs => rw [E.eq_sum_z_add_sum_zt v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Parseval identity for `energyNorm a v ^ 2` in the generalized eigenbasis `E`. -/
theorem energyNorm_sq_eq_sum (v : V) :
    energyNorm a v ^ 2 = ∑ i, a v (E.z i) ^ 2 + ∑ j, a v (E.zt j) ^ 2 := by
  have havv : a v v = ∑ i, a v (E.z i) ^ 2 + ∑ j, a v (E.zt j) ^ 2 := by
    simpa only [sq] using E.apply_eq_sum_z_add_sum_zt v v
  exact (energyNorm_sq <| havv ▸ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans havv

/-- Strict positivity `0 < energyNorm a v` for every nonzero `v : V`. -/
theorem energyNorm_pos_of_ne_zero (E : GeneralizedSPDEigenbasis a D) {v : V} (hv : v ≠ 0) :
    0 < energyNorm a v := by
  refine lt_of_le_of_ne (energyNorm_nonneg a v) fun h0 ↦ hv ?_
  have hsq : ∑ i, a v (E.z i) ^ 2 + ∑ j, a v (E.zt j) ^ 2 = 0 := by
    rw [← E.energyNorm_sq_eq_sum, ← h0, zero_pow two_ne_zero]
  have hsz : ∑ i, a v (E.z i) ^ 2 = 0 := le_antisymm
    (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (a v (E.zt j))])
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hszt : ∑ j, a v (E.zt j) ^ 2 = 0 := by linarith
  have hz0 : ∀ i, a v (E.z i) = 0 := fun i ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsz i (Finset.mem_univ i)
  have hzt0 : ∀ j, a v (E.zt j) = 0 := fun j ↦ sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hszt j (Finset.mem_univ j)
  rw [E.eq_sum_z_add_sum_zt v]; simp [hz0, hzt0]

/-- Each generalized eigenvector `E.zt j` has unit energy norm. -/
theorem energyNorm_zt (j : Fin (Module.finrank ℝ Q)) : energyNorm a (E.zt j) = 1 := by
  simp [energyNorm_def, E.zt_a_orthonormal]

private lemma zt_ne_zero (j : Fin (Module.finrank ℝ Q)) : E.zt j ≠ 0 := fun h0 ↦ by
  have h1 := E.energyNorm_zt j; simp [h0, energyNorm_def] at h1

/-- Constraint norm `‖D (E.zt j)‖ = E.σ j` of each generalized eigenvector. -/
theorem norm_D_zt (j : Fin (Module.finrank ℝ Q)) : ‖D (E.zt j)‖ = E.σ j := by
  have hsq : ‖D (E.zt j)‖ ^ 2 = (E.σ j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, E.inner_D_zt]; simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (E.σ_pos j).le]

/-- Variational generalized eigenvalue equation `⟪D (E.zt j), D v⟫_ℝ = (E.σ j)^2 * a (E.zt j) v`. -/
theorem inner_D_zt_eq_mul_a (j : Fin (Module.finrank ℝ Q)) (v : V) :
    ⟪D (E.zt j), D v⟫_ℝ = (E.σ j) ^ 2 * a (E.zt j) v := by
  conv_lhs => rw [E.eq_sum_z_add_sum_zt v]
  simp only [map_add, map_sum, map_smul, mem_kerD_iff.mp (E.z_mem _), smul_zero,
    Finset.sum_const_zero, zero_add, inner_sum, real_inner_smul_right, E.inner_D_zt, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [E.symm.apply_comm (E.zt j) v]; ring

section FiniteQ

variable [FiniteDimensional ℝ Q]

/-- Induced orthonormal basis `ψ_j = σ_j⁻¹ • D (zt j)` of `Q`. -/
def psi : OrthonormalBasis (Fin (Module.finrank ℝ Q)) ℝ Q :=
  OrthonormalBasis.mk (orthonormal_inv_sigma_smul_D_zt E) <| by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ Q) with h0 | hpos
    · have hsub : Subsingleton Q := Module.finrank_zero_iff.mp h0
      intro q _; rw [@Subsingleton.elim Q hsub q 0]; exact Submodule.zero_mem _
    · have : Nonempty (Fin (Module.finrank ℝ Q)) := ⟨⟨0, hpos⟩⟩
      rw [LinearIndependent.span_eq_top_of_card_eq_finrank
        (orthonormal_inv_sigma_smul_D_zt E).linearIndependent (Fintype.card_fin _)]
/-- Formula `E.psi j = (E.σ j)⁻¹ • D (E.zt j)` for the `j`-th basis vector of `Q`. -/
lemma psi_apply (j : Fin (Module.finrank ℝ Q)) : E.psi j = (E.σ j)⁻¹ • D (E.zt j) := by simp [psi]
/-- Action of `D` on `E.zt j` in terms of `E.psi j`: `D (E.zt j) = E.σ j • E.psi j`. -/
theorem D_zt_eq_smul_psi (j : Fin (Module.finrank ℝ Q)) : D (E.zt j) = E.σ j • (E.psi j : Q) := by
  rw [E.psi_apply, smul_smul, mul_inv_cancel₀ (E.σ_pos j).ne', one_smul]
/-- Inner product `⟪D v, E.psi j⟫_ℝ = E.σ j * a v (E.zt j)` for every `v : V`. -/
theorem inner_D_psi_eq (j : Fin (Module.finrank ℝ Q)) (v : V) :
    ⟪D v, E.psi j⟫_ℝ = E.σ j * a v (E.zt j) := by
  rw [E.psi_apply, real_inner_smul_right, real_inner_comm (x := D (E.zt j)),
    E.inner_D_zt_eq_mul_a, E.symm.apply_comm (E.zt j) v]
  have hne := (E.σ_pos j).ne'; field_simp [hne]
/-- Modal expansion of `D v` in the orthonormal basis `E.psi` of `Q`. -/
theorem D_eq_sum_psi (v : V) : D v = ∑ j, (E.σ j * a v (E.zt j)) • (E.psi j : Q) := by
  conv_lhs => rw [← E.psi.sum_repr' (D v)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, E.inner_D_psi_eq]
/-- Parseval identity `‖D v‖ ^ 2 = ∑ j, (E.σ j)^2 * a v (E.zt j)^2` for `D v` in `Q`. -/
theorem norm_D_sq_eq_sum (v : V) : ‖D v‖ ^ 2 = ∑ j, (E.σ j) ^ 2 * a v (E.zt j) ^ 2 := by
  have hsum := E.psi.sum_sq_norm_inner_right (D v)
  simp only [Real.norm_eq_abs, sq_abs] at hsum; rw [← hsum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, E.inner_D_psi_eq]; ring

end FiniteQ
end GeneralizedSPDEigenbasis
end EigenbasisStructure

/-! ### 2. Canonical Generalized Eigenbasis Construction under `(A3)` -/

section CanonicalEigenbasis

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

private def subspaceRieszOp (a : V →L[ℝ] V →L[ℝ] ℝ) (W : Submodule ℝ V) : W →ₗ[ℝ] W :=
  ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (a.bilinearComp W.subtypeL W.subtypeL)).toLinearMap

private lemma inner_subspaceRieszOp (a : V →L[ℝ] V →L[ℝ] ℝ) (W : Submodule ℝ V) (x y : W) :
    ⟪subspaceRieszOp a W x, y⟫_ℝ = a x.1 y.1 := InnerProductSpace.toDual_symm_apply

private lemma exists_a_orthonormal_basis {a : V →L[ℝ] V →L[ℝ] ℝ} {αt : ℝ}
    (hA3 : SatisfiesA3 a αt) (W : Submodule ℝ V) {n : ℕ} (hn : Module.finrank ℝ W = n) :
    ∃ f : Fin n → V, (∀ i, f i ∈ W) ∧ (∀ i j, a (f i) (f j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range f) = W := by
  have hS : (subspaceRieszOp a W).IsSymmetric := fun x y ↦ by
    rw [inner_subspaceRieszOp, real_inner_comm, inner_subspaceRieszOp, hA3.symm.apply_comm]
  have hμ (i : Fin n) : 0 < hS.eigenvalues hn i := by
    refine eigenvalue_pos_of_pos (hS.hasEigenvalue_eigenvalues hn i) fun x hx ↦ ?_
    change 0 < ⟪x, subspaceRieszOp a W x⟫_ℝ; rw [real_inner_comm, inner_subspaceRieszOp]
    exact (mul_pos hA3.satisfiesA2.pos
      (sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hx)))).trans_le
      (hA3.satisfiesA2.coercive x.1)
  let e := hS.eigenvectorBasis hn
  let g : Fin n → W := fun i ↦ (Real.sqrt (hS.eigenvalues hn i))⁻¹ • e i
  refine ⟨fun i ↦ (g i).1, fun i ↦ (g i).2, fun i j ↦ ?_, le_antisymm ?_ fun x hx ↦ ?_⟩
  · rw [← inner_subspaceRieszOp]; dsimp only [g]
    rw [map_smul, hS.apply_eigenvectorBasis hn i, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs with h
    · subst h; rw [mul_one, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hμ i).le]
      simp [inv_mul_cancel₀ (hμ i).ne']
    · ring
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (g i).2
  · rw [show x = ∑ i, (⟪e i, ⟨x, hx⟩⟫_ℝ * Real.sqrt (hS.eigenvalues hn i)) • (g i).1 from
      (congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩).symm).trans <| (Submodule.coe_sum _ _ _).trans <|
        Finset.sum_congr rfl fun i _ ↦ by
          rw [SetLike.val_smul]
          change ⟪e i, ⟨x, hx⟩⟫_ℝ • (e i).1 = (_ * _) • (_⁻¹ • (e i).1)
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ i)).ne', mul_one]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_canonical_zt {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β : ℝ}
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) :
    ∃ p : (Fin (Module.finrank ℝ Q) → V) × (Fin (Module.finrank ℝ Q) → ℝ),
      (∀ j, p.1 j ∈ leftAOrth a D) ∧
      (∀ i j, a (p.1 i) (p.1 j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range p.1) = leftAOrth a D ∧
      (∀ j, 0 < p.2 j) ∧ Monotone p.2 ∧
      (∀ i j, ⟪D (p.1 i), D (p.1 j)⟫_ℝ = if i = j then (p.2 i) ^ 2 else 0) := by
  have hwp := (hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ
  obtain ⟨f, hf_mem, hf_orth, hf_span⟩ :=
    exists_a_orthonormal_basis hA3 (leftAOrth a D) (finrank_leftAOrth_eq_finrank_Q hwp)
  let N := Module.finrank ℝ Q
  let Φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ∑ k, c k • f k
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  let B : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun c ↦ WithLp.toLp 2 fun k ↦ ⟪D (Φ c), D (f k)⟫_ℝ
      map_add' := fun _ _ ↦ by ext k; simp [map_add, inner_add_left]
      map_smul' := fun _ _ ↦ by ext k; simp [map_smul, real_inner_smul_left] }
  have hB_inner (c d : EuclideanSpace ℝ (Fin N)) : ⟪B c, d⟫_ℝ = ⟪D (Φ c), D (Φ d)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ k, d k * ⟪D (Φ c), D (f k)⟫_ℝ = ⟪D (Φ c), D (∑ k, d k • f k)⟫_ℝ
    simp [map_sum, map_smul, inner_sum, real_inner_smul_right]
  have hB_symm : B.IsSymmetric := fun c d ↦ by
    rw [hB_inner, real_inner_comm, ← hB_inner, real_inner_comm]
  have hΦ_a (c d : EuclideanSpace ℝ (Fin N)) : a (Φ c) (Φ d) = ⟪c, d⟫_ℝ := by
    change a (∑ i, c i • f i) (∑ j, d j • f j) = ⟪c, d⟫_ℝ
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hf_orth, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have hΦ_mem (c : EuclideanSpace ℝ (Fin N)) : Φ c ∈ leftAOrth a D := by
    change ∑ k, c k • f k ∈ leftAOrth a D
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hf_mem k)
  have hlam_pos (j : Fin N) : 0 < hB_symm.eigenvalues finrank_euclideanSpace_fin j := by
    refine eigenvalue_pos_of_pos (hB_symm.hasEigenvalue_eigenvalues finrank_euclideanSpace_fin j)
      fun c hc ↦ ?_
    change 0 < ⟪c, B c⟫_ℝ; rw [real_inner_comm, hB_inner, real_inner_self_eq_norm_sq]
    have hΦ_ne : Φ c ≠ 0 := fun h0 ↦ hc <| inner_self_eq_zero.mp <| by rw [← hΦ_a, h0]; simp
    exact sq_pos_of_pos <| norm_pos_iff.mpr fun hD0 ↦ hΦ_ne <| congrArg Subtype.val <|
      show (⟨Φ c, hΦ_mem c⟩ : leftAOrth a D) = 0 from
        (D_bijective_leftAOrth hwp).1 (by simpa using hD0)
  let eB := hB_symm.eigenvectorBasis finrank_euclideanSpace_fin
  refine ⟨(fun j ↦ Φ (eB j.rev),
      fun j ↦ Real.sqrt (hB_symm.eigenvalues finrank_euclideanSpace_fin j.rev)),
    fun j ↦ hΦ_mem (eB j.rev),
    fun i j ↦ by
      rw [hΦ_a, orthonormal_iff_ite.mp eB.orthonormal i.rev j.rev]; simp [Fin.rev_inj],
    le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hΦ_mem (eB j.rev)) ?_,
    fun j ↦ Real.sqrt_pos.mpr (hlam_pos j.rev),
    fun _ _ hij ↦ Real.sqrt_le_sqrt
      (hB_symm.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.rev_le_rev.mpr hij)),
    fun i j ↦ ?_⟩
  · rw [← hf_span, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe]
    let ek : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single k 1
    have hΦek : Φ ek = f k := by change ∑ i, ek i • f i = f k; simp [ek]
    have hek : ek = ∑ j : Fin N, ⟪eB j.rev, ek⟫_ℝ • eB j.rev := (eB.sum_repr' ek).symm.trans
      (Equiv.sum_comp Fin.revPerm fun i ↦ ⟪eB i, ek⟫_ℝ • eB i).symm
    dsimp only
    rw [← hΦek, hek, map_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [← hB_inner]; dsimp only [eB]
    rw [hB_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i.rev, real_inner_smul_left,
      orthonormal_iff_ite.mp
        (hB_symm.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal i.rev j.rev,
      Real.sq_sqrt (hlam_pos i.rev).le]
    simp [Fin.rev_inj]

/-- Canonical generalized SPD eigenbasis constructed for any finite-dimensional `(a, D)` satisfying
`SatisfiesA3 a αt` and `(DStar D).SatisfiesInfSupWith β`. -/
def canonicalSPDEigenbasis {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β : ℝ}
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) :
    GeneralizedSPDEigenbasis a D :=
  let hz := exists_a_orthonormal_basis hA3 (kerD D) rfl
  let hzt := exists_canonical_zt hA3 hβ
  { z := hz.choose
    zt := hzt.choose.1
    σ := hzt.choose.2
    symm := hA3.symm
    z_mem := hz.choose_spec.1
    z_a_orthonormal := hz.choose_spec.2.1
    span_z := hz.choose_spec.2.2
    zt_mem := hzt.choose_spec.1
    zt_a_orthonormal := hzt.choose_spec.2.1
    span_zt := hzt.choose_spec.2.2.1
    σ_pos := hzt.choose_spec.2.2.2.1
    σ_monotone := hzt.choose_spec.2.2.2.2.1
    inner_D_zt := hzt.choose_spec.2.2.2.2.2 }

/-- Existence of `(z, zt, σ, ψ)` under `SatisfiesA3 a αt` and `(DStar D).SatisfiesInfSupWith β`. -/
theorem exists_generalizedSPDEigenbasis {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β : ℝ}
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β) :
    Module.finrank ℝ (kerD D) + Module.finrank ℝ Q = Module.finrank ℝ V ∧
      ∃ E : GeneralizedSPDEigenbasis a D,
        (∀ j, E.psi j = (E.σ j)⁻¹ • D (E.zt j)) ∧
        Submodule.span ℝ (Set.range E.combinedBasis) = ⊤ :=
  ⟨finrank_kerD_add_finrank_Q ((hA3.satisfiesA1 (D := D)).isSaddleWellPosed hβ),
    canonicalSPDEigenbasis hA3 hβ, (canonicalSPDEigenbasis hA3 hβ).psi_apply,
    (canonicalSPDEigenbasis hA3 hβ).span_combinedBasis⟩

end CanonicalEigenbasis

/-! ### 3. Variational Characterizations of `β_{X, a}`, `M_{D, a}`, and `β_X` -/

section VariationalCharacterizations

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Energy-norm LBB inf–sup constant `β_{X, a}`. -/
def energyInfSupConstant (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : ℝ :=
  sInf ((fun q : {q : Q // q ≠ 0} ↦
    sSup ((fun v : {v : V // v ≠ 0} ↦ ⟪D v.1, q.1⟫_ℝ / (energyNorm a v.1 * ‖q.1‖)) ''
      Set.univ)) '' Set.univ)
/-- Definitional unfolding of `energyInfSupConstant`. -/
lemma energyInfSupConstant_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    energyInfSupConstant a D = sInf ((fun q : {q : Q // q ≠ 0} ↦
      sSup ((fun v : {v : V // v ≠ 0} ↦ ⟪D v.1, q.1⟫_ℝ / (energyNorm a v.1 * ‖q.1‖)) ''
        Set.univ)) '' Set.univ) := by rfl

/-- Energy-norm operator continuity constant `M_{D, a} = sup_{v ≠ 0} ‖D v‖ / energyNorm a v`. -/
def energyOpNorm (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) : ℝ :=
  sSup ((fun v : {v : V // v ≠ 0} ↦ ‖D v.1‖ / energyNorm a v.1) '' Set.univ)
/-- Definitional unfolding of `energyOpNorm`. -/
lemma energyOpNorm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    energyOpNorm a D = sSup ((fun v : {v : V // v ≠ 0} ↦ ‖D v.1‖ / energyNorm a v.1) ''
      Set.univ) := by rfl

/-- Attainment of `M_{D, a}` at the top generalized eigenvector `zt_{N_⊥}`. -/
theorem norm_D_zt_max_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) (hN : 0 < Module.finrank ℝ Q) :
    let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
    energyNorm a (E.zt jMax) = 1 ∧ ‖D (E.zt jMax)‖ = E.σ jMax * energyNorm a (E.zt jMax) := by
  intro jMax; exact ⟨E.energyNorm_zt jMax, by rw [E.norm_D_zt jMax, E.energyNorm_zt jMax, mul_one]⟩

section FiniteQ

variable [FiniteDimensional ℝ Q] {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}

/-- Upper continuity bound `‖D v‖ ≤ σ_{max} * energyNorm a v` for all `v : V`. -/
theorem norm_D_le_sigma_max_mul_energyNorm (E : GeneralizedSPDEigenbasis a D)
    (hN : 0 < Module.finrank ℝ Q) (v : V) :
    ‖D v‖ ≤ E.σ ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩ * energyNorm a v := by
  let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
  refine le_of_sq_le_sq_of_nonneg (norm_nonneg _)
    (mul_nonneg (E.σ_pos jMax).le (energyNorm_nonneg a v)) ?_
  rw [E.norm_D_sq_eq_sum, mul_pow, E.energyNorm_sq_eq_sum]
  have hsum : ∑ j, (E.σ j) ^ 2 * a v (E.zt j) ^ 2 ≤ (E.σ jMax) ^ 2 * ∑ j, a v (E.zt j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (E.σ_pos j).le (E.σ_monotone (Nat.le_sub_one_of_lt j.isLt)) 2) (sq_nonneg _)
  nlinarith [sq_nonneg (E.σ jMax),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (a v (E.z i))]

/-- Variational characterization `M_{D, a} = σ_{N_⊥}`. -/
theorem energyOpNorm_eq_sigma_max (E : GeneralizedSPDEigenbasis a D)
    (hN : 0 < Module.finrank ℝ Q) :
    energyOpNorm a D = E.σ ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
  let S := (fun v : {v : V // v ≠ 0} ↦ ‖D v.1‖ / energyNorm a v.1) '' Set.univ
  have hmem : E.σ jMax ∈ S := ⟨⟨E.zt jMax, E.zt_ne_zero jMax⟩, Set.mem_univ _, by
    dsimp only; rw [E.norm_D_zt jMax, E.energyNorm_zt jMax, div_one]⟩
  have hupper : ∀ x ∈ S, x ≤ E.σ jMax := by
    rintro _ ⟨v, -, rfl⟩
    exact (div_le_iff₀ (E.energyNorm_pos_of_ne_zero v.2)).mpr
      (norm_D_le_sigma_max_mul_energyNorm E hN v.1)
  rw [energyOpNorm_def]
  exact le_antisymm (csSup_le ⟨E.σ jMax, hmem⟩ hupper) (le_csSup ⟨E.σ jMax, hupper⟩ hmem)

/-- Attained energy-norm LBB lower bound `σ_1 * energyNorm a v * ‖q‖ ≤ ⟪D v, q⟫_ℝ` for `q ≠ 0`. -/
theorem sigma_min_attained_bound (E : GeneralizedSPDEigenbasis a D)
    (hN : 0 < Module.finrank ℝ Q) {q : Q} (hq : q ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ energyNorm a v = ‖q‖ ∧ E.σ ⟨0, hN⟩ * energyNorm a v * ‖q‖ ≤ ⟪D v, q⟫_ℝ := by
  let v : V := ∑ j, ⟪E.psi j, q⟫_ℝ • E.zt j
  have hav_z (i : Fin (Module.finrank ℝ (kerD D))) : a v (E.z i) = 0 := by
    simp [v, map_sum, map_smul, sum_apply, smul_apply, (E.a_z_zt_eq_zero i _).2]
  have hav_zt (k : Fin (Module.finrank ℝ Q)) : a v (E.zt k) = ⟪E.psi k, q⟫_ℝ := by
    simp [v, map_sum, map_smul, sum_apply, smul_apply, E.zt_a_orthonormal]
  have hq_sq : ∑ k, ⟪E.psi k, q⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using E.psi.sum_sq_norm_inner_right q
  have hev : energyNorm a v = ‖q‖ := by
    rw [← Real.sqrt_sq (energyNorm_nonneg a v), E.energyNorm_sq_eq_sum]
    simp [hav_z, hav_zt, hq_sq, Real.sqrt_sq (norm_nonneg q)]
  have hv_ne : v ≠ 0 := fun h0 ↦ hq <| norm_eq_zero.mp <| by simp [← hev, h0, energyNorm_def]
  refine ⟨v, hv_ne, hev, ?_⟩
  have hinner : ⟪D v, q⟫_ℝ = ∑ j, E.σ j * ⟪E.psi j, q⟫_ℝ ^ 2 := by
    conv_lhs => rw [← E.psi.sum_repr' q]
    simp only [inner_sum, real_inner_smul_right, E.inner_D_psi_eq, hav_zt]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hev, mul_assoc, ← sq, ← hq_sq, Finset.mul_sum, hinner]
  exact Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (E.σ_monotone (Nat.zero_le _)) (sq_nonneg _)

private lemma abs_inner_D_psi_le (E : GeneralizedSPDEigenbasis a D)
    (j : Fin (Module.finrank ℝ Q)) (v : V) : |⟪D v, E.psi j⟫_ℝ| ≤ E.σ j * energyNorm a v := by
  rw [E.inner_D_psi_eq, abs_mul, abs_of_pos (E.σ_pos j)]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq_of_nonneg (abs_nonneg _)
    (energyNorm_nonneg a v) ?_) (E.σ_pos j).le
  rw [sq_abs, E.energyNorm_sq_eq_sum]
  linarith [Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (a v (E.zt k)))
    (Finset.mem_univ j), Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (a v (E.z i))]

/-- Sharpness upper bound for `β_{X, a}`: any energy-norm inf–sup constant `γ` satisfies `γ ≤ σ_1`.
-/
theorem le_sigma_min_of_forall_exists (E : GeneralizedSPDEigenbasis a D)
    (hN : 0 < Module.finrank ℝ Q) {γ : ℝ}
    (hγ : ∀ q : Q, q ≠ 0 → ∃ v : V, v ≠ 0 ∧ γ * energyNorm a v * ‖q‖ ≤ ⟪D v, q⟫_ℝ) :
    γ ≤ E.σ ⟨0, hN⟩ := by
  let jMin : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
  have hnorm1 : ‖(E.psi jMin : Q)‖ = 1 := E.psi.orthonormal.1 jMin
  obtain ⟨v, hv_ne, hv_le⟩ := hγ (E.psi jMin) fun h0 ↦ by
    rw [h0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
  rw [hnorm1, mul_one] at hv_le
  exact le_of_mul_le_mul_right (hv_le.trans ((le_abs_self _).trans (abs_inner_D_psi_le E jMin v)))
    (E.energyNorm_pos_of_ne_zero hv_ne)

/-- Variational characterization `β_{X, a} = σ_1`. -/
theorem energyInfSupConstant_eq_sigma_min (E : GeneralizedSPDEigenbasis a D)
    (hN : 0 < Module.finrank ℝ Q) : energyInfSupConstant a D = E.σ ⟨0, hN⟩ := by
  let jMin : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
  let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
  let innerSup (q : {q : Q // q ≠ 0}) : ℝ :=
    sSup ((fun v : {v : V // v ≠ 0} ↦ ⟪D v.1, q.1⟫_ℝ / (energyNorm a v.1 * ‖q.1‖)) '' Set.univ)
  have hbba (q : {q : Q // q ≠ 0}) : BddAbove
      ((fun v : {v : V // v ≠ 0} ↦ ⟪D v.1, q.1⟫_ℝ / (energyNorm a v.1 * ‖q.1‖)) '' Set.univ) :=
    ⟨E.σ jMax, by
      rintro _ ⟨v, -, rfl⟩; dsimp only
      rw [div_le_iff₀ (mul_pos (E.energyNorm_pos_of_ne_zero v.2) (norm_pos_iff.mpr q.2))]
      calc ⟪D v.1, q.1⟫_ℝ ≤ ‖D v.1‖ * ‖q.1‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (E.σ jMax * energyNorm a v.1) * ‖q.1‖ :=
            mul_le_mul_of_nonneg_right (norm_D_le_sigma_max_mul_energyNorm E hN v.1) (norm_nonneg _)
        _ = E.σ jMax * (energyNorm a v.1 * ‖q.1‖) := by ring⟩
  have hlow (q : {q : Q // q ≠ 0}) : E.σ jMin ≤ innerSup q := by
    obtain ⟨v, hv_ne, -, hv_le⟩ := sigma_min_attained_bound E hN q.2
    refine le_csSup_of_le (hbba q) ⟨⟨v, hv_ne⟩, Set.mem_univ _, rfl⟩ ?_
    rwa [le_div_iff₀ (mul_pos (E.energyNorm_pos_of_ne_zero hv_ne) (norm_pos_iff.mpr q.2)),
      ← mul_assoc]
  have hnorm1 : ‖(E.psi jMin : Q)‖ = 1 := E.psi.orthonormal.1 jMin
  let q₀ : {q : Q // q ≠ 0} := ⟨E.psi jMin, fun h0 ↦ by
    rw [h0, norm_zero] at hnorm1; exact zero_ne_one hnorm1⟩
  have hup_q₀ : innerSup q₀ ≤ E.σ jMin :=
    csSup_le ⟨_, ⟨⟨E.zt jMin, E.zt_ne_zero jMin⟩, Set.mem_univ _, rfl⟩⟩ <| by
      rintro _ ⟨v, -, rfl⟩; dsimp only
      rw [div_le_iff₀ (mul_pos (E.energyNorm_pos_of_ne_zero v.2) (norm_pos_iff.mpr q₀.2)),
        show ‖q₀.1‖ = 1 from hnorm1, mul_one]
      exact (le_abs_self _).trans (abs_inner_D_psi_le E jMin v.1)
  have hlow_set : ∀ y ∈ innerSup '' Set.univ, E.σ jMin ≤ y := by rintro _ ⟨q, -, rfl⟩; exact hlow q
  rw [energyInfSupConstant_def]
  exact le_antisymm (csInf_le_of_le ⟨E.σ jMin, hlow_set⟩ ⟨q₀, Set.mem_univ _, rfl⟩ hup_q₀)
    (le_csInf ⟨innerSup q₀, q₀, Set.mem_univ _, rfl⟩ hlow_set)

/-- Specialization to `a(u, v) = ⟪u, v⟫_ℝ`: `(DStar D).infSupConstant` equals `σ_1 = β_{X, a}`. -/
theorem infSupConstant_DStar_eq_sigma_min (E : GeneralizedSPDEigenbasis a D)
    (ha_inner : ∀ u v : V, a u v = ⟪u, v⟫_ℝ) (hN : 0 < Module.finrank ℝ Q) :
    (DStar D).infSupConstant = E.σ ⟨0, hN⟩ ∧
      energyInfSupConstant a D = (DStar D).infSupConstant := by
  let jMin : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
  have : Nontrivial Q := Module.finrank_pos_iff.mp hN
  have henorm (v : V) : energyNorm a v = ‖v‖ := by
    rw [energyNorm_def, ha_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have hle1 : E.σ jMin ≤ (DStar D).infSupConstant := by
    rw [ContinuousLinearMap.le_infSupConstant_iff]; intro q
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · obtain ⟨v, hv_ne, -, hv_le⟩ := sigma_min_attained_bound E hN hq; rw [henorm] at hv_le
      refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hv_ne)
      calc E.σ jMin * ‖q‖ * ‖v‖ = E.σ jMin * ‖v‖ * ‖q‖ := by ring
        _ ≤ ⟪D v, q⟫_ℝ := hv_le
        _ ≤ ‖DStar D q v‖ := by rw [DStar_apply, Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖DStar D q‖ * ‖v‖ := (DStar D q).le_opNorm v
  have hle2 : (DStar D).infSupConstant ≤ E.σ jMin :=
    calc (DStar D).infSupConstant = (DStar D).infSupConstant * ‖(E.psi jMin : Q)‖ := by
          rw [E.psi.orthonormal.1 jMin, mul_one]
      _ ≤ ‖DStar D (E.psi jMin)‖ := (DStar D).infSupConstant_mul_norm_le _
      _ ≤ E.σ jMin := (DStar D (E.psi jMin)).opNorm_le_bound (E.σ_pos jMin).le fun v ↦ by
          rw [Real.norm_eq_abs, DStar_apply, ← henorm]; exact abs_inner_D_psi_le E jMin v
  have heq := le_antisymm hle2 hle1
  exact ⟨heq, (energyInfSupConstant_eq_sigma_min E hN).trans heq.symm⟩

end FiniteQ
end VariationalCharacterizations

/-! ### 4. Exact Modal Saddle-Point Expansion, Error Identities, and Modal Split -/

section ModalErrorIdentities

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- Exact eigenexpansion of the unpenalized saddle-point solution `(uX, pX)` in terms of `E`. -/
theorem saddleSolution_eq_eigenexpansion {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {uX : V} {pX : Q} (hsol : IsSaddleSolution a D F G uX pX) :
    uX = ∑ i, F (E.z i) • E.z i + ∑ j, ((E.σ j)⁻¹ * G (E.psi j)) • E.zt j ∧
      pX = ∑ j, ((E.σ j)⁻¹ * (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j))) • (E.psi j : Q) := by
  obtain ⟨h1, h2⟩ := isSaddleSolution_def a D F G uX pX ▸ hsol
  have hu_z (i : Fin (Module.finrank ℝ (kerD D))) : a uX (E.z i) = F (E.z i) := by
    simpa [mem_kerD_iff.mp (E.z_mem i)] using h1 (E.z i)
  have hu_zt (j : Fin (Module.finrank ℝ Q)) : a uX (E.zt j) = (E.σ j)⁻¹ * G (E.psi j) := by
    have hj := h2 (E.psi j); rw [E.inner_D_psi_eq] at hj; have hne := (E.σ_pos j).ne'
    calc a uX (E.zt j) = (E.σ j)⁻¹ * (E.σ j * a uX (E.zt j)) := by field_simp [hne]
      _ = (E.σ j)⁻¹ * G (E.psi j) := by rw [hj]
  refine ⟨by rw [E.eq_sum_z_add_sum_zt uX]; simp_rw [hu_z, hu_zt], ?_⟩
  conv_lhs => rw [← E.psi.sum_repr' pX]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ⟪E.psi j, pX⟫_ℝ = (E.σ j)⁻¹ * (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) by
    conv_lhs => rw [E.psi_apply, real_inner_smul_left]
    congr 1; linarith [hu_zt j, h1 (E.zt j)]]

private lemma isInvertible_augmentedForm_of_eigenbasis {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) {lam : ℝ} (hlam : 0 ≤ lam) :
    (augmentedForm a D lam).IsInvertible := by
  let invL : StrongDual ℝ V →L[ℝ] V :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (E.z i)).smulRight (E.z i) +
      ∑ j, ((1 + lam * (E.σ j) ^ 2)⁻¹ • (ContinuousLinearMap.apply ℝ ℝ (E.zt j)).smulRight (E.zt j))
  have hden (j : Fin (Module.finrank ℝ Q)) : 1 + lam * (E.σ j) ^ 2 ≠ 0 := by
    have := E.σ_pos j; positivity
  have hz_aug (u : V) (i : Fin (Module.finrank ℝ (kerD D))) :
      augmentedForm a D lam u (E.z i) = a u (E.z i) := by
    simp [augmentedForm_apply, mem_kerD_iff.mp (E.z_mem i)]
  have hzt_aug (u : V) (j : Fin (Module.finrank ℝ Q)) :
      augmentedForm a D lam u (E.zt j) = (1 + lam * (E.σ j) ^ 2) * a u (E.zt j) := by
    rw [augmentedForm_apply, real_inner_comm, E.inner_D_zt_eq_mul_a, E.symm.apply_comm (E.zt j)]
    ring
  have hleft : Function.LeftInverse invL (augmentedForm a D lam) := fun u ↦ by
    simp only [invL, add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.apply_apply, hz_aug, hzt_aug, smul_smul]
    conv_rhs => rw [E.eq_sum_z_add_sum_zt u]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (hden j), one_mul]
  have hright : Function.RightInverse invL (augmentedForm a D lam) := fun F ↦ by
    have hauz (i : Fin (Module.finrank ℝ (kerD D))) : a (invL F) (E.z i) = F (E.z i) := by
      simp [invL, map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, E.z_a_orthonormal,
        (E.a_z_zt_eq_zero i _).2]
    have hauzt (j : Fin (Module.finrank ℝ Q)) :
        a (invL F) (E.zt j) = (1 + lam * (E.σ j) ^ 2)⁻¹ * F (E.zt j) := by
      simp [invL, map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply, E.zt_a_orthonormal,
        (E.a_z_zt_eq_zero _ j).1]
    ext v
    conv_lhs => rw [E.eq_sum_z_add_sum_zt v]
    conv_rhs => rw [E.eq_sum_z_add_sum_zt v]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hz_aug, hzt_aug, hauz, hauzt]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hden j]
  exact ⟨ContinuousLinearEquiv.equivOfInverse (augmentedForm a D lam) invL hleft hright, rfl⟩

/-- Closed-form modal error coefficients of `e^n` and `r^n` in the generalized eigenbasis `E`. -/
theorem iterPenalty_spd_modal_coeffs {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) {lam : ℝ} (rho : ℝ) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    (∀ (n : ℕ) (k : Fin (Module.finrank ℝ Q)),
      ⟪E.psi k, pX - iterPenaltyP a D lam rho F G n⟫_ℝ =
        (E.σ k)⁻¹ * ((1 + (lam - rho) * (E.σ k) ^ 2) / (1 + lam * (E.σ k) ^ 2)) ^ n *
          (F (E.zt k) - (E.σ k)⁻¹ * G (E.psi k))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (∀ i, a (uX - iterPenaltyU a D lam rho F G n) (E.z i) = 0) ∧
      (∀ k, a (uX - iterPenaltyU a D lam rho F G n) (E.zt k) =
        -((1 + (lam - rho) * (E.σ k) ^ 2) ^ (n - 1) / (1 + lam * (E.σ k) ^ 2) ^ n) *
          (F (E.zt k) - (E.σ k)⁻¹ * G (E.psi k)))) := by
  have hinv := isInvertible_augmentedForm_of_eigenbasis E hlam.le
  obtain ⟨h1, h2⟩ := isSaddleSolution_def a D F G uX pX ▸ hsol
  have hrG : (InnerProductSpace.toDual ℝ Q).symm G = D uX :=
    (InnerProductSpace.toDual ℝ Q).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply]; ext q; exact (h2 q).symm
  have haug_err (m : ℕ) (v : V) :
      augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (m + 1)) v =
        -⟪D v, pX - iterPenaltyP a D lam rho F G m⟫_ℝ := by
    rw [map_sub, sub_apply, augmentedForm_iterPenaltyU_succ hinv m v, augmentedForm_apply,
      h2 (D v), inner_sub_right]; linarith [h1 v]
  have hp_rec (m : ℕ) : pX - iterPenaltyP a D lam rho F G (m + 1) =
      (pX - iterPenaltyP a D lam rho F G m) +
        rho • D (uX - iterPenaltyU a D lam rho F G (m + 1)) := by
    rw [iterPenaltyP_succ, hrG, map_sub]; module
  have he_z (m : ℕ) (i : Fin (Module.finrank ℝ (kerD D))) :
      a (uX - iterPenaltyU a D lam rho F G (m + 1)) (E.z i) = 0 := by
    simpa [augmentedForm_apply, mem_kerD_iff.mp (E.z_mem i)] using haug_err m (E.z i)
  have he_zt_step (m : ℕ) (k : Fin (Module.finrank ℝ Q)) :
      a (uX - iterPenaltyU a D lam rho F G (m + 1)) (E.zt k) =
        -(E.σ k / (1 + lam * (E.σ k) ^ 2)) * ⟪E.psi k, pX - iterPenaltyP a D lam rho F G m⟫_ℝ := by
    have hk := haug_err m (E.zt k)
    rw [augmentedForm_apply, real_inner_comm (y := D (uX - _)), E.inner_D_zt_eq_mul_a,
      E.symm.apply_comm (E.zt k), E.D_zt_eq_smul_psi, real_inner_smul_left] at hk
    have hden : 0 < 1 + lam * (E.σ k) ^ 2 := by have := E.σ_pos k; positivity
    field_simp [hden.ne']; linarith
  have hr_step (m : ℕ) (k : Fin (Module.finrank ℝ Q)) :
      ⟪E.psi k, pX - iterPenaltyP a D lam rho F G (m + 1)⟫_ℝ =
        ((1 + (lam - rho) * (E.σ k) ^ 2) / (1 + lam * (E.σ k) ^ 2)) *
          ⟪E.psi k, pX - iterPenaltyP a D lam rho F G m⟫_ℝ := by
    have hden : 0 < 1 + lam * (E.σ k) ^ 2 := by have := E.σ_pos k; positivity
    rw [hp_rec m, inner_add_right, real_inner_smul_right,
      real_inner_comm (x := D (uX - iterPenaltyU a D lam rho F G (m + 1))),
      E.inner_D_psi_eq, he_zt_step m k]; field_simp [hden.ne']; ring
  have hr_closed (n : ℕ) (k : Fin (Module.finrank ℝ Q)) :
      ⟪E.psi k, pX - iterPenaltyP a D lam rho F G n⟫_ℝ =
        (E.σ k)⁻¹ * ((1 + (lam - rho) * (E.σ k) ^ 2) / (1 + lam * (E.σ k) ^ 2)) ^ n *
          (F (E.zt k) - (E.σ k)⁻¹ * G (E.psi k)) := by
    induction n with
    | zero =>
      simp only [iterPenaltyP_zero, sub_zero, pow_zero, mul_one]
      rw [(saddleSolution_eq_eigenexpansion E hsol).2, inner_sum]
      simp [real_inner_smul_right, orthonormal_iff_ite.mp E.psi.orthonormal]
    | succ m ih => rw [hr_step m k, ih, pow_succ']; ring
  refine ⟨hr_closed, fun {n} hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  refine ⟨he_z m, fun k ↦ ?_⟩
  have hden : 0 < 1 + lam * (E.σ k) ^ 2 := by have := E.σ_pos k; positivity
  have hcancel : -(E.σ k / (1 + lam * (E.σ k) ^ 2)) * ((E.σ k)⁻¹ *
      ((1 + (lam - rho) * (E.σ k) ^ 2) ^ m / (1 + lam * (E.σ k) ^ 2) ^ m)) =
      -((1 + (lam - rho) * (E.σ k) ^ 2) ^ m / (1 + lam * (E.σ k) ^ 2) ^ (m + 1)) := by
    rw [pow_succ _ m, inv_eq_one_div]; field_simp [hden.ne', (E.σ_pos k).ne']
  rw [Nat.add_sub_cancel, he_zt_step m k, hr_closed m k, div_pow, ← mul_assoc, hcancel]

private lemma pow_sq_eq_abs_pow_two_mul (x : ℝ) (m : ℕ) : (x ^ m) ^ 2 = |x| ^ (2 * m) := by
  rw [← sq_abs, abs_pow, ← pow_mul, mul_comm]

/-- Exact modal error identities for the two-parameter iterated penalty method under `(A3)`. -/
theorem iterPenalty_spd_error_equalities {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) {lam : ℝ} (rho : ℝ) (hlam : 0 < lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) {n : ℕ} (hn : 1 ≤ n) :
    energyNorm a (uX - iterPenaltyU a D lam rho F G n) ^ 2 =
        ∑ j, (|1 + (lam - rho) * (E.σ j) ^ 2| ^ (2 * (n - 1)) / |1 + lam * (E.σ j) ^ 2| ^ (2 * n)) *
          (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) ^ 2 ∧
      ‖pX - iterPenaltyP a D lam rho F G n‖ ^ 2 =
        ∑ j, (1 / (E.σ j) ^ 2) *
            |(1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)| ^ (2 * n) *
          (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) ^ 2 ∧
      ‖(InnerProductSpace.toDual ℝ Q).symm G - D (iterPenaltyU a D lam rho F G n)‖ ^ 2 =
        ∑ j, ((E.σ j) ^ 2 * |1 + (lam - rho) * (E.σ j) ^ 2| ^ (2 * (n - 1)) /
            |1 + lam * (E.σ j) ^ 2| ^ (2 * n)) *
          (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) ^ 2 := by
  obtain ⟨hr, he⟩ := iterPenalty_spd_modal_coeffs E rho hlam hsol; obtain ⟨he_z, he_zt⟩ := he hn
  have hrG : (InnerProductSpace.toDual ℝ Q).symm G = D uX :=
    (InnerProductSpace.toDual ℝ Q).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply]; ext q
      exact ((isSaddleSolution_def a D F G uX pX ▸ hsol).2 q).symm
  refine ⟨?_, ?_, ?_⟩
  · have hz0 : ∑ i, a (uX - iterPenaltyU a D lam rho F G n) (E.z i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [he_z i, zero_pow two_ne_zero]
    rw [E.energyNorm_sq_eq_sum, hz0, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [he_zt j, mul_pow, neg_sq, div_pow, pow_sq_eq_abs_pow_two_mul, pow_sq_eq_abs_pow_two_mul]
  · have hsum := E.psi.sum_sq_norm_inner_right (pX - iterPenaltyP a D lam rho F G n)
    simp only [Real.norm_eq_abs, sq_abs] at hsum; rw [← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hr n j, mul_pow, mul_pow, inv_pow, one_div, pow_sq_eq_abs_pow_two_mul]
  · rw [hrG, ← map_sub, E.norm_D_sq_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [he_zt j, mul_pow, neg_sq, div_pow, pow_sq_eq_abs_pow_two_mul, pow_sq_eq_abs_pow_two_mul]
      ring

/-- Modal decomposition of the one-parameter (`lam = rho > 0`, `G = 0`) iterated penalty errors
into the first eigenmode (`j = 0`) and remaining eigenmodes (`1 ≤ j`). -/
theorem iterPenalty_oneParam_zeroG_modal_split {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    (E : GeneralizedSPDEigenbasis a D) {rho : ℝ} (hrho : 0 < rho) {F : StrongDual ℝ V}
    {uX : V} {pX : Q} (hsol : IsSaddleSolution a D F 0 uX pX) (hN : 0 < Module.finrank ℝ Q)
    {n : ℕ} (hn : 1 ≤ n) :
    let j0 : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
    let rem := Finset.univ.filter fun j : Fin (Module.finrank ℝ Q) ↦ 1 ≤ (j : ℕ)
    energyNorm a (uX - iterPenaltyU a D rho rho F 0 n) ^ 2 =
        (|F (E.zt j0)| / |1 + rho * (E.σ j0) ^ 2| ^ n) ^ 2 +
          ∑ j ∈ rem, |F (E.zt j)| ^ 2 / |1 + rho * (E.σ j) ^ 2| ^ (2 * n) ∧
      ‖pX - iterPenaltyP a D rho rho F 0 n‖ ^ 2 =
        (|F (E.zt j0)| / (E.σ j0 * |1 + rho * (E.σ j0) ^ 2| ^ n)) ^ 2 +
          ∑ j ∈ rem, |F (E.zt j)| ^ 2 / ((E.σ j) ^ 2 * |1 + rho * (E.σ j) ^ 2| ^ (2 * n)) ∧
      ‖D (iterPenaltyU a D rho rho F 0 n)‖ ^ 2 =
        (E.σ j0 * |F (E.zt j0)| / |1 + rho * (E.σ j0) ^ 2| ^ n) ^ 2 +
          ∑ j ∈ rem, (E.σ j) ^ 2 * |F (E.zt j)| ^ 2 / |1 + rho * (E.σ j) ^ 2| ^ (2 * n) := by
  intro j0 rem; obtain ⟨hu, hp, hd⟩ := iterPenalty_spd_error_equalities E rho hrho hsol hn
  have split_sum (f : Fin (Module.finrank ℝ Q) → ℝ) : ∑ j, f j = f j0 + ∑ j ∈ rem, f j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    congr 1; apply Finset.sum_congr _ (fun _ _ ↦ rfl); ext j; dsimp only [j0, rem]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      Fin.ne_iff_vne]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, split_sum]
    simp only [sub_self, zero_mul, add_zero, abs_one, one_pow, zero_apply, mul_zero, sub_zero,
      ← sq_abs (F _), pow_mul' _ 2 n]
    exact congrArg₂ _ (by rw [div_pow]; ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · rw [hp, split_sum]
    simp only [sub_self, zero_mul, add_zero, one_div, zero_apply, mul_zero, sub_zero, abs_inv,
      inv_pow, ← sq_abs (F _), pow_mul' _ 2 n]
    exact congrArg₂ _ (by rw [div_pow, mul_pow]; ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · rw [map_zero, zero_sub, norm_neg] at hd; rw [hd, split_sum]
    simp only [sub_self, zero_mul, add_zero, abs_one, one_pow, mul_one, zero_apply, mul_zero,
      sub_zero, ← sq_abs (F _), pow_mul' _ 2 n]
    exact congrArg₂ _ (by rw [div_pow, mul_pow]; ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

end ModalErrorIdentities

/-! ### 5. Spectral Convergence Rate Formula and Geometric Convergence on `(0, 2λ)` -/

section SpectralRateAndConvergence

/-- Spectral convergence rate of the two-parameter iterated penalty method under `(A3)`. -/
def spdSpectralRate (lam rho β_a M_Da : ℝ) : ℝ :=
  max ((1 + (lam - rho) * β_a ^ 2) / (1 + lam * β_a ^ 2))
    (((rho - lam) * M_Da ^ 2 - 1) / (1 + lam * M_Da ^ 2))
/-- Definitional unfolding of `spdSpectralRate`. -/
lemma spdSpectralRate_def (lam rho β_a M_Da : ℝ) : spdSpectralRate lam rho β_a M_Da =
    max ((1 + (lam - rho) * β_a ^ 2) / (1 + lam * β_a ^ 2))
      (((rho - lam) * M_Da ^ 2 - 1) / (1 + lam * M_Da ^ 2)) := by rfl

private lemma modalRatio_antitone_on {lam rho s t : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + (lam - rho) * t) / (1 + lam * t) ≤ (1 + (lam - rho) * s) / (1 + lam * s) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Nonnegativity of `spdSpectralRate` for `0 < lam`, `0 < rho`, `0 ≤ β_a`, and `β_a ≤ M_Da`. -/
theorem spdSpectralRate_nonneg {lam rho β_a M_Da : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (hβ : 0 ≤ β_a) (hle : β_a ≤ M_Da) : 0 ≤ spdSpectralRate lam rho β_a M_Da := by
  have hmono := modalRatio_antitone_on hlam hrho (sq_nonneg β_a) (pow_le_pow_left₀ hβ hle 2)
  have hneg : -((1 + (lam - rho) * M_Da ^ 2) / (1 + lam * M_Da ^ 2)) =
      ((rho - lam) * M_Da ^ 2 - 1) / (1 + lam * M_Da ^ 2) := by ring
  rw [spdSpectralRate_def, ← hneg]; by_contra hlt; push Not at hlt; rw [max_lt_iff] at hlt; linarith

/-- Strict contractivity `spdSpectralRate lam rho β_a M_Da < 1` for `ρ ∈ (0, 2λ)` and `0 < β_a`. -/
theorem spdSpectralRate_lt_one {lam rho β_a M_Da : ℝ} (hlam : 0 < lam) (hrho : 0 < rho)
    (hrho_lt : rho < 2 * lam) (hβ : 0 < β_a) (hle : β_a ≤ M_Da) :
    spdSpectralRate lam rho β_a M_Da < 1 := by
  have hM : 0 < M_Da := hβ.trans_le hle
  rw [spdSpectralRate_def, max_lt_iff]
  exact ⟨(div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hβ]),
    (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hM])⟩

/-- Worst-case modal contraction factor equals `spdSpectralRate lam rho σ_1 σ_{N_⊥}`. -/
theorem max_modal_rate_eq_spdSpectralRate {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} (E : GeneralizedSPDEigenbasis a D) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) (hN : 0 < Module.finrank ℝ Q) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun j ↦ |(1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)|) =
      spdSpectralRate lam rho (E.σ ⟨0, hN⟩)
        (E.σ ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩) := by
  let jMin : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
  let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
  let f (j : Fin (Module.finrank ℝ Q)) : ℝ :=
    (1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)
  have hneg_max : -f jMax = ((rho - lam) * (E.σ jMax) ^ 2 - 1) / (1 + lam * (E.σ jMax) ^ 2) := by
    dsimp only [f]; ring
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro j _
    have h1 := modalRatio_antitone_on hlam hrho (sq_nonneg _)
      (pow_le_pow_left₀ (E.σ_pos jMin).le (E.σ_monotone (show jMin ≤ j from Nat.zero_le j.1)) 2)
    have h2 := modalRatio_antitone_on hlam hrho (sq_nonneg _)
      (pow_le_pow_left₀ (E.σ_pos j).le
        (E.σ_monotone (show j ≤ jMax from Nat.le_sub_one_of_lt j.isLt)) 2)
    rw [spdSpectralRate_def, ← hneg_max]
    exact abs_le.mpr ⟨by linarith [le_max_right (f jMin) (-f jMax)],
      h1.trans (le_max_left (f jMin) (-f jMax))⟩
  · rw [spdSpectralRate_def, ← hneg_max, max_le_iff]
    exact ⟨(le_abs_self (f jMin)).trans (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ jMin)),
      (neg_le_abs (f jMax)).trans (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ jMax))⟩

private lemma modal_factor_split {lam rho σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) {n : ℕ}
    (hn : 1 ≤ n) :
    |1 + (lam - rho) * σ ^ 2| ^ (2 * (n - 1)) / |1 + lam * σ ^ 2| ^ (2 * n) =
      |(1 + (lam - rho) * σ ^ 2) / (1 + lam * σ ^ 2)| ^ (2 * (n - 1)) *
        (1 / |1 + lam * σ ^ 2| ^ 2) := by
  have hden : 1 + lam * σ ^ 2 ≠ 0 := by positivity
  rw [abs_div, div_pow, show 2 * n = 2 * (n - 1) + 2 by omega, pow_add]
  field_simp [abs_ne_zero.mpr hden]

/-- Sharp geometric error bounds for the two-parameter iterated penalty method in terms of
`r = spdSpectralRate lam rho (energyInfSupConstant a D) (energyOpNorm a D)`. -/
theorem iterPenalty_spd_geometric_bounds {V Q : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} (E : GeneralizedSPDEigenbasis a D) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
    {uX : V} {pX : Q} (hsol : IsSaddleSolution a D F G uX pX) (hN : 0 < Module.finrank ℝ Q) :
    let r := spdSpectralRate lam rho (energyInfSupConstant a D) (energyOpNorm a D)
    (∀ n : ℕ, ‖pX - iterPenaltyP a D lam rho F G n‖ ≤ r ^ n * ‖pX‖) ∧
      (∀ {n : ℕ}, 1 ≤ n → energyNorm a (uX - iterPenaltyU a D lam rho F G n) ≤
        r ^ (n - 1) * energyNorm a (uX - iterPenaltyU a D lam rho F G 1)) ∧
      (∀ {n : ℕ}, 1 ≤ n →
        ‖(InnerProductSpace.toDual ℝ Q).symm G - D (iterPenaltyU a D lam rho F G n)‖ ≤
          r ^ (n - 1) *
            ‖(InnerProductSpace.toDual ℝ Q).symm G - D (iterPenaltyU a D lam rho F G 1)‖) := by
  intro r
  let jMin : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
  let jMax : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
  have hr_eq : r = spdSpectralRate lam rho (E.σ jMin) (E.σ jMax) := by
    dsimp only [r]; rw [energyInfSupConstant_eq_sigma_min E hN, energyOpNorm_eq_sigma_max E hN]
  have hr_nn : 0 ≤ r := hr_eq ▸ spdSpectralRate_nonneg hlam hrho (E.σ_pos jMin).le
    (E.σ_monotone (show jMin ≤ jMax from Nat.zero_le jMax.1))
  have hmod_le (j : Fin (Module.finrank ℝ Q)) :
      |(1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)| ≤ r := by
    rw [hr_eq, ← max_modal_rate_eq_spdSpectralRate E hlam hrho hN]
    exact Finset.le_sup' (fun k ↦ |(1 + (lam - rho) * (E.σ k) ^ 2) / (1 + lam * (E.σ k) ^ 2)|)
      (Finset.mem_univ j)
  obtain ⟨hr_coeff, -⟩ := iterPenalty_spd_modal_coeffs E rho hlam hsol
  obtain ⟨hu1, -, hd1⟩ := iterPenalty_spd_error_equalities E rho hlam hsol le_rfl
  refine ⟨fun n ↦ ?_, fun {n} hn ↦ ?_, fun {n} hn ↦ ?_⟩
  · have hp_all (m : ℕ) : ‖pX - iterPenaltyP a D lam rho F G m‖ ^ 2 =
        ∑ j, |(1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)| ^ (2 * m) *
          ((1 / (E.σ j) ^ 2) * (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) ^ 2) := by
      have hs := E.psi.sum_sq_norm_inner_right (pX - iterPenaltyP a D lam rho F G m)
      simp only [Real.norm_eq_abs, sq_abs] at hs; rw [← hs]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hr_coeff m j, mul_pow, mul_pow, inv_pow, one_div, pow_sq_eq_abs_pow_two_mul]; ring
    have hp0 : ‖pX‖ ^ 2 = ∑ j, (1 / (E.σ j) ^ 2) * (F (E.zt j) - (E.σ j)⁻¹ * G (E.psi j)) ^ 2 := by
      simpa using hp_all 0
    refine le_of_sq_le_sq_of_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg hr_nn _) (norm_nonneg _)) ?_
    rw [hp_all n, mul_pow, ← pow_mul', hp0, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hmod_le j) _) (by positivity)
  · obtain ⟨hun, -, -⟩ := iterPenalty_spd_error_equalities E rho hlam hsol hn
    refine le_of_sq_le_sq_of_nonneg (energyNorm_nonneg _ _)
      (mul_nonneg (pow_nonneg hr_nn _) (energyNorm_nonneg _ _)) ?_
    rw [hun, mul_pow, ← pow_mul', hu1, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
    rw [modal_factor_split hlam (E.σ_pos j) hn, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmod_le j) _) (by positivity)
  · obtain ⟨-, -, hdn⟩ := iterPenalty_spd_error_equalities E rho hlam hsol hn
    refine le_of_sq_le_sq_of_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg hr_nn _) (norm_nonneg _)) ?_
    rw [hdn, mul_pow, ← pow_mul', hd1, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
    have hsplit : (E.σ j) ^ 2 * |1 + (lam - rho) * (E.σ j) ^ 2| ^ (2 * (n - 1)) /
        |1 + lam * (E.σ j) ^ 2| ^ (2 * n) =
        |(1 + (lam - rho) * (E.σ j) ^ 2) / (1 + lam * (E.σ j) ^ 2)| ^ (2 * (n - 1)) *
          ((E.σ j) ^ 2 / |1 + lam * (E.σ j) ^ 2| ^ 2) := by
      rw [mul_div_assoc, modal_factor_split hlam (E.σ_pos j) hn]; ring
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hmod_le j) _) (by positivity)

/-- Global convergence of `(iterPenaltyU, iterPenaltyP)` to `(uX, pX)` as `n → ∞` under `(A3)` and
LBB stability on finite-dimensional real Hilbert spaces for every `0 < lam` and `ρ ∈ (0, 2λ)`. -/
theorem iterPenalty_tendsto_spd {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {αt β lam rho : ℝ}
    (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hlam : 0 < lam) (hrho : 0 < rho) (hrho_lt : rho < 2 * lam)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    Filter.Tendsto (fun n ↦ (iterPenaltyU a D lam rho F G n, iterPenaltyP a D lam rho F G n))
      Filter.atTop (nhds (uX, pX)) := by
  let E := canonicalSPDEigenbasis hA3 hβ
  have hαt_pos := hA3.satisfiesA2.pos
  have hnorm_le_energy (v : V) : ‖v‖ ≤ (Real.sqrt αt)⁻¹ * energyNorm a v := by
    refine le_of_sq_le_sq_of_nonneg (norm_nonneg v)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (energyNorm_nonneg a v)) ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hαt_pos.le, le_inv_mul_iff₀ hαt_pos]
    have hcoer := hA3.satisfiesA2.coercive v
    rwa [energyNorm_sq ((mul_nonneg hαt_pos.le (sq_nonneg ‖v‖)).trans hcoer)]
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ Q) with h0 | hN
  · have hsub : Subsingleton Q := Module.finrank_zero_iff.mp h0
    have hemp : (Finset.univ : Finset (Fin (Module.finrank ℝ Q))) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun j ↦ absurd j.isLt (by omega)⟩
    refine ⟨tendsto_nhds_of_eventually_eq ?_,
      tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun _ ↦
        @Subsingleton.elim Q hsub _ _)⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨hun, -, -⟩ := iterPenalty_spd_error_equalities E rho hlam hsol hn
    simp only [hemp, Finset.sum_empty] at hun
    have hnorm0 : ‖uX - iterPenaltyU a D lam rho F G n‖ ≤ 0 := by
      simpa [sq_eq_zero_iff.mp hun] using hnorm_le_energy (uX - iterPenaltyU a D lam rho F G n)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))).symm
  · obtain ⟨hp_bd, hu_bd, -⟩ := iterPenalty_spd_geometric_bounds E hlam hrho hsol hN
    let r := spdSpectralRate lam rho (energyInfSupConstant a D) (energyOpNorm a D)
    let j0 : Fin (Module.finrank ℝ Q) := ⟨0, hN⟩
    let jM : Fin (Module.finrank ℝ Q) := ⟨Module.finrank ℝ Q - 1, Nat.sub_lt hN zero_lt_one⟩
    have hr_eq : r = spdSpectralRate lam rho (E.σ j0) (E.σ jM) := by
      dsimp only [r]; rw [energyInfSupConstant_eq_sigma_min E hN, energyOpNorm_eq_sigma_max E hN]
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (hr_eq ▸ spdSpectralRate_nonneg hlam hrho (E.σ_pos j0).le
        (E.σ_monotone (show j0 ≤ jM from Nat.zero_le jM.1)))
      (hr_eq ▸ spdSpectralRate_lt_one hlam hrho hrho_lt (E.σ_pos j0)
        (E.σ_monotone (show j0 ≤ jM from Nat.zero_le jM.1)))
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · let C : ℝ := (Real.sqrt αt)⁻¹ * energyNorm a (uX - iterPenaltyU a D lam rho F G 1)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ r ^ (n - 1) * C) 1).mp
          (by simpa using hpow0.mul_const C))
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [norm_sub_rev]
      calc ‖uX - iterPenaltyU a D lam rho F G n‖
          ≤ (Real.sqrt αt)⁻¹ * energyNorm a (uX - iterPenaltyU a D lam rho F G n) :=
            hnorm_le_energy _
        _ ≤ (Real.sqrt αt)⁻¹ * (r ^ (n - 1) * energyNorm a (uX - iterPenaltyU a D lam rho F G 1)) :=
            mul_le_mul_of_nonneg_left (hu_bd hn) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = r ^ (n - 1) * C := by ring
    · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hpow0.mul_const ‖pX‖)
      rw [norm_sub_rev]; exact hp_bd n

end SpectralRateAndConvergence

/-! ### 6. Non-Degenerate Intended-Domain Sanity Check (`V = ℝ³`, `Q = ℝ²`, `σ_1 = 1 < 2 = σ_2`) -/

section Witness

/-- Anisotropic symmetric coercive bilinear form `a(u, v) = 4 u_0 v_0 + u_1 v_1 + 9 u_2 v_2`. -/
def spdWitnessA : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (4 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) +
    (9 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))

/-- Surjective constraint operator `D(u) = (u_1, 6 u_2)` with `dim (kerD) = 1` and `σ = ![1, 2]`. -/
def spdWitnessD : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single 0 1) +
    (6 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single 1 1)

@[simp] lemma spdWitnessA_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    spdWitnessA u v = 4 * (u 0 * v 0) + u 1 * v 1 + 9 * (u 2 * v 2) := by simp [spdWitnessA]
@[simp] lemma spdWitnessD_apply_zero (u : EuclideanSpace ℝ (Fin 3)) : (spdWitnessD u) 0 = u 1 := by
  simp [spdWitnessD]
@[simp] lemma spdWitnessD_apply_one (u : EuclideanSpace ℝ (Fin 3)) :
    (spdWitnessD u) 1 = 6 * u 2 := by simp [spdWitnessD]

/-- `spdWitnessA` satisfies Assumption `(A3)` with coercivity constant `1`. -/
theorem spdWitness_satisfiesA3 : SatisfiesA3 spdWitnessA 1 := by
  rw [satisfiesA3_def, isSymmForm_def, satisfiesA2_def]
  refine ⟨fun u v ↦ by simp; ring, zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, spdWitnessA_apply]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

/-- `DStar spdWitnessD` satisfies the LBB inf–sup condition with constant `1`. -/
theorem spdWitness_infSup : (DStar spdWitnessD).SatisfiesInfSupWith 1 := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun q ↦ ?_⟩; rw [one_mul]
  let v : EuclideanSpace ℝ (Fin 3) :=
    q 0 • EuclideanSpace.single 1 1 + q 1 • EuclideanSpace.single 2 1
  have hv_norm : ‖v‖ = ‖q‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg q),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]; simp [v]
  have hinner : ‖q‖ ^ 2 ≤ DStar spdWitnessD q v := by
    rw [DStar_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [v]; nlinarith [sq_nonneg (q 1)]
  rcases eq_or_ne ‖q‖ 0 with hq0 | hq_ne
  · rw [hq0]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq_ne))
    calc ‖q‖ * ‖q‖ = ‖q‖ ^ 2 := (sq ‖q‖).symm
      _ ≤ ‖DStar spdWitnessD q v‖ := hinner.trans ((Real.norm_eq_abs _).symm ▸ le_abs_self _)
      _ ≤ ‖DStar spdWitnessD q‖ * ‖q‖ := hv_norm ▸ (DStar spdWitnessD q).le_opNorm v

private lemma mem_kerD_spdWitnessD (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ kerD spdWitnessD ↔ u 1 = 0 ∧ u 2 = 0 := by
  rw [mem_kerD_iff]; refine ⟨fun h ↦ ⟨by simpa using congr($h 0), ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h2 := congr($h 1); simp at h2; linarith
  · ext k; fin_cases k <;> simp [h1, h2]

private lemma finrank_kerD_spdWitnessD : Module.finrank ℝ (kerD spdWitnessD) = 1 := by
  have hsum := finrank_kerD_add_finrank_Q
    ((spdWitness_satisfiesA3.satisfiesA1 (D := spdWitnessD)).isSaddleWellPosed spdWitness_infSup)
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hQ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  omega

/-- Explicit rational generalized SPD eigenbasis on `(spdWitnessA, spdWitnessD)` (`σ = ![1, 2]`). -/
def spdWitnessEigenbasis : GeneralizedSPDEigenbasis spdWitnessA spdWitnessD :=
  let hdimQ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let hdimKer := finrank_kerD_spdWitnessD
  let zVec : Fin (Module.finrank ℝ (kerD spdWitnessD)) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  let ztVec : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ if (j : ℕ) = 0 then EuclideanSpace.single 1 1
      else (1 / 3 : ℝ) • EuclideanSpace.single 2 1
  let σVec : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ :=
    fun j ↦ if (j : ℕ) = 0 then 1 else 2
  have hz_mem (i) : zVec i ∈ kerD spdWitnessD :=
    (mem_kerD_spdWitnessD _).mpr ⟨by simp [zVec], by simp [zVec]⟩
  have hzt_mem (j) : ztVec j ∈ leftAOrth spdWitnessA spdWitnessD :=
    mem_leftAOrth_iff.mpr fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := (mem_kerD_spdWitnessD w).mp hw
      by_cases hj : (j : ℕ) = 0 <;> simp [ztVec, hj, hw1, hw2]
  have hfin2 {P : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → Prop}
      (h0 : P ⟨0, by simp⟩) (h1 : P ⟨1, by simp⟩) (i) : P i := by
    rcases i with ⟨_ | _ | n, hi⟩
    · exact h0
    · exact h1
    · omega
  { z := zVec, zt := ztVec, σ := σVec, symm := spdWitness_satisfiesA3.symm, z_mem := hz_mem
    z_a_orthonormal := fun i j ↦ by
      have hij : i = j := Fin.ext (by omega); subst hij; simp [zVec]; norm_num
    span_z := le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hz_mem i) fun u hu ↦ by
      obtain ⟨hu1, hu2⟩ := (mem_kerD_spdWitnessD u).mp hu
      let i0 : Fin (Module.finrank ℝ (kerD spdWitnessD)) := ⟨0, by omega⟩
      rw [show u = (2 * u 0) • zVec i0 by ext k; fin_cases k <;> simp [zVec, hu1, hu2]; ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, rfl⟩)
    zt_mem := hzt_mem
    zt_a_orthonormal := hfin2 (hfin2 (by simp [ztVec]) (by simp [ztVec]))
      (hfin2 (by simp [ztVec]) (by simp [ztVec]; norm_num))
    span_zt := le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hzt_mem j) fun u hu ↦ by
      have hu0 : u 0 = 0 := by
        have h := (mem_leftAOrth_iff.mp hu) (EuclideanSpace.single 0 1)
          ((mem_kerD_spdWitnessD _).mpr ⟨by simp, by simp⟩)
        simp at h; linarith
      let j0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨0, by omega⟩
      let j1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨1, by omega⟩
      rw [show u = u 1 • ztVec j0 + (3 * u 2) • ztVec j1 by
        ext k; fin_cases k <;> simp [ztVec, j0, j1, hu0]; ring]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j1, rfl⟩))
    σ_pos := hfin2 (by simp [σVec]) (by simp [σVec])
    σ_monotone := hfin2 (hfin2 (by simp [σVec]) (by simp [σVec]))
      (hfin2 (by intro h; simp at h) (by simp [σVec]))
    inner_D_zt := fun i j ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      revert i j
      exact hfin2
        (hfin2 (by simp [ztVec, σVec]) (by simp [ztVec]))
        (hfin2 (by simp [ztVec]) (by simp [ztVec, σVec]; norm_num)) }

/-- Canonical generalized SPD eigenbasis on `(spdWitnessA, spdWitnessD)` has `dim (kerD) = 1`,
`dim Q = 2`, distinct singular values `σ_1 = 1 < 2 = σ_2`, `β_{X, a} = 1`, and `M_{D, a} = 2`. -/
theorem spdWitness_canonical_singularValues :
    Module.finrank ℝ (kerD spdWitnessD) = 1 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      energyInfSupConstant spdWitnessA spdWitnessD = 1 ∧
      energyOpNorm spdWitnessA spdWitnessD = 2 ∧
      (canonicalSPDEigenbasis spdWitness_satisfiesA3 spdWitness_infSup).σ ⟨0, by simp⟩ <
        (canonicalSPDEigenbasis spdWitness_satisfiesA3 spdWitness_infSup).σ ⟨1, by simp⟩ := by
  have hdimQ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hN2 : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by omega
  have hβ_eq : energyInfSupConstant spdWitnessA spdWitnessD = 1 := by
    rw [energyInfSupConstant_eq_sigma_min spdWitnessEigenbasis hN2]; simp [spdWitnessEigenbasis]
  have hM_eq : energyOpNorm spdWitnessA spdWitnessD = 2 := by
    rw [energyOpNorm_eq_sigma_max spdWitnessEigenbasis hN2]; simp [spdWitnessEigenbasis]
  let Ec := canonicalSPDEigenbasis spdWitness_satisfiesA3 spdWitness_infSup
  have hEc0 : Ec.σ ⟨0, by simp⟩ = 1 := by
    rw [← energyInfSupConstant_eq_sigma_min Ec (by simp), hβ_eq]
  have hEc1 : Ec.σ ⟨1, by simp⟩ = 2 := by
    have hmax := energyOpNorm_eq_sigma_max Ec hN2
    have hidx : (⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1,
        Nat.sub_lt hN2 zero_lt_one⟩ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) =
        ⟨1, by simp⟩ := Fin.ext (by simp [hdimQ])
    rw [hidx] at hmax; linarith
  exact ⟨finrank_kerD_spdWitnessD, hdimQ, hβ_eq, hM_eq, by linarith⟩

end Witness

end Papers.arxiv_2605_27069
end
