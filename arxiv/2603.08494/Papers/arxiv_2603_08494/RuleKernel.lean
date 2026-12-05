module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkai Li, "First-Order Geometry,
   Spectral Compression, and Structural Compatibility under Bounded Computation",
   arXiv:2603.08494, https://arxiv.org/abs/2603.08494. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2603_08494.GeometricSetting

/-!
# Spectral Compression and Rule Kernel Approximation

Formalization of Section 5 (Theorem 2) of Changkai Li, *First-Order Geometry, Spectral Compression,
and Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`).

## Main declarations

* `Papers.arxiv_2603_08494.IsCompGeometryOp.posEigenval`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.posEigenvec`, and
  `Papers.arxiv_2603_08494.IsCompGeometryOp.eigenspace_zero_eq_orthogonal`: the decreasingly
  ordered positive eigenvalues, corresponding orthonormal eigenvectors spanning the reachable
  subspace `V`, and characterization of the `0`-eigenspace as `Vᗮ`.
* `Papers.arxiv_2603_08494.IsCompGeometryOp.eq_sum_posEigenval_rankOne` and
  `Papers.arxiv_2603_08494.IsCompGeometryOp.moorePenroseInverse_eq_sum_inv_posEigenval_rankOne`:
  spectral decompositions of `H_C` and `H_C.moorePenroseInverse`.
* `Papers.arxiv_2603_08494.spectralRuleKernel`,
  `Papers.arxiv_2603_08494.spectralRuleKernelResidual`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.ruleKernel`, and
  `Papers.arxiv_2603_08494.IsCompGeometryOp.ruleKernelResidual`: rank-`k` rule-kernel truncation
  and residual operators.
* `Papers.arxiv_2603_08494.dominantSpectralRuleKernel`: the complementary truncation retaining the
  `k` largest inverse eigenvalues `(λᵢ)⁻¹` of `H_C.moorePenroseInverse`.
* `IsCompGeometryOp.moorePenroseInverse_eq_spectralRuleKernel_add_residual`,
  `IsCompGeometryOp.norm_sq_spectralRuleKernelResidual`,
  `IsCompGeometryOp.norm_sq_dominantSpectralRuleKernelResidual`,
  `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel`, and
  `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel`:
  residual norm-squared identities and sharp operator-norm bounds for Theorem 2, together with
  manifold specializations `Papers.arxiv_2603_08494.ruleKernelApproximation` and
  `Papers.arxiv_2603_08494.dominantRuleKernelApproximation`.

## Source correspondence

Corresponds to `main.tex` (lines 393–517):
* Section 5.1 ("Spectral Structure of the Computational Operator", lines 395–420):
  `IsCompGeometryOp.posEigenval`, `IsCompGeometryOp.posEigenvec`,
  `IsCompGeometryOp.eigenspace_zero_eq_orthogonal`,
  `IsCompGeometryOp.eq_sum_posEigenval_rankOne`,
  `IsCompGeometryOp.moorePenroseInverse_eq_sum_inv_posEigenval_rankOne`.
* Section 5.2 ("Definition of the Rule Kernel", lines 422–435): `spectralRuleKernel` and
  `IsCompGeometryOp.ruleKernel`.
* Section 5.3–5.4 ("Main Result" and "Proof", Theorem 2, "Low-Rank Approximation of First-Order
  Direction", lines 436–517):
  `IsCompGeometryOp.moorePenroseInverse_eq_spectralRuleKernel_add_residual`,
  `IsCompGeometryOp.norm_sq_spectralRuleKernelResidual`,
  `IsCompGeometryOp.norm_sq_dominantSpectralRuleKernelResidual`,
  `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel`,
  `IsCompGeometryOp.opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel`,
  `ruleKernelApproximation`, and `dominantRuleKernelApproximation`.
-/

@[expose] public section

namespace Papers.arxiv_2603_08494

open Bundle
open scoped Manifold

section SpectralHelpers

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Sum of weighted rank-one self-projections `∑ i ∈ s, c i • rankOne ℝ (u i) (u i)`. -/
noncomputable def spectralSum {ι : Type*} (s : Finset ι) (u : ι → W) (c : ι → ℝ) :
    W →L[ℝ] W :=
  ∑ i ∈ s, c i • InnerProductSpace.rankOne ℝ (u i) (u i)

/-- Unfolding lemma for `spectralSum`. -/
theorem spectralSum_def {ι : Type*} (s : Finset ι) (u : ι → W) (c : ι → ℝ) :
    spectralSum s u c = ∑ i ∈ s, c i • InnerProductSpace.rankOne ℝ (u i) (u i) :=
  rfl

/-- Evaluation of `spectralSum` on any vector `x`. -/
@[simp]
theorem spectralSum_apply {ι : Type*} (s : Finset ι) (u : ι → W) (c : ι → ℝ) (x : W) :
    spectralSum s u c x = ∑ i ∈ s, (c i * inner ℝ (u i) x) • u i := by
  simp only [spectralSum_def, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

/-- For an orthonormal family `u`, `‖spectralSum s u c x‖ ^ 2 = ∑ i ∈ s, c i ^ 2 * ⟪u i, x⟫ ^ 2`. -/
theorem norm_sq_spectralSum_apply {ι : Type*} {s : Finset ι} {u : ι → W}
    (hu : Orthonormal ℝ u) (c : ι → ℝ) (x : W) :
    ‖spectralSum s u c x‖ ^ 2 = ∑ i ∈ s, c i ^ 2 * inner ℝ (u i) x ^ 2 := by
  classical
  rw [spectralSum_apply, ← real_inner_self_eq_norm_sq]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j ∈ s, inner ℝ (u i) (u j) = if i = j then (1 : ℝ) else 0 := fun j _ ↦
    orthonormal_iff_ite.mp hu i j
  calc ∑ j ∈ s, (c j * inner ℝ (u j) x) * ((c i * inner ℝ (u i) x) * inner ℝ (u i) (u j))
      = ∑ j ∈ s, (c j * inner ℝ (u j) x) *
          ((c i * inner ℝ (u i) x) * (if i = j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hinner j hj]
    _ = ∑ j ∈ s, if i = j then (c i ^ 2 * inner ℝ (u i) x ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · subst hij; ring
        · ring
    _ = c i ^ 2 * inner ℝ (u i) x ^ 2 := by
        simp [Finset.sum_ite_eq, ‹i ∈ s›]

/-- Action of `spectralSum` on a basis vector `u j` when `j ∈ s`. -/
theorem spectralSum_apply_of_mem {ι : Type*} {s : Finset ι} {u : ι → W}
    (hu : Orthonormal ℝ u) (c : ι → ℝ) {j : ι} (hj : j ∈ s) :
    spectralSum s u c (u j) = c j • u j := by
  classical
  rw [spectralSum_apply]
  have hterm : ∀ i ∈ s, (c i * inner ℝ (u i) (u j)) • u i =
      if i = j then c j • u j else 0 := fun i _ ↦ by
    rw [orthonormal_iff_ite.mp hu i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hj]

/-- Exact operator norm of `spectralSum s u c` for an orthonormal family `u` and nonnegative
weights `c` on a nonempty finset `s`. -/
theorem opNorm_spectralSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : ι → W} (hu : Orthonormal ℝ u) {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    ‖spectralSum s u c‖ = s.sup' hs c := by
  set M := s.sup' hs c
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (hc i₀ hi₀).trans (Finset.le_sup' c hi₀)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun x ↦ ?_
    have hsq : ‖spectralSum s u c x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [norm_sq_spectralSum_apply hu, mul_pow]
      calc ∑ i ∈ s, c i ^ 2 * inner ℝ (u i) x ^ 2
          ≤ ∑ i ∈ s, M ^ 2 * inner ℝ (u i) x ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hci : c i ≤ M := Finset.le_sup' c hi
            gcongr
            exact hc i hi
        _ = M ^ 2 * ∑ i ∈ s, ‖inner ℝ (u i) x‖ ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
        _ ≤ M ^ 2 * ‖x‖ ^ 2 := by
            gcongr
            exact hu.sum_inner_products_le x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs c
    have hM_eq : M = c i₀ := hi₀_eq
    rw [hM_eq]
    have hnorm1 : ‖u i₀‖ = 1 := hu.1 i₀
    have happly : ‖spectralSum s u c (u i₀)‖ = c i₀ := by
      rw [spectralSum_apply_of_mem hu c hi₀, norm_smul, Real.norm_of_nonneg (hc i₀ hi₀), hnorm1,
        mul_one]
    calc c i₀ = ‖spectralSum s u c (u i₀)‖ := happly.symm
      _ ≤ ‖spectralSum s u c‖ * ‖u i₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖spectralSum s u c‖ := by rw [hnorm1, mul_one]

end SpectralHelpers

section EigenStructure

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}

private lemma eigenvalues_nonneg (hOp : IsCompGeometryOp V H_C)
    (i : Fin (Module.finrank ℝ W)) :
    0 ≤ hOp.isSymmetric.eigenvalues rfl i :=
  eigenvalue_nonneg_of_nonneg (hOp.isSymmetric.hasEigenvalue_eigenvalues rfl i) hOp.inner_nonneg

private lemma card_fin_ge_eq (n m : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ m ≤ k.1).card = n - m := by
  have hbij : (Finset.univ.filter fun k : Fin n ↦ m ≤ k.1).card = (Finset.Ico m n).card := by
    refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_Ico.mpr ⟨hk, k.2⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro x hx
      rcases Finset.mem_Ico.mp hx with ⟨hmx, hxn⟩
      exact ⟨⟨x, hxn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmx⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma eigenvalue_pos_iff_lt_finrank (hOp : IsCompGeometryOp V H_C)
    (i : Fin (Module.finrank ℝ W)) :
    0 < hOp.isSymmetric.eigenvalues rfl i ↔ i.1 < Module.finrank ℝ V := by
  let n := Module.finrank ℝ W
  let r := Module.finrank ℝ V
  let eig : Fin n → ℝ := hOp.isSymmetric.eigenvalues rfl
  have hanti : Antitone eig := hOp.isSymmetric.eigenvalues_antitone rfl
  have hnonneg : ∀ j : Fin n, 0 ≤ eig j := eigenvalues_nonneg hOp
  have hker_dim : Module.finrank ℝ (LinearMap.ker H_C) = n - r := by
    have hsum := LinearMap.finrank_range_add_finrank_ker H_C
    rw [hOp.range_eq] at hsum
    omega
  have hcard : (Finset.univ.filter fun j : Fin n ↦ eig j = 0).card = n - r := by
    have h0 := hOp.isSymmetric.card_filter_eigenvalues_eq rfl 0
    rw [Module.End.eigenspace_zero, hker_dim] at h0
    exact h0
  have hzero_iff : ∀ j : Fin n, eig j = 0 ↔ r ≤ j.1 := by
    intro j
    constructor
    · intro hj
      by_contra hlt
      push Not at hlt
      have hsub : Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun k : Fin n ↦ eig k = 0) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact le_antisymm (hj ▸ hanti (Fin.mk_le_mk.mpr hk)) (hnonneg k)
      have hcard_ge := Finset.card_le_card hsub
      rw [card_fin_ge_eq n j.1, hcard] at hcard_ge
      omega
    · intro hrj
      by_contra hne
      have hposj : 0 < eig j := lt_of_le_of_ne (hnonneg j) (Ne.symm hne)
      have hsub : Finset.univ.filter (fun k : Fin n ↦ eig k = 0) ⊆
          Finset.univ.filter (fun k : Fin n ↦ j.1 + 1 ≤ k.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hle
        push Not at hle
        have hjk : eig j ≤ eig k := hanti (Fin.mk_le_mk.mpr (by omega))
        rw [hk] at hjk
        linarith
      have hcard_le := Finset.card_le_card hsub
      rw [card_fin_ge_eq n (j.1 + 1), hcard] at hcard_le
      omega
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    exact hpos.ne' ((hzero_iff i).mpr hge)
  · intro hlt
    exact lt_of_le_of_ne (hnonneg i) fun h0 ↦ by
      have := (hzero_iff i).mp h0.symm
      omega

namespace IsCompGeometryOp

/-- The positive eigenvalues `λ₁ ≥ λ₂ ≥ ... ≥ λᵣ > 0` of a computational geometry operator
`H_C`, indexed by `Fin (Module.finrank ℝ V)`. -/
noncomputable def posEigenval (hOp : IsCompGeometryOp V H_C)
    (i : Fin (Module.finrank ℝ V)) : ℝ :=
  hOp.isSymmetric.eigenvalues rfl (Fin.castLE (Submodule.finrank_le V) i)

/-- The orthonormal eigenvectors `u₁, ..., uᵣ` of `H_C` corresponding to its positive
eigenvalues, spanning `V`. -/
noncomputable def posEigenvec (hOp : IsCompGeometryOp V H_C)
    (i : Fin (Module.finrank ℝ V)) : W :=
  hOp.isSymmetric.eigenvectorBasis rfl (Fin.castLE (Submodule.finrank_le V) i)

/-- Every `hOp.posEigenval i` is strictly positive. -/
theorem posEigenval_pos (hOp : IsCompGeometryOp V H_C) (i : Fin (Module.finrank ℝ V)) :
    0 < hOp.posEigenval i :=
  (eigenvalue_pos_iff_lt_finrank hOp _).mpr i.2

/-- The positive eigenvalues `hOp.posEigenval` are sorted in nonincreasing order. -/
theorem posEigenval_antitone (hOp : IsCompGeometryOp V H_C) :
    Antitone hOp.posEigenval := fun _ _ hij ↦
  hOp.isSymmetric.eigenvalues_antitone rfl hij

/-- The family `hOp.posEigenvec` is orthonormal. -/
theorem orthonormal_posEigenvec (hOp : IsCompGeometryOp V H_C) :
    Orthonormal ℝ hOp.posEigenvec :=
  (hOp.isSymmetric.eigenvectorBasis rfl).orthonormal.comp _ (Fin.castLE_injective _)

/-- Eigenvalue equation for `hOp.posEigenvec`: `H_C (u i) = λ i • u i`. -/
theorem apply_posEigenvec (hOp : IsCompGeometryOp V H_C) (i : Fin (Module.finrank ℝ V)) :
    H_C (hOp.posEigenvec i) = hOp.posEigenval i • hOp.posEigenvec i :=
  hOp.isSymmetric.apply_eigenvectorBasis rfl _

/-- Every positive-eigenvalue eigenvector lies in `V`. -/
theorem posEigenvec_mem (hOp : IsCompGeometryOp V H_C) (i : Fin (Module.finrank ℝ V)) :
    hOp.posEigenvec i ∈ V := by
  have hpos : hOp.posEigenval i ≠ 0 := (hOp.posEigenval_pos i).ne'
  have hmem : hOp.posEigenvec i ∈ LinearMap.range H_C := by
    refine ⟨(hOp.posEigenval i)⁻¹ • hOp.posEigenvec i, ?_⟩
    rw [map_smul, hOp.apply_posEigenvec, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  rwa [hOp.range_eq] at hmem

/-- The positive-eigenvalue eigenvectors span `V`. -/
theorem span_posEigenvec_eq (hOp : IsCompGeometryOp V H_C) :
    Submodule.span ℝ (Set.range hOp.posEigenvec) = V := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hOp.posEigenvec_mem i
  · rw [finrank_span_eq_card hOp.orthonormal_posEigenvec.linearIndependent, Fintype.card_fin]

omit [FiniteDimensional ℝ W] in
/-- The `0`-eigenspace of `H_C` equals `Vᗮ`, matching `ker H_C = Vᗮ`. -/
theorem eigenspace_zero_eq_orthogonal (hOp : IsCompGeometryOp V H_C) :
    Module.End.eigenspace H_C 0 = Vᗮ := by
  rw [Module.End.eigenspace_zero, hOp.ker_eq]

/-- Spectral decomposition of any computational geometry operator along an arbitrary
orthonormal eigenvector family spanning `V`. -/
theorem eq_sum_rankOne_of_eigenfamily (hOp : IsCompGeometryOp V H_C) {r : ℕ}
    {u : Fin r → W} (hu : Orthonormal ℝ u) (hspan : Submodule.span ℝ (Set.range u) = V)
    {lam : Fin r → ℝ} (heig : ∀ i, H_C (u i) = lam i • u i) :
    H_C = (spectralSum Finset.univ u lam).toLinearMap := by
  ext x
  rw [ContinuousLinearMap.coe_coe, spectralSum_apply]
  have hdec : x = V.starProjection x + Vᗮ.starProjection x :=
    (V.starProjection_add_starProjection_orthogonal x).symm
  have hker : Vᗮ.starProjection x ∈ LinearMap.ker H_C := by
    rw [hOp.ker_eq]
    exact Vᗮ.starProjection_apply_mem x
  have hproj_mem : V.starProjection x ∈ Submodule.span ℝ (Set.range u) := by
    rw [hspan]
    exact V.starProjection_apply_mem x
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hproj_mem
  have hL : H_C x = ∑ i : Fin r, (c i * lam i) • u i := by
    nth_rw 1 [hdec, map_add, LinearMap.mem_ker.mp hker, add_zero, ← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i, smul_smul]
  have hR_inner : ∀ i : Fin r, inner ℝ (u i) x = c i := by
    intro i
    have horth : inner ℝ (u i) (Vᗮ.starProjection x) = 0 := by
      have hui : u i ∈ V := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
      exact (Submodule.mem_orthogonal V _).mp (Vᗮ.starProjection_apply_mem x) (u i) hui
    calc inner ℝ (u i) x
        = inner ℝ (u i) (V.starProjection x + Vᗮ.starProjection x) := by rw [← hdec]
      _ = inner ℝ (u i) (∑ j : Fin r, c j • u j) + inner ℝ (u i) (Vᗮ.starProjection x) := by
          rw [inner_add_right, hc]
      _ = ∑ j : Fin r, c j * inner ℝ (u i) (u j) := by
          rw [horth, add_zero, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right]
      _ = c i := by
          simp only [orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hR_inner i, mul_comm]

/-- Spectral decomposition of `H_C.moorePenroseInverse` along any orthonormal eigenvector
family spanning `V`. -/
theorem moorePenroseInverse_eq_sum_rankOne_of_eigenfamily (hOp : IsCompGeometryOp V H_C) {r : ℕ}
    {u : Fin r → W} (hu : Orthonormal ℝ u) (hspan : Submodule.span ℝ (Set.range u) = V)
    {lam : Fin r → ℝ} (hpos : ∀ i, 0 < lam i) (heig : ∀ i, H_C (u i) = lam i • u i) :
    H_C.moorePenroseInverse =
      (spectralSum Finset.univ u (fun i ↦ (lam i)⁻¹)).toLinearMap := by
  let B : W →ₗ[ℝ] W := (spectralSum Finset.univ u (fun i ↦ (lam i)⁻¹)).toLinearMap
  have hH_eq := hOp.eq_sum_rankOne_of_eigenfamily hu hspan heig
  have hu_mem : ∀ i, u i ∈ V := fun i ↦ hspan ▸ Submodule.subset_span ⟨i, rfl⟩
  have hBu : ∀ i : Fin r, B (u i) = (lam i)⁻¹ • u i := fun i ↦
    spectralSum_apply_of_mem hu (fun j ↦ (lam j)⁻¹) (Finset.mem_univ i)
  have hB_ker : ∀ w ∈ Vᗮ, B w = 0 := by
    intro w hw
    change spectralSum Finset.univ u (fun i ↦ (lam i)⁻¹) w = 0
    rw [spectralSum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hiw : inner ℝ (u i) w = 0 := (Submodule.mem_orthogonal V w).mp hw (u i) (hu_mem i)
    simp [hiw]
  have hHB : H_C ∘ₗ B = V.starProjection.toLinearMap := by
    ext x
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have hdec : x = V.starProjection x + Vᗮ.starProjection x :=
      (V.starProjection_add_starProjection_orthogonal x).symm
    have hproj_mem : V.starProjection x ∈ Submodule.span ℝ (Set.range u) := by
      rw [hspan]
      exact V.starProjection_apply_mem x
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hproj_mem
    have hBx : B x = ∑ i : Fin r, (c i * (lam i)⁻¹) • u i := by
      nth_rw 1 [hdec, map_add, hB_ker _ (Vᗮ.starProjection_apply_mem x), add_zero, ← hc, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hBu i, smul_smul]
    change H_C (B x) = V.starProjection x
    rw [hBx, map_sum]
    calc ∑ i : Fin r, H_C ((c i * (lam i)⁻¹) • u i)
        = ∑ i : Fin r, (c i * ((lam i)⁻¹ * lam i)) • u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, heig i, smul_smul, mul_assoc]
      _ = ∑ i : Fin r, c i • u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inv_mul_cancel₀ (hpos i).ne', mul_one]
      _ = V.starProjection x := hc
  have hBH : B ∘ₗ H_C = V.starProjection.toLinearMap := by
    ext x
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have hdec : x = V.starProjection x + Vᗮ.starProjection x :=
      (V.starProjection_add_starProjection_orthogonal x).symm
    have hker : Vᗮ.starProjection x ∈ LinearMap.ker H_C := by
      rw [hOp.ker_eq]
      exact Vᗮ.starProjection_apply_mem x
    have hproj_mem : V.starProjection x ∈ Submodule.span ℝ (Set.range u) := by
      rw [hspan]
      exact V.starProjection_apply_mem x
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hproj_mem
    nth_rw 1 [hdec, map_add, LinearMap.mem_ker.mp hker, add_zero, ← hc, map_sum, map_sum]
    calc ∑ i : Fin r, B (H_C (c i • u i))
        = ∑ i : Fin r, (c i * (lam i * (lam i)⁻¹)) • u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, heig i, map_smul, map_smul, hBu i, smul_smul, smul_smul, mul_assoc]
      _ = ∑ i : Fin r, c i • u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_inv_cancel₀ (hpos i).ne', mul_one]
      _ = V.starProjection x := hc
  have hmp : H_C.IsMoorePenroseInverse B := by
    refine
      { comp_comp_self := ?_
        comp_comp_self' := ?_
        isSymmetric_comp := hHB ▸ V.starProjection_isSymmetric
        isSymmetric_comp' := hBH ▸ V.starProjection_isSymmetric }
    · rw [← LinearMap.comp_assoc, hHB]
      ext x
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact V.starProjection_eq_self_iff.mpr (hOp.range_eq ▸ LinearMap.mem_range_self H_C x)
    · rw [← LinearMap.comp_assoc, hBH]
      ext x
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      have hBxV : B x ∈ V := by
        change spectralSum Finset.univ u (fun i ↦ (lam i)⁻¹) x ∈ V
        rw [spectralSum_apply]
        exact Submodule.sum_mem V fun i _ ↦ V.smul_mem _ (hu_mem i)
      exact V.starProjection_eq_self_iff.mpr hBxV
  exact ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse H_C).mp hmp).symm

/-- Spectral decomposition of `H_C` in terms of `hOp.posEigenval` and `hOp.posEigenvec`. -/
theorem eq_sum_posEigenval_rankOne (hOp : IsCompGeometryOp V H_C) :
    H_C = (spectralSum Finset.univ hOp.posEigenvec hOp.posEigenval).toLinearMap :=
  hOp.eq_sum_rankOne_of_eigenfamily hOp.orthonormal_posEigenvec hOp.span_posEigenvec_eq
    hOp.apply_posEigenvec

/-- Spectral decomposition of `H_C.moorePenroseInverse` in terms of `hOp.posEigenval` and
`hOp.posEigenvec`. -/
theorem moorePenroseInverse_eq_sum_inv_posEigenval_rankOne (hOp : IsCompGeometryOp V H_C) :
    H_C.moorePenroseInverse =
      (spectralSum Finset.univ hOp.posEigenvec (fun i ↦ (hOp.posEigenval i)⁻¹)).toLinearMap :=
  hOp.moorePenroseInverse_eq_sum_rankOne_of_eigenfamily hOp.orthonormal_posEigenvec
    hOp.span_posEigenvec_eq hOp.posEigenval_pos hOp.apply_posEigenvec

end IsCompGeometryOp

end EigenStructure

section RuleKernel

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The rank-`k` rule kernel associated with an eigenfamily `(u, lam)` of positive eigenvalues:
`H_{C,k}† := ∑_{i < k} λᵢ⁻¹ uᵢ ⊗ uᵢᵀ`. -/
noncomputable def spectralRuleKernel {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ) (k : ℕ) :
    W →L[ℝ] W :=
  spectralSum (Finset.univ.filter fun i : Fin r ↦ i.1 < k) u (fun i ↦ (lam i)⁻¹)

/-- Unfolding lemma for `spectralRuleKernel`. -/
theorem spectralRuleKernel_def {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ) (k : ℕ) :
    spectralRuleKernel u lam k =
      spectralSum (Finset.univ.filter fun i : Fin r ↦ i.1 < k) u (fun i ↦ (lam i)⁻¹) :=
  rfl

/-- The rank-`k` truncation residual operator `R_k := ∑_{k ≤ i < r} λᵢ⁻¹ uᵢ ⊗ uᵢᵀ`. -/
noncomputable def spectralRuleKernelResidual {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ)
    (k : ℕ) : W →L[ℝ] W :=
  spectralSum (Finset.univ.filter fun i : Fin r ↦ k ≤ i.1) u (fun i ↦ (lam i)⁻¹)

/-- Unfolding lemma for `spectralRuleKernelResidual`. -/
theorem spectralRuleKernelResidual_def {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ) (k : ℕ) :
    spectralRuleKernelResidual u lam k =
      spectralSum (Finset.univ.filter fun i : Fin r ↦ k ≤ i.1) u (fun i ↦ (lam i)⁻¹) :=
  rfl

/-- The dominant-mode rank-`k` rule kernel keeping the `k` largest singular values of `H_C†`,
corresponding to indices `r - k ≤ i < r` when `lam` is antitone. -/
noncomputable def dominantSpectralRuleKernel {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ)
    (k : ℕ) : W →L[ℝ] W :=
  spectralSum (Finset.univ.filter fun i : Fin r ↦ r - k ≤ i.1) u (fun i ↦ (lam i)⁻¹)

/-- Unfolding lemma for `dominantSpectralRuleKernel`. -/
theorem dominantSpectralRuleKernel_def {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ) (k : ℕ) :
    dominantSpectralRuleKernel u lam k =
      spectralSum (Finset.univ.filter fun i : Fin r ↦ r - k ≤ i.1) u (fun i ↦ (lam i)⁻¹) :=
  rfl

/-- The complementary residual operator for `dominantSpectralRuleKernel`, summing indices
`i < r - k`. -/
noncomputable def dominantSpectralRuleKernelResidual {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ)
    (k : ℕ) : W →L[ℝ] W :=
  spectralSum (Finset.univ.filter fun i : Fin r ↦ i.1 < r - k) u (fun i ↦ (lam i)⁻¹)

/-- Unfolding lemma for `dominantSpectralRuleKernelResidual`. -/
theorem dominantSpectralRuleKernelResidual_def {r : ℕ} (u : Fin r → W) (lam : Fin r → ℝ)
    (k : ℕ) :
    dominantSpectralRuleKernelResidual u lam k =
      spectralSum (Finset.univ.filter fun i : Fin r ↦ i.1 < r - k) u (fun i ↦ (lam i)⁻¹) :=
  rfl

variable [FiniteDimensional ℝ W] {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}

namespace IsCompGeometryOp

/-- Canonical rank-`k` rule kernel `H_{C,k}†` built from `hOp.posEigenvec` and
`hOp.posEigenval`. -/
noncomputable def ruleKernel (hOp : IsCompGeometryOp V H_C) (k : ℕ) : W →L[ℝ] W :=
  spectralRuleKernel hOp.posEigenvec hOp.posEigenval k

/-- Unfolding lemma for `IsCompGeometryOp.ruleKernel`. -/
theorem ruleKernel_def (hOp : IsCompGeometryOp V H_C) (k : ℕ) :
    hOp.ruleKernel k = spectralRuleKernel hOp.posEigenvec hOp.posEigenval k :=
  rfl

/-- Canonical rank-`k` rule-kernel residual operator. -/
noncomputable def ruleKernelResidual (hOp : IsCompGeometryOp V H_C) (k : ℕ) : W →L[ℝ] W :=
  spectralRuleKernelResidual hOp.posEigenvec hOp.posEigenval k

/-- Unfolding lemma for `IsCompGeometryOp.ruleKernelResidual`. -/
theorem ruleKernelResidual_def (hOp : IsCompGeometryOp V H_C) (k : ℕ) :
    hOp.ruleKernelResidual k = spectralRuleKernelResidual hOp.posEigenvec hOp.posEigenval k :=
  rfl

omit [FiniteDimensional ℝ W] in
private lemma spectralSum_split_lt {r : ℕ} (u : Fin r → W) (c : Fin r → ℝ) (m : ℕ) :
    spectralSum Finset.univ u c =
      spectralSum (Finset.univ.filter fun i : Fin r ↦ i.1 < m) u c +
        spectralSum (Finset.univ.filter fun i : Fin r ↦ m ≤ i.1) u c := by
  ext x
  simp only [spectralSum_def, add_apply, sum_apply]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin r ↦ i.1 < m)
      (Finset.univ.filter fun i : Fin r ↦ m ≤ i.1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  have hunion : (Finset.univ.filter fun i : Fin r ↦ i.1 < m) ∪
      (Finset.univ.filter fun i : Fin r ↦ m ≤ i.1) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.lt_or_ge i.1 m
  rw [← Finset.sum_union hdisj, hunion]

/-- **Theorem 2 (spectral decomposition of `H_C† g`)**: for any orthonormal eigenfamily
`(u, lam)` of `H_C` spanning `V` with positive eigenvalues, `H_C†` splits into `H_{C,k}†` plus
`R_k`. -/
theorem moorePenroseInverse_eq_spectralRuleKernel_add_residual (hOp : IsCompGeometryOp V H_C)
    {r : ℕ} {u : Fin r → W} (hu : Orthonormal ℝ u) (hspan : Submodule.span ℝ (Set.range u) = V)
    {lam : Fin r → ℝ} (hpos : ∀ i, 0 < lam i) (heig : ∀ i, H_C (u i) = lam i • u i)
    (k : ℕ) (g : W) :
    H_C.moorePenroseInverse g =
      spectralRuleKernel u lam k g + spectralRuleKernelResidual u lam k g := by
  have hmp := hOp.moorePenroseInverse_eq_sum_rankOne_of_eigenfamily hu hspan hpos heig
  have hsplit := spectralSum_split_lt u (fun i ↦ (lam i)⁻¹) k
  have hval := LinearMap.congr_fun hmp g
  rw [hval]
  exact DFunLike.congr_fun hsplit g

omit [FiniteDimensional ℝ W] in
/-- **Theorem 2 (squared norm of the residual)**:
`‖R_k(g)‖² = ∑_{k ≤ i < r} λᵢ⁻² |⟪g, uᵢ⟫|²`. -/
theorem norm_sq_spectralRuleKernelResidual {r : ℕ} {u : Fin r → W} (hu : Orthonormal ℝ u)
    (lam : Fin r → ℝ) (k : ℕ) (g : W) :
    ‖spectralRuleKernelResidual u lam k g‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ k ≤ i.1),
        (lam i)⁻¹ ^ 2 * |inner ℝ g (u i)| ^ 2 := by
  rw [spectralRuleKernelResidual_def, norm_sq_spectralSum_apply hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (u i) g, sq_abs]

omit [FiniteDimensional ℝ W] in
/-- Squared norm of the dominant-mode truncation residual:
`‖R_k(g)‖² = ∑_{i < r - k} λᵢ⁻² |⟪g, uᵢ⟫|²`. -/
theorem norm_sq_dominantSpectralRuleKernelResidual {r : ℕ} {u : Fin r → W}
    (hu : Orthonormal ℝ u) (lam : Fin r → ℝ) (k : ℕ) (g : W) :
    ‖dominantSpectralRuleKernelResidual u lam k g‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < r - k),
        (lam i)⁻¹ ^ 2 * |inner ℝ g (u i)| ^ 2 := by
  rw [dominantSpectralRuleKernelResidual_def, norm_sq_spectralSum_apply hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (u i) g, sq_abs]

/-- **Theorem 2 (repaired operator-norm bound)**: when `λ₀ ≥ λ₁ ≥ ... ≥ λ_{r-1} > 0` and
`k < r`, the operator norm of `H_C† - H_{C,k}†` equals `λ_{r-1}⁻¹` (the inverse of the
smallest positive eigenvalue of `H_C`, rather than `λ_k⁻¹`). -/
theorem opNorm_moorePenroseInverse_sub_spectralRuleKernel (hOp : IsCompGeometryOp V H_C)
    {r : ℕ} {u : Fin r → W} (hu : Orthonormal ℝ u) (hspan : Submodule.span ℝ (Set.range u) = V)
    {lam : Fin r → ℝ} (hpos : ∀ i, 0 < lam i) (hanti : Antitone lam)
    (heig : ∀ i, H_C (u i) = lam i • u i) {k : ℕ} (hk : k < r) :
    ‖H_C.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel u lam k‖ =
      (lam ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) one_pos⟩)⁻¹ := by
  have hdiff : H_C.moorePenroseInverse.toContinuousLinearMap - spectralRuleKernel u lam k =
      spectralRuleKernelResidual u lam k := by
    ext g
    rw [sub_apply, LinearMap.coe_toContinuousLinearMap',
      hOp.moorePenroseInverse_eq_spectralRuleKernel_add_residual hu hspan hpos heig k g,
      add_sub_cancel_left]
  rw [hdiff, spectralRuleKernelResidual_def]
  set s := Finset.univ.filter fun i : Fin r ↦ k ≤ i.1
  let last : Fin r := ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) one_pos⟩
  have hlast_mem : last ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, last]
    omega
  have hs : s.Nonempty := ⟨last, hlast_mem⟩
  rw [opNorm_spectralSum hs hu (fun i _ ↦ inv_nonneg.mpr (hpos i).le)]
  refine le_antisymm (Finset.sup'_le hs _ fun i _ ↦ ?_)
    (Finset.le_sup' (fun i : Fin r ↦ (lam i)⁻¹) hlast_mem)
  have hle : i ≤ last := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.2)
  exact (inv_anti₀ (hpos last) (hanti hle))

/-- **Theorem 2 (dominant-mode truncation operator-norm bound)**: when `λ₀ ≥ ... ≥ λ_{r-1} > 0`
and `k < r`, truncating to the `k` largest singular values of `H_C†` (indices `r - k ≤ i < r`)
leaves an operator-norm error of `λ_{r - 1 - k}⁻¹` (i.e. `μ_{k}⁻¹` in ascending order). -/
theorem opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel
    (hOp : IsCompGeometryOp V H_C) {r : ℕ} {u : Fin r → W} (hu : Orthonormal ℝ u)
    (hspan : Submodule.span ℝ (Set.range u) = V) {lam : Fin r → ℝ} (hpos : ∀ i, 0 < lam i)
    (hanti : Antitone lam) (heig : ∀ i, H_C (u i) = lam i • u i) {k : ℕ} (hk : k < r) :
    ‖H_C.moorePenroseInverse.toContinuousLinearMap - dominantSpectralRuleKernel u lam k‖ =
      (lam ⟨r - 1 - k, by omega⟩)⁻¹ := by
  have hsplit := spectralSum_split_lt u (fun i ↦ (lam i)⁻¹) (r - k)
  have hmp := hOp.moorePenroseInverse_eq_sum_rankOne_of_eigenfamily hu hspan hpos heig
  have hdiff : H_C.moorePenroseInverse.toContinuousLinearMap -
      dominantSpectralRuleKernel u lam k = dominantSpectralRuleKernelResidual u lam k := by
    ext g
    rw [sub_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.congr_fun hmp g]
    have hsplit_g : (spectralSum Finset.univ u (fun i ↦ (lam i)⁻¹)).toLinearMap g =
        (dominantSpectralRuleKernelResidual u lam k + dominantSpectralRuleKernel u lam k) g :=
      DFunLike.congr_fun hsplit g
    rw [hsplit_g, add_apply, add_sub_cancel_right]
  rw [hdiff, dominantSpectralRuleKernelResidual_def]
  set s := Finset.univ.filter fun i : Fin r ↦ i.1 < r - k
  let idx : Fin r := ⟨r - 1 - k, by omega⟩
  have hidx_mem : idx ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, idx]
    omega
  have hs : s.Nonempty := ⟨idx, hidx_mem⟩
  rw [opNorm_spectralSum hs hu (fun i _ ↦ inv_nonneg.mpr (hpos i).le)]
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_)
    (Finset.le_sup' (fun i : Fin r ↦ (lam i)⁻¹) hidx_mem)
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hle : i ≤ idx := Fin.mk_le_mk.mpr (by omega)
  exact inv_anti₀ (hpos idx) (hanti hle)

/-- Canonical `hOp.ruleKernel` specialization of Theorem 2 on `W`. -/
theorem norm_sq_ruleKernelResidual (hOp : IsCompGeometryOp V H_C) (k : ℕ) (g : W) :
    ‖hOp.ruleKernelResidual k g‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ V) ↦ k ≤ i.1),
        (hOp.posEigenval i)⁻¹ ^ 2 * |inner ℝ g (hOp.posEigenvec i)| ^ 2 :=
  norm_sq_spectralRuleKernelResidual hOp.orthonormal_posEigenvec hOp.posEigenval k g

/-- Canonical `hOp.ruleKernel` operator-norm error on `W` (`‖H_C† - H_{C,k}†‖ = λ_{r-1}⁻¹`). -/
theorem opNorm_moorePenroseInverse_sub_ruleKernel (hOp : IsCompGeometryOp V H_C) {k : ℕ}
    (hk : k < Module.finrank ℝ V) :
    ‖H_C.moorePenroseInverse.toContinuousLinearMap - hOp.ruleKernel k‖ =
      (hOp.posEigenval ⟨Module.finrank ℝ V - 1,
        Nat.sub_lt (Nat.zero_lt_of_lt hk) one_pos⟩)⁻¹ :=
  hOp.opNorm_moorePenroseInverse_sub_spectralRuleKernel hOp.orthonormal_posEigenvec
    hOp.span_posEigenvec_eq hOp.posEigenval_pos hOp.posEigenval_antitone
    hOp.apply_posEigenvec hk

end IsCompGeometryOp

end RuleKernel

section ManifoldTheorem2

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] [IsManifold I 1 Θ]
  [Bundle.RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

/-- **Theorem 2 (Riemannian manifold form)**: at a point `θ ∈ Θ` with gradient
`g = ∇J θ`, for any `k < dim V`, `H_C† g` decomposes as `H_{C,k}† g + R_k g` with exact
squared residual norm and sharp operator-norm error `λ_{r-1}⁻¹`. -/
theorem ruleKernelApproximation (J : Θ → ℝ) (θ : Θ)
    {V : Submodule ℝ (TangentSpace I θ)} {H_C : TangentSpace I θ →ₗ[ℝ] TangentSpace I θ}
    (hOp : IsCompGeometryOp V H_C) {k : ℕ} (hk : k < Module.finrank ℝ V) :
    let g := TauCeti.Manifold.mgradient I J θ
    H_C.moorePenroseInverse g = hOp.ruleKernel k g + hOp.ruleKernelResidual k g ∧
      ‖hOp.ruleKernelResidual k g‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ V) ↦ k ≤ i.1),
          (hOp.posEigenval i)⁻¹ ^ 2 * |inner ℝ g (hOp.posEigenvec i)| ^ 2 ∧
      ‖H_C.moorePenroseInverse.toContinuousLinearMap - hOp.ruleKernel k‖ =
        (hOp.posEigenval ⟨Module.finrank ℝ V - 1,
          Nat.sub_lt (Nat.zero_lt_of_lt hk) one_pos⟩)⁻¹ :=
  ⟨hOp.moorePenroseInverse_eq_spectralRuleKernel_add_residual hOp.orthonormal_posEigenvec
      hOp.span_posEigenvec_eq hOp.posEigenval_pos hOp.apply_posEigenvec k _,
    hOp.norm_sq_ruleKernelResidual k _,
    hOp.opNorm_moorePenroseInverse_sub_ruleKernel hk⟩

/-- **Theorem 2 (dominant-mode truncation on a Riemannian manifold)**: retaining the `k` largest
singular values of `H_C†` gives exact squared residual norm and operator-norm error
`λ_{r - 1 - k}⁻¹`. -/
theorem dominantRuleKernelApproximation (J : Θ → ℝ) (θ : Θ)
    {V : Submodule ℝ (TangentSpace I θ)} {H_C : TangentSpace I θ →ₗ[ℝ] TangentSpace I θ}
    (hOp : IsCompGeometryOp V H_C) {k : ℕ} (hk : k < Module.finrank ℝ V) :
    let g := TauCeti.Manifold.mgradient I J θ
    let Hk := dominantSpectralRuleKernel hOp.posEigenvec hOp.posEigenval k
    let Rk := dominantSpectralRuleKernelResidual hOp.posEigenvec hOp.posEigenval k
    H_C.moorePenroseInverse g = Hk g + Rk g ∧
      ‖Rk g‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Module.finrank ℝ V) ↦ i.1 < Module.finrank ℝ V - k),
          (hOp.posEigenval i)⁻¹ ^ 2 * |inner ℝ g (hOp.posEigenvec i)| ^ 2 ∧
      ‖H_C.moorePenroseInverse.toContinuousLinearMap - Hk‖ =
        (hOp.posEigenval ⟨Module.finrank ℝ V - 1 - k, by omega⟩)⁻¹ := by
  refine ⟨?_,
    IsCompGeometryOp.norm_sq_dominantSpectralRuleKernelResidual
      hOp.orthonormal_posEigenvec hOp.posEigenval k _,
    hOp.opNorm_moorePenroseInverse_sub_dominantSpectralRuleKernel
      hOp.orthonormal_posEigenvec hOp.span_posEigenvec_eq hOp.posEigenval_pos
      hOp.posEigenval_antitone hOp.apply_posEigenvec hk⟩
  have hmp := hOp.moorePenroseInverse_eq_sum_inv_posEigenval_rankOne
  have hval := LinearMap.congr_fun hmp (TauCeti.Manifold.mgradient I J θ)
  rw [hval]
  have hsplit := IsCompGeometryOp.spectralSum_split_lt hOp.posEigenvec
    (fun i ↦ (hOp.posEigenval i)⁻¹) (Module.finrank ℝ V - k)
  rw [add_comm] at hsplit
  exact DFunLike.congr_fun hsplit _

end ManifoldTheorem2

end Papers.arxiv_2603_08494
